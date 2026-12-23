import Canon.DefectTQFT.Orbifold.Sum
import Canon.Lemmas.Bordism.FundamentalCycleRel
import Canon.Lemmas.DefectTQFT.StateSum.EndTriangles
import Canon.Lemmas.Triangulation.CofaceBound

/-!
# Triangulated subspaces

The ends of a triangulated bordism and the parts of a triangulated disjoint union are spaces with a
triangulation of their own, carried into the larger one by an injection that keeps the order of the
vertices.

## Main definitions

* `FurtherTheory.IsSubtriangulation`: the relation.
* `FurtherTheory.IsSubtriangulation.simplex`: the simplex of the larger triangulation.

## Main statements

* `FurtherTheory.isSubtriangulation_in`, `FurtherTheory.isSubtriangulation_out`: the ends.
* `FurtherTheory.isSubtriangulation_inl`, `FurtherTheory.isSubtriangulation_inr`: the parts.
-/

open AlgebraicTopology DefectTQFT CategoryTheory MonoidalCategory

noncomputable section

namespace FurtherTheory

variable {S Z : Type} [TopologicalSpace S] [TopologicalSpace Z]

/-- The triangulation `T₀` is the restriction of the triangulation `T` to a subspace, the image of
the injection `j`, its vertices being carried to those of `T` by `ι` in their order. -/
structure IsSubtriangulation (T₀ : TriangulationB S) (T : TriangulationB Z) (j : C(S, Z))
    (ι : Fin T₀.numVertices → Fin T.numVertices) : Prop where
  injective : Function.Injective j
  strictMono : StrictMono ι
  image_mem : ∀ s ∈ T₀.faces, s.image ι ∈ T.faces
  apply_eq : ∀ (y : T₀.complex.stdRealization) (y' : T.complex.stdRealization),
    (∀ v, (y' : Fin T.numVertices → ℝ) (ι v) = (y : Fin T₀.numVertices → ℝ) v) →
      T.toHomeomorph y' = j (T₀.toHomeomorph y)

namespace IsSubtriangulation

variable {T₀ : TriangulationB S} {T : TriangulationB Z} {j : C(S, Z)}
  {ι : Fin T₀.numVertices → Fin T.numVertices} (h : IsSubtriangulation T₀ T j ι) {d : ℕ}
include h

/-- The vertices of the subspace. -/
theorem vertex_eq (v : Fin T₀.numVertices) :
    T.toHomeomorph (T.complex.vertex (ι v)) = j (T₀.toHomeomorph (T₀.complex.vertex v)) :=
  h.apply_eq _ _ fun c => by
    simp [AbstractSimplicialComplex.coe_vertex, Pi.single_apply, h.strictMono.injective.eq_iff]

/-- A simplex of the subspace as a simplex of the space. -/
def simplex (r : T₀.Simplex d) : T.Simplex d :=
  ⟨r.1.image ι, h.image_mem _ r.2.1, by
    rw [Finset.card_image_of_injective _ h.strictMono.injective]; exact r.2.2⟩

/-- The vertices of a simplex of the subspace. -/
theorem vertex_simplex (r : T₀.Simplex d) (i : Fin (d + 1)) :
    (h.simplex r).vertex i = ι (r.vertex i) :=
  congrFun (Finset.orderEmbOfFin_unique (h.simplex r).2.2 (f := fun i => ι (r.vertex i))
    (fun i => Finset.mem_image_of_mem ι (Finset.orderEmbOfFin_mem r.1 r.2.2 i))
    (h.strictMono.comp r.vertex.strictMono)).symm i

theorem simplex_injective : Function.Injective (h.simplex (d := d)) := fun _ _ e =>
  Subtype.ext (Finset.image_injective h.strictMono.injective (congrArg Subtype.val e))

/-- The points of a simplex of the subspace. -/
theorem toSingular_simplex (r : T₀.Simplex d) (q : stdSimplex ℝ (Fin (d + 1))) :
    (h.simplex r).toSingular q = j (r.toSingular q) := by
  classical
  refine h.apply_eq _ _ fun v => ?_
  show (stdSimplex.map (h.simplex r).vertex q : Fin T.numVertices → ℝ) (ι v) =
    (stdSimplex.map r.vertex q : Fin T₀.numVertices → ℝ) v
  rw [stdSimplex.map_coe, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_congr (Finset.filter_congr fun k _ => by
    rw [h.vertex_simplex, h.strictMono.injective.eq_iff]) fun _ _ => rfl

/-- A simplex of the subspace as a singular simplex. -/
theorem toSSet_simplex (r : T₀.Simplex d) :
    (h.simplex r).toSSet = singularSimplexMap d j r.toSSet :=
  SingularSimplex.ext_toMap fun q => by
    rw [toMap_singularSimplexMap, TriangulationB.Simplex.toMap_toSSet,
      TriangulationB.Simplex.toMap_toSSet]
    exact h.toSingular_simplex r q

/-- A simplex whose barycentre lies in the subspace is one of its simplices. -/
theorem exists_simplex_eq (t : T.Simplex d) {y : S}
    (hy : j y = t.toSingular stdSimplex.barycenter) :
    ∃ r, h.simplex r = t := by
  obtain ⟨s, hs, hst⟩ := exists_face_of_barycentre_eq h.strictMono.injective h.image_mem h.apply_eq
    t.2.1 (hy.trans (TriangulationB.Simplex.toSingular_barycenter t))
  refine ⟨⟨s, hs, ?_⟩, Subtype.ext hst⟩
  rw [← Finset.card_image_of_injective s h.strictMono.injective, hst]
  exact t.2.2

/-- The image of the chain of signs on the simplices of the subspace. -/
theorem singularChainPush_signedChain (ε : T₀.Simplex d → ℤˣ) :
    singularChainPush d j (T₀.signedChain ε) =
      ∑ r, Finsupp.single (h.simplex r).toSSet ((ε r : ℤˣ) : ℤ) := by
  rw [TriangulationB.signedChain, map_sum]
  exact Finset.sum_congr rfl fun r _ => by rw [singularChainPush_single, h.toSSet_simplex]

/-- A chain of simplices of the space that is a chain of the subspace up to one that avoids it
consists, on the subspace, of the coefficients of its simplices. -/
theorem eq_sum_single {c : T.Simplex d → ℤ} {y : singularChain S d} {z : singularChain Z d}
    (hz : ∀ σ, z (singularSimplexMap d j σ) = 0)
    (hc : ∑ t, Finsupp.single t.toSSet (c t) = singularChainPush d j y + z) :
    y = ∑ r, Finsupp.single r.toSSet (c (h.simplex r)) := by
  classical
  ext σ
  have h1 := DFunLike.congr_fun hc (singularSimplexMap d j σ)
  rw [Finsupp.add_apply, hz, add_zero, singularChainPush, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_apply (singularSimplexMap_injective d h.injective)] at h1
  rw [← h1, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  refine (Finset.sum_of_injOn h.simplex h.simplex_injective.injOn (fun _ _ => Finset.mem_univ _)
    (fun t _ ht => ?_) fun r _ => ?_).symm
  · rw [Finsupp.single_apply, if_neg]
    intro he
    have hb := congrArg (fun σ => SingularSimplex.toMap σ stdSimplex.barycenter) he
    simp only [TriangulationB.Simplex.toMap_toSSet, toMap_singularSimplexMap] at hb
    obtain ⟨r, hr⟩ := h.exists_simplex_eq t hb.symm
    exact ht ⟨r, Finset.mem_coe.2 (Finset.mem_univ r), hr⟩
  · rw [h.toSSet_simplex, Finsupp.single_apply, Finsupp.single_apply]
    exact if_congr (singularSimplexMap_injective d h.injective).eq_iff.symm rfl rfl

end IsSubtriangulation

variable {m : ℕ} {X Y : BordismB.ClosedOrientedManifold m}

section Ends

variable {W : BordismB X Y} {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
  (t : BordismTriangulation W τ₁ τ₂)

/-- The source of a triangulated bordism. -/
theorem isSubtriangulation_in :
    IsSubtriangulation τ₁.toTriangulation t.toTriangulation W.inEnd t.inVertex where
  injective := W.isClosedEmbedding_inCollar_zero.injective
  strictMono := t.strictMono_inVertex
  image_mem := t.inVertex_mem
  apply_eq y y' h := t.inVertex_apply y y' (Manifold.halfLineMk 0) (by simp [Manifold.halfLineMk]) h

/-- The target of a triangulated bordism. -/
theorem isSubtriangulation_out :
    IsSubtriangulation τ₂.toTriangulation t.toTriangulation W.outEnd t.outVertex where
  injective := W.isClosedEmbedding_outCollar_zero.injective
  strictMono := t.strictMono_outVertex
  image_mem := t.outVertex_mem
  apply_eq y y' h :=
    t.outVertex_apply y y' (Manifold.halfLineMk 0) (by simp [Manifold.halfLineMk]) h

end Ends

section Parts

/-- A triangulation that has the points of a subspace with the same coordinates restricts to it. -/
theorem isSubtriangulation_of_exists {S Z : Type} [TopologicalSpace S] [TopologicalSpace Z]
    {T₀ : TriangulationB S} {T : TriangulationB Z} {j : C(S, Z)} (hj : Function.Injective j)
    {ι : Fin T₀.numVertices → Fin T.numVertices} (hι : StrictMono ι)
    (h : ∀ y : T₀.complex.stdRealization, ∃ y' : T.complex.stdRealization,
      (∀ v, (y' : Fin T.numVertices → ℝ) (ι v) = (y : Fin T₀.numVertices → ℝ) v) ∧
        T.toHomeomorph y' = j (T₀.toHomeomorph y)) : IsSubtriangulation T₀ T j ι := by
  classical
  -- the coordinates at the other vertices vanish
  have hzero : ∀ (y : T₀.complex.stdRealization) (y' : T.complex.stdRealization),
      (∀ v, (y' : Fin T.numVertices → ℝ) (ι v) = (y : Fin T₀.numVertices → ℝ) v) →
        ∀ w ∉ Set.range ι, (y' : Fin T.numVertices → ℝ) w = 0 := by
    intro y y' hy w hw
    obtain ⟨f, hf, hyf⟩ := Set.mem_iUnion₂.1 y'.2
    obtain ⟨f₀, hf₀, hyf₀⟩ := Set.mem_iUnion₂.1 y.2
    have h1 := hyf.1.2
    rw [← Finset.sum_add_sum_compl (Finset.univ.image ι), Finset.sum_image hι.injective.injOn,
      Finset.sum_congr rfl fun v _ => hy v, hyf₀.1.2] at h1
    refine (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hyf.1.1 i).1 (by linarith) w ?_
    simpa using hw
  refine ⟨hj, hι, fun s hs => ?_, fun y y' hy => ?_⟩
  · obtain ⟨y', hy', -⟩ := h (T₀.barycentreCoord s hs)
    obtain ⟨f, hf, hyf⟩ := Set.mem_iUnion₂.1 y'.2
    refine T.down_closed f hf _ (fun w hw => ?_) ((T₀.nonempty_of_mem s hs).image ι)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    refine AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hyf ((hy' v).trans_ne ?_)
    exact (if_pos hv).trans_ne (inv_ne_zero (Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨v, hv⟩).ne'))
  · obtain ⟨y'', hy'', he⟩ := h y
    rw [← he]
    refine congrArg T.toHomeomorph (Subtype.ext (funext fun w => ?_))
    by_cases hw : w ∈ Set.range ι
    · obtain ⟨v, rfl⟩ := hw
      exact (hy v).trans (hy'' v).symm
    · exact (hzero y y' hy w hw).trans (hzero y y'' hy'' w hw).symm

variable {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
  {τ : OrderedTriangulation (X ⊗ Y)}
  {f₁ : Fin τ₁.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}
  {f₂ : Fin τ₂.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}
  (h : τ.IsSum τ₁ τ₂ f₁ f₂)
include h

/-- The first part of a triangulated disjoint union. -/
theorem isSubtriangulation_inl : IsSubtriangulation τ₁.toTriangulation τ.toTriangulation
    (ContinuousMap.sumInl : C(X.carrier, X.carrier ⊕ Y.carrier)) f₁ :=
  isSubtriangulation_of_exists Sum.inl_injective h.strictMono_left h.exists_left

/-- The second part of a triangulated disjoint union. -/
theorem isSubtriangulation_inr : IsSubtriangulation τ₂.toTriangulation τ.toTriangulation
    (ContinuousMap.sumInr : C(Y.carrier, X.carrier ⊕ Y.carrier)) f₂ :=
  isSubtriangulation_of_exists Sum.inr_injective h.strictMono_right h.exists_right

end Parts

end FurtherTheory

end
