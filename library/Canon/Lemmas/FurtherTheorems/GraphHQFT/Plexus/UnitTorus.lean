/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.Crossing
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.TorusPresentation
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.UnitColours

/-!
# A graph in the torus coloured by the unit object

## Main results

* `FurtherTheory.GraphHQFT.StateSumPresentation.stateSum_smul`: the state sum is linear in the
  colours of the coupons.
* `FurtherTheory.GraphHQFT.TorusPlexus.elem_between`: the tracks of the graph in the torus differ by
  the unit element.
* `FurtherTheory.GraphHQFT.TorusPlexus.stateSum_unit`: the state sum of this graph.
-/

open Set CategoryTheory MonoidalCategory TensorCat

universe w w' v' v'' v u' u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G}
  {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {n : G → ℕ} {R : ∀ a, Fin (n a) → C}
  {D : Type u'} [Category.{v''} D] [MonoidalCategory D] [RightRigidCategory D]
  [PivotalCategoryB D] {F : D ⥤ C} [F.Monoidal]

private theorem finsum_mul_left {ι : Sort*} (b : k) (f : ι → k) :
    ∑ᶠ i, b * f i = b * ∑ᶠ i, f i :=
  (smul_finsum b f).symm

omit [RightRigidCategory D] [PivotalCategoryB D] in
theorem couponWeight_smul {m n : ℕ} {A : Fin m → D} {B : Fin n → D}
    {f g : tensorObj A ⟶ tensorObj B} {a : k} (h : F.map f = a • F.map g)
    (i : Fin (m + 1) → C) (j : Fin (n + 1) → C) (x : ∀ l, i l.castSucc ⟶ F.obj (A l) ⊗ i l.succ)
    (y : ∀ l, F.obj (B l) ⊗ j l.succ ⟶ j l.castSucc) :
    couponWeight k F f i j x y = a * couponWeight k F g i j x y := by
  unfold couponWeight
  split_ifs
  · rw [h]
    simp
  · simp

theorem switchPair_congr {rises : Bool} {W W' : C} {near far : Bool → Fin 3 → C}
    {y : ∀ i, far true i ⟶ W ⊗ far false i} {κ κ' : ∀ A, A ⊗ W ⟶ W' ⊗ A} {s s' : Bool → ℕ}
    (h : rises → κ (near true 0) = κ' (near true 0))
    (h' : ¬ rises → κ (far true 0) = κ' (far true 0)) :
    switchPair k rises near far y κ s s' = switchPair k rises near far y κ' s s' := by
  cases rises
  · exact congrArg (fun f => passBack k _ (passFront k (y 2) _ _ s' f) _ _ s) (h' (by simp))
  · exact congrArg (passFront k _ _ _ s) (h rfl)

namespace StateSumPresentation

variable {P : GGraph X x} {Q : StateSumPresentation P} {U : P.graph.Leg → D}
  {V : Fin P.graph.arcs → D}
  {κ κ' : ∀ (l : P.graph.Leg) (A : C), A ⊗ F.obj (signed (l.tip.2 != false) (V l.tip.1)) ⟶
    F.obj (signed (l.tip.2 != false) (U l)) ⊗ A}
  {f g : ∀ c : Fin P.graph.coupons,
    tensorObj (fun i => signed (((P.graph.legs c false).get i).2 != false) (U ⟨c, false, i⟩)) ⟶
      tensorObj fun i => signed (((P.graph.legs c true).get i).2 != true) (U ⟨c, true, i⟩)}

/-- The state sum is linear in the colours of the coupons. -/
theorem stateSum_smul {a : Fin P.graph.coupons → k} (h : ∀ c, F.map (f c) = a c • F.map (g c)) :
    Q.stateSum φ R F U V κ f = (∏ c, a c) * Q.stateSum φ R F U V κ g := by
  simp only [stateSum, couponWeight_smul (h _), Finset.prod_mul_distrib, mul_left_comm _ (∏ c, a c),
    finsum_mul_left]

/-- Only the crossings with the faces in front of the arcs count. -/
theorem stateSum_congr_crossing
    (h : ∀ (z : Q.FaceColouring φ n) l, Q.rises l →
      κ l (z.obj R (Q.near l, true) 0) = κ' l (z.obj R (Q.near l, true) 0))
    (h' : ∀ (z : Q.FaceColouring φ n) l, ¬ Q.rises l →
      κ l (z.obj R (Q.far l, true) 0) = κ' l (z.obj R (Q.far l, true) 0)) :
    Q.stateSum (k := k) φ R F U V κ f = Q.stateSum φ R F U V κ' f := by
  have key (z : Q.FaceColouring φ n) (s m o l) :
      strip (k := k) R z F U V κ s m o l = strip R z F U V κ' s m o l := by
    rw [strip_eq_switchPair, strip_eq_switchPair, switchPair_congr (h z l) (h' z l)]
  simp only [stateSum, key]

end StateSumPresentation

namespace TorusPlexus

open StateSumPresentation

variable {f : C(TorusCobordism.Torus, X)} {hf : ∀ s (n : ℤ) z, f (wind (s, n / 3, z)) = x}

theorem exists_hasEdgeHolonomy : ∃ α, HQFT.HasEdgeHolonomy (presentation f hf).T f φ α := by
  have hα (e : (presentation f hf).T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
      ∃ p : Path x x, ∀ t, p t =
        f ((presentation f hf).T.edgePath (v := e.1.1) (w := e.1.2) e.2.2 t) :=
    ⟨(((presentation f hf).T.edgePath (v := e.1.1) (w := e.1.2) e.2.2).map f.continuous).cast
      ((presentation f hf).map_vertex e.1.1).symm ((presentation f hf).map_vertex e.1.2).symm,
      fun _ => rfl⟩
  choose p hp using hα
  exact ⟨fun e => φ (.mk (p e)), fun e => ⟨p e, hp e, rfl⟩⟩

/-- The edges of the strips have the holonomy `1`. -/
theorem holonomy_eq_one {α} (hα : HQFT.HasEdgeHolonomy (presentation f hf).T f φ α) {a : Fin 2}
    {e : (presentation f hf).T.Simplex 1}
    (he : (presentation f hf).T.simplex e.1 ⊆ (leg x a).strip) :
    α ((presentation f hf).T.ordEdgeEquiv.symm e) = 1 := by
  obtain ⟨p, hp, hα⟩ := hα ((presentation f hf).T.ordEdgeEquiv.symm e)
  suffices h : p = .refl x by
    rw [← hα, h, ← FundamentalGroup.Concat.one_eq_mk_refl, map_one]
  refine Path.ext (funext fun t => (hp t).trans ?_)
  have hm : (presentation f hf).T.edgePath ((presentation f hf).T.ordEdgeEquiv.symm e).2.2 t ∈
      (presentation f hf).T.simplex e.1 := by
    refine (TriangulationB.mem_simplex_iff_symm _).2 fun v hv => ?_
    have h₀ : v ≠ e.vertex 0 := fun h => hv (h ▸ Finset.orderEmbOfFin_mem _ _ _)
    have h₁ : v ≠ e.vertex 1 := fun h => hv (h ▸ Finset.orderEmbOfFin_mem _ _ _)
    refine (congrArg (fun y => y.1 v)
      ((presentation f hf).T.toHomeomorph.symm_apply_apply _)).trans ?_
    change (1 - (t : ℝ)) • ((presentation f hf).T.complex.vertex (e.vertex 0) : _ → ℝ) v +
      (t : ℝ) • ((presentation f hf).T.complex.vertex (e.vertex 1) : _ → ℝ) v = 0
    rw [AbstractSimplicialComplex.coe_vertex, AbstractSimplicialComplex.coe_vertex,
      Pi.single_eq_of_ne h₀, Pi.single_eq_of_ne h₁]
    simp
  have hl := he hm
  rw [strip_leg] at hl
  obtain ⟨q, -, hq⟩ := hl
  exact (congrArg f hq.symm).trans (by simpa using hf (((a : ℕ) + q.1) / 3) 0 (q.2 / 3))

/-- The faces in front of the arc have the label `1`. -/
theorem colour_eq_one {n : G → ℕ} (z : (presentation f hf).FaceColouring φ n) (l : (graph x).Leg)
    {t} (ht : t = (presentation f hf).near l ∨ t = (presentation f hf).far l) (o : Bool)
    (j : Fin 3) : (z.colour (Quot.mk _ ((t, o), j))).1 = 1 := by
  obtain ⟨α, hα⟩ := exists_hasEdgeHolonomy (φ := φ) (f := f) (hf := hf)
  refine ((isLabel_iff φ (fun _ => rfl) hα _ _).1 (z.isLabel _)).trans ?_
  rw [inv_eq_one]
  revert ht
  refine forall_leg x (p := fun l => t = (presentation f hf).near l ∨
    t = (presentation f hf).far l → _) (fun a ht => holonomy_eq_one hα (a := a) ?_) l
  have hm : (presentation f hf).T.simplex (t.face j).1 ⊆ (presentation f hf).T.simplex t.1 :=
    fun w hw => (TriangulationB.mem_simplex_iff_symm _).2 fun v hv =>
      (TriangulationB.mem_simplex_iff_symm _).1 hw v fun h => hv (Finset.mem_of_mem_erase h)
  refine hm.trans (((presentation f hf).strip_eq (leg x a)).symm ▸ ?_)
  obtain rfl | rfl := ht
  exacts [subset_union_left, subset_union_right]

/-- The tracks of the arc and of the coupons agree. -/
theorem elem_between (l : (gGraph f hf).graph.Leg) :
    GGraph.elem φ (p := (presentation f hf).point (.inl l.tip.1))
      (q := (presentation f hf).point (.inr l.1))
      (((presentation f hf).track (.inl l.tip.1)).trans
        (GGraph.leg ((presentation f hf).track (.inr l.1)) l.2.1 l.2.2).symm) = 1 := by
  refine forall_leg x (p := fun l : (gGraph f hf).graph.Leg =>
    GGraph.elem φ (p := (presentation f hf).point (.inl l.tip.1))
      (q := (presentation f hf).point (.inr l.1))
      (((presentation f hf).track (.inl l.tip.1)).trans
        (GGraph.leg ((presentation f hf).track (.inr l.1)) l.2.1 l.2.2).symm) = 1) (fun a => ?_) l
  refine (congrArg (GGraph.elem φ (p := (presentation f hf).point (.inl (0 : Fin 1)))
    (q := (presentation f hf).point (.inl (0 : Fin 1)))) ?_).trans (GGraph.elem_refl φ)
  have h {u v : ↥(graph x).supportᶜ} (p : Path u v) : Path.Homotopic.Quotient.trans
      (.mk (.refl v)) (Path.Homotopic.Quotient.trans (.mk p.symm) (.mk p)).symm = .refl v := by
    rw [Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.symm_trans]
    exact (Path.Homotopic.Quotient.refl_trans _).trans (congrArg _ Path.refl_symm)
  match a with
  | 0 => exact h ((graph x).legPath (0 : Fin 2) true (0 : Fin 1))
  | 1 => exact h ((graph x).legPath (1 : Fin 2) false (0 : Fin 1))

theorem isSingularManifold :
    (presentation f hf).T.complex.toPreAbstractSimplicialComplex.IsSingularManifold := by
  have h := TorusCobordism.isSingularManifold.map
    (f := TorusCobordism.triangulation.reindexVertex number) (Equiv.injective _)
  have e : (presentation f hf).T.complex.toPreAbstractSimplicialComplex =
      (TorusKuhn.complex 3).toPreAbstractSimplicialComplex.map
        (TorusCobordism.triangulation.reindexVertex number) := by
    refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ⟨fun hs => ?_, ?_⟩)
    · obtain ⟨t, ht, rfl⟩ := TriangulationB.exists_image_reindexVertex hs
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact (TriangulationB.image_mem_reindex_faces_iff _).2 ht
  exact e ▸ h

/-- **A graph coloured by the unit object** in the torus, with scalars on its coupons, is worth
their product times the state sum invariant of the torus with its map. -/
theorem stateSum_unit {γ : Grading G C} (hγ : γ.IsGFusion k)
    (hR : ∀ a, γ.IsRepresentativeSimples k a (R a))
    (hdim : PivotalCategoryB.categoryDim k (R 1) ≠ 0)
    {κ : ∀ (l : (gGraph f hf).graph.Leg) (A : C), A ⊗ F.obj (signed (l.tip.2 != false) (𝟙_ D)) ⟶
      F.obj (signed (l.tip.2 != false) (𝟙_ D)) ⊗ A}
    (hκ : ∀ l A, γ.component 1 A → κ l A = unitCrossing D F (l.tip.2 != false) A)
    {g : ∀ c : Fin (gGraph f hf).graph.coupons,
      tensorObj (fun i => signed ((((gGraph f hf).graph.legs c false).get i).2 != false) (𝟙_ D)) ⟶
        tensorObj fun i => signed ((((gGraph f hf).graph.legs c true).get i).2 != true) (𝟙_ D)}
    {a : Fin (gGraph f hf).graph.coupons → k} (hg : ∀ c, F.map (g c) = a c • F.map
      ((tensorUnit fun i =>
          signedUnit ((((gGraph f hf).graph.legs c false).get i).2 != false)).hom ≫
        (tensorUnit fun i =>
          signedUnit ((((gGraph f hf).graph.legs c true).get i).2 != true)).inv)) {z : k}
    (hz : HQFT.IsGradedStateSum k γ φ (gGraph f hf).space.orientation.toOrientation f z) :
    (presentation f hf).stateSum φ R F (fun _ => 𝟙_ D) (fun _ => 𝟙_ D) κ g = (∏ c, a c) * z := by
  refine (StateSumPresentation.stateSum_smul (Q := presentation f hf) (φ := φ) (R := R) hg).trans
    (congrArg (_ * ·) ?_)
  have hcol (c : (presentation f hf).FaceColouring φ n) (l : (gGraph f hf).graph.Leg) {t}
      (ht : t = (presentation f hf).near l ∨ t = (presentation f hf).far l) (o : Bool) (j : Fin 3) :
      γ.component 1 (c.obj R (t, o) j) := by
    have h {b : G} (hb : b = 1) {A : C} (hA : γ.component b A) : γ.component 1 A := hb ▸ hA
    exact h (colour_eq_one c l ht o j) ((hR _).mem _)
  refine (StateSumPresentation.stateSum_congr_crossing (Q := presentation f hf) (φ := φ) (R := R)
    (κ' := fun l A => unitCrossing D F (l.tip.2 != false) A)
    (fun c l _ => hκ _ _ (hcol c l (.inl rfl) _ _))
    fun c l _ => hκ _ _ (hcol c l (.inr rfl) _ _)).trans ?_
  obtain ⟨α, hα⟩ := exists_hasEdgeHolonomy (φ := φ) (f := f) (hf := hf)
  have : T2Space (gGraph f hf).space.W := (presentation f hf).T.toHomeomorph.t2Space
  have := ModelWithCorners.Boundaryless.of_boundary_eq_empty (presentation f hf).boundary_eq
  obtain ⟨oT, ho⟩ := (presentation f hf).isOfClass.exists_orientation_sign_eq
    (presentation f hf).isFundamentalCycle
  have hR' (p q : Σ a, Fin (n a)) (hpq : p ≠ q) (g : R p.1 p.2 ⟶ R q.1 q.2) : g = 0 := by
    obtain ⟨b, i⟩ := p
    obtain ⟨c, j⟩ := q
    by_cases h : b = c
    · subst h
      exact (hR b).eq_zero i j (fun h => hpq (h ▸ rfl)) g
    · exact γ.eq_zero_of_ne h ((hR b).mem i) ((hR c).mem j) g
  refine (StateSumPresentation.stateSum_unit φ F hγ.isNonDegenerate (fun a i => (hR a).end_scalar i)
    hR' (fun _ => rfl) hα oT ho isSingularManifold).trans ?_
  refine (hz _).1 ⟨(presentation f hf).T, oT, f, α, n, R, hR, hγ, hdim, isSingularManifold, ?_,
    .refl f, hα, rfl⟩
  rw [← oT.signedChain_sign, ho]
  exact (presentation f hf).isFundamentalCycle

end TorusPlexus

end FurtherTheory.GraphHQFT
end
