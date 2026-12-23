/-
The tori of the common surface of a union of two three-manifolds.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.PartModel
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.SurfaceTori

/-!
# The tori of a union

Let a closed three-manifold be the union of `A` and of the reverse of `B` along an incompressible
surface `S`.  Every edge of the tree of `S` is that at a point of `S`, and its stabiliser is the
fundamental group of the component of this point.  So the tori of `S` represent the edges whose
stabilisers are torus groups.  The classes at the two sides of such an edge belong to `A` and `B`.

## Main definitions

* `UniversalPairing.boundaryClasses`: the classes of a part at a point of the surface.
* `UniversalPairing.seamMap`: the group of a component of the surface in that of the union.
* `UniversalPairing.seamLeft`, `UniversalPairing.seamRight`: the two ends of an edge.

## Main results

* `UniversalPairing.exists_smul_seam`: edges in one orbit.
* `UniversalPairing.isTorusSystem_union`: the tori.
* `UniversalPairing.sideClasses_seamLeft`, `UniversalPairing.sideClasses_seamRight`: the classes at
  the two sides of an edge.
-/

noncomputable section

open scoped Manifold ContDiff unitInterval Topology
open Set Function MulAction BordismB Topology FieldTheoryResults.UniversalPairing
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut quotient_map_trans quotient_map_symm)
open Canon.TreeSplitting (NoInversion)
open RelSimplyConnectedCover (symm_trans_trans)

namespace UniversalPairing

section Paths

variable {S N M : Type*} [TopologicalSpace S] [TopologicalSpace N] [TopologicalSpace M] {x₀ : M}

/-- The peripheral homomorphism of a composite. -/
theorem peripheral_comp_map (f : C(N, M)) (g : C(S, N)) {s : S} (γ : Path x₀ (f (g s))) :
    (peripheral f γ).comp (FundamentalGroup.map g s) = peripheral (f.comp g) γ := by
  ext c
  induction c using Path.Homotopic.Quotient.ind with
  | mk l => rfl

theorem peripheral_cast {f f' : C(S, M)} (e : f = f') {s : S} (γ : Path x₀ (f s))
    (h : f' s = f s) : peripheral f' (γ.cast rfl h) = peripheral f γ := by
  subst e
  rfl

theorem of_cast {W : Set M} {x y : M} (e : y = x) (hy : y ∈ W) (hx : x ∈ W) (γ : Path x₀ x) :
    Piece.of hy (qmk (γ.cast rfl e)) = Piece.of hx (qmk γ) := by
  subst e
  rfl

end Paths

section Sides

variable {M : Type*} [TopologicalSpace M] {K L : Set M} {x₀ : M}

/-- **The two sides of the tree of a seam** are known from the distances. -/
theorem even_dist_seamGraph_iff (hT : (seamGraph K L x₀).Connected)
    (v w : Piece x₀ K ⊕ Piece x₀ L) :
    Even ((seamGraph K L x₀).dist v w) ↔ (v.isLeft ↔ w.isLeft) := by
  let c : (seamGraph K L x₀).Coloring Bool := SimpleGraph.Coloring.mk Sum.isLeft fun {v w} h => by
    rcases v with v | v <;> rcases w with w | w
    · exact (not_seamGraph_adj_inl_inl h).elim
    · exact Bool.noConfusion
    · exact Bool.noConfusion
    · exact (not_seamGraph_adj_inr_inr h).elim
  obtain ⟨p, hp⟩ := hT.exists_walk_length_eq_dist v w
  rw [← hp]
  exact c.even_length_iff_congr p

theorem isLeft_smul (g : FundamentalGroup M x₀) (v : Piece x₀ K ⊕ Piece x₀ L) :
    (g • v).isLeft = v.isLeft := by
  cases v <;> rfl

variable (K L x₀) in
/-- No element exchanges two neighbours. -/
theorem noInversion_seamGraph : NoInversion (FundamentalGroup M x₀) (seamGraph K L x₀) := by
  rintro g (v | v) (w | w) h e
  · exact (not_seamGraph_adj_inl_inl h).elim
  · exact (Sum.inl_ne_inr e).elim
  · exact (Sum.inr_ne_inl e).elim
  · exact (not_seamGraph_adj_inr_inr h).elim

end Sides

/-- **The classes at the boundary of a part**: classes of loops in the boundary that are classes of
loops at another lifted component of the boundary. -/
def boundaryClasses {S : ClosedOrientedManifold 2} (A : SigmaManifold S) (s : S.carrier) :
    Set (PowerClass (FundamentalGroup S.carrier s)) :=
  {c | c ≠ .mk 1 ∧ ∃ e : Piece (boundaryInclusion A s) (range (boundaryInclusion A)),
    e ≠ Piece.of (mem_range_self s) (.refl _) ∧
      (c.map (FundamentalGroup.map (boundaryInclusion A) s)).Meets (stabilizer _ e)}

section Union

variable {S : ClosedOrientedManifold 2} {A B : SigmaManifold S}
  {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {b : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold 3}
  {i : A.carrier → X.carrier} {j : B.carrier → X.carrier} (h : A.IsUnionAlong B a b X i j)
  {x₀ : X.carrier}

/-- The group of a component of the surface of a union. -/
def seamMap {s : S.carrier} (γ : Path x₀ (unionLeft h (boundaryInclusion A s))) :
    FundamentalGroup S.carrier s →* FundamentalGroup X.carrier x₀ :=
  (peripheral (unionLeft h) γ).comp (FundamentalGroup.map (boundaryInclusion A) s)

/-- The end in the first part of the edge at a point of the surface. -/
def seamLeft {s : S.carrier} (γ : Path x₀ (unionLeft h (boundaryInclusion A s))) :
    Piece x₀ (range i) ⊕ Piece x₀ (range j) :=
  .inl (Piece.of (mem_range_self (f := i) _) (qmk γ))

/-- The end in the second part of the edge at a point of the surface. -/
def seamRight {s : S.carrier} (γ : Path x₀ (unionLeft h (boundaryInclusion A s))) :
    Piece x₀ (range i) ⊕ Piece x₀ (range j) :=
  .inr (Piece.of ((unionLeft_mem_range h).2 (mem_range_self s)) (qmk γ))

theorem edgeLeft_of_refl {s : S.carrier} (γ : Path x₀ (unionLeft h (boundaryInclusion A s))) :
    edgeLeft h γ (Piece.of (mem_range_self s) (.refl _)) = seamRight h γ :=
  congrArg Sum.inr (congrArg (Piece.of _) (Path.Homotopic.Quotient.trans_refl (qmk γ)))

theorem seamGraph_adj_seam {s : S.carrier} (γ : Path x₀ (unionLeft h (boundaryInclusion A s))) :
    (seamGraph (range i) (range j) x₀).Adj (seamLeft h γ) (seamRight h γ) :=
  seamGraph_adj_inl.2 ⟨_, _, _, _, rfl, rfl⟩

/-- **Every edge is that at a point of the surface.** -/
theorem exists_seam_of_adj {v w : Piece x₀ (range i) ⊕ Piece x₀ (range j)}
    (hvw : (seamGraph (range i) (range j) x₀).Adj v w) :
    ∃ (s : S.carrier) (γ : Path x₀ (unionLeft h (boundaryInclusion A s))),
      seamLeft h γ = v ∧ seamRight h γ = w ∨ seamLeft h γ = w ∧ seamRight h γ = v := by
  have key : ∀ {P w}, (seamGraph (range i) (range j) x₀).Adj (.inl P) w → ∃ (s : S.carrier)
      (γ : Path x₀ (unionLeft h (boundaryInclusion A s))), seamLeft h γ = .inl P ∧
        seamRight h γ = w := fun hvw => by
    obtain ⟨x, ⟨p, rfl⟩, hxj, c, rfl, rfl⟩ := seamGraph_adj_inl.1 hvw
    obtain ⟨s, rfl⟩ := (unionLeft_mem_range h).1 hxj
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
    exact ⟨s, γ, rfl, rfl⟩
  rcases v with v | v
  · obtain ⟨s, γ, hγ⟩ := key hvw
    exact ⟨s, γ, .inl hγ⟩
  · rcases w with w | w
    · obtain ⟨s, γ, hγ⟩ := key hvw.symm
      exact ⟨s, γ, .inr hγ⟩
    · exact (not_seamGraph_adj_inr_inr hvw).elim

/-- **There are two orbits of vertices**, one for each part. -/
theorem exists_smul_eq_vertex [ConnectedSpace A.carrier] [ConnectedSpace B.carrier] {p : A.carrier}
    {q : B.carrier} (γ : Path x₀ (unionLeft h p)) (δ : Path x₀ (unionRight h q))
    (v : Piece x₀ (range i) ⊕ Piece x₀ (range j)) :
    (∃ g : FundamentalGroup X.carrier x₀,
        g • (.inl (Piece.of (mem_range_self (f := i) p) (qmk γ)) : _ ⊕ _) = v) ∨
      ∃ g : FundamentalGroup X.carrier x₀,
        g • (.inr (Piece.of (mem_range_self (f := j) q) (qmk δ)) : _ ⊕ _) = v := by
  have hpath : ∀ (C : SigmaManifold S) [ConnectedSpace C.carrier], PathConnectedSpace C.carrier :=
    fun C _ => by
      have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) C.carrier
      exact pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := hpath A
  have := hpath B
  rcases v with v | v
  · obtain ⟨c, rfl⟩ := exists_of_range (f := unionLeft h) p v
    obtain ⟨g, hg⟩ := exists_smul_of (R := range i) (mem_range_self p) (qmk γ) c
    exact .inl ⟨g, congrArg Sum.inl hg⟩
  · obtain ⟨c, rfl⟩ := exists_of_range (f := unionRight h) q v
    obtain ⟨g, hg⟩ := exists_smul_of (R := range j) (mem_range_self q) (qmk δ) c
    exact .inr ⟨g, congrArg Sum.inr hg⟩

variable [ConnectedSpace X.carrier]

/-- **Translates of edges** are at points in the same component of the surface. -/
theorem exists_smul_seam {s t : S.carrier} (γ : Path x₀ (unionLeft h (boundaryInclusion A s)))
    (δ : Path x₀ (unionLeft h (boundaryInclusion A t))) :
    (∃ g : FundamentalGroup X.carrier x₀, g • seamLeft h γ = seamLeft h δ ∧
      g • seamRight h γ = seamRight h δ) ↔ s ∈ connectedComponent t := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.carrier
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let f : C(S.carrier, X.carrier) := (unionLeft h).comp (boundaryInclusion A)
  have hf : IsEmbedding f := (h.2.2.1.continuous.isClosedEmbedding h.2.2.2.2.1).isEmbedding.comp
    A.isBoundary_boundaryMap.2.1
  have hfK : ∀ s, f s ∈ range i ∩ range j := fun s =>
    ⟨mem_range_self _, (unionLeft_mem_range h).2 (mem_range_self s)⟩
  rw [← pathComponent_eq_connectedComponent]
  constructor
  · rintro ⟨g, h1, h2⟩
    obtain ⟨η, hη, e1⟩ := Piece.of_eq_of_iff.1 (Sum.inl_injective h1)
    obtain ⟨ζ, hζ, e2⟩ := Piece.of_eq_of_iff.1 (Sum.inr_injective h2)
    have e3 := congrArg (fun c => ((g⁻¹).toPath.trans (qmk γ)).symm.trans c) (e1.symm.trans e2)
    replace e3 := (symm_trans_trans _ _).symm.trans (e3.trans (symm_trans_trans _ _))
    obtain ⟨θ, hθ, -⟩ := exists_path_seam
      (Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡 3) (M := X.carrier)) (seamCut h) rfl
      (fun s t => (unionBicollar_mem_range_left h).trans neg_nonpos)
      (fun s t => (unionBicollar_mem_range_right h).trans neg_nonneg) (hfK s) (hfK t) hη hζ
      (Path.Homotopic.Quotient.eq.1 e3)
    obtain ⟨θ, -⟩ := exists_map_path_eq hf θ fun u => by
      obtain ⟨⟨p, hp⟩, hj⟩ := hθ u
      rw [← hp] at hj ⊢
      obtain ⟨s, rfl⟩ := (unionLeft_mem_range h).1 hj
      exact ⟨s, rfl⟩
    exact ⟨θ.symm⟩
  · rintro ⟨η⟩
    obtain ⟨g, hg⟩ := exists_smul_of (hfK s) (qmk γ) ((qmk δ).trans (qmk (η.map f.continuous)))
    rw [Piece.of_trans (hfK t) (hfK s) (qmk δ) _ fun u => hfK (η u)] at hg
    exact ⟨g, congrArg (fun e => Sum.inl (Piece.ofSubset inter_subset_left e)) hg,
      congrArg (fun e => Sum.inr (Piece.ofSubset inter_subset_right e)) hg⟩

variable (hSA : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion A) p))
  (hSB : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion B) p))
include hSA hSB

theorem seamMap_injective {s : S.carrier} (γ : Path x₀ (unionLeft h (boundaryInclusion A s))) :
    Injective (seamMap h γ) :=
  (isVertexModel_left h hSA hSB γ).injective.comp (hSA s)

/-- **The stabiliser of an edge** is the group of a component of the surface. -/
theorem range_seamMap {s : S.carrier} (γ : Path x₀ (unionLeft h (boundaryInclusion A s))) :
    (seamMap h γ).range = stabilizer _ (seamLeft h γ) ⊓ stabilizer _ (seamRight h γ) := by
  have key := isVertexModel_left h hSA hSB γ
  have h1 := stabilizer_of_range (f := boundaryInclusion A) A.isBoundary_boundaryMap.2.1 s (.refl _)
  rw [mulEquivOfPath_refl] at h1
  have h2 : (seamMap h γ).range = (stabilizer (FundamentalGroup A.carrier (boundaryInclusion A s))
      (Piece.of (W := range (boundaryInclusion A)) (mem_range_self s) (qmk (.refl _)))).map
        (peripheral (unionLeft h) γ) := by
    rw [h1, seamMap, MonoidHom.range_comp]
    rfl
  rw [h2, ← key.comap_stabilizer, Subgroup.map_comap_eq, key.range_eq]
  exact congrArg (_ ⊓ stabilizer _ ·) (edgeLeft_of_refl h γ)

include h

/-- **The stabilisers of the edges** are the groups of the components of the surface. -/
theorem exists_range_eq_of_adj {v w : Piece x₀ (range i) ⊕ Piece x₀ (range j)}
    (hvw : (seamGraph (range i) (range j) x₀).Adj v w) :
    ∃ (s : S.carrier) (θ : FundamentalGroup S.carrier s →* FundamentalGroup X.carrier x₀),
      Injective θ ∧ θ.range = stabilizer _ v ⊓ stabilizer _ w := by
  obtain ⟨s, γ, hγ⟩ := exists_seam_of_adj h hvw
  refine ⟨s, seamMap h γ, seamMap_injective h hSA hSB γ, (range_seamMap h hSA hSB γ).trans ?_⟩
  rcases hγ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [rfl, inf_comm _ _]

/-- **The classes at the first side of an edge** are known from the first part. -/
theorem sideClasses_seamLeft {s : S.carrier}
    (γ : Path x₀ (unionLeft h (boundaryInclusion A s))) :
    sideClasses (seamGraph (range i) (range j) x₀) (seamMap h γ) (seamLeft h γ) (seamRight h γ) =
      boundaryClasses A s := by
  have key := isVertexModel_left h hSA hSB γ
  have hmap : ∀ c : PowerClass (FundamentalGroup S.carrier s), c.map (seamMap h γ) =
      (c.map (FundamentalGroup.map (boundaryInclusion A) s)).map (peripheral (unionLeft h) γ) :=
    fun c => by
      obtain ⟨x, rfl⟩ := PowerClass.mk_surjective c
      rfl
  ext c
  refine and_congr_right fun _ => ⟨fun ⟨b, hb, hbq, hc⟩ => ?_, fun ⟨e, he, hc⟩ =>
    ⟨edgeLeft h γ e, key.adj e, ?_, ?_⟩⟩
  · obtain ⟨e, rfl⟩ := key.adj_iff.1 hb
    exact ⟨e, fun he => hbq (by rw [he, edgeLeft_of_refl]), key.meets_iff.1 (hmap c ▸ hc)⟩
  · rw [← edgeLeft_of_refl]
    exact key.injective_edge.ne he
  · rw [hmap]
    exact key.meets_iff.2 hc

/-- **The classes at the second side of an edge** are known from the second part. -/
theorem sideClasses_seamRight {s : S.carrier}
    (γ : Path x₀ (unionLeft h (boundaryInclusion A s))) :
    sideClasses (seamGraph (range i) (range j) x₀) (seamMap h γ) (seamRight h γ) (seamLeft h γ) =
      boundaryClasses B s := by
  have hs : unionRight h (boundaryInclusion B s) = unionLeft h (boundaryInclusion A s) :=
    ((h.2.2.2.2.2.2.2.1 _ _).2 ⟨s, rfl, rfl⟩).symm
  have key := isVertexModel_right h hSA hSB (q := boundaryInclusion B s) (γ.cast rfl hs)
  have hv : seamRight h γ = .inr (Piece.of (mem_range_self (f := j) _) (qmk (γ.cast rfl hs))) :=
    congrArg Sum.inr (of_cast hs _ _ γ).symm
  have he : edgeRight h (γ.cast rfl hs) (Piece.of (mem_range_self s) (.refl _)) = seamLeft h γ :=
    congrArg Sum.inl ((congrArg (Piece.of _) (Path.Homotopic.Quotient.trans_refl _)).trans
      (of_cast hs _ _ γ))
  have hmap : ∀ c : PowerClass (FundamentalGroup S.carrier s), c.map (seamMap h γ) =
      (c.map (FundamentalGroup.map (boundaryInclusion B) s)).map
        (peripheral (unionRight h) (γ.cast rfl hs)) := fun c => by
    obtain ⟨x, rfl⟩ := PowerClass.mk_surjective c
    have e : (unionLeft h).comp (boundaryInclusion A) = (unionRight h).comp (boundaryInclusion B) :=
      ContinuousMap.ext fun s => (h.2.2.2.2.2.2.2.1 _ _).2 ⟨s, rfl, rfl⟩
    refine congrArg PowerClass.mk ?_
    have h1 := DFunLike.congr_fun (peripheral_comp_map (unionLeft h) (boundaryInclusion A) γ) x
    have h2 := DFunLike.congr_fun (peripheral_comp_map (unionRight h) (boundaryInclusion B)
      (γ.cast rfl hs)) x
    exact h1.trans ((DFunLike.congr_fun (peripheral_cast e γ hs) x).symm.trans h2.symm)
  rw [hv]
  ext c
  refine and_congr_right fun _ => ⟨fun ⟨b, hb, hbq, hc⟩ => ?_, fun ⟨e, he', hc⟩ =>
    ⟨edgeRight h (γ.cast rfl hs) e, key.adj e, ?_, ?_⟩⟩
  · obtain ⟨e, rfl⟩ := key.adj_iff.1 hb
    exact ⟨e, fun he' => hbq (by rw [he', he]), key.meets_iff.1 (hmap c ▸ hc)⟩
  · rw [← he]
    exact key.injective_edge.ne he'
  · rw [hmap]
    exact key.meets_iff.2 hc

/-- **The tori of the surface of a union** with their two ends. -/
theorem isTorusSystem_union {J : Type*} {r : J → S.carrier}
    (γ : ∀ t, Path x₀ (unionLeft h (boundaryInclusion A (r t))))
    (hr : ∀ t t', r t ∈ connectedComponent (r t') → t = t')
    (hL : ∀ t, IsTorusGroup (⊤ : Subgroup (FundamentalGroup S.carrier (r t))))
    (hcov : ∀ s, IsTorusGroup (⊤ : Subgroup (FundamentalGroup S.carrier s)) →
      ∃ t, r t ∈ connectedComponent s) :
    IsTorusSystem (seamGraph (range i) (range j) x₀) (fun t => seamMap h (γ t))
      (fun t => seamLeft h (γ t)) fun t => seamRight h (γ t) where
  adj t := seamGraph_adj_seam h (γ t)
  injective t := seamMap_injective h hSA hSB (γ t)
  range_eq t := range_seamMap h hSA hSB (γ t)
  isTorusGroup t := by
    rw [← range_seamMap h hSA hSB, MonoidHom.range_eq_map,
      isTorusGroup_map_iff (seamMap_injective h hSA hSB (γ t))]
    exact hL t
  exists_smul_eq x y hxy hxyL := by
    obtain ⟨s, δ, hδ⟩ := exists_seam_of_adj h hxy
    have hL : IsTorusGroup (seamMap h δ).range := by
      rw [range_seamMap h hSA hSB]
      rcases hδ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxyL
      · rwa [inf_comm]
    rw [MonoidHom.range_eq_map, isTorusGroup_map_iff (seamMap_injective h hSA hSB δ)] at hL
    obtain ⟨t, ht⟩ := hcov s hL
    obtain ⟨g, hg⟩ := (exists_smul_seam h (γ t) δ).2 ht
    refine ⟨t, g, ?_⟩
    rwa [hg.1, hg.2]
  eq_of_smul_eq t t' g h1 h2 := hr t t' ((exists_smul_seam h _ _).1 ⟨g, h1, h2⟩)
  smul_ne t t' g := Sum.inl_ne_inr

end Union

end UniversalPairing
