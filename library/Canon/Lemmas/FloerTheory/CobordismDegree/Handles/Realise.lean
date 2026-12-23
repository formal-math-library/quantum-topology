/-
Every one-cochain below the handles that is closed on the boundary is a primitive.
-/
import Canon.Lemmas.FloerTheory.CobordismDegree.Handles.Torus
import Canon.Lemmas.RelativeCohomology.LocalPrimitives

/-!
# Relative classes with a given primitive

A one-cochain below the handles which is closed on the boundary is the primitive of a class of the
four-manifold relative to the boundary: it is continued into the handles, and the local primitives
are put together.

## Main results

* `FloerTheory.CobordismDegree.IsTwoHandles.exists_relativeCocycle`.
-/

open Set Metric Filter Topology AlgebraicTopology CategoryTheory Simplicial Opposite
open SingularSimplex
open FloerTheory.NegativeDefinite.TraceSquare
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.CobordismDegree.IsTwoHandles

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {n : ℕ} {o : Manifold.Orientation (𝓡∂ 4) X} {C : Set X}
  {h : Fin n → Plane × Plane → X} {R : Type} [CommRing R]

/-- The attaching part of a handle. -/
def attach (H : IsTwoHandles o C h) (j : Fin n) : C(SolidTorus, ↥C) :=
  ⟨fun p => ⟨h j (solidIncl p), (H.mem_iff j (solidIncl p).2).2 (norm_eq_of_mem_sphere p.1)⟩,
    ((H.handleMap j).continuous.comp solidIncl.continuous).subtype_mk _⟩

omit [T2Space X] in
/-- A boundary point of a handle off its attaching part has second vector of norm one. -/
theorem norm_snd_eq_one (H : IsTwoHandles o C h) (j : Fin n) {q : Plane × Plane}
    (hq : q ∈ fullHandle) (hb : h j q ∈ (𝓡∂ 4).boundary X) (hC : h j q ∉ C) : ‖q.2‖ = 1 := by
  by_contra h2
  have h1 : ‖q.1‖ ≠ 1 := fun h1 => hC ((H.mem_iff j hq).2 h1)
  exact (𝓡∂ 4).disjoint_interior_boundary.le_bot ⟨H.isInteriorPoint j q
    ⟨mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hq.1) h1),
      mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hq.2) h2)⟩, hb⟩

/-- A simplex in the union of the handles is in one handle. -/
theorem exists_simplex_handleMap (H : IsTwoHandles o C h) {m : ℕ}
    {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌} (hσ : ∀ t, toMap σ t ∈ range H.handlesMap) :
    ∃ j τ, (TopCat.toSSet.map (TopCat.ofHom (H.handleMap j))).app (op ⦋m⦌) τ = σ := by
  have : PreconnectedSpace (stdSimplex ℝ (Fin (m + 1))) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
  obtain ⟨τ, rfl⟩ := exists_simplex_map_eq H.isClosedEmbedding_handlesMap.isEmbedding hσ
  refine ⟨(toMap τ (stdSimplex.vertex 0)).1,
    (TopCat.toSSet.map (TopCat.ofHom ContinuousMap.snd)).app _ τ, ext_toMap fun t => ?_⟩
  have hc : (toMap τ (stdSimplex.vertex 0)).1 = (toMap τ t).1 :=
    PreconnectedSpace.constant inferInstance (continuous_fst.comp (toMap τ).continuous)
  show h _ _ = h _ _
  rw [hc]
  rfl

omit [T2Space X] in
/-- A cochain with given pull-backs to the handles. -/
theorem exists_cochain (H : IsTwoHandles o C h) {m : ℕ}
    (β : Fin n → singularCochain ↥fullHandle R m) :
    ∃ B : singularCochain X R m, ∀ j, singularCochainMap R R m (H.handleMap j) B = β j := by
  refine ⟨∑ j, singularCochainExtend R R m (H.handleMap j) (β j), fun i => ?_⟩
  rw [map_sum, Finset.sum_eq_single i]
  · exact singularCochainMap_singularCochainExtend m _ (H.handleMap_injective i) _
  · refine fun j _ hji => funext fun σ => ?_
    rw [singularCochainMap_apply]
    refine singularCochainExtend_apply_of_not_exists m _ _ _ ?_
    rintro ⟨τ, hτ⟩
    have e : h j (toMap τ (stdSimplex.vertex 0)) = h i (toMap σ (stdSimplex.vertex 0)) :=
      congrArg (fun ρ => toMap ρ (stdSimplex.vertex 0)) hτ
    exact hji (H.eq_of_eq j i _ (toMap τ _).2 _ (toMap σ _).2 e).1
  · exact fun hi => (hi (Finset.mem_univ i)).elim

/-- **Relative classes with a given primitive.**  A one-cochain of the set to which the handles are
attached which is closed on the boundary is the primitive of a cocycle relative to the boundary. -/
theorem exists_relativeCocycle (H : IsTwoHandles o C h) {K : singularCochain ↥C R 1}
    (hK : IsVanishingOn (singularCoboundary R ↥C R 1 K)
      {p | (p : X) ∈ (𝓡∂ 4).boundary X}) :
    ∃ φ : relativeCocycles R X R ((𝓡∂ 4).boundary X) 2,
      singularCochainMap R R 2 ((ContinuousMap.id X).restrict C) φ.1 =
        singularCoboundary R ↥C R 1 K := by
  obtain ⟨F, hF0, hFC, hF1, hFh⟩ := H.exists_deformation
  let i : C(↥(middlesCompl h), X) := (ContinuousMap.id X).restrict (middlesCompl h)
  let r : C(↥(middlesCompl h), ↥C) :=
    ⟨fun p => ⟨F (1, p), hF1 p⟩, (continuous_subtype_val.comp
      (F.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  set α := singularCochainExtend R R 1 i (singularCochainMap R R 1 r K)
  have hα : singularCochainMap R R 1 i α = singularCochainMap R R 1 r K :=
    singularCochainMap_singularCochainExtend 1 i Subtype.val_injective _
  -- the cochains of the handles
  have hκ : ∀ j, singularCoboundary R _ R 1 (singularCochainMap R R 1 torusIncl
      (singularCochainMap R R 1 (H.attach j) K)) = 0 := fun j => by
    rw [singularCochainMap_map 1 (H.attach j) torusIncl, ← singularCochainMap_singularCoboundary]
    funext σ
    rw [singularCochainMap_apply]
    exact hK _ fun t => H.isBoundaryPoint j _ (solidIncl (torusIncl (toMap σ t))).2
      (norm_eq_of_mem_sphere (toMap σ t).2)
  choose β hβ₁ hβ₂ using fun j => exists_handleCochain (hκ j)
  obtain ⟨B, hB⟩ := H.exists_cochain β
  -- the points off the set to which the handles are attached
  have hran : ∀ x, x ∉ C → x ∈ range H.handlesMap := fun x hx =>
    (H.mem_or_mem_range x).resolve_left hx
  have hcov : middlesCompl h ∪ Cᶜ = univ := eq_univ_of_forall fun x => by
    by_cases hx : x ∈ C
    · exact Or.inl (H.subset_middlesCompl hx)
    · exact Or.inr hx
  -- the two cochains in a handle off its middle disc
  let g : Fin n → C(↥offDisc, ↥(middlesCompl h)) := fun j =>
    ⟨fun q => ⟨H.handleMap j q, H.mem_middlesCompl j (q : ↥fullHandle).2 q.2⟩,
      ((H.handleMap j).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hrg : ∀ j, r.comp (g j) = (H.attach j).comp moveOut := fun j =>
    ContinuousMap.ext fun q => Subtype.ext (hFh (g j q) j _ (q : ↥fullHandle).2 rfl)
  have hdiff : ∀ j, singularCochainMap R R 1 (i.comp (g j)) (α - B) =
      singularCochainMap R R 1 moveOut (singularCochainMap R R 1 (H.attach j) K) -
        singularCochainMap R R 1 ((ContinuousMap.id ↥fullHandle).restrict offDisc) (β j) := by
    intro j
    rw [map_sub, ← singularCochainMap_map (R := R) 1 i (g j) α, hα, singularCochainMap_map, hrg,
      ← singularCochainMap_map, ← hB, singularCochainMap_map]
    rfl
  have h₁ : IsVanishingOn (singularCoboundary R X R 1 α) ((𝓡∂ 4).boundary X ∩ middlesCompl h) := by
    intro σ hσ
    obtain ⟨τ, rfl⟩ := exists_simplex_map_eq (f := i) IsEmbedding.subtypeVal
      fun t => ⟨⟨_, (hσ t).2⟩, rfl⟩
    show singularCochainMap R R 2 i (singularCoboundary R X R 1 α) τ = 0
    rw [singularCochainMap_singularCoboundary, hα, ← singularCochainMap_singularCoboundary,
      singularCochainMap_apply]
    refine hK _ fun t => ?_
    have hb : ((toMap τ t : ↥(middlesCompl h)) : X) ∈ (𝓡∂ 4).boundary X := (hσ t).1
    show (F (1, toMap τ t) : X) ∈ (𝓡∂ 4).boundary X
    by_cases hc : ((toMap τ t : ↥(middlesCompl h)) : X) ∈ C
    · rw [hFC 1 _ hc]
      exact hb
    · obtain ⟨⟨j, q⟩, hq⟩ := hran _ hc
      have hq' : h j q = (toMap τ t : ↥(middlesCompl h)) := hq
      rw [← hq'] at hb hc
      have hn := H.norm_snd_eq_one j q.2 hb hc
      rw [hFh _ j q q.2 hq']
      refine H.isBoundaryPoint j _ ⟨mem_closedBall_zero_iff.2 ?_, q.2.2⟩ hn
      rw [norm_smul, norm_inv, norm_norm]
      exact inv_mul_le_one
  have h₂ : IsVanishingOn (singularCoboundary R X R 1 B) ((𝓡∂ 4).boundary X ∩ Cᶜ) := by
    intro σ hσ
    obtain ⟨j, τ, rfl⟩ := H.exists_simplex_handleMap fun t => hran _ (hσ t).2
    show singularCochainMap R R 2 (H.handleMap j) (singularCoboundary R X R 1 B) τ = 0
    rw [singularCochainMap_singularCoboundary, hB]
    exact hβ₁ j τ fun t => H.norm_snd_eq_one j (toMap τ t).2 (hσ t).1 (hσ t).2
  have h₃ : IsVanishingOn (singularCoboundary R X R 1 (α - B)) (middlesCompl h ∩ Cᶜ) := by
    intro σ hσ
    obtain ⟨j, τ, rfl⟩ := H.exists_simplex_handleMap fun t => hran _ (hσ t).2
    obtain ⟨τ, rfl⟩ := exists_simplex_map_eq (f := (ContinuousMap.id ↥fullHandle).restrict offDisc)
      IsEmbedding.subtypeVal fun t => ⟨⟨toMap τ t, fun h0 => (hσ t).1
        (mem_iUnion.2 ⟨j, _, ⟨h0, (toMap τ t).2.2⟩, rfl⟩)⟩, rfl⟩
    show singularCochainMap R R 2 (i.comp (g j)) (singularCoboundary R X R 1 (α - B)) τ = 0
    rw [singularCochainMap_singularCoboundary, hdiff, hβ₂]
    rfl
  obtain ⟨φ, hφA, -⟩ := exists_relativeCocycle_of_primitives (R := R)
    H.isOpen_middlesCompl H.isClosed.isOpen_compl hcov h₁ h₂ h₃
  refine ⟨φ, ?_⟩
  let ι : C(↥C, ↥(middlesCompl h)) := ⟨inclusion H.subset_middlesCompl, continuous_inclusion _⟩
  have hι : r.comp ι = ContinuousMap.id _ := ContinuousMap.ext fun p => Subtype.ext
    (congrArg (fun w : ↥(middlesCompl h) => (w : X)) (hFC 1 (ι p) p.2))
  have e : singularCochainMap R R 2 ((ContinuousMap.id X).restrict C)
      (φ.1 - singularCoboundary R X R 1 α) = 0 := funext fun σ => by
    rw [singularCochainMap_apply]
    exact hφA _ fun t => H.subset_middlesCompl (toMap σ t).2
  rw [map_sub, sub_eq_zero] at e
  rw [e, singularCochainMap_singularCoboundary]
  refine congrArg _ ?_
  rw [show (ContinuousMap.id X).restrict C = i.comp ι from rfl, ← singularCochainMap_map, hα,
    singularCochainMap_map, hι, singularCochainMap_id, LinearMap.id_apply]

end FloerTheory.CobordismDegree.IsTwoHandles

end
