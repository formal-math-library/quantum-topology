/-
Insertions with given base points.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.BasePoint
import Canon.Lemmas.FurtherProofs.PropertyP.Count.SamePlaces
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.Solution

/-!
# Insertions with given base points

Any two points of a connected open set are joined by smooth paths.  So the base points of insertions
may be moved to any points of connected open sets in which the perturbation vanishes and which
contain the zeros of the functions of the points.

## Main results

* `FurtherProofs.PropertyP.exists_smoothPath`: paths in connected sets.
* `FurtherProofs.PropertyP.Insertions.IsAdmissible.exists_isSimilar_base`: the insertions.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Paths

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [LocallyConnectedSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {x y : M} {O K : Set M}

/-- Points of a connected subset of an open invariant set are joined by smooth paths in this set, up
to the group. -/
theorem exists_smoothPath (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (hO : IsOpen O)
    (hGO : ∀ (g : G), ∀ x ∈ O, g • x ∈ O) (hK : IsPreconnected K) (hKO : K ⊆ O) (hx : x ∈ K)
    {g : G} (hy : g • y ∈ K) :
    ∃ (g' : G) (δ : SmoothPath e x (g' • y)), ∀ s, δ.point s ∈ O := by
  set U := connectedComponentIn O x
  have hU : IsOpen U := hO.connectedComponentIn
  have hKU : K ⊆ U := hK.subset_connectedComponentIn hx hKO
  have hUO : U ⊆ O := connectedComponentIn_subset O x
  set Ω := {z | ∃ g : G, g • z ∈ U}
  have hΩ : IsOpen Ω := by
    have h1 : Ω = ⋃ g : G, (g • ·) ⁻¹' U := by
      ext z
      simp [Ω]
    rw [h1]
    exact isOpen_iUnion fun g => hU.preimage (ht.contMDiff_smul g).continuous
  have hΩG : ∀ (g : G), ∀ z ∈ Ω, g • z ∈ Ω := fun g z ⟨g', h⟩ =>
    ⟨g' * g⁻¹, by rwa [mul_smul, inv_smul_smul]⟩
  have hΩO : Ω ⊆ O := fun z ⟨g', h⟩ => by
    have h1 := hGO g'⁻¹ _ (hUO h)
    rwa [inv_smul_smul] at h1
  obtain ⟨-, γ, hγ, hγO, -⟩ := transportsIn_nonempty (q := q) (A := 0) he ht hΩ hΩG
    isPreconnected_connectedComponentIn (fun z hz => ⟨1, by rwa [one_smul]⟩) (fun z hz => hz)
    (isConnection_zero I) (x := x) (y := y) ⟨1, by rw [one_smul]; exact hKU hx⟩ ⟨g, hKU hy⟩
  exact ⟨γ.element, γ.path hγ, fun s => hΩO (hγO y hγ s)⟩

end Paths

section Base

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [LocallyConnectedSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] [Countable G]
  {q : G → ℍ[ℝ]} (he : IsLocalFrameOn I E ∞ e univ) {P : Perturbation (I := I) e q}
  {ι κ : Type*} [Fintype ι] [Fintype κ] {C : Insertions e G ι κ ℂ}

/-- **Insertions with given base points.** -/
theorem Insertions.IsAdmissible.exists_isSimilar_base (ht : IsTwist e q) (hC : C.IsAdmissible P)
    (hGC : ∀ i (g : G), ∀ x ∈ C.region i, g • x ∈ C.region i)
    (hw : ∀ i k, tsupport (C.weight i k) ⊆ C.region i) {b : ι → M} {O : ι → Set M}
    (hO : ∀ i, IsOpen (O i)) (hOc : ∀ i, IsPreconnected (O i))
    (hGO : ∀ i (g : G), ∀ x ∈ O i, g • x ∈ O i) (hOP : ∀ i, Disjoint (O i) P.support)
    (hb : ∀ i, b i ∈ O i) (hzero : ∀ i, ∀ x ∈ C.domain i, C.place i x = 0 → x ∈ O i) :
    ∃ (γ : ∀ i, κ → PathSystem e G (b i)) (w : ι → κ → M → ℝ),
      (∀ i k, tsupport (w i k) ⊆ tsupport (C.weight i k)) ∧
      (⟨b, γ, fun i => C.region i ∪ O i, C.domain, w, C.place⟩ :
        Insertions e G ι κ ℂ).IsAdmissible P ∧
      C.IsSimilar he ⟨b, γ, fun i => C.region i ∪ O i, C.domain, w, C.place⟩ q := by
  have hOu : ∀ i, IsOpen (C.region i ∪ O i) := fun i => (hC.isOpen_region i).union (hO i)
  have hGu : ∀ i (g : G), ∀ x ∈ C.region i ∪ O i, g • x ∈ C.region i ∪ O i := fun i g x hx =>
    hx.imp (hGC i g x) (hGO i g x)
  have key : ∀ i, ∃ (s : Σ x : M, κ → PathSystem e G x) (w : κ → M → ℝ) (g : G)
      (δ : SmoothPath e (b i) (g • s.1)), (∀ r, δ.point r ∈ C.region i ∪ O i) ∧
      (∀ k, tsupport (w k) ⊆ tsupport (C.weight i k)) ∧ IsTransportWeight s.2 w ∧
      (∀ k, ∀ x ∈ C.region i, x ∈ tsupport (w k) → ∀ r ∈ Icc (0 : ℝ) 1,
        (s.2 k).point (r, x) ∈ C.region i) ∧ ∀ x ∈ C.domain i, C.place i x = 0 → ∀ A,
          transportSum q s.2 w A =ᶠ[𝓝 x] transportSum q (C.path i) (C.weight i) A ∧
            ∀ a, transportSumDeriv q s.2 w A a x =
              transportSumDeriv q (C.path i) (C.weight i) A a x := fun i => by
    by_cases h : ∃ x ∈ C.domain i, C.place i x = 0 ∧ ∃ k, x ∈ tsupport (C.weight i k)
    · obtain ⟨x, hx, hx0, k, hk⟩ := h
      have h1 := (hC.isTransportWeight i).tsupport_subset k hk
      have h2 := hC.point_mem i k (hC.domain_subset i hx) hk
      have h3 : IsPreconnected (O i ∪ (fun r : ℝ => (C.path i k).point (r, x)) '' Icc 0 1) :=
        (hOc i).union ((C.path i k).element • x) (hGO i _ x (hzero i x hx hx0))
          ⟨1, right_mem_Icc.2 zero_le_one, (C.path i k).point_one h1⟩
          (isPreconnected_Icc.image _ ((C.path i k).continuous_point h1).continuousOn)
      obtain ⟨g, δ, hδ⟩ := exists_smoothPath he ht (hOu i) (hGu i) h3 (union_subset
        subset_union_right (image_subset_iff.2 fun r hr => .inl (h2 r hr))) (x := b i) (.inl (hb i))
        (y := C.base i) (g := 1) (.inr ⟨0, left_mem_Icc.2 zero_le_one, by
          rw [one_smul]
          exact (C.path i k).point_zero h1⟩)
      exact ⟨⟨C.base i, C.path i⟩, C.weight i, g, δ, hδ, fun k => subset_rfl,
        hC.isTransportWeight i, fun k x hx hk => hC.point_mem i k hx hk,
        fun x _ _ A => ⟨.rfl, fun a => rfl⟩⟩
    · obtain ⟨γ⟩ : Nonempty (PathSystem e G (b i)) := by
        have h1 := inv_mem_transportsIn he ht (hO i) (g := 1) (x := b i)
          (by rw [one_smul]; exact hb i) 0
        rw [one_smul] at h1
        exact ⟨h1.choose⟩
      obtain ⟨g, δ, hδ⟩ := exists_smoothPath he ht (hOu i) (hGu i) (hOc i) subset_union_right
        (hb i) (y := b i) (g := 1) (by rw [one_smul]; exact hb i)
      have h0 : ∀ k, tsupport (0 : M → ℝ) ⊆ tsupport (C.weight i k) := fun k => by simp
      refine ⟨⟨b i, fun _ => γ⟩, 0, g, δ, hδ, h0, ⟨fun k => contMDiff_const, fun k => by simp⟩,
        fun k x _ hk => by simp at hk, fun x hx hx0 A => ?_⟩
      have h1 : ∀ k, C.weight i k =ᶠ[𝓝 x] 0 := fun k =>
        notMem_tsupport_iff_eventuallyEq.1 fun hk => h ⟨x, hx, hx0, k, hk⟩
      refine ⟨?_, fun a => ?_⟩
      · filter_upwards [Filter.eventually_all.2 h1] with y hy
        simp [transportSum, hy]
      · simp [transportSumDeriv, fun k => (h1 k).eq_of_nhds]
  choose s w g δ hδ hsupp hsw hmem hsum using key
  let C' : Insertions e G ι κ ℂ :=
    ⟨fun i => (s i).1, fun i => (s i).2, fun i => C.region i ∪ O i, C.domain, w, C.place⟩
  have hC' : C'.IsAdmissible P :=
    { isOpen_region := hOu
      isOpen_domain := hC.isOpen_domain
      domain_subset := fun i => (hC.domain_subset i).trans subset_union_left
      disjoint_support := fun i => disjoint_union_left.2 ⟨hC.disjoint_support i, hOP i⟩
      isTransportWeight := hsw
      point_mem := fun i k x _ hk r hr => .inl (hmem i k x (hw i k (hsupp i k hk)) hk r hr)
      contMDiff_place := hC.contMDiff_place }
  have hδ' : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, (δ i).point r ∈ C'.region i := fun i r _ => hδ i r
  obtain ⟨σ, hσ⟩ := hC'.exists_isSimilar_rebase he ht hGu hδ'
  refine ⟨_, _, fun i k => ?_, hC'.rebase ht hGu hδ' σ,
    Insertions.IsSimilar.trans ?_ hσ fun i => subset_rfl⟩
  · exact tsupport_mul_subset_right.trans (hsupp i k)
  · exact isSimilar_of_eq (u := fun _ _ => 1) (fun i x => .rfl) hsum (fun i x _ _ =>
      ⟨mdifferentiableAt_const, one_ne_zero, .of_eq (funext fun y => (one_mul _).symm)⟩) fun i =>
        (hC.contMDiff_place i).mdifferentiable (by simp)

end Base

end FurtherProofs.PropertyP
