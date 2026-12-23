/-
Insertions with bounded domains and regions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.SamePlaces

/-!
# Cutting insertions down

The conditions of insertions only depend on their data near the zeros of the functions of the
points.  If these zeros form compact sets, then the weights may be replaced by weights with compact
support, and the domains and the regions by bounded sets.

## Main result

* `FurtherProofs.PropertyP.Insertions.IsAdmissible.exists_isSimilar_cut`
-/

open scoped Manifold ContDiff Quaternion Topology
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} (he : IsLocalFrameOn I E ∞ e univ) {P : Perturbation (I := I) e q}
  {ι κ : Type*} [Fintype ι] [Fintype κ] {C : Insertions e G ι κ ℂ}

/-- **Insertions with bounded domains and regions.** -/
theorem Insertions.IsAdmissible.exists_isSimilar_cut (hC : C.IsAdmissible P) {τ : M → ℝ}
    (hτ : Continuous τ) (hZ : ∀ i, IsCompact {x | x ∈ C.domain i ∧ C.place i x = 0})
    {V : ι → Set M} (hV : ∀ i, IsOpen (V i)) (hVC : ∀ i, V i ⊆ C.domain i)
    (hVτ : ∀ i, ∃ T, ∀ x ∈ V i, τ x ≤ T) (hZV : ∀ i, ∀ x ∈ C.domain i, C.place i x = 0 → x ∈ V i) :
    ∃ (w : ι → κ → M → ℝ) (T₀ : ℝ),
      (∀ i k, HasCompactSupport (w i k) ∧ tsupport (w i k) ⊆ V i) ∧ ∀ T, T₀ ≤ T →
      (⟨C.base, C.path, fun i => C.region i ∩ {x | τ x < T}, V, w, C.place⟩ :
        Insertions e G ι κ ℂ).IsAdmissible P ∧
      C.IsSimilar he ⟨C.base, C.path, fun i => C.region i ∩ {x | τ x < T}, V, w, C.place⟩ q := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have hcut : ∀ i, ∃ (χ : M → ℝ) (K : Set M), ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧ IsCompact K ∧ K ⊆ V i ∧
      (∀ x ∈ C.domain i, C.place i x = 0 → χ =ᶠ[𝓝 x] 1) ∧ ∀ x ∉ K, χ x = 0 := fun i => by
    obtain ⟨K, hK, hSK, hKV⟩ := exists_compact_between (hZ i) (hV i) fun x hx => hZV i x hx.1 hx.2
    obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤)
      (hZ i).isClosed hSK
    exact ⟨χ, K, χ.contMDiff, hK, hKV, fun x hx hx0 => hχ1.filter_mono
      (nhds_le_nhdsSet (s := {x | x ∈ C.domain i ∧ C.place i x = 0}) ⟨hx, hx0⟩), hχ0⟩
  choose χ K hχ hK hKV hχ1 hχ0 using hcut
  choose S hS using hVτ
  -- the paths from the points of the supports are bounded
  have hpath : ∀ i k, ∃ T, ∀ x ∈ K i, x ∈ tsupport (C.weight i k) → ∀ s ∈ Icc (0 : ℝ) 1,
      τ ((C.path i k).point (s, x)) ≤ T := fun i k => by
    have h1 : IsCompact (Icc (0 : ℝ) 1 ×ˢ (K i ∩ tsupport (C.weight i k))) :=
      isCompact_Icc.prod ((hK i).inter_right (isClosed_tsupport _))
    obtain ⟨T, hT⟩ := (h1.image_of_continuousOn (hτ.comp_continuousOn
      ((C.path i k).contMDiffOn_point.continuousOn.mono (prod_mono (subset_univ _)
        fun x hx => (hC.isTransportWeight i).tsupport_subset k hx.2)))).bddAbove
    exact ⟨T, fun x hx hxk s hs => hT ⟨(s, x), ⟨hs, hx, hxk⟩, rfl⟩⟩
  choose R hR using hpath
  obtain ⟨T₁, hT₁⟩ := (finite_range S).bddAbove
  obtain ⟨T₂, hT₂⟩ := (finite_range fun p : ι × κ => R p.1 p.2).bddAbove
  have hsupp : ∀ i k, tsupport (fun x => χ i x * C.weight i k x) ⊆ K i := fun i k =>
    closure_minimal (fun x hx => by_contra fun h => hx (by simp [hχ0 i x h])) (hK i).isClosed
  refine ⟨fun i k x => χ i x * C.weight i k x, max T₁ T₂ + 1, fun i k =>
    ⟨(hK i).of_isClosed_subset (isClosed_tsupport _) (hsupp i k), (hsupp i k).trans (hKV i)⟩,
    fun T hT => ⟨?_, Insertions.isSimilar_of_eq (u := fun _ _ => 1) (fun i x => ⟨fun h =>
      ⟨hVC i h.1, h.2⟩, fun h => ⟨hZV i x h.1 h.2, h.2⟩⟩) (fun i x hx hx0 A => ?_) (fun i x _ _ =>
        ⟨mdifferentiableAt_const, one_ne_zero, .of_eq (funext fun y => (one_mul _).symm)⟩) fun i =>
          (hC.contMDiff_place i).mdifferentiable (by simp)⟩⟩
  · exact
    { isOpen_region := fun i => (hC.isOpen_region i).inter (isOpen_lt hτ continuous_const)
      isOpen_domain := hV
      domain_subset := fun i x hx => ⟨hC.domain_subset i (hVC i hx), by
        have h1 := (hS i x hx).trans (hT₁ (mem_range_self i))
        show τ x < T
        linarith [le_max_left T₁ T₂]⟩
      disjoint_support := fun i => (hC.disjoint_support i).mono_left inter_subset_left
      isTransportWeight := fun i => ⟨fun k => (hχ i).mul ((hC.isTransportWeight i).contMDiff k),
        fun k => tsupport_mul_subset_right.trans ((hC.isTransportWeight i).tsupport_subset k)⟩
      point_mem := fun i k x hx hk s hs => by
        have h1 := tsupport_mul_subset_right hk
        have h2 := (hR i k x (hsupp i k hk) h1 s hs).trans (hT₂ (mem_range_self (i, k)))
        refine ⟨hC.point_mem i k hx.1 h1 s hs, ?_⟩
        show τ _ < T
        linarith [le_max_right T₁ T₂]
      contMDiff_place := hC.contMDiff_place }
  · refine ⟨?_, fun a => ?_⟩
    · filter_upwards [hχ1 i x hx hx0] with y hy
      simp [transportSum, hy]
    · simp [transportSumDeriv, (hχ1 i x hx hx0).eq_of_nhds]

end FurtherProofs.PropertyP
