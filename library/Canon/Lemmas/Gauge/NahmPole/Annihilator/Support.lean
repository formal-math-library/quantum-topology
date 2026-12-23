/-
Supports of elements of the weighted space of values and restrictions to subsets of the manifold.
-/
import Canon.Lemmas.Gauge.NahmPole.Complete

/-!
# Supports in the weighted space of values

An element of `y^λ L²` can be cut to a subset of the manifold, and one that lives over a core is
determined by its reading in that chart.  Cutting along a finite open cover writes every element
as a sum of such pieces, so bounds for a functional on the pieces bound its norm.

## Main definitions

* `KapustinWitten.EdgeLebesgue.IsSupported u S`: the readings vanish off `S`.

## Main results

* `KapustinWitten.EdgeLebesgue.eq_of_isSupported`: the reading in one chart determines the element.
* `KapustinWitten.EdgeLebesgue.norm_le_of_isSupported`: the norm of a functional from the pieces.
-/

open Set MeasureTheory Filter Topology
open scoped Manifold ContDiff ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  {𝒰 : Atlas P o} {lam : ℝ}

namespace EdgeLebesgue

/-- The readings of the element vanish almost everywhere off the set `S` of the manifold. -/
def IsSupported (u : EdgeLebesgue 𝒰 lam) (S : Set W) : Prop :=
  ∀ d, ∀ᵐ z ∂volume.restrict (𝒰.region d), param (𝒰.chart d) z ∉ S → u.rep d z = 0

theorem IsSupported.mono {u : EdgeLebesgue 𝒰 lam} {S S' : Set W} (h : u.IsSupported S)
    (hS : S ⊆ S') : u.IsSupported S' := fun d => by
  filter_upwards [h d] with z hz hzS using hz fun h' => hzS (hS h')

/-- **The reading in one chart determines an element that lives over its core.** -/
theorem eq_of_isSupported {c : Fin 𝒰.size} {S : Set W} (hS : S ⊆ 𝒰.core c)
    {u v : EdgeLebesgue 𝒰 lam} (hu : u.IsSupported S) (hv : v.IsSupported S)
    (h : u.rep c =ᵐ[volume.restrict (𝒰.region c)] v.rep c) : u = v := by
  refine Subtype.ext (funext fun d => Lp.ext ?_)
  filter_upwards [hu d, hv d, (isWeightedValue_coe u.2).2 d c, (isWeightedValue_coe v.2).2 d c,
    𝒰.ae_comp_change d c h, ae_restrict_mem (𝒰.isOpen_region d).measurableSet]
    with z hzu hzv hru hrv hz hzd
  show u.rep d z = v.rep d z
  by_cases hzS : param (𝒰.chart d) z ∈ S
  · obtain ⟨a, b, b'⟩ := hru (hS hzS)
    obtain ⟨a', c1, c2⟩ := hrv (hS hzS)
    have he : u.1 c (𝒰.change d c z) = v.1 c (𝒰.change d c z) := hz (hS hzS)
    have hne : z 3 ^ lam ≠ 0 := (Real.rpow_pos_of_pos hzd.2 lam).ne'
    simp only [EdgeLebesgue.rep] at a b b' a' c1 c2 ⊢
    rw [he] at b b'
    simp only [he] at a
    refine Prod.ext (funext₂ fun μ ν => ?_) (Prod.ext ?_ ?_) <;>
      refine smul_right_injective 𝔸 hne ?_
    · exact (a μ ν).trans (a' μ ν).symm
    · exact b.trans c1.symm
    · exact b'.trans c2.symm
  · rw [hzu hzS, hzv hzS]

/-- An element can be cut to a set of the manifold whose preimages in the regions are measurable,
without increasing its norm. -/
theorem exists_restrict (u : EdgeLebesgue 𝒰 lam) (S : Set W)
    (hS : ∀ d, MeasurableSet (𝒰.region d ∩ param (𝒰.chart d) ⁻¹' S)) :
    ∃ v : EdgeLebesgue 𝒰 lam, (∀ d, v.rep d =ᵐ[volume.restrict (𝒰.region d)]
      (param (𝒰.chart d) ⁻¹' S).indicator (u.rep d)) ∧ ‖v‖ ≤ ‖u‖ := by
  set F : (d : Fin 𝒰.size) → Lp (Target 𝔸) 2 (volume.restrict (𝒰.region d)) := fun d =>
    ((Lp.memLp (u.1 d)).indicator (hS d)).toLp _
  have hF : ∀ d, F d =ᵐ[volume.restrict (𝒰.region d)]
      (param (𝒰.chart d) ⁻¹' S).indicator (u.rep d) := fun d => by
    filter_upwards [((Lp.memLp (u.1 d)).indicator (hS d)).coeFn_toLp,
      ae_restrict_mem (𝒰.isOpen_region d).measurableSet] with z hz hzd
    rw [hz]
    by_cases h : z ∈ param (𝒰.chart d) ⁻¹' S
    · rw [indicator_of_mem h, indicator_of_mem (show z ∈ 𝒰.region d ∩ param (𝒰.chart d) ⁻¹' S from ⟨hzd, h⟩)]
      rfl
    · rw [indicator_of_notMem h,
        indicator_of_notMem fun (h' : z ∈ 𝒰.region d ∩ param (𝒰.chart d) ⁻¹' S) => h h'.2]
  obtain ⟨h1, h2⟩ := isWeightedValue_coe u.2
  have hmem : F ∈ edgeLebesgueSubmodule 𝒰 lam := by
    refine ⟨fun d => (param (𝒰.chart d) ⁻¹' S).indicator (u.rep d), hF, fun d => ?_, fun d e => ?_⟩
    · filter_upwards [h1 d] with z hz
      by_cases h : z ∈ param (𝒰.chart d) ⁻¹' S
      · rw [indicator_of_mem h]; exact hz
      · rw [indicator_of_notMem h]
        exact ⟨fun μ ν => ⟨by simp, zero_mem _⟩, zero_mem _, zero_mem _⟩
    · filter_upwards [h2 d e, ae_restrict_mem (𝒰.isOpen_region d).measurableSet] with z hz hzd he
      have hp := 𝒰.param_change (c := d) (d := e) ⟨hzd, he⟩
      by_cases h : z ∈ param (𝒰.chart d) ⁻¹' S
      · have h' : 𝒰.change d e z ∈ param (𝒰.chart e) ⁻¹' S := by rwa [mem_preimage, hp]
        simp only [indicator_of_mem h, indicator_of_mem h']
        exact hz he
      · have h' : 𝒰.change d e z ∉ param (𝒰.chart e) ⁻¹' S := by rwa [mem_preimage, hp]
        simp only [indicator_of_notMem h, indicator_of_notMem h']
        simp [Atlas.carry_zero]
  refine ⟨⟨F, hmem⟩, hF, (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun d => ?_⟩
  refine le_trans (Lp.norm_le_norm_of_ae_le ?_) (norm_le_pi_norm u.1 d)
  filter_upwards [hF d] with z hz
  show ‖F d z‖ ≤ ‖u.1 d z‖
  rw [hz]
  exact norm_indicator_le_norm_self _ _

/-- An element is a sum of pieces, none larger, that live over the members of a finite open
cover. -/
theorem exists_eq_sum_isSupported {N : ℕ} {S : Fin N → Set W} (hSo : ∀ c, IsOpen (S c))
    (hScov : ∀ x, ∃ c, x ∈ S c) (u : EdgeLebesgue 𝒰 lam) :
    ∃ v : Fin N → EdgeLebesgue 𝒰 lam,
      (∀ c, (v c).IsSupported (S c)) ∧ (∀ c, ‖v c‖ ≤ ‖u‖) ∧ u = ∑ c, v c := by
  classical
  set D : Fin N → Set W := fun c => S c \ ⋃ e, ⋃ (_ : e < c), S e with hD
  have hdisj : ∀ c e, c < e → ∀ x ∈ D e, x ∉ D c := fun c e hce x hx hx' =>
    hx.2 (mem_iUnion₂.2 ⟨c, hce, hx'.1⟩)
  have hex : ∀ x, ∃ c, x ∈ D c := fun x => by
    obtain ⟨c, hc, hmin⟩ := (Set.toFinite {c | x ∈ S c}).exists_minimal (hScov x)
    exact ⟨c, hc, fun he => by
      obtain ⟨e, hec, he'⟩ := mem_iUnion₂.1 he
      exact hec.not_ge (hmin he' hec.le)⟩
  have hmeas : ∀ c d, MeasurableSet (𝒰.region d ∩ param (𝒰.chart d) ⁻¹' D c) := fun c d => by
    have h : ∀ T : Set W, IsOpen T →
        MeasurableSet (𝒰.region d ∩ param (𝒰.chart d) ⁻¹' T) := fun T hT => by
      have h' := ((𝒰.isOpen_region_inter_preimage d ((𝒰.isOpen_core d).inter hT))).measurableSet
      convert h' using 1
      ext z
      simp only [Atlas.region, mem_inter_iff, mem_preimage, Set.mem_ofPred_eq]
      tauto
    convert (h _ (hSo c)).diff (h (⋃ e, ⋃ (_ : e < c), S e)
      (isOpen_iUnion fun e => isOpen_iUnion fun _ => hSo e)) using 1
    ext z
    simp only [hD, mem_inter_iff, mem_preimage, Set.mem_sdiff]
    tauto
  choose v hv hvn using fun c => u.exists_restrict (D c) (hmeas c)
  have hsum : u = ∑ c, v c := by
    refine Subtype.ext (funext fun d => Lp.ext ?_)
    have hs : (∑ c, v c).1 d = ∑ c, (v c).1 d := by
      have := map_sum ((LinearMap.proj d).comp (edgeLebesgueSubmodule 𝒰 lam).subtype) v Finset.univ
      exact this
    rw [hs]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun c => (v c).1 d,
      eventually_all.2 fun c => hv c d] with z hz hzv
    show u.rep d z = _
    rw [hz, Finset.sum_apply]
    obtain ⟨c, hc⟩ := hex (param (𝒰.chart d) z)
    rw [Finset.sum_eq_single c (fun e _ hne => ?_) (by simp)]
    · show _ = (v c).rep d z
      rw [hzv c, indicator_of_mem (show z ∈ param (𝒰.chart d) ⁻¹' D c from hc)]
    · show (v e).rep d z = 0
      rw [hzv e]
      refine indicator_of_notMem (fun he : z ∈ param (𝒰.chart d) ⁻¹' D e => ?_) _
      rcases lt_or_gt_of_ne hne with h | h
      · exact hdisj e c h _ hc he
      · exact hdisj c e h _ he hc
  have hsupp : ∀ c, IsSupported (v c) (S c) := fun c d => by
    filter_upwards [hv c d] with z hz hzS
    rw [hz]
    exact indicator_of_notMem (fun h : z ∈ param (𝒰.chart d) ⁻¹' D c => hzS h.1) _
  exact ⟨v, hsupp, hvn, hsum⟩

/-- **The norm from the pieces.**  For an open cover, a functional bounded by `B c ‖u‖` on the
elements supported in the set `S c` has norm at most the sum of the `B c`. -/
theorem norm_le_of_isSupported {N : ℕ} {S : Fin N → Set W} (hSo : ∀ c, IsOpen (S c))
    (hScov : ∀ x, ∃ c, x ∈ S c) (ℓ : StrongDual ℝ (EdgeLebesgue 𝒰 lam)) {B : Fin N → ℝ}
    (hB0 : ∀ c, 0 ≤ B c) (hB : ∀ c u, IsSupported u (S c) → |ℓ u| ≤ B c * ‖u‖) :
    ‖ℓ‖ ≤ ∑ c, B c := by
  refine ℓ.opNorm_le_bound (Finset.sum_nonneg fun c _ => hB0 c) fun u => ?_
  obtain ⟨v, hsupp, hvn, hsum⟩ := u.exists_eq_sum_isSupported hSo hScov
  calc ‖ℓ u‖ = ‖∑ c, ℓ (v c)‖ := by rw [hsum, map_sum]
    _ ≤ ∑ c, ‖ℓ (v c)‖ := norm_sum_le _ _
    _ ≤ ∑ c, B c * ‖u‖ := Finset.sum_le_sum fun c _ =>
        (hB c _ (hsupp c)).trans (mul_le_mul_of_nonneg_left (hvn c) (hB0 c))
    _ = (∑ c, B c) * ‖u‖ := (Finset.sum_mul _ _ _).symm

end EdgeLebesgue

end KapustinWitten

end
