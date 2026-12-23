/-
Weighted jets times smooth functions, and the restriction of weighted forms to a subatlas.
-/
import Canon.Lemmas.Gauge.NahmPole.Refine.SubAtlas
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Cutting weighted jets, and restriction to a subatlas

Weighted jets times a smooth function of the manifold are weighted jets.  Along a partition of
unity an element on a subatlas is therefore a sum of extensions by zero, so restriction to a
subatlas of `y^λ H¹₀` is bijective.

## Main definitions

* `KapustinWitten.mulJet`: the weighted jet of a product with a scalar.

## Main results

* `KapustinWitten.EdgeSobolev.restrictCLM_bijective`: restriction is bijective.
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

/-- The weighted jet, at height `y`, of a product with a scalar of value `p` and derivatives
`dp`. -/
def mulJet (y p : ℝ) (dp : Fin 4 → ℝ) (j : OneJet 𝔸) : OneJet 𝔸 :=
  (p • j.1, fun μ ν => p • j.2 μ ν + (dp μ * y) • j.1 ν)

/-- The jet of a product by the rule of Leibniz. -/
theorem unweight_mulJet (lam : ℝ) {y : ℝ} (hy : 0 < y) (p : ℝ) (dp : Fin 4 → ℝ) (j : OneJet 𝔸) :
    unweight lam y (mulJet y p dp j) =
      (p • (unweight lam y j).1,
        fun μ => p • (unweight lam y j).2 μ + dp μ • (unweight lam y j).1) := by
  have e : y ^ lam = y ^ (lam - 1) * y := by rw [← Real.rpow_add_one hy.ne', sub_add_cancel]
  refine Prod.ext ?_ (funext₂ fun μ ν => ?_)
  · exact smul_comm (y ^ lam) p j.1
  · simp only [unweight, mulJet, Pi.add_apply, Pi.smul_apply, smul_add, smul_smul, e]
    by_cases hμ : μ = 3 <;> simp [hμ] <;> module

namespace Atlas

variable (𝒰 : Atlas P o)

/-- A smooth function of the manifold is bounded on a region with its derivatives. -/
theorem exists_bound_comp_param (k : Fin 𝒰.size) {η : W → ℝ}
    (hη : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ η) :
    ContDiffOn ℝ ∞ (fun z => η (param (𝒰.chart k) z)) (𝒰.region k) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ 𝒰.region k, |η (param (𝒰.chart k) z)| ≤ C ∧ z 3 ≤ C ∧
        ∀ μ, |fderiv ℝ (fun z => η (param (𝒰.chart k) z)) z (Pi.single μ 1)| ≤ C := by
  have hφ := (𝒰.isOrientedChart k).1
  set D := domain (𝒰.chart k)
  set f : Coord → ℝ := fun z => η (param (𝒰.chart k) z)
  have hf : ContDiffOn ℝ ∞ f D :=
    contMDiffOn_iff_contDiffOn.1 (hη.comp_contMDiffOn (contMDiffOn_param hφ))
  have hR : 𝒰.region k ⊆ D := fun z hz => hz.1.1
  set Q := coords (𝒰.chart k) '' closure (𝒰.core k)
  have hQ : IsCompact Q := (𝒰.isCompact_closure_core k).image_of_continuousOn
    ((contMDiffOn_coords hφ).continuousOn.mono (𝒰.closure_core_subset k))
  have hQD : Q ⊆ D :=
    image_subset_iff.2 fun x hx => coords_mem_domain (𝒰.closure_core_subset k hx)
  have hRQ : 𝒰.region k ⊆ Q := fun z hz => ⟨_, subset_closure hz.1.2, coords_param hz.1.1⟩
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_domain _
  obtain ⟨C₁, hC₁⟩ := hQ.exists_bound_of_continuousOn (hf.continuousOn.mono hQD)
  obtain ⟨C₂, hC₂⟩ := hQ.exists_bound_of_continuousOn
    (f := fun z => fun μ => fderivWithin ℝ f D z (Pi.single μ 1))
    ((continuousOn_pi.2 fun μ =>
      (hf.continuousOn_fderivWithin hu (by simp)).clm_apply continuousOn_const).mono hQD)
  obtain ⟨C₃, hC₃⟩ := hQ.exists_bound_of_continuousOn (continuous_apply (3 : Fin 4)).continuousOn
  refine ⟨hf.mono hR, max (max C₁ C₂) (max C₃ 0), le_max_of_le_right (le_max_right _ _),
    fun z hz => ⟨(hC₁ z (hRQ hz)).trans (le_max_of_le_left (le_max_left _ _)),
      ((le_abs_self _).trans (hC₃ z (hRQ hz))).trans (le_max_of_le_right (le_max_left _ _)),
      fun μ => ?_⟩⟩
  rw [← fderivWithin_of_mem_nhds (mem_of_superset ((𝒰.isOpen_region k).mem_nhds hz) hR)]
  exact ((norm_le_pi_norm (fun μ => fderivWithin ℝ f D z (Pi.single μ 1)) μ).trans
    (hC₂ z (hRQ hz))).trans (le_max_of_le_left (le_max_right _ _))

variable {𝒰}

/-- **Weighted jets times a smooth function.** -/
theorem exists_cutJet [FiniteDimensional ℝ 𝔸] (lam : ℝ) (k : Fin 𝒰.size) {η : W → ℝ}
    (hη : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ η) {u : Coord → OneJet 𝔸}
    (hu : MemLp u 2 (volume.restrict (𝒰.region k)))
    (hV : ∀ᵐ w ∂volume.restrict (𝒰.region k),
      ∀ ν, (u w).1 ν ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hg : IsWeakGradientOn (𝒰.region k) (fun w => (unweight lam (w 3) (u w)).1)
      fun μ w => (unweight lam (w 3) (u w)).2 μ) :
    ∃ v : Coord → OneJet 𝔸, MemLp v 2 (volume.restrict (𝒰.region k)) ∧
      (∀ᵐ w ∂volume.restrict (𝒰.region k),
        ∀ ν, (v w).1 ν ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) ∧
      IsWeakGradientOn (𝒰.region k) (fun w => (unweight lam (w 3) (v w)).1)
        (fun μ w => (unweight lam (w 3) (v w)).2 μ) ∧
      (∀ w, (v w).1 = η (param (𝒰.chart k) w) • (u w).1) ∧
      ∀ w ∈ 𝒰.region k, param (𝒰.chart k) w ∉ tsupport η → v w = 0 := by
  obtain ⟨hf, C, hC, hb⟩ := 𝒰.exists_bound_comp_param k hη
  set R := 𝒰.region k
  have hRo : IsOpen R := 𝒰.isOpen_region k
  set ψ : Coord → ℝ := fun z => η (param (𝒰.chart k) z)
  set dψ : Fin 4 → Coord → ℝ := fun μ z => fderiv ℝ ψ z (Pi.single μ 1)
  set v : Coord → OneJet 𝔸 := fun w => mulJet (w 3) (ψ w) (fun μ => dψ μ w) (u w)
  have hdc : ∀ μ, ContinuousOn (dψ μ) R := fun μ =>
    (hf.continuousOn_fderiv_of_isOpen hRo (by simp)).clm_apply continuousOn_const
  have hc : ∀ {f : Coord → ℝ}, ContinuousOn f R → AEStronglyMeasurable f (volume.restrict R) :=
    fun hf => hf.aestronglyMeasurable hRo.measurableSet
  have hu₁ : ∀ {f : OneJet 𝔸 → 𝔸}, Continuous f →
      AEStronglyMeasurable (fun w => f (u w)) (volume.restrict R) := fun hf =>
    hf.comp_aestronglyMeasurable hu.aestronglyMeasurable
  have hvm : AEStronglyMeasurable v (volume.restrict R) :=
    ((hc hf.continuousOn).smul (continuous_fst.comp_aestronglyMeasurable
      hu.aestronglyMeasurable)).prodMk
      (aestronglyMeasurable_of_eval fun μ => aestronglyMeasurable_of_eval fun ν =>
        ((hc hf.continuousOn).smul (hu₁ (f := fun j : OneJet 𝔸 => j.2 μ ν)
          ((continuous_apply ν).comp ((continuous_apply μ).comp continuous_snd)))).add
          (((hc (hdc μ)).mul (hc (continuous_apply 3).continuousOn)).smul
            (hu₁ ((continuous_apply ν).comp continuous_fst))))
  have hvb : ∀ᵐ w ∂volume.restrict R, ‖v w‖ ≤ (C + C * C) * ‖u w‖ := by
    refine (ae_restrict_iff' hRo.measurableSet).2 (Eventually.of_forall fun w hw => ?_)
    obtain ⟨h1, h2, h3⟩ := hb w hw
    have h0 : 0 ≤ (C + C * C) * ‖u w‖ := by positivity
    have hn : ∀ ν, ‖(u w).1 ν‖ ≤ ‖u w‖ := fun ν => (norm_le_pi_norm _ ν).trans (norm_fst_le _)
    refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg h0).2 fun ν => ?_,
      (pi_norm_le_iff_of_nonneg h0).2 fun μ => (pi_norm_le_iff_of_nonneg h0).2 fun ν => ?_⟩
    · show ‖ψ w • (u w).1 ν‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (h1.trans (le_add_of_nonneg_right (mul_nonneg hC hC))) (hn ν)
        (norm_nonneg _) (by positivity)
    · show ‖ψ w • (u w).2 μ ν + (dψ μ w * w 3) • (u w).1 ν‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      rw [add_mul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_pos (show (0 : ℝ) < w 3 from hw.2)]
      exact add_le_add (mul_le_mul h1 ((norm_le_pi_norm _ ν).trans ((norm_le_pi_norm _ μ).trans
          (norm_snd_le _))) (norm_nonneg _) hC)
        (mul_le_mul (mul_le_mul (h3 μ) h2 (le_of_lt hw.2) hC) (hn ν) (norm_nonneg _)
          (mul_nonneg hC hC))
  refine ⟨v, hu.of_le_mul hvm hvb, hV.mono fun w hw ν => Submodule.smul_mem _ _ (hw ν), ?_,
    fun w => rfl, fun w hw hS => ?_⟩
  · obtain ⟨hi, hi'⟩ := locallyIntegrableOn_unweight (lam := lam) hu
    set L : Coord → (Fin 4 → 𝔸) →L[ℝ] Fin 4 → 𝔸 := fun z =>
      ψ z • ContinuousLinearMap.id ℝ (Fin 4 → 𝔸)
    refine (hg.clm_apply hRo (L := L) (hf.smul contDiffOn_const) hi hi').congr_ae
      (Eventually.of_forall fun w hw => ?_) fun μ => Eventually.of_forall fun w hw => ?_
    · show ψ w • (unweight lam (w 3) (u w)).1 = _
      rw [unweight_mulJet lam hw.2]
    · have hd : DifferentiableAt ℝ ψ w :=
        (hf.contDiffAt (hRo.mem_nhds hw)).differentiableAt (by simp)
      simp only [L, v, unweight_mulJet lam hw.2, fderiv_smul_const hd]
      rfl
  · have he : ψ =ᶠ[𝓝 w] fun _ => 0 :=
      (((contMDiffOn_param (𝒰.isOrientedChart k).1).continuousOn.mono
        (fun z (hz : z ∈ R) => hz.1.1)).continuousAt (hRo.mem_nhds hw)).eventually
        (notMem_tsupport_iff_eventuallyEq.1 hS)
    simp [v, mulJet, dψ, he.eq_of_nhds, he.fderiv_eq, Prod.ext_iff, funext_iff]

/-- Values related to another weighted form by a function in one chart are so in every chart. -/
theorem IsWeightedForm.fst_ae_eq_smul {lam : ℝ} {j j' : Fin 𝒰.size → Coord → OneJet 𝔸}
    (h : 𝒰.IsWeightedForm lam j) (h' : 𝒰.IsWeightedForm lam j') (i : Fin 𝒰.size) {η : W → ℝ}
    {S : Set W} (hS : S ⊆ 𝒰.core i) (hη : ∀ x ∉ S, η x = 0)
    (hi : ∀ᵐ w ∂volume.restrict (𝒰.region i),
      (j i w).1 = η (param (𝒰.chart i) w) • (j' i w).1)
    (d : Fin 𝒰.size) (hd : ∀ᵐ z ∂volume.restrict (𝒰.region d),
      param (𝒰.chart d) z ∉ S → (j d z).1 = 0) :
    ∀ᵐ z ∂volume.restrict (𝒰.region d),
      (j d z).1 = η (param (𝒰.chart d) z) • (j' d z).1 := by
  filter_upwards [hd, h.2.2 d i, h'.2.2 d i, 𝒰.ae_comp_change d i hi,
    ae_restrict_mem (𝒰.isOpen_region d).measurableSet] with z hz hr hr' hzi hzd
  by_cases hx : param (𝒰.chart d) z ∈ S
  · funext μ
    refine smul_right_injective 𝔸 (Real.rpow_pos_of_pos (show 0 < z 3 from hzd.2) lam).ne' ?_
    show z 3 ^ lam • (j d z).1 μ = z 3 ^ lam • η (param (𝒰.chart d) z) • (j' d z).1 μ
    rw [hr (hS hx) μ, smul_comm, hr' (hS hx) μ, hzi (hS hx),
      𝒰.param_change (show z ∈ 𝒰.overlap d i from ⟨hzd, hS hx⟩), Finset.smul_sum]
    simp only [Pi.smul_apply, carry_smul, smul_smul]
    exact Finset.sum_congr rfl fun ν _ => by congr 1; ring
  · rw [hz hx, hη _ hx, zero_smul]

end Atlas

namespace EdgeSobolev

variable [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] {𝒰 : Atlas P o} {lam : ℝ} {n : ℕ}

/-- An element is determined by its values. -/
theorem eq_of_fst_ae_eq {f g : EdgeSobolev 𝒰 lam}
    (h : ∀ c, ∀ᵐ z ∂volume.restrict (𝒰.region c),
      (f.rep c z).1.1 = (g.rep c z).1.1 ∧ (f.rep c z).2.1 = (g.rep c z).2.1) : f = g := by
  obtain ⟨f1, f2⟩ := f.isWeightedForm_rep
  obtain ⟨g1, g2⟩ := g.isWeightedForm_rep
  refine Subtype.ext (funext fun c => Lp.ext ?_)
  filter_upwards [f1.ae_eq_of_fst g1 (memLp_prod_iff.1 (Lp.memLp (f.1 c))).1
      (memLp_prod_iff.1 (Lp.memLp (g.1 c))).1 ((h c).mono fun z hz => hz.1),
    f2.ae_eq_of_fst g2 (memLp_prod_iff.1 (Lp.memLp (f.1 c))).2
      (memLp_prod_iff.1 (Lp.memLp (g.1 c))).2 ((h c).mono fun z hz => hz.2)] with z h1 h2
  exact Prod.ext h1 h2

/-- Pieces that live over the cores and read as the element times a partition of unity sum to
it. -/
theorem sum_eq_of_fst (g : EdgeSobolev 𝒰 lam) {ρ : Fin 𝒰.size → W → ℝ}
    (hρ : ∀ i, tsupport (ρ i) ⊆ 𝒰.core i) (hone : ∀ x, ∑ i, ρ i x = 1)
    {q : Fin 𝒰.size → EdgeSobolev 𝒰 lam} (hS : ∀ i, (q i).IsSupported (tsupport (ρ i)))
    (hq : ∀ i, ∀ᵐ w ∂volume.restrict (𝒰.region i),
      ((q i).rep i w).1.1 = ρ i (param (𝒰.chart i) w) • (g.rep i w).1.1 ∧
        ((q i).rep i w).2.1 = ρ i (param (𝒰.chart i) w) • (g.rep i w).2.1) :
    ∑ i, q i = g := by
  refine eq_of_fst_ae_eq fun c => ?_
  have hs : (∑ i, q i).1 c = ∑ i, (q i).1 c :=
    map_sum ((LinearMap.proj c).comp (edgeSobolevSubmodule 𝒰 lam).subtype) q Finset.univ
  obtain ⟨g1, g2⟩ := g.isWeightedForm_rep
  have hsm : ∀ i, ∀ᵐ z ∂volume.restrict (𝒰.region c),
      ((q i).rep c z).1.1 = ρ i (param (𝒰.chart c) z) • (g.rep c z).1.1 ∧
        ((q i).rep c z).2.1 = ρ i (param (𝒰.chart c) z) • (g.rep c z).2.1 := fun i => by
    obtain ⟨w1, w2⟩ := (q i).isWeightedForm_rep
    have h0 : ∀ x ∉ tsupport (ρ i), ρ i x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
    exact (w1.fst_ae_eq_smul g1 i (hρ i) h0 ((hq i).mono fun w hw => hw.1) c
        ((hS i c).mono fun z hz hx => by rw [hz hx]; rfl)).and
      (w2.fst_ae_eq_smul g2 i (hρ i) h0 ((hq i).mono fun w hw => hw.2) c
        ((hS i c).mono fun z hz hx => by rw [hz hx]; rfl))
  have hrep : (∑ i, q i).rep c =ᵐ[volume.restrict (𝒰.region c)]
      fun z => ∑ i, (q i).rep c z := by
    show ⇑((∑ i, q i).1 c) =ᵐ[volume.restrict (𝒰.region c)] _
    rw [hs]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i => (q i).1 c] with z hz
    rw [hz, Finset.sum_apply]
    rfl
  filter_upwards [hrep, eventually_all.2 hsm] with z hr hz
  rw [hr]
  constructor
  · rw [Prod.fst_sum, Prod.fst_sum, Finset.sum_congr rfl fun i _ => (hz i).1, ← Finset.sum_smul,
      hone, one_smul]
  · rw [Prod.snd_sum, Prod.fst_sum, Finset.sum_congr rfl fun i _ => (hz i).2, ← Finset.sum_smul,
      hone, one_smul]

/-- An element times a smooth function, as local data in one chart. -/
theorem exists_cut (g : EdgeSobolev 𝒰 lam) (i : Fin 𝒰.size) {η : W → ℝ}
    (hη : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ η) :
    ∃ v : Coord → OneJet 𝔸 × OneJet 𝔸, MemLp v 2 (volume.restrict (𝒰.region i)) ∧
      (∀ᵐ w ∂volume.restrict (𝒰.region i), ∀ ν,
        (v w).1.1 ν ∈ Submodule.span ℝ (Gauge.lieAlgebra G) ∧
          (v w).2.1 ν ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) ∧
      IsWeakGradientOn (𝒰.region i) (fun w => (unweight lam (w 3) (v w).1).1)
        (fun μ w => (unweight lam (w 3) (v w).1).2 μ) ∧
      IsWeakGradientOn (𝒰.region i) (fun w => (unweight lam (w 3) (v w).2).1)
        (fun μ w => (unweight lam (w 3) (v w).2).2 μ) ∧
      (∀ᵐ w ∂volume.restrict (𝒰.region i), param (𝒰.chart i) w ∉ tsupport η → v w = 0) ∧
      ∀ w, (v w).1.1 = η (param (𝒰.chart i) w) • (g.rep i w).1.1 ∧
        (v w).2.1 = η (param (𝒰.chart i) w) • (g.rep i w).2.1 := by
  obtain ⟨g1, g2⟩ := g.isWeightedForm_rep
  obtain ⟨hm1, hm2⟩ : MemLp (fun w => (g.rep i w).1) 2 (volume.restrict (𝒰.region i)) ∧
      MemLp (fun w => (g.rep i w).2) 2 (volume.restrict (𝒰.region i)) :=
    memLp_prod_iff.1 (Lp.memLp (g.1 i))
  obtain ⟨v₁, hv₁, hV₁, hd₁, he₁, hz₁⟩ := Atlas.exists_cutJet lam i hη hm1
    ((g1.1 i).mono fun w h => h.1) (g1.isWeakGradientOn hm1)
  obtain ⟨v₂, hv₂, hV₂, hd₂, he₂, hz₂⟩ := Atlas.exists_cutJet lam i hη hm2
    ((g2.1 i).mono fun w h => h.1) (g2.isWeakGradientOn hm2)
  exact ⟨fun w => (v₁ w, v₂ w), memLp_prod_iff.2 ⟨hv₁, hv₂⟩,
    (hV₁.and hV₂).mono fun w h ν => ⟨h.1 ν, h.2 ν⟩, hd₁, hd₂,
    (ae_restrict_mem (𝒰.isOpen_region i).measurableSet).mono fun w hw hS =>
      Prod.ext (hz₁ w hw hS) (hz₂ w hw hS), fun w => ⟨he₁ w, he₂ w⟩⟩

/-- **Restriction to a subatlas is bijective.** -/
theorem restrictCLM_bijective [CompactSpace W] [T2Space W] (lam : ℝ)
    (σ : Fin n → Fin 𝒰.size) (hσ : ∀ x, ∃ i, x ∈ 𝒰.core (σ i)) :
    Function.Bijective (restrictCLM (𝒰 := 𝒰) lam σ hσ) := by
  refine ⟨restrictCLM_injective lam σ hσ, fun g => ?_⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (ι := Fin n) (𝓡∂ 4) isClosed_univ
    (fun i => 𝒰.core (σ i)) (fun i => 𝒰.isOpen_core (σ i))
    fun x _ => mem_iUnion.2 (hσ x)
  have hpiece : ∀ i : Fin n, ∃ f : EdgeSobolev 𝒰 lam, f.IsSupported (tsupport (ρ i)) ∧
      ∀ᵐ w ∂volume.restrict (𝒰.region (σ i)),
        (f.rep (σ i) w).1.1 = ρ i (param (𝒰.chart (σ i)) w) • (g.rep i w).1.1 ∧
        (f.rep (σ i) w).2.1 = ρ i (param (𝒰.chart (σ i)) w) • (g.rep i w).2.1 := fun i => by
    obtain ⟨v, hv, hV, hd₁, hd₂, hz, he⟩ := g.exists_cut i (ρ i).contMDiff
    obtain ⟨M, -, hM⟩ := exists_extend (𝒰 := 𝒰) (lam := lam) (σ i)
      (isClosed_tsupport (ρ i)) (hρ i)
    obtain ⟨f, hf, hfS, -⟩ := hM v hv hV hd₁ hd₂ hz
    exact ⟨f, hfS, hf.mono fun w hw => by rw [hw]; exact he w⟩
  choose f hfS hfe using hpiece
  refine ⟨∑ i, f i, (map_sum (restrictCLM (𝒰 := 𝒰) lam σ hσ) f Finset.univ).trans ?_⟩
  refine sum_eq_of_fst g (ρ := fun i => ρ i) hρ (fun x => ?_) (fun i l => hfS i (σ l)) hfe
  exact (finsum_eq_sum_of_fintype _).symm.trans (ρ.sum_eq_one (mem_univ x))

end EdgeSobolev

end KapustinWitten

end
