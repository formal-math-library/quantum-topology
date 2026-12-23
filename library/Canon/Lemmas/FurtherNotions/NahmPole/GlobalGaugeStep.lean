/-
The gauge of a window at a Nahm pole, applied to the fields on the manifold.
-/
import Canon.Lemmas.FurtherNotions.NahmPole.CutoffGauge
import Canon.Lemmas.FurtherNotions.NahmPole.GlobalGaugeSupported
import Canon.Lemmas.FurtherNotions.NahmPole.PoleWindowAt
import Canon.Lemmas.FurtherNotions.NahmPole.RegularAt

/-!
# One step towards a regular gauge

Round a boundary point the fields have a gauge in which they are polyhomogeneous.  Cut off, it is a
gauge transformation of the fields on the whole manifold, as near to the identity as desired.  The
new fields are polyhomogeneous wherever the old ones are, and differ from them by less than the
pole.

## Main results

* `FurtherNotions.NahmPole.HasPoleWindow.exists_regular_step`: this step.
-/

open Set Filter Gauge KapustinWitten KapustinWitten.StatementNotions
open FurtherTheory.NahmPole (coords_normal_eq_zero)
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.NahmPole

universe w

section Local

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- A gauge `u h u⁻¹` in the gauge `u` is the gauge `h`. -/
theorem gauge_conjugate {U : Set Coord} (hU : IsOpen U) {u v h k : Coord → 𝔸}
    (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U) (hh : ContDiffOn ℝ ∞ h U)
    {z : Coord} (hz : z ∈ U) (hvu : v z * u z = 1) (hkh : k z * h z = 1) (a : 𝔸) (μ : Fin 4) :
    u z * k z * v z * a * (u z * h z * v z) +
        u z * k z * v z * fderiv ℝ (fun w => u w * h w * v w) z (Pi.single μ 1) =
      u z * (k z * (v z * a * u z + v z * fderiv ℝ u z (Pi.single μ 1)) * h z +
          k z * fderiv ℝ h z (Pi.single μ 1)) * v z +
        u z * fderiv ℝ v z (Pi.single μ 1) := by
  have hd : ∀ p : Coord → 𝔸, ContDiffOn ℝ ∞ p U → DifferentiableAt ℝ p z := fun p hp =>
    (hp.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have h1 : u z * k z * v z * u z = u z * k z := by rw [mul_assoc, hvu, mul_one]
  have h2 : u z * k z * h z = u z := by rw [mul_assoc, hkh, mul_one]
  rw [fderiv_fun_mul' ((hd u hu).fun_mul (hd h hh)) (hd v hv),
    fderiv_fun_mul' (hd u hu) (hd h hh)]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, mul_add, add_mul, ← mul_assoc, h1, h2]
  abel

end Local

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {n : Type*} [Fintype n] [DecidableEq n]
  {G : Submonoid (Matrix n n ℂ)} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {o : Manifold.Orientation (𝓡∂ 4) W} {t : Fin 3 → Matrix n n ℂ} {F : Fields P}

/-- The structure group has curves. -/
theorem hasCurves (hG : IsCompactSimpleUnitaryGroup G) : HasCurves G :=
  ⟨fun _ hX => (mem_span_lieAlgebra_iff hG.isClosed).1 hX,
    fun _ _ hγ h0 hmem => KnotPoleEmpty.deriv_mem_lieAlgebra hG hγ h0 hmem⟩

/-- One step towards a regular gauge, in a given window. -/
theorem exists_regular_step [T2Space W] (𝒰 : Atlas P o) (hG : IsCompactSimpleUnitaryGroup G)
    (ht : IsPrincipalTriple G t) {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {i : P.ι} (hi : φ.source ⊆ P.baseSet i)
    {u v : Coord → Matrix n n ℂ} (hus : ContDiffOn ℝ ∞ u (domain φ) ∧ ContDiffOn ℝ ∞ v (domain φ))
    (huv : ∀ z ∈ domain φ, u z ∈ G ∧ v z ∈ G ∧ u z * v z = 1 ∧ v z * u z = 1)
    {Ω : Set Coord} (hΩd : Ω ∩ closedUpperPart ⊆ domain φ) {ε : ℝ}
    {e : Coord → Matrix (Fin 4) (Fin 4) ℝ}
    (hw : IsPoleWindow G t ε Ω e
      (fun z μ => v z * F.connectionIn φ i z μ * u z + v z * fderiv ℝ u z (Pi.single μ 1))
      (fun z μ => v z * F.higgsIn φ i z μ * u z))
    {K : Set Coord} (hK : IsCompact K) (hKΩ : K ⊆ Ω) {O : Set W} (hO : IsOpen O)
    (hKO : ∀ x ∈ φ.source, coords φ x ∈ K → x ∈ O) {η : ℝ} (hη : 0 < η) :
    ∃ (h : (interiorBundle P).IsomorphismOn (interiorBundle P) univ) (F' : Fields P) (M : Set W)
      (ε' : ℝ), Carries h F F' ∧ IsClose ε' F F' ∧ 0 < ε' ∧
        (IsClosed M ∧ M ⊆ O ∧ IsSmallGauge 𝒰 h M η) ∧
        (∀ x ∈ (𝓡∂ 4).boundary W, x ∈ φ.source → coords φ x ∈ K → IsRegularAt F' x) ∧
        ∀ x ∈ (𝓡∂ 4).boundary W, IsRegularAt F x → IsRegularAt F' x := by
  obtain ⟨U, hU, hUe⟩ := continuousOn_iff'.1 (contMDiffOn_param hφ).continuousOn O hO
  obtain ⟨S₀, hS₀, hS₀Ω, hcut⟩ := exists_cutoff_gauge (O := U) hG ht hw hK hKΩ hU
    fun z hz h0 => have hzd := hΩd ⟨hKΩ hz, h0.ge⟩
      (hUe.subset ⟨hKO _ (param_mem_source hzd) (by rwa [coords_param hzd]), hzd⟩).1
  have hS₀' : IsCompact (S₀ ∩ closedUpperPart) := hS₀.inter_right isClosed_closedUpperPart
  have hS₀d : S₀ ∩ closedUpperPart ⊆ domain φ := fun z hz => hΩd ⟨hS₀Ω hz.1, hz.2⟩
  obtain ⟨C₁, hC₁, hsmall⟩ := exists_isSmallGauge 𝒰 hφ hi hS₀' hS₀d
  obtain ⟨C₂, hC₂, hconj⟩ := exists_edgeSize_conj_le hus.1 hus.2 (fun z hz => (huv z hz).2.2.1)
    (uniqueDiffOn_domain φ) hS₀' hS₀d
  obtain ⟨S, h, k, A', Φ', ε', C, ⟨hS, hSS₀, hoff⟩, ⟨hh, hk⟩, hhk, hA', hΦ', hε', hlim, hclose,
    hreg, hkeep⟩ := hcut (η / (C₁ * C₂)) (by positivity)
  have hSΩ : S ⊆ Ω := fun z hz => hS₀Ω (hSS₀ hz).1
  set D := domain φ ∩ {z | 0 < z 3}
  have hDo : IsOpen D := isOpen_domain_inter_pos φ
  have hDu : D ⊆ upperPart := inter_subset_right
  have hus' : ContDiffOn ℝ ∞ u D ∧ ContDiffOn ℝ ∞ v D :=
    ⟨hus.1.mono inter_subset_left, hus.2.mono inter_subset_left⟩
  have hS' : IsCompact (S ∩ closedUpperPart) := hS.inter_right isClosed_closedUpperPart
  have hSd : S ∩ closedUpperPart ⊆ domain φ := fun z hz => hΩd ⟨hSΩ hz.1, hz.2⟩
  have hsize : ∀ z ∈ D, edgeSize (fun w => u w * h w * v w) z ≤ C₂ * edgeSize h z := fun z hz => by
    have hz3 : 0 < z 3 := hz.2
    by_cases hzS : z ∈ S
    · exact hconj h z ⟨(hSS₀ hzS).1, hz3.le⟩ (mem_of_superset (hDo.mem_nhds hz) inter_subset_left)
        hz3.le ((hh.contDiffAt (isOpen_upperPart.mem_nhds (hDu hz))).differentiableAt (by simp))
    · rw [edgeSize_eq_zero]
      · exact mul_nonneg hC₂.le (edgeSize_nonneg h hz3.le)
      · filter_upwards [hDo.mem_nhds hz, hS.isClosed.isOpen_compl.mem_nhds hzS] with w hw hwS
        rw [(hoff w hwS).1, mul_one, (huv w hw.1).2.2.1]
  have hmul : ∀ z ∈ D, ∀ p q, p * q = 1 → u z * p * v z * (u z * q * v z) = 1 :=
    fun z hz p q hpq => by
      obtain ⟨-, -, h1, h2⟩ := huv z hz.1
      rw [mul_assoc, ← mul_assoc (v z), ← mul_assoc (v z), h2, one_mul, mul_assoc (u z),
        ← mul_assoc p, hpq, one_mul, h1]
  obtain ⟨h', F', hF', ⟨hone, htriv, hread⟩, hFoff, hFin⟩ := exists_supported_fields
    (S := S ∩ closedUpperPart) (f := fun z => u z * h z * v z) (k := fun z => u z * k z * v z)
    (hasCurves hG) F hφ hi hS' hSd
    ((hus'.1.mul (hh.mono hDu)).mul hus'.2)
    (fun z hz => by
      obtain ⟨h1, h2, -, -⟩ := huv z hz.1
      obtain ⟨h3, h4, h5, h6⟩ := hhk z (hDu hz)
      exact ⟨mul_mem (mul_mem h1 h3) h2, mul_mem (mul_mem h1 h4) h2, hmul z hz _ _ h5,
        hmul z hz _ _ h6⟩)
    (fun z hz hzS => by
      have hzS' : z ∉ S := fun h => hzS ⟨h, nonneg_of_mem_domain hz⟩
      simp only [(hoff z hzS').1, mul_one, (huv z hz).2.2.1])
    (fun z₀ hz₀ h0 => by
      have hc : Continuous fun z : Coord => C₂ * (C * z 3 ^ ε') :=
        (((continuous_apply 3).rpow_const fun _ => .inr hε'.le).const_mul C).const_mul C₂
      have h1 := (hc.tendsto z₀).mono_left (nhdsWithin_le_nhds (s := D))
      rw [h0, Real.zero_rpow hε'.ne', mul_zero, mul_zero] at h1
      exact squeeze_zero'
        (mem_of_superset self_mem_nhdsWithin fun z hz => edgeSize_nonneg _ (le_of_lt hz.2))
        (mem_of_superset self_mem_nhdsWithin fun z hz => (hsize z hz).trans
          (mul_le_mul_of_nonneg_left (hlim z (hDu hz)).1 hC₂.le)) h1)
  have hFw : ∀ z ∈ D, ∀ μ,
      F'.connectionIn φ i z μ = u z * A' z μ * v z + u z * fderiv ℝ v z (Pi.single μ 1) ∧
        F'.higgsIn φ i z μ = u z * Φ' z μ * v z := fun z hz μ => by
    obtain ⟨-, -, -, hvu⟩ := huv z hz.1
    obtain ⟨-, -, -, hkh⟩ := hhk z (hDu hz)
    rw [(hFin z hz.1 hz.2 μ).1, (hFin z hz.1 hz.2 μ).2, hA', hΦ']
    exact ⟨gauge_conjugate hDo hus'.1 hus'.2 (hh.mono hDu) hz hvu hkh _ μ, by noncomm_ring⟩
  have hback : ∀ x ∈ (𝓡∂ 4).boundary W, x ∈ φ.source → coords φ x ∈ Ω →
      IsPolyhomogeneousAt A' (coords φ x) → IsPolyhomogeneousAt Φ' (coords φ x) →
      IsRegularAt F' x := fun x _ hxφ hxΩ h1 h2 => by
    have hΩD : Ω ∩ upperPart ⊆ D := fun z hz => ⟨hΩd ⟨hz.1, upperPart_subset hz.2⟩, hz.2⟩
    obtain ⟨h3, h4⟩ := isPolyhomogeneousAt_gauge hw.isOpen hxΩ (hus.2.mono hΩd) (hus.1.mono hΩd)
      h1 h2
    have hp : IsPolyhomogeneousNear F' φ i x :=
      ⟨h3.congr hw.isOpen hxΩ fun z hz => funext fun μ => (hFw z (hΩD hz) μ).1.symm,
        h4.congr hw.isOpen hxΩ fun z hz => funext fun μ => (hFw z (hΩD hz) μ).2.symm⟩
    exact fun ψ hψ j hj hxψ => hp.change hφ hψ hi hj hxφ hxψ
  have hM : IsClosed (param φ '' (S ∩ closedUpperPart)) :=
    (hS'.image_of_continuousOn ((contMDiffOn_param hφ).continuousOn.mono hSd)).isClosed
  refine ⟨h', F', _, ε', hF', ?_, hε', ⟨hM, ?_, ?_⟩, fun x hx hxφ hxK => ?_, fun x hx hF => ?_⟩
  · have hB : ∀ p : Coord → Matrix n n ℂ, ContDiffOn ℝ ∞ p (domain φ) →
        ∃ B, ∀ z ∈ S ∩ closedUpperPart, ‖p z‖ ≤ B := fun p hp =>
      hS'.exists_bound_of_continuousOn (hp.continuousOn.mono hSd)
    obtain ⟨Bu, hBu⟩ := hB u hus.1
    obtain ⟨Bv, hBv⟩ := hB v hus.2
    refine isClose_of_chart (C := |Bu| * |C| * |Bv|) hφ hi hS' hSd hFoff fun z hz hpos μ => ?_
    have hzD : z ∈ D := ⟨hSd hz, hpos⟩
    obtain ⟨h1, h2⟩ := hclose z ⟨hSΩ hz.1, hpos⟩ μ
    have key : ∀ a b : Matrix n n ℂ, ‖a - b‖ ≤ C * z 3 ^ (ε' - 1) →
        ‖u z * (a - b) * v z‖ ≤ |Bu| * |C| * |Bv| * z 3 ^ (ε' - 1) := fun a b hab => by
      have hpw : 0 ≤ z 3 ^ (ε' - 1) := Real.rpow_nonneg hpos.le _
      calc ‖u z * (a - b) * v z‖ ≤ |Bu| * (|C| * z 3 ^ (ε' - 1)) * |Bv| :=
            (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
              (mul_le_mul ((hBu z hz).trans (le_abs_self _))
                (hab.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hpw)) (norm_nonneg _)
                (abs_nonneg _))) ((hBv z hz).trans (le_abs_self _)) (norm_nonneg _) (by positivity))
        _ = _ := by ring
    have e1 : u z * (v z * F.connectionIn φ i z μ * u z + v z * fderiv ℝ u z (Pi.single μ 1)) *
        v z + u z * fderiv ℝ v z (Pi.single μ 1) = F.connectionIn φ i z μ :=
      gauge_inverse hDo hus'.1 hus'.2 (fun w hw => (huv w hw.1).2.2.1) hzD _ μ
    have e2 : u z * (v z * F.higgsIn φ i z μ * u z) * v z = F.higgsIn φ i z μ := by
      simp only [← mul_assoc, (huv z hzD.1).2.2.1, one_mul]
      rw [mul_assoc, (huv z hzD.1).2.2.1, mul_one]
    have h3 := key _ _ h1
    have h4 := key _ _ h2
    rw [mul_sub, sub_mul] at h3 h4
    rw [e2, ← (hFw z hzD μ).2] at h4
    rw [← add_sub_add_right_eq_sub _ _ (u z * fderiv ℝ v z (Pi.single μ 1)), e1,
      ← (hFw z hzD μ).1] at h3
    exact ⟨h3, h4⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hUe.superset ⟨(hSS₀ hz.1).2, hSd hz⟩).1
  · have h1 := hsmall h' _ (C₂ * (η / (C₁ * C₂))) hS' (fun z hz => ⟨(hSS₀ hz.1).1, hz.2⟩)
      (by positivity) hone htriv fun z hz hz3 => by
        rw [hread z (hSd hz) hz3]
        exact (hsize z ⟨hSd hz, hz3⟩).trans
          (mul_le_mul_of_nonneg_left (hlim z hz3).2 hC₂.le)
    rwa [← mul_assoc, mul_div_cancel₀ _ (by positivity : C₁ * C₂ ≠ 0)] at h1
  · obtain ⟨h1, h2⟩ := hreg _ hxK (coords_normal_eq_zero hφ hxφ hx)
    exact hback x hx hxφ (hKΩ hxK) h1 h2
  · by_cases hxM : x ∈ param φ '' (S ∩ closedUpperPart)
    · obtain ⟨z, hz, rfl⟩ := hxM
      have hxφ := param_mem_source (hSd hz)
      have hxΩ : coords φ (param φ z) ∈ Ω := by
        rw [coords_param (hSd hz)]
        exact hSΩ hz.1
      obtain ⟨h1, h2⟩ := hF φ hφ i hi hxφ
      obtain ⟨h3, h4⟩ := isPolyhomogeneousAt_gauge hw.isOpen hxΩ (hus.1.mono hΩd)
        (hus.2.mono hΩd) h1 h2
      obtain ⟨h5, h6⟩ := hkeep _ hxΩ (coords_normal_eq_zero hφ hxφ hx) h3 h4
      exact hback _ hx hxφ hxΩ h5 h6
    · exact hF.congr hM.isOpen_compl hxM fun j y hy => hFoff j y hy

/-- **One step towards a regular gauge.**  A boundary point with a window has a neighbourhood `N`
such that solutions close to the given one are made polyhomogeneous near the boundary points of a
compact part of `N` by a gauge transformation, as near to the identity as desired and supported near
this part. -/
theorem HasPoleWindow.exists_regular_step [T2Space W] {x : W} (hF : HasPoleWindow g o t F x)
    (𝒰 : Atlas P o) (hG : IsCompactSimpleUnitaryGroup G) (ht : IsPrincipalTriple G t) :
    ∃ N : Set W, IsOpen N ∧ x ∈ N ∧ ∀ (F₁ : Fields P) (ε₁ : ℝ), IsSolution g o F₁ →
      IsClose ε₁ F F₁ → 0 < ε₁ → ∀ K, IsCompact K → K ⊆ N → ∀ O, IsOpen O → K ⊆ O →
        ∀ η : ℝ, 0 < η →
          ∃ (h : (interiorBundle P).IsomorphismOn (interiorBundle P) univ) (F₂ : Fields P)
            (M : Set W) (ε₂ : ℝ), Carries h F₁ F₂ ∧ IsClose ε₂ F₁ F₂ ∧ 0 < ε₂ ∧
              (IsClosed M ∧ M ⊆ O ∧ IsSmallGauge 𝒰 h M η) ∧
              (∀ y ∈ (𝓡∂ 4).boundary W, y ∈ K → IsRegularAt F₂ y) ∧
              ∀ y ∈ (𝓡∂ 4).boundary W, IsRegularAt F₁ y → IsRegularAt F₂ y := by
  obtain ⟨ε, φ, i, u, v, e, Ω, hxφ, hφ, hi, hframe, hxΩ, hΩd, hw⟩ := hF
  have hc := (contMDiffOn_coords hφ.1).continuousOn
  refine ⟨φ.source ∩ coords φ ⁻¹' Ω, hc.isOpen_inter_preimage φ.open_source hw.isOpen, ⟨hxφ, hxΩ⟩,
    fun F₁ ε₁ hsol hcl hε₁ K hK hKN O hO hKO η hη => ?_⟩
  obtain ⟨h, F₂, M, ε₂, h1, h2, h3, h4, h5, h6⟩ := NahmPole.exists_regular_step 𝒰 hG ht hφ.1 hi
    hframe.contDiffOn_gauge hframe.gauge hΩd
    (isPoleWindow_of_isClose hG hsol hcl hε₁ hφ hi hframe hΩd hw)
    (hK.image_of_continuousOn (hc.mono fun y hy => (hKN hy).1))
    (image_subset_iff.2 fun y hy => (hKN hy).2) hO (fun y hy hyK => by
      obtain ⟨y', hy', e⟩ := hyK
      rw [← param_coords hy, ← e, param_coords (hKN hy').1]
      exact hKO hy') hη
  exact ⟨h, F₂, M, ε₂, h1, h2, h3, h4, fun y hy hyK => h5 y hy (hKN hyK).1 ⟨y, hyK, rfl⟩, h6⟩

end FurtherNotions.NahmPole

end
