/-
The local model of the linearisation at a Nahm pole.
-/
import Canon.Lemmas.Gauge.NahmPole.AdaptedAtlas
import Canon.Lemmas.Gauge.NahmPole.Frobenius
import Canon.Lemmas.Gauge.NahmPole.LocalModel.Chart

/-!
# The local model at a Nahm pole

In a chart with the data of the boundary condition the coframe is that of the boundary followed by
`dy`, so the normal symbol is the identity and the tangential ones, extended to the whole
coordinate space, give the data of a system with a simple pole.  The zero order term is `y⁻¹`
times the pole up to `O(1 + y^{ε-1})` on compact boxes.

## Main definitions

* `KapustinWitten.extendFrame M`: the coframe `M` followed by `dy`.

## Main results

* `KapustinWitten.IsPoleChart.exists_poleSystem`: the model on a box.
* `KapustinWitten.exists_remainder_le_div`: the remainder is small against `y⁻¹`.
* `KapustinWitten.exists_poleModel`: the Lie algebra with the pole of a principal triple.
-/

open Set Filter Topology NahmPole
open scoped Manifold ContDiff Bundle Matrix RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

/-- The coframe of the boundary followed by `dy`. -/
def extendFrame (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (Matrix.fromBlocks M 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).submatrix
    (finSumFinEquiv (m := 3) (n := 1)).symm (finSumFinEquiv (m := 3) (n := 1)).symm

theorem extendFrame_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3) :
    extendFrame M a.castSucc b.castSucc = M a b ∧ extendFrame M a.castSucc 3 = 0 ∧
      extendFrame M 3 b.castSucc = 0 ∧ extendFrame M 3 3 = 1 := by
  have h3 : (finSumFinEquiv (m := 3) (n := 1)).symm 3 = Sum.inr 0 := rfl
  have hc : ∀ c : Fin 3, (finSumFinEquiv (m := 3) (n := 1)).symm c.castSucc = Sum.inl c :=
    fun c => finSumFinEquiv_symm_apply_castAdd c
  simp [extendFrame, h3, hc]

theorem extendFrame_mul (M N : Matrix (Fin 3) (Fin 3) ℝ) :
    extendFrame M * extendFrame N = extendFrame (M * N) := by
  simp [extendFrame, Matrix.fromBlocks_multiply]

theorem extendFrame_inv {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : IsUnit M.det) :
    (extendFrame M)⁻¹ = extendFrame M⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [extendFrame_mul, Matrix.mul_nonsing_inv _ hM]
  simp [extendFrame, Matrix.fromBlocks_one]

theorem det_extendFrame (M : Matrix (Fin 3) (Fin 3) ℝ) : (extendFrame M).det = M.det := by
  simp [extendFrame, Matrix.det_submatrix_equiv_self]

theorem extendFrame_transpose (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (extendFrame M)ᵀ = extendFrame Mᵀ := by
  simp [extendFrame, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose]

/-- In a product chart an orthonormal coframe of the boundary followed by `dy` is orthonormal. -/
theorem IsProductChart.extendFrame_transpose_mul_self {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
    {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} (hφ : IsProductChart g φ) {z : Coord}
    (hz : z ∈ domain φ) {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : Mᵀ * M = (gram g φ z).submatrix Fin.castSucc Fin.castSucc) :
    (extendFrame M)ᵀ * extendFrame M = gram g φ z := by
  obtain ⟨h33, hz3⟩ := hφ.2.1 z hz
  have hsymm : ∀ a b, gram g φ z a b = gram g φ z b a := fun a b => by
    simp [gram, g.symm]
  rw [extendFrame_transpose, extendFrame_mul, hM]
  ext a b
  induction a using Fin.lastCases <;> induction b using Fin.lastCases
  case last.last => rw [show (Fin.last 3 : Fin 4) = 3 from rfl, h33,
    (extendFrame_apply _ 0 0).2.2.2]
  case last.cast b => rw [show (Fin.last 3 : Fin 4) = 3 from rfl, hsymm, hz3,
    (extendFrame_apply _ 0 b).2.2.1]
  case cast.last a => rw [show (Fin.last 3 : Fin 4) = 3 from rfl, hz3,
    (extendFrame_apply _ a 0).2.1]
  case cast.cast a b => rw [(extendFrame_apply _ a b).1]; rfl

/-- The remainder `C (1 + y^{ε-1})` is small against `y⁻¹` near `y = 0`. -/
theorem exists_remainder_le_div {ε : ℝ} (hε : 0 < ε) (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0 : ℝ), ∀ y, 0 < y → y < δ → C * (1 + y ^ (ε - 1)) ≤ η * y⁻¹ := by
  have hlim : Tendsto (fun y : ℝ => C * (y + y ^ ε)) (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt (fun y : ℝ => C * (y + y ^ ε)) 0 :=
      continuousAt_const.mul (continuousAt_id.add (Real.continuousAt_rpow_const 0 ε (Or.inr hε.le)))
    simpa [Real.zero_rpow hε.ne'] using h.tendsto
  obtain ⟨δ, hδ, hδη⟩ := Metric.eventually_nhds_iff.1 (hlim.eventually (gt_mem_nhds hη))
  refine ⟨δ, hδ, fun y hy hyδ => ?_⟩
  have hlt := hδη (y := y) (by rwa [Real.dist_eq, sub_zero, abs_of_pos hy])
  rw [le_mul_inv_iff₀ hy]
  refine le_of_eq_of_le ?_ hlt.le
  rw [mul_assoc, add_mul, one_mul, ← Real.rpow_add_one hy.ne', sub_add_cancel]

/-- A one-form moved by a matrix is bounded by the sum of its entries. -/
theorem norm_pullOne_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (K : Matrix (Fin 4) (Fin 4) ℝ) (p : Fin 4 → 𝔸) :
    ‖pullOne K p‖ ≤ (∑ μ, ∑ a, |K μ a|) * ‖p‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ => ?_
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_smul_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm p a) (norm_nonneg _)))).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  simp only [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun ν => ∑ a, |K ν a|)
    (fun ν _ => Finset.sum_nonneg fun a _ => abs_nonneg _) (Finset.mem_univ μ)

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]

omit [ChartedSpace (EuclideanHalfSpace 4) W] in
/-- The tangential coordinates of a chart form an open set. -/
theorem isOpen_image_init_domain (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) :
    IsOpen (Fin.init '' domain φ : Set (Fin 3 → ℝ)) := by
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_domain_eq φ
  let L : Coord →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi fun b =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) b.castSucc
  have hsurj : Function.Surjective L := fun x =>
    ⟨Fin.snoc x 0, funext fun b => by simp [L]⟩
  have heq : (Fin.init '' domain φ : Set (Fin 3 → ℝ)) = L '' (domain φ ∩ {z | 0 < z 3}) := by
    refine Subset.antisymm ?_ (fun x ⟨z, hz, hx⟩ => ⟨z, hz.1, hx⟩)
    rintro _ ⟨z, hz, rfl⟩
    rw [hUe] at hz
    have hc : Continuous fun s : ℝ => z + s • (Pi.single 3 1 : Coord) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hz0 : z + (0 : ℝ) • (Pi.single 3 1 : Coord) ∈ U := by simpa using hz.1
    have hn : ∀ᶠ s in 𝓝 (0 : ℝ), z + s • (Pi.single 3 1 : Coord) ∈ U :=
      hc.continuousAt.preimage_mem_nhds (hU.mem_nhds hz0)
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), z + s • (Pi.single 3 1 : Coord) ∈ U :=
      hn.filter_mono nhdsWithin_le_nhds
    obtain ⟨s, hsU, hs⟩ := (hev.and self_mem_nhdsWithin).exists
    have hs3 : (0 : ℝ) < (z + s • (Pi.single 3 1 : Coord)) 3 := by
      have hz3 : (0 : ℝ) ≤ z 3 := hz.2
      have hs0 : (0 : ℝ) < s := hs
      simp
      linarith
    refine ⟨z + s • (Pi.single 3 1 : Coord), ⟨hUe ▸ ⟨hsU, hs3.le⟩, hs3⟩, funext fun b => ?_⟩
    have hb : (b.castSucc : Fin 4) ≠ 3 := (Fin.castSucc_lt_last b).ne
    simp [L, Fin.init, hb]
  rw [heq]
  exact L.isOpenMap hsurj _ (isOpen_domain_inter_pos φ)

variable [IsManifold (𝓡∂ 4) ∞ W]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {o : Manifold.Orientation (𝓡∂ 4) W} {t : Fin 3 → 𝔸} {F : Fields P} {ε : ℝ}
  {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {i : P.ι}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- On a compact part of a chart with gauge and coframe the zero order term is `r` times the
pole up to the bounds of the connection and of the one-form less `r ∑ tₐ eᵃ` in the gauge. -/
theorem IsGaugedCoframe.exists_remainder_bound {e : Coord → Matrix (Fin 4) (Fin 4) ℝ}
    {u v : Coord → 𝔸} (h : IsGaugedCoframe g φ G e u v) (hφ : IsOrientedChart o φ)
    {K : Set Coord} (hK : IsCompact K) (hKd : K ⊆ domain φ) {inc : V →ₗ[ℝ] 𝔸}
    {proj : 𝔸 →ₗ[ℝ] V} (hproj : ∀ X, proj (inc X) = X) {cl : Fin 3 → V →ₗ[ℝ] V}
    (hcl : ∀ a X, inc (cl a X) = t a * inc X - inc X * t a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, 0 < z 3 → ∀ (r ρ : ℝ), 0 ≤ ρ →
      (∀ μ : Fin 4,
        ‖v z * F.connectionIn φ i z μ * u z + v z * fderiv ℝ u z (Pi.single μ 1)‖ ≤ ρ ∧
        ‖v z * F.higgsIn φ i z μ * u z - r • pullOne (e z)ᵀ ![t 0, t 1, t 2, 0] μ‖ ≤ ρ) →
      ‖frameZero g F φ i e u v inc proj z - r • poleMap cl‖ ≤ C * (1 + ρ) := by
  let jets : Coord → Blocks V →ₗ[ℝ] OneJet 𝔸 × OneJet 𝔸 := fun z =>
    derivJet ∘ₗ LinearMap.pi fun μ =>
      (fderivWithin ℝ (frameField e u v inc) (domain φ) z (Pi.single μ 1)).toLinearMap
  let S : Coord → Blocks V →L[ℝ] Blocks V := fun z =>
    LinearMap.toContinuousLinearMap
      ((frameValueInv e u v proj z).toLinearMap ∘ₗ linearizationMap (gram g φ z) 0 0 0 ∘ₗ jets z)
  obtain ⟨hMs, -, -, hIs⟩ := h.contDiffOn_frame inc proj
  obtain ⟨hu, hv⟩ := h.contDiffOn_gauge
  have hS : ContinuousOn S (domain φ) := by
    refine ContDiffOn.continuousOn (n := ∞) (contDiffOn_clm_apply.2 fun x => ?_)
    refine hIs.clm_apply (contDiffOn_linearization (contDiffOn_sqrt_det g hφ)
      (contDiffOn_gram_inv g hφ) (fun _ => contDiffOn_const) (fun _ => contDiffOn_const)
      (fun _ => contDiffOn_const) ?_)
    exact (LinearMap.toContinuousLinearMap (derivJet (𝔸 := 𝔸))).contDiff.comp_contDiffOn
      (contDiffOn_pi.2 fun μ => ((hMs.fderivWithin (uniqueDiffOn_domain φ) le_rfl).clm_apply
        contDiffOn_const).clm_apply contDiffOn_const)
  obtain ⟨CS, hCS⟩ := hK.exists_bound_of_continuousOn (hS.mono hKd)
  obtain ⟨CK, hCK⟩ := hK.exists_bound_of_continuousOn (f := fun z => ∑ μ, ∑ a, |((e z)⁻¹)ᵀ μ a|)
    (continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun a _ =>
      ((h.contDiffOn_inv_coframe a μ).continuousOn.mono hKd).abs)
  obtain ⟨Cc, hCc⟩ := hK.exists_bound_of_continuousOn
    (f := fun z l => ∑ ν, divCoeff (gram g φ) (domain φ) z ν * (e z)ᵀ ν l)
    (continuousOn_pi.2 fun l => continuousOn_finsetSum _ fun ν _ =>
      ((continuousOn_divCoeff g hφ ν).mono hKd).mul
        ((h.contDiffOn_coframe l ν).continuousOn.mono hKd))
  obtain ⟨Cu, hCu⟩ := hK.exists_bound_of_continuousOn
    (f := fun z μ => v z * fderivWithin ℝ u (domain φ) z (Pi.single μ 1))
    (continuousOn_pi.2 fun μ => (hv.continuousOn.mono hKd).mul
      (((hu.continuousOn_fderivWithin (uniqueDiffOn_domain φ) (by simp)).mono hKd).clm_apply
        continuousOn_const))
  let R := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (Blocks V →ₗ[ℝ] Blocks V) ≃ₗ[ℝ] _).toLinearMap ∘ₗ
      remainderMap inc proj)
  refine ⟨‖R‖ * (|Cc| + |CK| * (|Cu| + 1)) + |CS|, by positivity, fun z hz hz3 r ρ hρ hb => ?_⟩
  have hzd : z ∈ domain φ := hKd hz
  have hdn : domain φ ∈ 𝓝 z :=
    mem_of_superset ((isOpen_domain_inter_pos φ).mem_nhds ⟨hzd, hz3⟩) inter_subset_left
  obtain ⟨hJK, hKJ, hJ, hg⟩ := h.transpose_mul_inv hzd
  obtain ⟨hm, hσ, hσ'⟩ := h.gauge_automorphism hzd
  set T : Fin 4 → 𝔸 := ![t 0, t 1, t 2, 0]
  set Ah := formChange ((e z)⁻¹)ᵀ (LinearMap.mulLeftRight ℝ (v z, u z)) (F.connectionIn φ i z)
    with hAh
  set φh := formChange ((e z)⁻¹)ᵀ (LinearMap.mulLeftRight ℝ (v z, u z)) (F.higgsIn φ i z) - r • T
    with hφh
  have hsum : ∑ μ, ∑ a, |((e z)⁻¹)ᵀ μ a| ≤ |CK| :=
    ((le_abs_self _).trans (hCK z hz)).trans (le_abs_self _)
  have hpull : ∀ (p : Fin 4 → 𝔸), (∀ μ, ‖p μ‖ ≤ |Cu| + ρ) →
      ‖pullOne ((e z)⁻¹)ᵀ p‖ ≤ |CK| * (|Cu| + ρ) := fun p hp =>
    (norm_pullOne_le _ _).trans (mul_le_mul hsum
      ((pi_norm_le_iff_of_nonneg (by positivity)).2 hp) (norm_nonneg _) (abs_nonneg _))
  have hfc : ∀ p : Fin 4 → 𝔸, formChange ((e z)⁻¹)ᵀ (LinearMap.mulLeftRight ℝ (v z, u z)) p =
      pullOne ((e z)⁻¹)ᵀ fun a => v z * p a * u z := fun p => by
    simp only [formChange, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mulLeftRight_apply]
  have hA : ‖Ah‖ ≤ |CK| * (|Cu| + ρ) := by
    rw [hAh, hfc]
    refine hpull _ fun μ => ?_
    have h1 := (hb μ).1
    rw [← fderivWithin_of_mem_nhds hdn] at h1
    have h2 : ‖v z * fderivWithin ℝ u (domain φ) z (Pi.single μ 1)‖ ≤ |Cu| :=
      ((norm_le_pi_norm (fun μ => v z * fderivWithin ℝ u (domain φ) z (Pi.single μ 1)) μ).trans
        (hCu z hz)).trans (le_abs_self _)
    calc ‖v z * F.connectionIn φ i z μ * u z‖
        = ‖(v z * F.connectionIn φ i z μ * u z +
            v z * fderivWithin ℝ u (domain φ) z (Pi.single μ 1)) -
            v z * fderivWithin ℝ u (domain φ) z (Pi.single μ 1)‖ := by rw [add_sub_cancel_right]
      _ ≤ |Cu| + ρ := (norm_sub_le _ _).trans (by linarith)
  have hΦ : ‖φh‖ ≤ |CK| * (|Cu| + ρ) := by
    have h1 : pullOne ((e z)⁻¹)ᵀ (pullOne (e z)ᵀ T) = T := by
      rw [pullOne_pullOne, hKJ, pullOne_one]
    have h2 : φh = pullOne ((e z)⁻¹)ᵀ
        (fun μ => v z * F.higgsIn φ i z μ * u z - r • pullOne (e z)ᵀ T μ) := by
      rw [hφh, hfc]
      conv_lhs => rw [← h1]
      funext a
      simp [pullOne, smul_sub, Finset.smul_sum, smul_comm r, Finset.sum_sub_distrib]
    rw [h2]
    exact hpull _ fun μ => (hb μ).2.trans (le_add_of_nonneg_left (abs_nonneg _))
  have hCK0 : 0 ≤ |CK| * (|Cu| + ρ) := by positivity
  have hk : ‖((fun l => ∑ ν, divCoeff (gram g φ) (domain φ) z ν * (e z)ᵀ ν l, Ah, φh) :
      (Fin 4 → ℝ) × (Fin 4 → 𝔸) × (Fin 4 → 𝔸))‖ ≤ |Cc| + |CK| * (|Cu| + ρ) := by
    refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
    · exact ((hCc z hz).trans (le_abs_self _)).trans (le_add_of_nonneg_right hCK0)
    · exact hA.trans (le_add_of_nonneg_left (abs_nonneg _))
    · exact hΦ.trans (le_add_of_nonneg_left (abs_nonneg _))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have hx : (frameZero g F φ i e u v inc proj z - r • poleMap cl) x =
      R (fun l => ∑ ν, divCoeff (gram g φ) (domain φ) z ν * (e z)ᵀ ν l, Ah, φh) x + S z x := by
    have hR : ∀ k, R k x = remainderMap inc proj k x := fun k => rfl
    have hSx : S z x = valueInv ((e z)⁻¹)ᵀ (LinearMap.mulLeftRight ℝ (v z, u z)) proj
        (jetLinearization (gram g φ z) 0 0 0 (derivJet fun μ =>
          (fderivWithin ℝ (frameField e u v inc) (domain φ) z (Pi.single μ 1)).toLinearMap x)) :=
      rfl
    rw [sub_apply, smul_apply, hR, hSx, frameZero, LinearMap.coe_toContinuousLinearMap',
      zeroOrder_eq hJ hg hJK hm hσ hσ' hproj hcl r, hAh, hφh]
    abel
  rw [hx]
  calc ‖R _ x + S z x‖ ≤ ‖R‖ * (|Cc| + |CK| * (|Cu| + ρ)) * ‖x‖ + |CS| * ‖x‖ :=
        (norm_add_le _ _).trans (add_le_add (((R _).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right ((R.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left hk (norm_nonneg R))) (norm_nonneg _)))
          (((S z).le_opNorm x).trans (mul_le_mul_of_nonneg_right
            ((hCS z hz).trans (le_abs_self _)) (norm_nonneg _))))
    _ ≤ _ := by
        rw [← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        nlinarith [mul_nonneg (norm_nonneg R) (mul_nonneg (abs_nonneg CK) (abs_nonneg Cu)),
          mul_nonneg (norm_nonneg R) (abs_nonneg Cc), mul_nonneg (norm_nonneg R) (abs_nonneg CK),
          mul_nonneg (mul_nonneg (norm_nonneg R) (mul_nonneg (abs_nonneg CK) (abs_nonneg Cu))) hρ,
          mul_nonneg (mul_nonneg (norm_nonneg R) (abs_nonneg Cc)) hρ,
          mul_nonneg (abs_nonneg CS) hρ]

/-- **The model at the pole on a box.**  In a chart with the data of the boundary condition there
are a gauge and a coframe in which the normal symbol is the identity, the tangential ones are the
data of a system with a pole, and the zero order term is `y⁻¹` times the pole up to
`C (1 + y^{ε-1})` on the box. -/
theorem IsPoleChart.exists_poleSystem (hP : IsPoleChart g o t F ε φ i) {B : Set Coord}
    (hB : IsCompact B) (hBd : B ∩ {z | 0 ≤ z 3} ⊆ domain φ)
    (hBi : Fin.init '' B ⊆ Fin.init '' domain φ) {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V}
    (hproj : ∀ X, proj (inc X) = X) {cl : Fin 3 → V →ₗ[ℝ] V}
    (hcl : ∀ a X, inc (cl a X) = t a * inc X - inc X * t a)
    (hskew : ∀ a p q, ⟪cl a p, q⟫ = -⟪p, cl a q⟫) (hb : IsTriple cl)
    (hC : ∀ p, 2 * ⟪p, p⟫ ≤ ⟪p, casimir cl p⟫) :
    ∃ (e : Coord → Matrix (Fin 4) (Fin 4) ℝ) (u v : Coord → 𝔸), IsGaugedCoframe g φ G e u v ∧
      ∃ (a : Fin 3 → Coord → Blocks V →L[ℝ] Blocks V) (Γ : Fin 3 → Fin 3 → Coord → ℝ) (c₀ C : ℝ),
        PoleData (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) (Pi.single 3 1)
          (fun j : Fin 3 => Pi.single j.castSucc 1) (poleMap cl) a Γ 1 ∧
        (∀ j, ContDiff ℝ ∞ (a j)) ∧ (∀ j k, ContDiff ℝ ∞ (Γ j k)) ∧ 0 < c₀ ∧
        (∀ z ∈ B, ∀ p : Fin 3 → Blocks V,
          c₀ * ∑ j, ‖p j‖ ^ 2 ≤ ∑ j, ∑ k, Γ j k z * ⟪p j, p k⟫) ∧
        ∀ z ∈ B, 0 < z 3 → frameSymbol e 3 z = ContinuousLinearMap.id ℝ (Blocks V) ∧
          (∀ j : Fin 3, frameSymbol e j.castSucc z = a j z) ∧
          ‖frameZero g F φ i e u v inc proj z - (z 3)⁻¹ • poleMap cl‖ ≤
            C * (1 + z 3 ^ (ε - 1)) := by
  obtain ⟨u, v, e3, C₀, ⟨hφ, hprod, -⟩, ⟨hu, hv, huv⟩, ⟨he3, hge3⟩, hbound⟩ := hP
  set e : Coord → Matrix (Fin 4) (Fin 4) ℝ := fun z => extendFrame (e3 (Fin.init z)) with he
  set O : Set Coord := Fin.init ⁻¹' (Fin.init '' domain φ) with hOdef
  have hdet : ∀ z ∈ O, 0 < (e3 (Fin.init z)).det := by
    rintro z ⟨z', hz', hzz'⟩
    rw [← hzz']
    exact (hge3 z' hz').1
  have hinit : ContDiff ℝ ∞ (Fin.init : Coord → Fin 3 → ℝ) :=
    contDiff_pi.2 fun b => contDiff_apply ℝ ℝ b.castSucc
  have hOo : IsOpen O := (isOpen_image_init_domain φ).preimage hinit.continuous
  have heO : ∀ a b, ContDiffOn ℝ ∞ (fun z => e z a b) O := by
    intro a b
    induction a using Fin.lastCases <;> induction b using Fin.lastCases
    case last.last => simpa [he, show (Fin.last 3 : Fin 4) = 3 from rfl,
      (extendFrame_apply _ 0 0).2.2.2] using contDiffOn_const
    case last.cast b => simpa [he, show (Fin.last 3 : Fin 4) = 3 from rfl,
      fun M => (extendFrame_apply M 0 b).2.2.1] using contDiffOn_const
    case cast.last a => simpa [he, show (Fin.last 3 : Fin 4) = 3 from rfl,
      fun M => (extendFrame_apply M a 0).2.1] using contDiffOn_const
    case cast.cast a b =>
      simp only [he, fun M => (extendFrame_apply M a b).1]
      exact (he3 a b).comp hinit.contDiffOn fun z hz => hz
  have hdO : domain φ ⊆ O := fun z hz => mem_image_of_mem _ hz
  have hinv : ∀ z ∈ O, (e z)⁻¹ = extendFrame (e3 (Fin.init z))⁻¹ := fun z hz =>
    extendFrame_inv (isUnit_iff_ne_zero.2 (hdet z hz).ne')
  have heinv : ∀ a b, ContDiffOn ℝ ∞ (fun z => (e z)⁻¹ a b) O := fun a b =>
    contDiffOn_inv_apply heO (fun z hz => by rw [he, det_extendFrame]; exact (hdet z hz).ne') a b
  have hframe : IsGaugedCoframe g φ G e u v := by
    refine ⟨fun a b => (heO a b).mono hdO, ⟨hu, hv⟩, fun z hz => ?_, fun z hz => ?_, huv⟩
    · rw [he, det_extendFrame]; exact (hge3 z hz).1
    · exact hprod.extendFrame_transpose_mul_self hz (hge3 z hz).2
  have hBO : B ⊆ O := fun z hz => hBi (mem_image_of_mem _ hz)
  obtain ⟨θ, hθ, -, hθO, -, N, -, hBN, hθ1⟩ := DiracSystem.exists_cutoff hB hOo hBO
  set Fm : Coord → Matrix (Fin 4) (Fin 4) ℝ := fun z => θ z • (e z)⁻¹ with hFm
  have hFs : ∀ a b, ContDiff ℝ ∞ fun z => Fm z a b := fun a b => by
    simpa [hFm] using DiracSystem.contDiff_smul_of_contDiffOn hOo hθ hθO (heinv a b)
  have hF3 : ∀ z (j : Fin 3), Fm z j.castSucc 3 = 0 := fun z j => by
    by_cases hz : z ∈ O
    · simp [hFm, hinv z hz, (extendFrame_apply _ j j).2.1]
    · simp [hFm, image_eq_zero_of_notMem_tsupport fun h => hz (hθO h)]
  have hθB : ∀ z ∈ B, θ z = 1 := fun z hz => hθ1 z (hBN hz)
  obtain ⟨c₀, hc₀, hpos⟩ := exists_form_bound (V := Blocks V) hB
    (F := fun z => (e3 (Fin.init z))⁻¹) (fun z hz => by
      refine (continuousAt_matrix_inv _ ?_).comp_continuousWithinAt ?_
      · rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ (hdet z (hBO hz)).ne'
      · exact continuousWithinAt_pi.2 fun a => continuousWithinAt_pi.2 fun b =>
          (((he3 a b).comp hinit.contDiffOn fun z hz => hz).continuousOn.mono hBO z hz))
    fun z hz => (Matrix.isUnit_nonsing_inv_det _
      (isUnit_iff_ne_zero.2 (hdet z (hBO hz)).ne')).ne_zero
  obtain ⟨C, hC0, hrem⟩ := hframe.exists_remainder_bound (F := F) (i := i) hφ
    (hB.inter_right (isClosed_le continuous_const (continuous_apply 3))) hBd hproj hcl
  refine ⟨e, u, v, hframe, fun j z => symbolMap (Fm z j.castSucc),
    fun j k z => Fm z j.castSucc ⬝ᵥ Fm z k.castSucc, c₀, C * (1 + |C₀|),
    poleData_blocks (by simp) (fun j => by
      have hj : (3 : Fin 4) ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
      simp [Pi.single_eq_of_ne hj])
      hskew hb hC (fun j a => (hFs _ a).of_le (by simp)) hF3,
    fun j => contDiffOn_univ.1 (contDiffOn_symbolMap (contDiff_pi.2 (hFs _)).contDiffOn),
    fun j k => ContDiff.sum fun a _ => (hFs _ a).mul (hFs _ a), hc₀, fun z hz p => ?_,
    fun z hz hz3 => ⟨?_, fun j => ?_, ?_⟩⟩
  · refine (hpos z hz p).trans_eq
      (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_)
    congr 1
    simp [hFm, hθB z hz, hinv z (hBO hz), dotProduct, Fin.sum_univ_castSucc (n := 3),
      show (Fin.last 3 : Fin 4) = 3 from rfl, (extendFrame_apply _ j j).2.1,
      fun a b => (extendFrame_apply (e3 (Fin.init z))⁻¹ a b).1]
  · rw [frameSymbol, hinv z (hBO hz)]
    refine (congrArg symbolMap ?_).trans symbolMap_normal
    funext b
    induction b using Fin.lastCases
    case last => simp [show (Fin.last 3 : Fin 4) = 3 from rfl, (extendFrame_apply _ 0 0).2.2.2]
    case cast b =>
      have hb' : b.castSucc ≠ (3 : Fin 4) := (Fin.castSucc_lt_last b).ne
      simp [(extendFrame_apply _ 0 b).2.2.1, Pi.single_eq_of_ne hb']
  · simp [frameSymbol, hFm, hθB z hz]
  · set y := z 3 ^ (ε - 1)
    have hy : 0 ≤ y := Real.rpow_nonneg hz3.le _
    have hT : pullOne (e z)ᵀ ![t 0, t 1, t 2, 0] =
        (Fin.snoc (fun b => ∑ a, e3 (Fin.init z) a b • t a) 0 : Fin 4 → 𝔸) := by
      funext μ
      induction μ using Fin.lastCases
      case last =>
        rw [Fin.snoc_last, pullOne, Fin.sum_univ_castSucc]
        simp [he, show (Fin.last 3 : Fin 4) = 3 from rfl,
          fun a : Fin 3 => (extendFrame_apply (e3 (Fin.init z)) a 0).2.1]
      case cast b =>
        rw [Fin.snoc_castSucc, pullOne, Fin.sum_univ_castSucc,
          show (Fin.last 3 : Fin 4) = 3 from rfl, Matrix.transpose_apply]
        simp only [he]
        rw [(extendFrame_apply (e3 (Fin.init z)) 0 b).2.2.1, zero_smul, add_zero]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Matrix.transpose_apply, (extendFrame_apply (e3 (Fin.init z)) a b).1]
        fin_cases a <;> rfl
    refine (hrem z ⟨hz, hz3.le⟩ hz3 (z 3)⁻¹ (|C₀| * y) (by positivity) fun μ => ?_).trans ?_
    · rw [hT]
      obtain ⟨h1, h2⟩ := hbound z (hBd ⟨hz, hz3.le⟩) hz3 μ
      exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hy),
        h2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hy)⟩
    · nlinarith [abs_nonneg C₀, mul_nonneg hC0 hy, mul_nonneg hC0 (abs_nonneg C₀)]

omit [FiniteDimensional ℝ 𝔸] [FiniteDimensional ℝ V] in
open scoped Matrix.Norms.Frobenius in
/-- The Lie algebra of a compact simple group with the inner product of the Frobenius norm and the
operators of a principal triple satisfy the hypotheses of the local model. -/
theorem exists_poleModel {n : Type*} [Fintype n] [DecidableEq n]
    {G : Submonoid (Matrix n n ℂ)} (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    {t : Fin 3 → Matrix n n ℂ} (ht : Gauge.IsPrincipalTriple G t) :
    let _ := Gauge.frobeniusInner n
    let L := Submodule.span ℝ (Gauge.lieAlgebra G)
    (∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L) ∧
      ∃ (proj : Matrix n n ℂ →ₗ[ℝ] L) (cl : Fin 3 → L →ₗ[ℝ] L),
        (∀ X, proj (L.subtype X) = X) ∧
        (∀ a X, L.subtype (cl a X) = t a * L.subtype X - L.subtype X * t a) ∧
        (∀ a p q, ⟪cl a p, q⟫ = -⟪p, cl a q⟫) ∧ IsTriple cl ∧
        ∀ p, 2 * ⟪p, p⟫ ≤ ⟪p, casimir cl p⟫ := by
  let _ := Gauge.frobeniusInner n
  obtain ⟨proj, hproj⟩ :=
    (Submodule.span ℝ (Gauge.lieAlgebra G)).subtype.exists_leftInverse_of_injective
      (Submodule.ker_subtype _)
  exact ⟨fun X hX Y hY => Submodule.subset_span (Gauge.commutator_mem_lieAlgebra hG.isClosed
      ((Gauge.mem_span_lieAlgebra_iff hG.isClosed).1 hX)
      ((Gauge.mem_span_lieAlgebra_iff hG.isClosed).1 hY)),
    proj, fun a => Gauge.lieAd hG.isClosed ⟨t a, Submodule.subset_span (ht.1 a)⟩,
    fun X => LinearMap.congr_fun hproj X, fun a X => rfl,
    fun a => Gauge.lieAd_skew hG _, Gauge.isTriple_lieAd hG.isClosed ht.1 ht.2.1,
    Gauge.two_mul_inner_le_casimir_lieAd hG ht⟩

end KapustinWitten

end
