/-
The linearisation along a link as a bounded operator between all doubly weighted spaces.
-/
import Canon.Lemmas.FurtherTheory.NahmPole.IteratedOperator
import Canon.Lemmas.Gauge.NahmPole.KnotComparison

/-!
# The linearisation along a link on the doubly weighted spaces

At fields with the Nahm pole condition modified along a link `y A` and `y Φ` are bounded, though not
continuous, in every chart.  So the linearisation is a bounded operator between the doubly weighted
spaces of every pair of weights.

## Main results

* `KapustinWitten.exists_isClose_of_isKnotPole`: the fields differ by `O(1/y)` from fields smooth up
  to the boundary.
* `KapustinWitten.exists_isIteratedLinearisationOn_of_isKnotPole`: the operator.
-/

open Set ComparisonTheorems.IteratedEdge FurtherNotions.NahmPole
open scoped Manifold ContDiff Matrix.Norms.Frobenius

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

section Bounds

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {i : P.ι}

/-- Where `y A` and `y Φ` are bounded, the coefficients of `y^{1-λ} L y^λ` are bounded. -/
theorem exists_clm_eq_smul_linearization_of_bound
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)) (F : Fields P) (hφ : IsOrientedChart o φ)
    (hi : φ.source ⊆ P.baseSet i) (lam : ℝ) {S : Set Coord} (hS : IsCompact S)
    (hSd : S ⊆ domain φ) {C : ℝ} (hC : ∀ z ∈ S, 0 < z 3 →
      ‖z 3 • F.connectionIn φ i z‖ ≤ C ∧ ‖z 3 • F.higgsIn φ i z‖ ≤ C) :
    ∃ Λ : Coord → OneJet 𝔸 × OneJet 𝔸 →L[ℝ] Target 𝔸,
      ContinuousOn Λ (domain φ ∩ {z | 0 < z 3}) ∧ (∃ B, ∀ z ∈ S, 0 < z 3 → ‖Λ z‖ ≤ B) ∧
      ∀ z, 0 < z 3 → ∀ j, Λ z j = z 3 ^ (1 - lam) •
        linearization g F φ i z (unweight lam (z 3) j.1, unweight lam (z 3) j.2) := by
  let d : Fin 4 → OneJet 𝔸 × OneJet 𝔸 →ₗ[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸) := fun μ =>
    { toFun := fun j => (j.1.2 μ + (if μ = 3 then lam else 0) • j.1.1,
        j.2.2 μ + (if μ = 3 then lam else 0) • j.2.1)
      map_add' := fun j j' => by simp [add_add_add_comm]
      map_smul' := fun r j => by simp [smul_comm r] }
  -- the operator as a function of the point and of `y A` and `y Φ`
  let M : Coord × (Fin 4 → 𝔸) × (Fin 4 → 𝔸) → OneJet 𝔸 × OneJet 𝔸 →L[ℝ] Target 𝔸 := fun q =>
    LinearMap.toContinuousLinearMap
      { toFun := fun j => ∑ μ, linearisationSymbol (gram g φ q.1) (Pi.single μ 1) (d μ j) +
          jetLinearization (gram g φ q.1) (q.1 3 • divCoeff (gram g φ) (domain φ) q.1) q.2.1 q.2.2
            ((j.1.1, 0), (j.2.1, 0))
        map_add' := fun j j' => by
          simp only [map_add, linearisationSymbol_add, Finset.sum_add_distrib]
          rw [add_add_add_comm, ← linearization_add]
          simp
        map_smul' := fun r j => by
          simp only [map_smul, linearisationSymbol_smul, ← Finset.smul_sum, RingHom.id_apply]
          rw [smul_add, ← linearization_smul]
          simp }
  have hM : ContinuousOn M (domain φ ×ˢ univ) := by
    have hfst : MapsTo Prod.fst (domain φ ×ˢ (univ : Set ((Fin 4 → 𝔸) × (Fin 4 → 𝔸))))
      (domain φ) := fun q hq => hq.1
    have hd := (contDiffOn_sqrt_det g hφ).comp contDiff_fst.contDiffOn hfst
    have hg := fun μ ν => (contDiffOn_gram_inv g hφ μ ν).comp contDiff_fst.contDiffOn hfst
    refine ContDiffOn.continuousOn (n := ∞) (contDiffOn_clm_apply.2 fun j => ?_)
    exact (ContDiffOn.sum fun μ _ => contDiffOn_linearisationSymbol hd hg _ _).add
      (contDiffOn_jetLinearization hd hg (fun ν => ((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn.mul
        (contDiffOn_divCoeff g hφ ν)).comp contDiff_fst.contDiffOn hfst)
        (fun ν => ((contDiff_apply ℝ 𝔸 ν).comp contDiff_snd.fst).contDiffOn)
        (fun ν => ((contDiff_apply ℝ 𝔸 ν).comp contDiff_snd.snd).contDiffOn) _)
  have hc := fun z (hz : z ∈ domain φ ∩ {z | 0 < z 3}) (μ : Fin 4) =>
    contDiffAt_connectionIn_higgsIn F hφ.1 hi hz.1 hz.2 μ
  refine ⟨fun z => M (z, z 3 • F.connectionIn φ i z, z 3 • F.higgsIn φ i z),
    hM.comp (continuousOn_id.prodMk (((continuous_apply 3).continuousOn.smul
      (continuousOn_pi.2 fun μ z hz => (hc z hz μ).1.continuousAt.continuousWithinAt)).prodMk
      ((continuous_apply 3).continuousOn.smul (continuousOn_pi.2 fun μ z hz =>
        (hc z hz μ).2.continuousAt.continuousWithinAt)))) fun z hz => ⟨hz.1, mem_univ _⟩, ?_,
    fun z hy j => ?_⟩
  · obtain ⟨B, hB⟩ := (hS.prod ((isCompact_closedBall (0 : Fin 4 → 𝔸) C).prod
      (isCompact_closedBall (0 : Fin 4 → 𝔸) C))).exists_bound_of_continuousOn
        (hM.mono (prod_mono hSd (subset_univ _)))
    exact ⟨B, fun z hz hy => hB _ ⟨hz, mem_closedBall_zero_iff.2 (hC z hz hy).1,
      mem_closedBall_zero_iff.2 (hC z hz hy).2⟩⟩
  · have hj : ((unweight lam (z 3) j.1, unweight lam (z 3) j.2) : OneJet 𝔸 × OneJet 𝔸) =
        z 3 ^ (lam - 1) •
          ((z 3 • j.1.1, fun μ => (d μ j).1), (z 3 • j.2.1, fun μ => (d μ j).2)) := by
      have hp : z 3 ^ lam = z 3 ^ (lam - 1) * z 3 := by
        rw [← Real.rpow_add_one hy.ne', sub_add_cancel]
      refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl) <;> simp [unweight, hp, mul_smul]
    rw [hj, linearization, linearization_smul, smul_smul, ← Real.rpow_add hy,
      show 1 - lam + (lam - 1) = (0 : ℝ) by ring, Real.rpow_zero, one_smul]
    refine smul_right_injective _ hy.ne' (Eq.symm ((smul_linearization (gram g φ z)
      (divCoeff (gram g φ) (domain φ) z) (F.connectionIn φ i z) (F.higgsIn φ i z) (z 3)
      (z 3 • (j.1.1, j.2.1)) fun μ => d μ j).trans ?_))
    simp only [linearisationSymbol_smul, ← Finset.smul_sum]
    refine Eq.trans ?_ (smul_add _ _ _).symm
    rw [← linearization_smul]
    simp

end Bounds

variable {W : Type*} [TopologicalSpace W] {n : Type*} [Fintype n] [DecidableEq n]
  {G : Submonoid (Matrix n n ℂ)} {ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}

/-- What extends to the blow-up along the axis after multiplication by `y` is `O(1/y)`. -/
theorem exists_norm_smul_le_of_scaledExtends {f : Coord → Fin 4 → Matrix n n ℂ}
    (hf : ScaledExtends knotBlowDown (knotBlowUp ψ) f) {S : Set Coord} (hS : IsCompact S)
    (hSd : S ⊆ domain ψ) : ∃ C, ∀ z ∈ S, 0 < z 3 → ‖z 3 • f z‖ ≤ C := by
  obtain ⟨f₁, hf₁, h⟩ := hf
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn continuousOn_id
  have hBμ : ∀ z ∈ S, ∀ μ, |z μ| ≤ B := fun z hz μ => (norm_le_pi_norm z μ).trans (hB z hz)
  set Q := {q : ℝ × ℝ × (Fin 3 → ℝ) | 0 ≤ q.2.1 ∧ ∑ a, q.2.2 a ^ 2 = 1 ∧ 0 ≤ q.2.2 2} ∩
    knotBlowDown ⁻¹' S
  have hQ : IsCompact Q := by
    refine Metric.isCompact_of_isClosed_isBounded (((isClosed_le continuous_const
      continuous_snd.fst).and ((isClosed_eq (by fun_prop) continuous_const).and (isClosed_le
        continuous_const (by fun_prop)))).inter (hS.isClosed.preimage
          KnotElliptic.contDiff_knotBlowDown.continuous))
      ((Metric.isBounded_closedBall (x := 0) (r := 2 * |B| + 1)).subset fun q hq => ?_)
    obtain ⟨⟨h0, h1, -⟩, hqS⟩ := hq
    have hb : ∀ μ, knotBlowDown q μ ^ 2 ≤ |B| ^ 2 := fun μ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hBμ _ hqS μ).trans (le_abs_self B)) 2
    have h3 := add_le_add (hb 1) (add_le_add (hb 2) (hb 3))
    simp only [knotBlowDown, Matrix.cons_val] at h3
    rw [Fin.sum_univ_three] at h1
    have hR : q.2.1 ^ 2 = (q.2.1 * q.2.2 0) ^ 2 + ((q.2.1 * q.2.2 1) ^ 2 +
        (q.2.1 * q.2.2 2) ^ 2) := by
      linear_combination -q.2.1 ^ 2 * h1
    have hB0 := abs_nonneg B
    refine mem_closedBall_zero_iff.2 (norm_prod_le_iff.2 ⟨(hBμ _ hqS 0).trans
      ((le_abs_self B).trans (by linarith)), norm_prod_le_iff.2 ⟨?_,
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_⟩⟩)
    · rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact (sq_le_sq₀ h0 (by positivity)).1 (by nlinarith)
    · rw [Real.norm_eq_abs]
      refine (abs_le_one_iff_mul_self_le_one.2 ?_).trans (by linarith)
      fin_cases a <;> simp <;> nlinarith [sq_nonneg (q.2.2 0), sq_nonneg (q.2.2 1),
        sq_nonneg (q.2.2 2)]
  obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn
    (hf₁.continuousOn.mono fun q hq => ⟨hq.1.1, hq.1.2.1, hq.1.2.2, hSd hq.2⟩)
  refine ⟨C, fun z hz hy => ?_⟩
  set q : ℝ × ℝ × (Fin 3 → ℝ) := (z 0, axisDist z, (axisDist z)⁻¹ • Fin.tail z)
  have hq : knotBlowDown q = z := funext fun κ => by
    fin_cases κ <;> simp [q, knotBlowDown, Fin.tail, mul_inv_cancel_left₀ (axisDist_pos hy).ne']
  have hqQ : q ∈ Q := ⟨⟨Real.sqrt_nonneg _, KnotElliptic.direction_mem hy⟩, by
    rwa [mem_preimage, hq]⟩
  have := h q ⟨hqQ.1.1, hqQ.1.2.1, hqQ.1.2.2, hSd hqQ.2⟩ (by rwa [hq])
  rw [hq] at this
  exact this ▸ hC q hqQ

variable [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] [CompactSpace W]
  [T2Space W] {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {F : Fields P} {t : Fin 3 → Matrix n n ℂ}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)} {o : Manifold.Orientation (𝓡∂ 4) W} {k : ℕ}
  {K : Fin k → Set W} {d : Fin k → (x : W) → TangentSpace (𝓡∂ 4) x} {H : Fin k → Matrix n n ℂ}

/-- Fields with the condition modified along a link differ by `O(1/y)` from fields that are smooth
up to the boundary after multiplication by `y`. -/
theorem exists_isClose_of_isKnotPole (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (hpole : IsKnotPole g o t K d H F) :
    ∃ F₀ : Fields P, IsClose 0 F F₀ ∧ ∀ φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W, ∀ i : P.ι,
      φ.source ⊆ P.baseSet i → HasExtension F₀ φ i ∞ id (domain φ) := by
  have hspan := fun X => (Gauge.mem_span_lieAlgebra_iff hG.isClosed (X := X)).1
  obtain ⟨⟨ht, -⟩, ε, hε, hoff, hon⟩ := id hpole
  have h0 : ∀ S, ScaledExtends id S fun (_ : Coord) (_ : Fin 4) => (0 : Matrix n n ℂ) := fun S =>
    ⟨_, contDiffOn_const, fun _ _ _ => (smul_zero _).symm⟩
  obtain ⟨F₀, hF₀, hext⟩ := exists_extendsNear (Inv := IsClose 0 F) hspan isClosed_empty
    (IsClose.refl 0 F) fun x hx => by
      obtain ⟨ψ, j, e, A₀, Φ₀, hxψ, hM, hm, hA, hΦ⟩ : ∃ ψ j e A₀ Φ₀, x ∈ ψ.source ∧
          IsModelledBy g o F ψ j e ε A₀ Φ₀ ∧
          (∀ z : Coord, 0 < z 3 → ∀ μ, A₀ z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G) ∧
            Φ₀ z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) ∧
          ScaledExtends knotBlowDown (knotBlowUp ψ) A₀ ∧
            ScaledExtends knotBlowDown (knotBlowUp ψ) Φ₀ := by
        by_cases hxK : x ∈ ⋃ j, K j
        · obtain ⟨l, hl⟩ := mem_iUnion.1 hxK
          obtain ⟨ψ, j, e, A₀, Φ₀, hxψ, -, -, -, -, hmod, hM⟩ := hon l x hl
          exact ⟨ψ, j, e, A₀, Φ₀, hxψ, hM, fun z hz => (hmod.2.2.2.1 z hz).1,
            scaledExtends_of_isModelKnotSolution hG hmod⟩
        · obtain ⟨ψ, j, e, hxψ, hM⟩ := hoff x hx hxK
          exact ⟨ψ, j, e, _, _, hxψ, hM, fun z _ => pole_mem (fun a =>
            Submodule.subset_span (ht.1 a)) z, ⟨_, contDiffOn_const, fun _ _ _ =>
              (smul_zero _).symm⟩, ⟨_, contDiffOn_const, fun q _ hy =>
                (smul_inv_smul₀ (ne_of_gt hy) (Fin.snoc t 0 : Fin 4 → Matrix n n ℂ)).symm⟩⟩
      obtain ⟨A₁, Φ₁, -, hmodel, hbound⟩ := exists_modelFields_of_isModelledBy hG hM hm
      obtain ⟨hA₁, hΦ₁⟩ := hmodel KnotElliptic.contDiff_knotBlowDown (fun q hq => hq.2.2.2) ⟨hA, hΦ⟩
      refine ⟨ψ, j, fun _ _ => 0, fun _ _ => 0, ⟨hxψ, hM.1.1.1, hM.1.2.2⟩,
        fun _ _ _ _ => ⟨zero_mem _, zero_mem _⟩, ⟨h0 _, h0 _⟩, .inl ⟨notMem_empty x, h0 _, h0 _⟩,
        fun F' F'' χ hχ hs hb hF' => hb.isClose hM.1.1.1 hM.1.2.2 hχ hs (fun S hS hSd => ?_) hF'⟩
      obtain ⟨C, hC⟩ := hbound S hS hSd
      obtain ⟨C₁, hC₁⟩ := exists_norm_smul_le_of_scaledExtends hA₁ hS hSd
      obtain ⟨C₂, hC₂⟩ := exists_norm_smul_le_of_scaledExtends hΦ₁ hS hSd
      obtain ⟨B, hB0, hB⟩ := exists_rpow_le_mul_rpow hS (show (0 : ℝ) - 1 ≤ ε - 1 by linarith)
      have key : ∀ z ∈ S, 0 < z 3 → ∀ (a : Matrix n n ℂ) (a₁ : Fin 4 → Matrix n n ℂ) (μ : Fin 4),
          ‖a₁ μ - a‖ ≤ C * z 3 ^ (ε - 1) → ‖z 3 • a₁‖ ≤ max C₁ C₂ →
            ‖0 - a‖ ≤ (|C| * B + max C₁ C₂) * z 3 ^ ((0 : ℝ) - 1) := by
        intro z hz hy a a₁ μ h1 h2
        rw [show 0 - a = (a₁ μ - a) - a₁ μ by abel, add_mul, mul_assoc]
        refine (norm_sub_le _ _).trans (add_le_add (h1.trans ((mul_le_mul_of_nonneg_right
          (le_abs_self C) (Real.rpow_nonneg hy.le _)).trans (mul_le_mul_of_nonneg_left
            (hB z hz hy) (abs_nonneg C)))) ?_)
        rw [zero_sub, Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ hy, mul_comm]
        refine le_trans (le_of_eq ?_) ((norm_le_pi_norm (z 3 • a₁) μ).trans h2)
        rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hy.le]
      exact ⟨_, fun z hz hy μ => ⟨key z hz hy _ _ μ (hC z hz hy μ).1 ((hC₁ z hz hy).trans
        (le_max_left _ _)), key z hz hy _ _ μ (hC z hz hy μ).2 ((hC₂ z hz hy).trans
          (le_max_right _ _))⟩⟩
  exact ⟨F₀, hF₀, fun φ hφ i hi => hasExtension_of_extendsNear (𝒮 := .plain W) hφ hi fun p _ hp =>
    (hext p hp).1 (notMem_empty p)⟩

/-- **Along a link the linearisation is a bounded operator between the doubly weighted spaces** of
every pair of weights. -/
theorem exists_isIteratedLinearisationOn_of_isKnotPole (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (hpole : IsKnotPole g o t K d H F) (𝒰 : Atlas P o) {ρ : W → ℝ} (hρ : IsKnotDistance K ρ)
    (mu nu : ℝ) :
    ∃ T : IteratedEdgeSobolev 𝒰 hρ mu nu →L[ℝ] IteratedEdgeLebesgue 𝒰 hρ (mu - 1) (nu - 1),
      IsIteratedLinearisationOn g F T := by
  have hspan := fun X => (Gauge.mem_span_lieAlgebra_iff hG.isClosed (X := X)).1
  obtain ⟨F₀, hclose, hext⟩ := exists_isClose_of_isKnotPole hG hpole
  refine exists_isIteratedLinearisationOn_of_bound (fun X hX Y hY => Submodule.subset_span
    (Gauge.commutator_mem_lieAlgebra hG.isClosed (hspan X hX) (hspan Y hY))) 𝒰 hρ mu fun c => ?_
  have hφ := 𝒰.isOrientedChart c
  have hS : IsCompact (coords (𝒰.chart c) '' closure (𝒰.core c)) :=
    (𝒰.isCompact_closure_core c).image_of_continuousOn
      ((contMDiffOn_coords hφ.1).continuousOn.mono (𝒰.closure_core_subset c))
  have hSd : coords (𝒰.chart c) '' closure (𝒰.core c) ⊆ domain (𝒰.chart c) :=
    image_subset_iff.2 fun x hx => coords_mem_domain (𝒰.closure_core_subset c hx)
  obtain ⟨C, hC⟩ := hclose _ hφ.1 _ (𝒰.source_subset c) _ hS hSd
  obtain ⟨A, Φ, hA, hΦ, h⟩ := hext _ hφ.1 _ (𝒰.source_subset c)
  obtain ⟨C₁, hC₁⟩ := hS.exists_bound_of_continuousOn (hA.continuousOn.mono hSd)
  obtain ⟨C₂, hC₂⟩ := hS.exists_bound_of_continuousOn (hΦ.continuousOn.mono hSd)
  have key : ∀ z : Coord, 0 < z 3 → ∀ a a₀ : Fin 4 → Matrix n n ℂ, ‖z 3 • a₀‖ ≤ max C₁ C₂ →
      (∀ μ, ‖a₀ μ - a μ‖ ≤ C * z 3 ^ ((0 : ℝ) - 1)) → ‖z 3 • a‖ ≤ max C₁ C₂ + |C| := by
    intro z hy a a₀ h1 h2
    rw [← sub_sub_cancel (z 3 • a₀) (z 3 • a), ← smul_sub]
    refine (norm_sub_le _ _).trans (add_le_add h1 ?_)
    rw [norm_smul, Real.norm_of_nonneg hy.le, ← le_div_iff₀' hy, div_eq_mul_inv]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ => (h2 μ).trans ?_
    rw [zero_sub, Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (inv_nonneg.2 hy.le)
  obtain ⟨Λ, hΛc, ⟨B, hB⟩, hΛ⟩ := exists_clm_eq_smul_linearization_of_bound g F hφ
    (𝒰.source_subset c) nu hS hSd fun z hz hy => ⟨key z hy _ _ (((h z (hSd hz) hy).1 ▸
      hC₁ z hz).trans (le_max_left _ _)) fun μ => (hC z hz hy μ).1, key z hy _ _
        (((h z (hSd hz) hy).2 ▸ hC₂ z hz).trans (le_max_right _ _)) fun μ => (hC z hz hy μ).2⟩
  exact ⟨Λ, hΛc.mono fun z hz => ⟨hz.1.1, hz.2⟩, ⟨B, fun z hz => hB z
    ⟨param (𝒰.chart c) z, subset_closure hz.1.2, coords_param hz.1.1⟩ hz.2⟩,
    fun z hz j _ => hΛ z hz.2 j⟩

end KapustinWitten

end
