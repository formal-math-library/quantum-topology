/-
From gauge fixing for forms in coordinates to gauge fixing for connections on the four-ball.
-/
import Canon.Gauge.DomainConnection
import Canon.Lemmas.Gauge.Uhlenbeck.BallExtension
import Canon.Lemmas.Gauge.Uhlenbeck.GaugeAction
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The bridge to connections on the closed four-ball

`Gauge.Uhlenbeck.HasCoulombGauge` is gauge fixing for a group of unitaries and forms given by their
four components on `ℝ⁴`.  For a group `G` of matrices over `ℝ` or `ℂ` whose image in the complex
matrices is such a group, it implies gauge fixing for the connections on the closed unit ball of
`EuclideanSpace ℝ (Fin 4)`: in an orthonormal frame the form extends to `ℝ⁴` with values in the Lie
algebra, and the norms of both sides are equivalent.

## Main definitions and results

* `Gauge.Uhlenbeck.HasCoulombGauge`: gauge fixing in coordinates.
* `Gauge.Uhlenbeck.exists_coulomb_of_hasCoulombGauge`: gauge fixing for connections on the ball.
-/

open Set Metric MeasureTheory Filter Module
open scoped ContDiff ENNReal NNReal Matrix.Norms.L2Operator Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.Uhlenbeck

section Gauge

variable {𝔹 : Type*} [CStarAlgebra 𝔹]

/-- Gauge fixing in coordinates: a smooth form on `ℝ⁴` with values in `𝔤` and small curvature on
the unit ball is carried by a smooth map to `G` to a form which is in Coulomb gauge on the open
ball, with `L²_1` norm bounded by the curvature. -/
def HasCoulombGauge (G : Submonoid 𝔹) (𝔤 : Submodule ℝ 𝔹) : Prop :=
  ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ A : Fin 4 → (Fin 4 → ℝ) → 𝔹, (∀ i, ContDiff ℝ ∞ (A i)) →
    (∀ i x, A i x ∈ 𝔤) → ∫ x in unitBall, density A x < η →
      ∃ u : (Fin 4 → ℝ) → 𝔹, ContDiff ℝ ∞ u ∧ (∀ x, u x ∈ G) ∧
        (∀ x, sqSum x < 1 → div (gaugeAct u A) x = 0) ∧
        ∫ x in {x | sqSum x < 1}, ((∑ i, ‖gaugeAct u A i x‖ ^ 2) +
          ∑ i, ∑ j, ‖pd i (gaugeAct u A j) x‖ ^ 2) ≤ C * ∫ x in unitBall, density A x

variable {G : Submonoid 𝔹} {𝔤 : Submodule ℝ 𝔹} {u : (Fin 4 → ℝ) → 𝔹}
  {A : Fin 4 → (Fin 4 → ℝ) → 𝔹}

/-- The transform of a smooth form by a smooth map is smooth. -/
theorem contDiff_gaugeAct_of_contDiff (hu : ContDiff ℝ ∞ u) (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (i : Fin 4) : ContDiff ℝ ∞ (gaugeAct u A i) := by
  have hs : ContDiff ℝ ∞ fun x => star (u x) := (starL' ℝ : 𝔹 ≃L[ℝ] 𝔹).contDiff.comp hu
  exact ((hs.mul (hA i)).mul hu).add
    (hs.mul ((hu.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const))

end Gauge

section Frame

/-- Euclidean four-space. -/
abbrev E4 : Type :=
  EuclideanSpace ℝ (Fin 4)

/-- The standard orthonormal basis of Euclidean four-space, indexed by `Fin 4`. -/
def frame : OrthonormalBasis (Fin 4) ℝ E4 :=
  (stdOrthonormalBasis ℝ E4).reindex (finCongr finrank_euclideanSpace_fin)

/-- The coordinates in the frame. -/
def coords : (Fin 4 → ℝ) ≃L[ℝ] E4 :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm.trans
    frame.repr.symm.toContinuousLinearEquiv

/-- A unit vector of coordinates is a vector of the frame. -/
theorem coords_single (i : Fin 4) : coords (Pi.single i (1 : ℝ)) = frame i := by
  show frame.repr.symm (WithLp.toLp 2 (Pi.single i (1 : ℝ))) = _
  rw [PiLp.toLp_single, OrthonormalBasis.repr_symm_single]

/-- The coordinates of a vector are its components in the frame. -/
theorem coords_symm_apply (v : E4) (i : Fin 4) : coords.symm v i = frame.repr v i :=
  rfl

/-- The squared length in coordinates. -/
theorem norm_coords_sq (x : Fin 4 → ℝ) : ‖coords x‖ ^ 2 = sqSum x := by
  show ‖frame.repr.symm (WithLp.toLp 2 x)‖ ^ 2 = _
  rw [LinearIsometryEquiv.norm_map, PiLp.norm_sq_eq_of_L2]
  simp [sqSum]

/-- The coordinates preserve volume. -/
theorem measurePreserving_coords : MeasurePreserving coords volume volume :=
  frame.repr.symm.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin 4))

/-- The open unit ball in coordinates. -/
theorem coords_preimage_ball : coords ⁻¹' ball (0 : E4) 1 = {x | sqSum x < 1} := by
  ext x
  rw [mem_preimage, mem_ball_zero_iff, mem_ofPred_eq, ← norm_coords_sq]
  exact ⟨fun h => pow_lt_one₀ (norm_nonneg _) h two_ne_zero,
    fun h => lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rwa [one_pow])⟩

/-- The closed unit ball in coordinates. -/
theorem coords_preimage_closedBall : coords ⁻¹' closedBall (0 : E4) 1 = unitBall := by
  ext x
  rw [mem_preimage, mem_closedBall_zero_iff, unitBall, mem_ofPred_eq]
  show _ ↔ sqSum x ≤ 1
  rw [← norm_coords_sq]
  exact ⟨fun h => pow_le_one₀ (norm_nonneg _) h,
    fun h => le_of_pow_le_pow_left₀ two_ne_zero zero_le_one (by rwa [one_pow])⟩

/-- Integrals over the ball in coordinates. -/
theorem setLIntegral_ball_eq (F : E4 → ℝ≥0∞) :
    ∫⁻ y in ball (0 : E4) 1, F y = ∫⁻ x in {x | sqSum x < 1}, F (coords x) := by
  rw [← coords_preimage_ball]
  exact (measurePreserving_coords.setLIntegral_comp_preimage_emb
    coords.toHomeomorph.measurableEmbedding F _).symm

/-- The sphere is null, so that the open and the closed ball give the same integrals. -/
theorem setLIntegral_closedBall_eq (F : E4 → ℝ≥0∞) :
    ∫⁻ y in closedBall (0 : E4) 1, F y = ∫⁻ y in ball (0 : E4) 1, F y := by
  refine setLIntegral_congr ((ae_eq_set).2 ⟨?_, ?_⟩)
  · exact measure_mono_null (fun y hy => mem_sphere.2 <| le_antisymm (mem_closedBall.1 hy.1)
      (not_lt.1 fun h => hy.2 (mem_ball.2 h))) (Measure.addHaar_sphere_of_ne_zero _ 0 one_ne_zero)
  · rw [sdiff_eq_empty.2 ball_subset_closedBall, measure_empty]

/-- The square of the square root of an extended nonnegative number. -/
theorem sq_rpow_half (I : ℝ≥0∞) : (I ^ (1 / 2 : ℝ)) ^ 2 = I := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]

/-- A sum over the standard orthonormal basis is a sum over the frame. -/
theorem sum_stdOrthonormalBasis (F : E4 → ℝ) :
    ∑ i, F (stdOrthonormalBasis ℝ E4 i) = ∑ i, F (frame i) :=
  Fintype.sum_equiv (finCongr finrank_euclideanSpace_fin) _ _ fun i => by simp [frame]

end Frame

section Algebra

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormedRing B] [NormedAlgebra ℝ B]
  [CompleteSpace A] {φ : A →ₐ[ℝ] B}

/-- A continuous homomorphism of normed algebras commutes with the exponential. -/
theorem map_exp_smul (hφ : Continuous φ) (t : ℝ) (X : A) :
    φ (NormedSpace.exp (t • X)) = NormedSpace.exp (t • φ X) := by
  rw [← map_smul]
  exact NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) φ hφ (t • X)
    ((NormedSpace.expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _)

/-- The image of the Lie algebra is in the Lie algebra of the image. -/
theorem map_mem_lieAlgebra_iff (hφ : Continuous φ) (hinj : Function.Injective φ) {G : Submonoid A}
    {X : A} : φ X ∈ lieAlgebra (G.map φ) ↔ X ∈ lieAlgebra G := by
  refine ⟨fun h t => ?_, fun h t => ⟨_, h t, map_exp_smul hφ t X⟩⟩
  obtain ⟨g, hg, hgX⟩ := h t
  rwa [hinj (hgX.trans (map_exp_smul hφ t X).symm)] at hg

variable [CompleteSpace B] {ψ : B →L[ℝ] A}

omit [CompleteSpace A] in
/-- The Lie algebra of the image is in the image. -/
theorem apply_apply_of_mem_lieAlgebra_map (hφ : Continuous φ) (hψ : ∀ X, ψ (φ X) = X)
    {G : Submonoid A} {X : B} (hX : X ∈ lieAlgebra (G.map φ)) : φ (ψ X) = X := by
  let φL : A →L[ℝ] B := ⟨φ.toLinearMap, hφ⟩
  have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  have hd' := (φL.comp ψ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  have heq : (φL.comp ψ) ∘ (fun t : ℝ => NormedSpace.exp (t • X)) =
      fun t : ℝ => NormedSpace.exp (t • X) := funext fun t => by
    obtain ⟨g, -, hg⟩ := hX t
    show φ (ψ (NormedSpace.exp (t • X))) = NormedSpace.exp (t • X)
    rw [← hg]
    exact congrArg φ (hψ g)
  rw [heq] at hd'
  exact hd'.unique hd

end Algebra

section Bridge

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {𝔹 : Type} [CStarAlgebra 𝔹]
  {φ : 𝔸 →ₐ[ℝ] 𝔹} {G : Submonoid 𝔸} {𝔤 : Submodule ℝ 𝔹}

/-- A connection on the closed ball has, in the frame, an extension to `ℝ⁴` with values in the
Lie algebra, with the same form and the same curvature inside the ball. -/
theorem exists_coordForm [CompleteSpace 𝔸] [FiniteDimensional ℂ 𝔹]
    (hφ : Continuous φ) (h𝔤 : (𝔤 : Set _) = lieAlgebra (G.map φ))
    (A : DomainConnection G (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ e : Fin 4 → (Fin 4 → ℝ) → 𝔹, (∀ i, ContDiff ℝ ∞ (e i)) ∧
      (∀ i x, e i x ∈ 𝔤) ∧ (∀ i, ∀ x ∈ unitBall, e i x = φ (A.form (coords x) (frame i))) ∧
      ∀ x, sqSum x < 1 → ∀ i j,
        curv e i j x = φ (A.curvature (coords x) (frame i) (frame j)) := by
  have : FiniteDimensional ℝ 𝔹 := FiniteDimensional.complexToReal 𝔹
  let φL : 𝔸 →L[ℝ] 𝔹 := ⟨φ.toLinearMap, hφ⟩
  have hball : ∀ x ∈ unitBall, coords x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun x hx => by rwa [← mem_preimage, coords_preimage_closedBall]
  have hsmooth : ∀ i, ContDiffOn ℝ ∞ (fun x => φL (A.form (coords x) (frame i))) unitBall :=
    fun i => φL.contDiff.comp_contDiffOn
      ((A.smoothOn.comp coords.contDiff.contDiffOn hball).clm_apply contDiffOn_const)
  have hval : ∀ i, ∀ x ∈ unitBall, φL (A.form (coords x) (frame i)) ∈ 𝔤 := fun i x hx => by
    rw [← SetLike.mem_coe, h𝔤]
    exact fun t => ⟨_, A.mem_lieAlgebra _ (hball x hx) (frame i) t, map_exp_smul hφ t _⟩
  choose e he hemem heq using fun i => exists_contDiff_eqOn_unitBall_mem (hsmooth i) 𝔤 (hval i)
  refine ⟨e, he, hemem, fun i x hx => heq i hx, fun x hx i j => ?_⟩
  have hnhds : unitBall ∈ 𝓝 x := Filter.mem_of_superset
    ((isOpen_lt contDiff_sqSum.continuous continuous_const).mem_nhds hx) fun y hy =>
      le_of_lt (show sqSum y < 1 from hy)
  have hy : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∈ 𝓝 (coords x) := by
    refine Filter.mem_of_superset (isOpen_ball.mem_nhds ?_) ball_subset_closedBall
    rwa [← mem_preimage, coords_preimage_ball]
  have hd := ((A.smoothOn.contDiffAt hy).differentiableAt (by simp)).hasFDerivAt
  have hpd : ∀ i j, pd i (e j) x = φ (A.partialDeriv (coords x) (frame i) (frame j)) :=
    fun i j => by
      have h1 : HasFDerivAt (fun x => φL (A.form (coords x) (frame j))) _ x :=
        φL.hasFDerivAt.comp x
          ((hd.comp x coords.hasFDerivAt).clm_apply (hasFDerivAt_const (frame j) x))
      rw [pd, ((eventuallyEq_of_mem hnhds (heq j)).fderiv_eq :
          fderiv ℝ (e j) x = fderiv ℝ (fun x => φL (A.form (coords x) (frame j))) x),
        h1.fderiv, DomainConnection.partialDeriv, fderivWithin_of_mem_nhds hy]
      show φ _ = φ _
      congr 1
      simp [coords_single]
  have hx' : x ∈ unitBall := le_of_lt hx
  rw [curv, hpd, hpd, heq i hx', heq j hx', DomainConnection.curvature]
  simp only [map_add, map_sub, map_mul]
  rfl

/-- The form on the open ball that comes back from a smooth coordinate form with values in the
Lie algebra of the image. -/
def ofCoordForm [CompleteSpace 𝔸] {G : Submonoid 𝔸} (hφ : Continuous φ)
    (ψ : 𝔹 →L[ℝ] 𝔸) (hψ : ∀ X, ψ (φ X) = X)
    (𝔤 : Submodule ℝ 𝔹) (h𝔤 : (𝔤 : Set _) = lieAlgebra (G.map φ))
    (b : Fin 4 → (Fin 4 → ℝ) → 𝔹) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hmem : ∀ i x, b i x ∈ 𝔤) :
    DomainConnection G (ball (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  form := (ball (0 : EuclideanSpace ℝ (Fin 4)) 1).indicator fun y =>
    ∑ i, (innerSL ℝ (frame i)).smulRight (ψ (b i (coords.symm y)))
  uniqueDiffOn := isOpen_ball.uniqueDiffOn
  smoothOn := (ContDiff.sum fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ _ _ (innerSL ℝ (frame i))).contDiff.comp
      (ψ.contDiff.comp ((hb i).comp coords.symm.contDiff))).contDiffOn.congr
    fun _ hy => Set.indicator_of_mem hy _
  form_eq_zero _ hy := Set.indicator_of_notMem hy _
  mem_lieAlgebra y hy v := by
    rw [Set.indicator_of_mem hy]
    refine (map_mem_lieAlgebra_iff hφ (Function.LeftInverse.injective hψ)).1 ?_
    rw [← h𝔤, SetLike.mem_coe, sum_apply, map_sum]
    refine sum_mem fun i _ => ?_
    rw [ContinuousLinearMap.smulRight_apply, map_smul,
      apply_apply_of_mem_lieAlgebra_map hφ hψ (h𝔤 ▸ SetLike.mem_coe.2 (hmem i (coords.symm y)))]
    exact 𝔤.smul_mem _ (hmem i _)

/-- **Gauge fixing on the ball from gauge fixing in coordinates**, the norms being measured by a
function `q` that is equivalent to the square of the norm of the image. -/
theorem exists_coulomb_of_hasCoulombGauge [FiniteDimensional ℝ 𝔸] [FiniteDimensional ℂ 𝔹]
    (φ : 𝔸 →ₐ[ℝ] 𝔹) (hinj : Function.Injective φ) (hG : GaugeGroup (G.map φ) 𝔤)
    (h𝔤 : (𝔤 : Set _) = lieAlgebra (G.map φ)) (hgf : HasCoulombGauge (G.map φ) 𝔤)
    {q : 𝔸 → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁' : ∀ X, ‖φ X‖ ^ 2 ≤ c₁ * q X)
    (hc₂ : 0 < c₂) (hc₂' : ∀ X, q X ≤ c₂ * ‖φ X‖ ^ 2) :
    ∃ ε C : ℝ≥0, 0 < ε ∧ 0 < C ∧
      ∀ A : DomainConnection G (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
        (∫⁻ x in {x | sqSum x < 1}, ENNReal.ofReal (2⁻¹ * ∑ i, ∑ j,
            q (A.curvature (coords x) (frame i) (frame j)))) ^ (1 / 2 : ℝ) < (ε : ℝ≥0∞) →
          ∃ a : DomainConnection G (ball (0 : EuclideanSpace ℝ (Fin 4)) 1),
            A.GaugeEquivalentOn a ∧ a.IsCoulombGauge ∧
              (∫⁻ x in {x | sqSum x < 1}, ENNReal.ofReal
                ((∑ i, q (a.form (coords x) (frame i))) + ∑ i, ∑ j,
                  q (a.partialDeriv (coords x) (frame i) (frame j)))) ^ (1 / 2 : ℝ) ≤
                (C : ℝ≥0∞) * (∫⁻ x in {x | sqSum x < 1}, ENNReal.ofReal (2⁻¹ * ∑ i, ∑ j,
                  q (A.curvature (coords x) (frame i) (frame j)))) ^ (1 / 2 : ℝ) := by
  have : FiniteDimensional ℝ 𝔹 := FiniteDimensional.complexToReal 𝔹
  have hφ : Continuous φ := φ.toLinearMap.continuous_of_finiteDimensional
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ _
  obtain ⟨ψ₀, hψ₀⟩ :=
    φ.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
  let ψ := LinearMap.toContinuousLinearMap ψ₀
  have hψ : ∀ X, ψ (φ X) = X := fun X => LinearMap.congr_fun hψ₀ X
  let φL : 𝔸 →L[ℝ] 𝔹 := ⟨φ.toLinearMap, hφ⟩
  set c₃ : ℝ := c₂ * (‖φL.comp ψ‖ ^ 2 + 1) with hc₃def
  have hc₃ : 0 < c₃ := by positivity
  have hq : ∀ Z, q (ψ Z) ≤ c₃ * ‖Z‖ ^ 2 := fun Z => by
    refine (hc₂' (ψ Z)).trans ?_
    rw [hc₃def, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc₂.le
    calc ‖φ (ψ Z)‖ ^ 2 ≤ (‖φL.comp ψ‖ * ‖Z‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((φL.comp ψ).le_opNorm Z) 2
      _ ≤ _ := by rw [mul_pow]; nlinarith [sq_nonneg ‖Z‖]
  obtain ⟨η, C₀, hη, hC₀, hmain⟩ := hgf
  refine ⟨Real.toNNReal √(η / (4 * c₁)), Real.toNNReal √(c₃ * C₀ * (2 * c₁)),
    Real.toNNReal_pos.2 (by positivity), Real.toNNReal_pos.2 (by positivity), fun A hA => ?_⟩
  set L := (∫⁻ x in {x | sqSum x < 1}, ENNReal.ofReal (2⁻¹ * ∑ i, ∑ j,
    q (A.curvature (coords x) (frame i) (frame j)))) ^ (1 / 2 : ℝ) with hL
  obtain ⟨e, he, hemem, heq, hcurv⟩ := exists_coordForm hφ h𝔤 A
  -- the curvature in coordinates
  set E₀ := ∫ x in unitBall, density e x with hE₀
  have hint : IntegrableOn (density e) unitBall :=
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((((((he j).fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const).continuous).sub
        (((he i).fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const).continuous).add
        (((he i).continuous.mul (he j).continuous).sub
          ((he j).continuous.mul (he i).continuous))).norm.pow 2).continuousOn
      |>.integrableOn_compact (by
        rw [← coords_preimage_closedBall]
        exact coords.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _))
  have hE : ENNReal.ofReal E₀ ≤ ENNReal.ofReal (2 * c₁) * L ^ 2 := by
    have hae : (unitBall : Set (Fin 4 → ℝ)) =ᵐ[volume] {x | sqSum x < 1} := by
      rw [← coords_preimage_closedBall, ← coords_preimage_ball]
      refine measurePreserving_coords.quasiMeasurePreserving.preimage_ae_eq ?_
      refine ae_eq_set.2 ⟨?_, by rw [sdiff_eq_empty.2 ball_subset_closedBall, measure_empty]⟩
      exact measure_mono_null (fun y hy => mem_sphere.2 <| le_antisymm (mem_closedBall.1 hy.1)
        (not_lt.1 fun h => hy.2 (mem_ball.2 h))) (Measure.addHaar_sphere_of_ne_zero _ 0 one_ne_zero)
    rw [hE₀, ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x => density_nonneg e x), setLIntegral_congr hae,
      hL, sq_rpow_half, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (measurableSet_lt contDiff_sqSum.continuous.measurable
      measurable_const) fun x hx => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show ∀ r : ℝ, 2 * c₁ * (2⁻¹ * r) = c₁ * r from fun r => by ring, density, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hcurv x hx i j]
    exact hc₁' _
  have hsmall : E₀ < η := by
    have h2 := pow_le_pow_left₀ (zero_le (α := ℝ≥0∞)) hA.le 2
    have h3 := hE.trans (mul_le_mul_right h2 _)
    rw [← ENNReal.ofReal, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), Real.sq_sqrt (by positivity),
      show 2 * c₁ * (η / (4 * c₁)) = η / 2 by field_simp; ring] at h3
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
    linarith
  obtain ⟨u, hus, huG, hdiv, hbound⟩ := hmain e he hemem hsmall
  have hga : ∀ i, ContDiff ℝ ∞ (gaugeAct u e i) := contDiff_gaugeAct_of_contDiff hus he
  have hgam : ∀ i x, gaugeAct u e i x ∈ 𝔤 :=
    fun i x => hG.gaugeAct_mem (hus.differentiable (by simp)) huG i (hemem i x)
  set a := ofCoordForm (G := G) hφ ψ hψ 𝔤 h𝔤 (gaugeAct u e) hga hgam with ha
  have hform : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ i,
      a.form y (frame i) = ψ (gaugeAct u e i (coords.symm y)) := fun y hy i => by
    simp only [ha, ofCoordForm, indicator_of_mem hy, sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      OrthonormalBasis.inner_eq_ite]
    simp
  have hpd : ∀ x, sqSum x < 1 → ∀ i j,
      a.partialDeriv (coords x) (frame i) (frame j) = ψ (pd i (gaugeAct u e j) x) := by
    intro x hx i j
    have hy : coords x ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
      rwa [← mem_preimage, coords_preimage_ball]
    have hd := ((a.smoothOn.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt
      (by simp)).hasFDerivAt
    have h1 := hd.clm_apply (hasFDerivAt_const (frame j) (coords x))
    have h2 := ψ.hasFDerivAt.comp (coords x) (HasFDerivAt.comp (coords x)
      ((hga j).differentiable (by simp) (coords.symm (coords x))).hasFDerivAt
      coords.symm.hasFDerivAt)
    have h1 := h1.congr_of_eventuallyEq
      (f₁ := ψ ∘ gaugeAct u e j ∘ coords.symm)
      (eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) fun z hz => (hform z hz j).symm)
    have h3 := congrArg (fun L => L (frame i)) (h1.unique h2)
    simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      coords.symm_apply_apply] at h3
    rw [DomainConnection.partialDeriv, fderivWithin_of_isOpen isOpen_ball hy, h3, pd,
      ← coords_single, coords.symm_apply_apply]
  have hgroup : ∀ x, φ (ψ (u x)) = u x ∧ ψ (u x) ∈ G ∧ IsUnit (ψ (u x)) ∧
      Ring.inverse (ψ (u x)) ∈ G ∧ φ (Ring.inverse (ψ (u x))) = star (u x) := by
    intro x
    obtain ⟨g, hg, hgu⟩ := huG x
    obtain ⟨g', hg', hgu'⟩ := hG.star_mem _ (huG x)
    have hgu2 : ψ (u x) = g := by rw [← hgu]; exact hψ g
    have hU := hG.mem_unitary _ (huG x)
    have h1 : g * g' = 1 := hinj (by
      rw [map_mul, map_one]
      exact (congrArg₂ (· * ·) hgu hgu').trans (Unitary.mul_star_self_of_mem hU))
    have h2 : g' * g = 1 := hinj (by
      rw [map_mul, map_one]
      exact (congrArg₂ (· * ·) hgu' hgu).trans (Unitary.star_mul_self_of_mem hU))
    have hinv : Ring.inverse g = g' :=
      Ring.inverse_unit (⟨g, g', h1, h2⟩ : 𝔸ˣ)
    rw [hgu2, hinv]
    exact ⟨hgu, hg, ⟨⟨g, g', h1, h2⟩, rfl⟩, hg', hgu'⟩
  refine ⟨a, ⟨ball_subset_closedBall, fun y => ψ (u (coords.symm y)),
    (ψ.contDiff.comp (hus.comp coords.symm.contDiff)).contDiffOn,
    fun y _ => ⟨(hgroup _).2.1, (hgroup _).2.2.1, (hgroup _).2.2.2.1⟩, fun y hy v => ?_⟩,
    fun y hy => ?_, ?_⟩
  · refine hinj ?_
    set x := coords.symm y with hx
    have hxb : x ∈ unitBall := by
      rw [← coords_preimage_closedBall, mem_preimage, hx, coords.apply_symm_apply]
      exact ball_subset_closedBall hy
    have hd : φ (fderivWithin ℝ (fun y => ψ (u (coords.symm y))) (ball 0 1) y v) =
        fderiv ℝ u x (coords.symm v) := by
      rw [fderivWithin_of_isOpen isOpen_ball hy]
      have h1 := φL.hasFDerivAt.comp y (ψ.hasFDerivAt.comp y (HasFDerivAt.comp y
        ((hus.differentiable (by simp)) (coords.symm y)).hasFDerivAt coords.symm.hasFDerivAt))
      have h2 := HasFDerivAt.comp y ((hus.differentiable (by simp)) (coords.symm y)).hasFDerivAt
        coords.symm.hasFDerivAt
      rw [show φL ∘ ψ ∘ u ∘ coords.symm = u ∘ coords.symm from
        funext fun z => (hgroup _).1] at h1
      have h4 : HasFDerivAt (fun y => ψ (u (coords.symm y))) _ y :=
        ψ.hasFDerivAt.comp y h2
      rw [h4.fderiv]
      exact congrArg (fun L => L v) (h1.unique h2)
    rw [map_add, map_mul, map_mul, map_mul, (hgroup x).1, (hgroup x).2.2.2.2, hd]
    have hexp : ∀ T : EuclideanSpace ℝ (Fin 4) →L[ℝ] 𝔸,
        φ (T v) = ∑ i, frame.repr v i • φ (T (frame i)) := fun T => by
      conv_lhs => rw [(frame.sum_repr v).symm]
      simp
    have hw : fderiv ℝ u x (coords.symm v) = ∑ i, frame.repr v i • pd i u x := by
      conv_lhs => arg 2; rw [eq_sum_smul_single (coords.symm v)]
      simp [pd, coords_symm_apply]
    rw [hw, hexp, hexp]
    simp only [hform y hy, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      ← Finset.sum_add_distrib, ← smul_add, ← hx]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [apply_apply_of_mem_lieAlgebra_map hφ hψ (h𝔤 ▸ SetLike.mem_coe.2 (hgam i x)), gaugeAct,
      heq i x hxb, hx, coords.apply_symm_apply]

  · have hx : sqSum (coords.symm y) < 1 := by
      rw [← norm_coords_sq, coords.apply_symm_apply]
      exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hy) two_ne_zero
    have h := congrArg ψ (hdiv _ hx)
    simp only [div, map_sum, map_zero, ← hpd _ hx, coords.apply_symm_apply] at h
    rw [← h]
    exact Fintype.sum_equiv (finCongr finrank_euclideanSpace_fin) _ _ fun i => by simp [frame]
  · set S : (Fin 4 → ℝ) → ℝ := fun x => (∑ i, ‖gaugeAct u e i x‖ ^ 2) +
      ∑ i, ∑ j, ‖pd i (gaugeAct u e j) x‖ ^ 2 with hS
    have hS0 : ∀ x, 0 ≤ S x := fun x => by rw [hS]; positivity
    have hSi : IntegrableOn S {x | sqSum x < 1} := by
      refine IntegrableOn.mono_set ?_ (show {x | sqSum x < 1} ⊆ unitBall from
        fun x hx => le_of_lt (show sqSum x < 1 from hx))
      refine ((continuous_finsetSum _ fun i _ => (hga i).continuous.norm.pow 2).add
        (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          (((hga j).fderiv_right (m := ∞) le_rfl).clm_apply
            contDiff_const).continuous.norm.pow 2)).continuousOn.integrableOn_compact ?_
      rw [← coords_preimage_closedBall]
      exact coords.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _)
    calc _ ≤ (∫⁻ x in {x | sqSum x < 1}, ENNReal.ofReal (c₃ * S x)) ^ (1 / 2 : ℝ) := by
          refine ENNReal.rpow_le_rpow (setLIntegral_mono' (measurableSet_lt
            contDiff_sqSum.continuous.measurable measurable_const) fun x hx =>
              ENNReal.ofReal_le_ofReal ?_) (by norm_num)
          have hxb : coords x ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
            rwa [← mem_preimage, coords_preimage_ball]
          simp only [hS, mul_add, Finset.mul_sum, hform (coords x) hxb, coords.symm_apply_apply,
            hpd x hx]
          exact add_le_add (Finset.sum_le_sum fun i _ => hq _)
            (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hq _)
      _ ≤ (ENNReal.ofReal (c₃ * C₀ * (2 * c₁)) * L ^ 2) ^ (1 / 2 : ℝ) := by
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          rw [← ofReal_integral_eq_lintegral_ofReal (hSi.const_mul c₃)
            (Eventually.of_forall fun x => mul_nonneg hc₃.le (hS0 x)), integral_const_mul,
            ENNReal.ofReal_mul (show 0 ≤ c₃ * C₀ by positivity)]
          refine le_trans ?_ (le_of_le_of_eq (mul_le_mul_right hE _) (mul_assoc _ _ _).symm)
          rw [← ENNReal.ofReal_mul (show 0 ≤ c₃ * C₀ by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          exact (mul_le_mul_of_nonneg_left hbound hc₃.le).trans (le_of_eq (mul_assoc _ _ _).symm)
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
            ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
            show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow]
          rfl

end Bridge

section Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} [NormedAlgebra ℝ (Matrix (Fin N) (Fin N) 𝕜)]

/-- The operator norm is bounded by the sum of the squares of the entries. -/
theorem exists_sq_norm_le_sum (N : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ X : Matrix (Fin N) (Fin N) ℂ,
    ‖X‖ ^ 2 ≤ c * ∑ p, ∑ q, ‖X p q‖ ^ 2 := by
  let L : (Fin N → Fin N → ℂ) →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap
  refine ⟨‖L‖ ^ 2 + 1, by positivity, fun X => ?_⟩
  set S := ∑ p, ∑ q, ‖X p q‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => sq_nonneg _
  have hent : ∀ p q, ‖X p q‖ ≤ √S := fun p q => Real.le_sqrt_of_sq_le <|
    (Finset.single_le_sum (f := fun b => ‖X p b‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ q)).trans (Finset.single_le_sum (f := fun a => ∑ b, ‖X a b‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ p))
  have h : ‖X‖ ≤ ‖L‖ * √S := (L.le_opNorm (Matrix.of.symm X)).trans <|
    mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun p =>
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun q => hent p q) (norm_nonneg L)
  calc ‖X‖ ^ 2 ≤ (‖L‖ * √S) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = ‖L‖ ^ 2 * S := by rw [mul_pow, Real.sq_sqrt hS0]
    _ ≤ _ := by linarith

/-- The squares of the entries are bounded by the square of the operator norm. -/
theorem exists_sum_sq_le (N : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ X : Matrix (Fin N) (Fin N) ℂ,
    ∑ p, ∑ q, ‖X p q‖ ^ 2 ≤ c * ‖X‖ ^ 2 := by
  let E : Fin N → Fin N → Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ := fun p q =>
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ p q)
  refine ⟨(∑ p, ∑ q, ‖E p q‖ ^ 2) + 1, by positivity, fun X => ?_⟩
  calc ∑ p, ∑ q, ‖X p q‖ ^ 2 ≤ ∑ p, ∑ q, (‖E p q‖ ^ 2 * ‖X‖ ^ 2) :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) ((E p q).le_opNorm X) 2
    _ = (∑ p, ∑ q, ‖E p q‖ ^ 2) * ‖X‖ ^ 2 := by simp only [Finset.sum_mul]
    _ ≤ _ := by nlinarith [sq_nonneg ‖X‖]

/-- The curvature norm of a connection on the closed ball, read in the frame. -/
theorem curvatureL2Norm_eq {G : Submonoid (Matrix (Fin N) (Fin N) 𝕜)}
    (A : DomainConnection G (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    A.curvatureL2Norm = (∫⁻ x in {x | sqSum x < 1}, ENNReal.ofReal (2⁻¹ *
      ∑ i, ∑ j, ∑ p, ∑ q, ‖A.curvature (coords x) (frame i) (frame j) p q‖ ^ 2)) ^
        (1 / 2 : ℝ) := by
  rw [DomainConnection.curvatureL2Norm, setLIntegral_closedBall_eq, setLIntegral_ball_eq]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [sum_stdOrthonormalBasis fun a => ∑ j, ∑ p, ∑ q,
    ‖A.curvature (coords x) a (stdOrthonormalBasis ℝ _ j) p q‖ ^ 2]
  exact congrArg (fun r => ENNReal.ofReal (2⁻¹ * r)) <| Finset.sum_congr rfl fun i _ =>
    sum_stdOrthonormalBasis fun b => ∑ p, ∑ q, ‖A.curvature (coords x) (frame i) b p q‖ ^ 2

/-- The Sobolev norm of a connection on the open ball, read in the frame. -/
theorem sobolevNorm_eq {G : Submonoid (Matrix (Fin N) (Fin N) 𝕜)}
    (a : DomainConnection G (ball (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    a.sobolevNorm = (∫⁻ x in {x | sqSum x < 1}, ENNReal.ofReal
      ((∑ i, ∑ p, ∑ q, ‖a.form (coords x) (frame i) p q‖ ^ 2) +
        ∑ i, ∑ j, ∑ p, ∑ q, ‖a.partialDeriv (coords x) (frame i) (frame j) p q‖ ^ 2)) ^
          (1 / 2 : ℝ) := by
  rw [DomainConnection.sobolevNorm, setLIntegral_ball_eq]
  congr 1
  refine lintegral_congr fun x => congrArg ENNReal.ofReal (congrArg₂ (· + ·) ?_ ?_)
  · exact sum_stdOrthonormalBasis fun b => ∑ p, ∑ q, ‖a.form (coords x) b p q‖ ^ 2
  · rw [sum_stdOrthonormalBasis fun b => ∑ j, ∑ p, ∑ q,
      ‖a.partialDeriv (coords x) b (stdOrthonormalBasis ℝ _ j) p q‖ ^ 2]
    exact Finset.sum_congr rfl fun i _ =>
      sum_stdOrthonormalBasis fun b => ∑ p, ∑ q, ‖a.partialDeriv (coords x) (frame i) b p q‖ ^ 2

end Matrix

end Gauge.Uhlenbeck
