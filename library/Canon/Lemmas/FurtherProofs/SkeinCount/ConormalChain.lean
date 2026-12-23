/-
Four-chains for the Lagrangians of knots in the resolved conifold.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Conifold
import Canon.Lemmas.FurtherTheory.Faithful.Operator.SmoothField
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldImmersion
import Canon.Lemmas.FurtherProofs.SkeinCount.ShiftedConormal
import Canon.Lemmas.FurtherProofs.SkeinCount.TorusWall

/-!
# Four-chains for the Lagrangians of knots

Let `L` be the shifted conormal of a knot, made Lagrangian in the resolved conifold by Moser's
isotopy, and `J` a tame almost complex structure.  In the chart at the ends `L` lies in `y = 0`, and
`J ∂/∂x₃` is a vector `N` with `0 < re y(N)`.  So the sheets `P ± a N + (0, 0, t², 0)`, where `P`
runs through `L` and `a` is a small multiple of `t`, meet `L` for `t = 0` only.

## Main results

* `SkeinCount.IsChartIsotopy.exists_sheet`: the sheets.
* `SkeinCount.IsChartIsotopy.nonempty_fourChain`: the four-chain, for the vertical vector field.
-/

open Filter Homfly Real Set SkeinsOnBranes.Flat
open scoped ContDiff Manifold Topology

noncomputable section

namespace SkeinCount

open ConifoldTransition

/-- The sum of the squares of the coordinates. -/
def squareSum (n : ℝ × ℂ × ℝ × ℂ) : ℝ :=
  n.1 ^ 2 + ‖n.2.1‖ ^ 2 + n.2.2.1 ^ 2 + ‖n.2.2.2‖ ^ 2

/-- The square of the norm is at most the sum of the squares of the coordinates. -/
theorem norm_sq_le_squareSum (n : ℝ × ℂ × ℝ × ℂ) : ‖n‖ ^ 2 ≤ squareSum n := by
  have h : ∀ {a b c d : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
      max a (max b (max c d)) ^ 2 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := fun {a b c d} _ _ _ _ => by
    rcases max_choice a (max b (max c d)) with h | h <;> rw [h]
    · nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
    rcases max_choice b (max c d) with h | h <;> rw [h]
    · nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d]
    rcases max_choice c d with h | h <;> rw [h] <;>
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have h1 := h (norm_nonneg n.1) (norm_nonneg n.2.1) (norm_nonneg n.2.2.1) (norm_nonneg n.2.2.2)
  simpa [squareSum, Prod.norm_def, norm_eq_abs] using h1

/-- The vector `t n`, shortened to a length of at most `r / 4`. -/
def shorten (r t : ℝ) (n : ℝ × ℂ × ℝ × ℂ) : ℝ × ℂ × ℝ × ℂ :=
  (t / (1 + 4 * squareSum n * t ^ 2 / r ^ 2)) • n

/-- The sum of the squares is not negative. -/
theorem squareSum_nonneg (n : ℝ × ℂ × ℝ × ℂ) : 0 ≤ squareSum n :=
  (sq_nonneg _).trans (norm_sq_le_squareSum n)

/-- The denominator of the shortened vector is positive. -/
theorem shorten_denominator_pos (r t : ℝ) (n : ℝ × ℂ × ℝ × ℂ) :
    0 < 1 + 4 * squareSum n * t ^ 2 / r ^ 2 := by
  have := squareSum_nonneg n
  positivity

/-- The shortened vector has length at most `r / 4`. -/
theorem norm_shorten_le {r : ℝ} (hr : 0 < r) (t : ℝ) (n : ℝ × ℂ × ℝ × ℂ) :
    ‖shorten r t n‖ ≤ r / 4 := by
  have h1 := shorten_denominator_pos r t n
  have h2 := norm_sq_le_squareSum n
  rw [shorten, norm_smul, norm_div, norm_of_nonneg h1.le, norm_eq_abs, div_mul_eq_mul_div,
    div_le_iff₀ h1]
  have h3 : r / 4 * (1 + 4 * squareSum n * t ^ 2 / r ^ 2) = r / 4 + squareSum n * t ^ 2 / r := by
    field_simp
  rw [h3, ← sub_nonneg]
  have h4 : (r / 2 - |t| * ‖n‖) ^ 2 / r ≤ r / 4 + squareSum n * t ^ 2 / r - |t| * ‖n‖ := by
    rw [div_le_iff₀ hr]
    have h5 : (r / 4 + squareSum n * t ^ 2 / r - |t| * ‖n‖) * r =
        r ^ 2 / 4 + squareSum n * t ^ 2 - |t| * ‖n‖ * r := by field_simp
    rw [h5]
    have h6 := mul_le_mul_of_nonneg_right h2 (sq_nonneg |t|)
    rw [sq_abs] at h6
    nlinarith [sq_abs t]
  exact (div_nonneg (sq_nonneg _) hr.le).trans h4

/-- The shortened vector depends smoothly on `t` and on the vector. -/
theorem contDiff_shorten (r : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ × ℝ × ℂ => shorten r p.1 p.2 := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ × ℝ × ℂ => squareSum p.2 := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ × ℝ × ℂ => p.2 := contDiff_snd
    exact (((h1.fst.pow 2).add (h1.snd.fst.norm_sq ℝ)).add (h1.snd.snd.fst.pow 2)).add
      (h1.snd.snd.snd.norm_sq ℝ)
  exact (contDiff_fst.div (contDiff_const.add (((contDiff_const.mul h).mul
    (contDiff_fst.pow 2)).div_const _)) fun p =>
      (shorten_denominator_pos r p.1 p.2).ne').smul contDiff_snd

/-- To first order in `t` nothing is shortened. -/
theorem hasDerivAt_shorten (r s : ℝ) (n : ℝ × ℂ × ℝ × ℂ) :
    HasDerivAt (fun t => shorten r (s * t) n) (s • n) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => s * t) s 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul s
  have h2 := h1.fun_div
    ((((h1.fun_pow 2).const_mul (4 * squareSum n)).div_const (r ^ 2)).const_add 1)
    (shorten_denominator_pos r (s * 0) n).ne'
  exact (h2.smul_const n).congr_deriv (by simp)

variable {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} {σ : SymplecticForm 𝓘(ℝ, E) X}

/-- Tangent vectors of the resolved conifold are values of the differentials of immersions of a
six-dimensional space. -/
theorem IsResolvedConifold.exists_fderiv_eq (he : IsResolvedConifold η e σ) {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] (hZ : Module.finrank ℝ Z = 6)
    {ψ : Z → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (hψ : ContDiff ℝ ∞ ψ)
    (hψm : ∀ z, ψ z ∈ resolvedConifold \ zeroSection) {z : Z}
    (hψi : Function.Injective (fderiv ℝ ψ z)) {q : X} (hq : e q = ψ z) (v : E) :
    ∃ n, fderiv ℝ ψ z n =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e q v := by
  let D : E →L[ℝ] (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) :=
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e q
  have hd : HasFDerivAt (e ∘ (extChartAt 𝓘(ℝ, E) q).symm) D (extChartAt 𝓘(ℝ, E) q q) := by
    have h := (he.isSmoothEmbedding.contMDiff.mdifferentiableAt (x := q) (by simp)).hasMFDerivAt.2
    rw [modelWithCornersSelf_coe, range_id] at h
    exact hasFDerivWithinAt_univ.1 h
  have hz : (e ∘ (extChartAt 𝓘(ℝ, E) q).symm) (extChartAt 𝓘(ℝ, E) q q) = ψ z := by
    rw [Function.comp_apply, extChartAt_to_inv, hq]
  have hm : ∀ᶠ y in 𝓝 (extChartAt 𝓘(ℝ, E) q q),
      (e ∘ (extChartAt 𝓘(ℝ, E) q).symm) y ∈ resolvedConifold \ zeroSection := by
    have h2 : ((e ∘ (extChartAt 𝓘(ℝ, E) q).symm) (extChartAt 𝓘(ℝ, E) q q)).2 ≠ 0 := by
      rw [hz]
      exact fun h => (hψm z).2 ⟨(hψm z).1, h⟩
    filter_upwards [(continuousAt_snd.comp hd.continuousAt).eventually_ne h2] with y hy
    exact ⟨he.range_eq ▸ ⟨_, rfl⟩, fun h => hy h.2⟩
  obtain ⟨n, hn⟩ := ConifoldTransition.exists_fderiv_eq hZ (hψ.differentiable (by simp) z)
    (.of_forall hψm) hψi hd.differentiableAt hm hz.symm v
  exact ⟨n, hn.trans (congrArg (fun L : E →L[ℝ] _ => L v) hd.fderiv)⟩

variable {γ T e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 4)} {r ε C s₀ τ : ℝ}
  {Φ : ℝ → ℝ × ℂ × ℝ × ℂ → ℝ × ℂ × ℝ × ℂ}

/-- The field `J ∂/∂x₃` along the knot Lagrangian, in the chart at the ends.  Its first normal
coordinate is positive, as `J` is tame. -/
theorem IsChartIsotopy.exists_turnedField_coord (hF : IsKnotFrame γ T e₁ e₂)
    (hΦ : IsChartIsotopy η γ T e₁ e₂ r ε C s₀ Φ) (hτ₀ : s₀ ≤ τ) (hτ : C * exp (-ε * τ) ≤ r / 4)
    (he : IsResolvedConifold η e σ)
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J) {i : thickening Annulus.region → X}
    (hi : ∀ x, e (i (torusPoint x)) = endMap γ T e₁ e₂ (Φ 1 (shiftedPoint τ x))) :
    ∃ N : ℝ × ℂ → ℝ × ℂ × ℝ × ℂ, ContDiff ℝ ∞ N ∧ (∀ x, N (x + (2 * π, 0)) = N x) ∧
      (∀ x, 0 < (N x).2.1.re) ∧ ∀ x,
        fderiv ℝ (endMap γ T e₁ e₂ ∘ Φ 1) (shiftedPoint τ x) (N x) =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e (i (torusPoint x))
            (turnedField J i (upward _) (torusPoint x) : E) := by
  set ψ := endMap γ T e₁ e₂ ∘ Φ 1 with hψdef
  have hψ : ContDiff ℝ ∞ ψ := hF.contDiff_endMap.comp hΦ.contDiff_one
  have hP := contDiff_shiftedPoint τ
  have hψi : ∀ x, Function.Injective (fderiv ℝ ψ (shiftedPoint τ x)) := fun x =>
    hΦ.injective_fderiv_endMap hF hτ (by
      simpa [shiftedPoint, endPoint] using (div_pos hΦ.radius_pos four_pos).le)
      (endPoint_bounds τ _).1
  obtain ⟨his, hid⟩ := contMDiff_of_torusPoint he.isSmoothEmbedding (hψ.comp hP) hi
  choose N hN using fun x => he.exists_fderiv_eq (by simp [Complex.finrank_real_complex]) hψ
    (fun z => hF.endMap_mem (Φ 1 z)) (hψi x) (hi x) (turnedField J i (upward _) (torusPoint x))
  refine ⟨N, ?_, fun x => ?_, fun x => ?_, hN⟩
  · have h1 : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ torusPoint :=
      Manifold.contMDiff_opens_iff.2 contDiff_coe_torusPoint.contMDiff
    have h2 := (contMDiff_mfderiv_turnedField hJ he.isSmoothEmbedding.contMDiff his).comp h1
    refine contMDiff_iff_contDiff.1 fun x => FurtherTheory.Faithful.contMDiffAt_of_clm_apply
      (A := fun x => fderiv ℝ ψ (shiftedPoint τ x)) ?_ ((h2 x).congr_of_eventuallyEq
        (.of_forall fun y => hN y)) (hψi x)
    exact ((hψ.fderiv_right (m := ∞) (by simp)).comp hP).contMDiff x
  · have h1 : shiftedPoint τ (x + (2 * π, 0)) = shiftedPoint τ x + (2 * π, 0, 0, 0) := by
      simp [shiftedPoint, endPoint]
    have h2 : torusPoint (x + (2 * π, 0)) = torusPoint x :=
      (torusPoint_eq_iff.2 ⟨1, by simp⟩).symm
    have h3 : ∀ z, ψ (z + (2 * π, 0, 0, 0)) = ψ z := fun z => by
      rw [hψdef, Function.comp_apply, hΦ.apply_add, hF.endMap_periodic]
      rfl
    refine hψi x ((?_ : _ = _).trans ((hN (x + (2 * π, 0))).trans (h2 ▸ (hN x).symm)))
    rw [h1, ← fderiv_comp_add_right, show (fun z => ψ (z + (2 * π, 0, 0, 0))) = ψ from funext h3]
  · set m := torusPoint x
    let v : E := mfderiv (𝓡 3) 𝓘(ℝ, E) i m (upward _ m)
    have h1 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e (i m) v :
        (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) =
          fderiv ℝ ψ (shiftedPoint τ x) (fderiv ℝ (shiftedPoint τ) x (0, 1)) := by
      refine (hid x).trans ?_
      rw [fderiv_comp x (hψ.differentiable (by simp) _) (hP.differentiable (by simp) x)]
      rfl
    have h2 := hΦ.form_endMap hF hτ₀ x
    rw [← hi, ← h1] at h2
    have hv : v ≠ 0 := fun h0 => by
      have h4 := h2 (0, 1, 0, 0)
      rw [h0, show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e (i m) (0 : E) = 0 from
        map_zero _, (η _).map_coord_zero 0 rfl] at h4
      simp at h4
    have h3 := ht (i m) v hv
    rw [he.form_apply] at h3
    rw [← h2, hN]
    exact h3

/-- A sheet over the knot Lagrangian that leaves it along `s J ∂/∂x₃`, for `s = ± 1`. -/
theorem IsChartIsotopy.exists_sheet (hF : IsKnotFrame γ T e₁ e₂)
    (hΦ : IsChartIsotopy η γ T e₁ e₂ r ε C s₀ Φ) (hτ₀ : s₀ ≤ τ) (hτ₁ : 1 ≤ τ)
    (hτ : C * exp (-ε * (τ - 1)) ≤ r / 4) (he : IsResolvedConifold η e σ)
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J) {i : thickening Annulus.region → X}
    (hi : ∀ x, e (i (torusPoint x)) = endMap γ T e₁ e₂ (Φ 1 (shiftedPoint τ x))) {s : ℝ}
    (hs : s ^ 2 = 1) :
    ∃ f : wall (thickening Annulus.region) → X, ContMDiff (𝓡∂ 4) 𝓘(ℝ, E) ∞ f ∧ IsProperMap f ∧
      (∀ m, f (wallEdge _ m) = i m) ∧ (∀ p, f p ∈ range i → p.1.1 0 = 0) ∧
      ∀ m, (show E from mfderiv (𝓡∂ 4) 𝓘(ℝ, E) f (wallEdge _ m) (EuclideanSpace.single 0 1)) =
        s • turnedField J i (upward _) m := by
  have hτ' : C * exp (-ε * τ) ≤ r / 4 := (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by
    nlinarith [hΦ.rate_pos])) hΦ.bound_nonneg).trans hτ
  obtain ⟨N, hN, hNp, hNr, hNe⟩ := hΦ.exists_turnedField_coord hF hτ₀ hτ' he hJ ht hi
  set ψ := endMap γ T e₁ e₂ ∘ Φ 1 with hψdef
  have hψ : ContDiff ℝ ∞ ψ := hF.contDiff_endMap.comp hΦ.contDiff_one
  -- the sheet in the chart
  let S : ℝ × ℝ × ℂ → ℝ × ℂ × ℝ × ℂ := fun q =>
    shiftedPoint τ q.2 + shorten r (s * q.1) (N q.2) + (0, 0, q.1 ^ 2, 0)
  have hS : ContDiff ℝ ∞ S := (((contDiff_shiftedPoint τ).comp contDiff_snd).add
    ((contDiff_shorten r).comp ((contDiff_const.mul contDiff_fst).prodMk
      (hN.comp contDiff_snd)))).add (contDiff_const.prodMk (contDiff_const.prodMk
        ((contDiff_fst.pow 2).prodMk contDiff_const)))
  have hSp : ∀ q, S (q + (0, 2 * π, 0)) = S q + (2 * π, 0, 0, 0) := fun q => by
    have h1 : shiftedPoint τ (q.2 + (2 * π, 0)) = shiftedPoint τ q.2 + (2 * π, 0, 0, 0) := by
      simp [shiftedPoint, endPoint]
    simp only [S, Prod.snd_add, Prod.fst_add, add_zero, hNp, h1]
    abel
  have hbd : ∀ q : ℝ × ℝ × ℂ, ‖shorten r (s * q.1) (N q.2)‖ ≤ r / 4 := fun q =>
    norm_shorten_le hΦ.radius_pos _ _
  have hSy : ∀ q, ‖(S q).2.1‖ ≤ r / 4 := fun q => by
    refine le_trans (le_of_eq ?_) ((IsKnotFrame.coordinate_norm_le _).1.trans (hbd q))
    simp [S, shiftedPoint, endPoint]
  have hSs : ∀ q : ℝ × ℝ × ℂ,
      τ - 1 + log (1 + ‖exp (-τ) • q.2.2‖ ^ 2) / 2 + q.1 ^ 2 ≤ (S q).2.2.1 := fun q => by
    have h1 := (abs_le.1 ((IsKnotFrame.coordinate_norm_le _).2.trans (hbd q))).1
    have h2 : (S q).2.2.1 = τ + log (1 + ‖exp (-τ) • q.2.2‖ ^ 2) / 2 +
      (shorten r (s * q.1) (N q.2)).2.2.1 + q.1 ^ 2 := rfl
    linarith [hΦ.radius_le]
  have hlog : ∀ v : ℂ, 0 ≤ log (1 + ‖exp (-τ) • v‖ ^ 2) := fun v =>
    log_nonneg (le_add_of_nonneg_right (sq_nonneg _))
  have hSσ : ∀ q, τ - 1 ≤ (S q).2.2.1 := fun q => by
    linarith [hSs q, hlog q.2.2, sq_nonneg q.1]
  have hS0 : ∀ x, S (0, x) = shiftedPoint τ x := fun x => by simp [S, shorten]
  obtain ⟨f, hf, hfx, hfd⟩ := exists_wallMap he.isSmoothEmbedding (hψ.comp hS)
    (fun q => by
      rw [Function.comp_apply, hSp, hψdef, Function.comp_apply, hΦ.apply_add, hF.endMap_periodic]
      rfl)
    (fun q => he.range_eq ▸ (hF.endMap_mem (Φ 1 (S q))).1)
  have hfe : ∀ x, f (wallEdge _ (torusPoint x)) = i (torusPoint x) := fun x =>
    he.isSmoothEmbedding.isEmbedding.injective (by
      rw [hfx _ x (edgeInv_edge _), hi, show (wallEdge _ (torusPoint x)).1.1 0 = 0 from
        congrFun (edgeLinear_apply _) 0, Function.comp_apply, hS0]
      rfl)
  refine ⟨f, hf, ?_, fun m => ?_, ?_, fun m => ?_⟩
  · -- properness
    refine isProperMap_wall hf.continuous he.isSmoothEmbedding.isEmbedding fun ρ =>
      ⟨exp τ * (ρ ^ 2 * exp C), fun p x hx hρ => ?_⟩
    rw [hfx p x hx] at hρ
    have h1 := hΦ.exp_le_of_norm_endMap_le hF hρ
    have h2 := hSs (p.1.1 0, x)
    have h3 := hlog x.2
    have h4 : 1 ≤ exp τ := one_le_exp (by linarith)
    have h5 : exp (log (1 + ‖exp (-τ) • x.2‖ ^ 2) / 2) ≤ ρ ^ 2 * exp C :=
      (exp_le_exp.2 (by nlinarith [sq_nonneg (p.1.1 0)])).trans h1
    have h6 : p.1.1 0 ^ 2 + 1 ≤ ρ ^ 2 * exp C :=
      (add_one_le_exp _).trans ((exp_le_exp.2 (by linarith)).trans h1)
    have h7 : ‖exp (-τ) • x.2‖ ≤ ρ ^ 2 * exp C := by
      have hpos : (0 : ℝ) < 1 + ‖exp (-τ) • x.2‖ ^ 2 := by positivity
      have h8 : ‖exp (-τ) • x.2‖ ≤ √(1 + ‖exp (-τ) • x.2‖ ^ 2) := le_sqrt_of_sq_le (by linarith)
      refine h8.trans (le_of_eq_of_le ?_ h5)
      rw [sqrt_eq_rpow, rpow_def_of_pos hpos]
      ring_nf
    refine ⟨by nlinarith [sq_nonneg (p.1.1 0 - 1)], ?_⟩
    rw [norm_smul, norm_of_nonneg (exp_pos _).le, exp_neg, inv_mul_le_iff₀ (exp_pos τ)] at h7
    exact h7
  · obtain ⟨x, rfl⟩ := torusPoint_surjective m
    exact hfe x
  · -- the sheet meets the Lagrangian in its edge
    rintro p ⟨m', hm'⟩
    obtain ⟨x', rfl⟩ := torusPoint_surjective m'
    obtain ⟨x, hx⟩ := torusPoint_surjective ⟨edgeInv p.1, p.2⟩
    have h1 : ψ (S (p.1.1 0, x)) = ψ (shiftedPoint τ x') :=
      (hfx p x (congrArg Subtype.val hx).symm).symm.trans ((congrArg e hm').symm.trans (hi x'))
    rw [← hS0] at h1
    obtain ⟨k, hk⟩ := hΦ.exists_eq_add_of_endMap_eq hF hτ (hSy _) (hSσ _) (hSy _) (hSσ _) h1
    have h2 : (shorten r (s * p.1.1 0) (N x)).2.1 = 0 := by
      simpa [S, shiftedPoint, endPoint, shorten] using congrArg (fun z : ℝ × ℂ × ℝ × ℂ => z.2.1) hk
    have h3 := (div_eq_zero_iff.1 ((smul_eq_zero.1 h2).resolve_right fun h =>
      (hNr x).ne' (congrArg Complex.re h))).resolve_right (shorten_denominator_pos _ _ _).ne'
    exact (mul_eq_zero.1 h3).resolve_left fun h => by simp [h] at hs
  · -- the direction of the sheet at its edge
    obtain ⟨x, rfl⟩ := torusPoint_surjective m
    have h1 : fderiv ℝ S (0, x) (1, 0) = s • N x := by
      have h2 := (hS.differentiable (by simp) (0, x)).hasFDerivAt.hasLineDerivAt (1, 0)
      have h3 := ((hasDerivAt_shorten r s (N x)).const_add (shiftedPoint τ x)).add
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).prodMk
          (((hasDerivAt_id (0 : ℝ)).fun_pow 2).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℂ)))))
      refine (h2.unique (h3.congr_of_eventuallyEq (.of_forall fun t => ?_))).trans (by simp)
      simp [S]
    have h2 := hfd x
    rw [fderiv_comp _ (hψ.differentiable (by simp) _) (hS.differentiable (by simp) _),
      ContinuousLinearMap.comp_apply, h1, hS0, map_smul, hNe, hfe] at h2
    exact he.isSmoothEmbedding.isImmersion.injective_mfderiv (by simp) (i (torusPoint x))
      (h2.trans (map_smul _ s _).symm)

/-- **Four-chains for the Lagrangians of knots**: the Lagrangian of a knot that is shifted far out
has for every tame `J` a four-chain with the vertical vector field. -/
theorem IsChartIsotopy.nonempty_fourChain [FiniteDimensional ℝ E] (hF : IsKnotFrame γ T e₁ e₂)
    (hΦ : IsChartIsotopy η γ T e₁ e₂ r ε C s₀ Φ) (hτ₀ : s₀ ≤ τ) (hτ₁ : 1 ≤ τ)
    (hτ : C * exp (-ε * (τ - 1)) ≤ r / 4) (he : IsResolvedConifold η e σ)
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J) {i : thickening Annulus.region → X}
    (hL : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hi : ∀ x, e (i (torusPoint x)) = endMap γ T e₁ e₂ (Φ 1 (shiftedPoint τ x))) :
    Nonempty (FourChain J i (thickeningOrientation Annulus.region) (upward _)) := by
  obtain ⟨f, hf, hfp, hfi, hfr, hfd⟩ :=
    hΦ.exists_sheet hF hτ₀ hτ₁ hτ he hJ ht hi (s := 1) (one_pow 2)
  obtain ⟨g, hg, hgp, hgi, hgr, hgd⟩ :=
    hΦ.exists_sheet hF hτ₀ hτ₁ hτ he hJ ht hi (s := -1) (by norm_num)
  have h0 : EuclideanSpace.single 0 1 + edgeLinear 0 = EuclideanSpace.single 0 1 := by
    rw [map_zero, add_zero]
  exact ⟨.ofSheets (isFourChain_sumElim hJ ht hL (contMDiff_upward _)
    (fun _ => SkeinsOnBranes.Flat.field_ne_zero) hf hg hfp hgp hfi hgi hfr hgr
    (fun m => ⟨0, (congrArg _ h0).trans ((hfd m).trans (one_smul ℝ _))⟩)
    fun m => ⟨0, (congrArg _ h0).trans ((hgd m).trans (neg_one_smul ℝ _))⟩)⟩

end SkeinCount
