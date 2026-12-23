/-
Complex linear terms for sums of static operators with different units of time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.DilatedPaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.LinearTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.StaticSums
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedSums

/-!
# Complex linear terms if time runs backwards in some components

Let `G` be the inverse of a static operator `A`.  Multiples of the inverse of `d/dt + A` belong to
operators for which time runs in another unit, or backwards.  If a complex structure commutes with a
direct sum of such operators up to a bounded term, then the sum becomes complex linear and
invertible after a bounded change.

## Main definition

* `FurtherProofs.InstantonKnot.IsStatic a R`: the operator `R` is `a` times the Green operator of
  a static operator with a compact inverse.

## Main results

* `FurtherProofs.InstantonKnot.IsStatic.dilatedOperator`: another unit of time.
* `FurtherProofs.InstantonKnot.exists_isInvertible_linear_sum`: **complex linear terms.**
-/

open Function MeasureTheory WithLp
open ContinuousLinearMap (adjoint)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Single

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : PathOperator H} {a : ℝ}

/-- Multiples of Green operators. -/
private theorem IsGreen.const_smul (hR : IsGreen R) (a : ℝ) : IsGreen (a • R) where
  exists_norm_sub_le := by
    obtain ⟨C, hC⟩ := hR.exists_norm_sub_le
    refine ⟨|a| * C, fun θ c s hθ h1 hs f => ?_⟩
    rw [smul_apply, smul_apply, map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc,
      mul_assoc, ← mul_assoc C]
    exact mul_le_mul_of_nonneg_left (hC θ c s hθ h1 hs f) (abs_nonneg a)
  mem_approximable hθ := by
    rw [ContinuousLinearMap.comp_smul]
    exact Submodule.smul_mem _ a (hR.mem_approximable hθ)

/-- A path with a derivative which takes longer. -/
private theorem IsTimeDeriv.dilated {x x' : SquarePaths H} (h : IsTimeDeriv x x') {c : ℝ}
    (hc : 0 < c) : IsTimeDeriv (dilatedPath hc x) (c⁻¹ • dilatedPath hc x') := by
  have h1 : HasDerivAt (fun a => cutPath 1 (a / c) x) (c⁻¹ • x') 0 := by
    have h2 := HasDerivAt.scomp (h := fun a : ℝ => a / c) 0 (g₁ := fun a => cutPath 1 a x)
      (by rwa [zero_div]) ((hasDerivAt_id (0 : ℝ)).div_const c)
    rwa [one_div] at h2
  have h2 := ((dilatedPath (H := H) hc).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    ).comp_hasDerivAt 0 h1
  rw [map_smul] at h2
  exact h2.congr_of_eventuallyEq (.of_forall fun a => (dilatedPath_cutPath hc (fun _ => rfl)
    (mul_div_cancel₀ a hc.ne').symm x).symm)

/-- Constant operators act on paths which take longer. -/
private theorem compLpL_dilatedPath (G : H →L[ℝ] H) {c : ℝ} (hc : 0 < c) (f : SquarePaths H) :
    dilatedPath hc (G.compLpL 2 volume f) = G.compLpL 2 volume (dilatedPath hc f) := by
  have h1 := DFunLike.congr_fun (dilatedOperator_greenOperator (R := .id ℝ (SquarePaths H)) hc
    (b := .const ℝ G) (b' := .const ℝ G) fun _ => rfl) (dilatedPath hc f)
  have h2 : dilatedPath hc ((dilatedPath hc).symm (dilatedPath hc f) +
      FloerAnalysis.fibreMul volume 2 (.const ℝ G) ((dilatedPath hc).symm (dilatedPath hc f))) =
      dilatedPath hc f + FloerAnalysis.fibreMul volume 2 (.const ℝ G)
        (dilatedPath hc ((dilatedPath hc).symm (dilatedPath hc f))) := h1
  rwa [fibreMul_const, fibreMul_const, LinearIsometryEquiv.symm_apply_apply, map_add,
    add_right_inj] at h2

variable [CompleteSpace H]

/-- The operator `R` is `a` times the Green operator of a static operator with a compact inverse. -/
def IsStatic (a : ℝ) (R : PathOperator H) : Prop :=
  ∃ G : H →L[ℝ] H, G.toLinearMap.IsSymmetric ∧ IsCompactOperator G ∧ Injective G ∧
    R = a • timeGreen G

namespace IsStatic

theorem neg (h : IsStatic a R) : IsStatic (-a) (-R) := by
  obtain ⟨G, hG, hc, hi, rfl⟩ := h
  exact ⟨G, hG, hc, hi, (neg_smul a (timeGreen G)).symm⟩

theorem injective (h : IsStatic a R) (ha : a ≠ 0) : Injective R := by
  obtain ⟨G, hG, -, hi, rfl⟩ := h
  exact (smul_right_injective _ ha).comp (injective_timeGreen hG hi)

theorem denseRange (h : IsStatic a R) (ha : a ≠ 0) : DenseRange R := by
  obtain ⟨G, hG, -, hi, rfl⟩ := h
  exact (Homeomorph.smulOfNeZero a ha).surjective.denseRange.comp (denseRange_timeGreen hG hi)
    (continuous_const_smul a)

theorem isGreen (h : IsStatic a R) : IsGreen R := by
  obtain ⟨G, hG, hc, -, rfl⟩ := h
  exact (isGreen_timeGreen hG hc).const_smul a

/-- Another unit of time. -/
theorem dilatedOperator (h : IsStatic a R) {c : ℝ} (hc : 0 < c) :
    IsStatic (a / c) (dilatedOperator hc R) := by
  obtain ⟨G, hG, hGc, hGi, rfl⟩ := h
  have hcG : (c • G).toLinearMap.IsSymmetric := hG.smul (conj_trivial c)
  refine ⟨c • G, hcG, hGc.smul c, (smul_right_injective H hc.ne').comp hGi,
    ContinuousLinearMap.ext fun f => ?_⟩
  obtain ⟨f, rfl⟩ := (dilatedPath hc).surjective f
  refine induction_staticMap hG (P := fun f => InstantonKnot.dilatedOperator hc (a • timeGreen G)
    (dilatedPath hc f) = ((a / c) • timeGreen (c • G)) (dilatedPath hc f))
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun x x' hx => ?_) f
  have h1 := (hx.dilated hc).staticInverse_eq hcG
  have h2 : InstantonKnot.dilatedOperator hc (a • timeGreen G)
      (dilatedPath hc (x + G.compLpL 2 volume x')) = a • G.compLpL 2 volume (dilatedPath hc x) := by
    change dilatedPath hc (a • timeGreen G ((dilatedPath hc).symm _)) = _
    rw [LinearIsometryEquiv.symm_apply_apply, timeGreen_apply hG, hx.staticInverse_eq hG, map_smul,
      compLpL_dilatedPath]
  have h3 (f : SquarePaths H) : (c • G).compLpL 2 volume f = c • G.compLpL 2 volume f :=
    DFunLike.congr_fun (ContinuousLinearMap.smul_compLpL c G) f
  rw [h3, map_smul, smul_inv_smul₀ hc.ne'] at h1
  rw [h2, smul_apply, timeGreen_apply hcG, map_add, compLpL_dilatedPath, h1, h3, smul_smul,
    div_mul_cancel₀ a hc.ne']

end IsStatic

end Single

section Values

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H']

private theorem smul_id_compLpL_comp (a : ℝ) (R : PathOperator H) :
    (a • ContinuousLinearMap.id ℝ H).compLpL 2 volume ∘L R = a • R :=
  ContinuousLinearMap.ext fun f =>
    (DFunLike.congr_fun (ContinuousLinearMap.smul_compLpL a (.id ℝ H)) (R f)).trans
      (congrArg (a • ·) (Lp.ext ((ContinuousLinearMap.id ℝ H).coeFn_compLpL (R f))))

private theorem compLpL_comp_greenSum (A : H →L[ℝ] H) (B : H' →L[ℝ] H') (R : PathOperator H)
    (R' : PathOperator H') : (termSum A B).compLpL 2 volume ∘L greenSum R R' =
      greenSum (A.compLpL 2 volume ∘L R) (B.compLpL 2 volume ∘L R') :=
  ContinuousLinearMap.ext fun f => (lpProd H H' volume).injective <| by
    rw [ContinuousLinearMap.comp_apply, lpProd_compLpL_termSum, lpProd_greenSum, lpProd_greenSum]
    rfl

end Values

/-- **Complex linear terms** exist as well if constant operators follow the Green operator. -/
theorem exists_isInvertible_linear_comp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {G J C ε ε' : H →L[ℝ] H} (hG : G.toLinearMap.IsSymmetric)
    (hGc : IsCompactOperator G) (hGi : Injective G) (hJ : J ∘L J = -.id ℝ H)
    (hJ' : adjoint J = -J) (hε : ε ∘L ε' = .id ℝ H) (hε' : ε' ∘L ε = .id ℝ H)
    (hεJ : ε' ∘L J = J ∘L ε')
    (hC : HasCommutator (ε.compLpL 2 volume ∘L timeGreen G) (ε.compLpL 2 volume ∘L timeGreen G)
      J C) : ∃ γ : H →L[ℝ] H, conjugateTerm J C γ = γ ∧
        (greenOperator (ε.compLpL 2 volume ∘L timeGreen G) (.const ℝ γ)).IsInvertible := by
  have h1 (f : SquarePaths H) : ε'.compLpL 2 volume (ε.compLpL 2 volume f) = f := by
    rw [compLpL_compLpL, hε']
    exact Lp.ext ((ContinuousLinearMap.id ℝ H).coeFn_compLpL f)
  have h2 (f : SquarePaths H) : ε'.compLpL 2 volume (J.compLpL 2 volume f) =
      J.compLpL 2 volume (ε'.compLpL 2 volume f) := by
    rw [compLpL_compLpL, compLpL_compLpL, hεJ]
  have h3 : HasCommutator (timeGreen G) (timeGreen G) J (C ∘L ε) := fun f => by
    have h3 := congrArg (ε'.compLpL 2 volume) (hC f)
    simp only [ContinuousLinearMap.comp_apply, map_sub, h1, h2] at h3
    rw [h3, compLpL_compLpL]
  obtain ⟨γ, -, h4, h5⟩ :=
    exists_isInvertible_linear hG hGc hGi hJ hJ' (h3.comp_sub_comp hG hG)
  refine ⟨γ ∘L ε', ContinuousLinearMap.ext fun x => ?_, ?_⟩
  · have h6 : -(J (γ (J (ε' x))) + J (C (ε (ε' x)))) = γ (ε' x) := DFunLike.congr_fun h4 (ε' x)
    rwa [show ε (ε' x) = x from DFunLike.congr_fun hε x,
      ← show ε' (J x) = J (ε' x) from DFunLike.congr_fun hεJ x] at h6
  · have h6 : greenOperator (ε.compLpL 2 volume ∘L timeGreen G) (.const ℝ (γ ∘L ε')) =
        greenOperator (timeGreen G) (.const ℝ γ) := ContinuousLinearMap.ext fun f => by
      have h6 : (γ ∘L ε').compLpL 2 volume (ε.compLpL 2 volume (timeGreen G f)) =
          γ.compLpL 2 volume (timeGreen G f) := by
        rw [← compLpL_compLpL, h1]
      exact congrArg (f + ·) ((fibreMul_const _ _).trans (h6.trans (fibreMul_const _ _).symm))
    rwa [h6]

variable {H₁ H₂ H₃ H₄ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [NormedAddCommGroup H₃]
  [InnerProductSpace ℝ H₃] [CompleteSpace H₃] [NormedAddCommGroup H₄] [InnerProductSpace ℝ H₄]
  [CompleteSpace H₄] {a b : ℝ} {R₁ : PathOperator H₁} {R₂ : PathOperator H₂} {R₃ : PathOperator H₃}
  {R₄ : PathOperator H₄}

/-- **Complex linear terms** for two copies of a static operator beside another one. -/
theorem exists_isInvertible_linear_sum (ha : a ≠ 0) (hb : b ≠ 0) (h₁ : IsStatic a R₁)
    (h₂ : IsStatic b R₂) (h₃ : IsStatic a R₃) (h₄ : IsStatic b R₄)
    {J C : WithLp 2 (WithLp 2 (H₁ × H₂) × WithLp 2 (H₃ × H₄)) →L[ℝ]
      WithLp 2 (WithLp 2 (H₁ × H₂) × WithLp 2 (H₃ × H₄))} (hJ : J ∘L J = -.id ℝ _)
    (hJ' : adjoint J = -J)
    (hε : Commute J (termSum (termSum (.id ℝ H₁) 0) (termSum (.id ℝ H₃) 0)))
    (hC : HasCommutator (greenSum (greenSum R₁ R₂) (greenSum R₃ R₄))
      (greenSum (greenSum R₁ R₂) (greenSum R₃ R₄)) J C) :
    ∃ γ, conjugateTerm J C γ = γ ∧
      (greenOperator (greenSum (greenSum R₁ R₂) (greenSum R₃ R₄)) (.const ℝ γ)).IsInvertible := by
  obtain ⟨G₁, s₁, c₁, i₁, rfl⟩ := h₁
  obtain ⟨G₂, s₂, c₂, i₂, rfl⟩ := h₂
  obtain ⟨G₃, s₃, c₃, i₃, rfl⟩ := h₃
  obtain ⟨G₄, s₄, c₄, i₄, rfl⟩ := h₄
  let e (a b : ℝ) := termSum (termSum (a • .id ℝ H₁) (b • .id ℝ H₂))
    (termSum (a • .id ℝ H₃) (b • .id ℝ H₄))
  have he {a b c d : ℝ} (h : a * c = 1) (h' : b * d = 1) : e a b ∘L e c d = .id ℝ _ := by
    refine ContinuousLinearMap.ext fun p => ofLp_injective 2 (Prod.ext (ofLp_injective 2 (Prod.ext
      ?_ ?_)) (ofLp_injective 2 (Prod.ext ?_ ?_)))
    · exact (smul_smul a c p.fst.fst).trans (by rw [h, one_smul]; rfl)
    · exact (smul_smul b d p.fst.snd).trans (by rw [h', one_smul]; rfl)
    · exact (smul_smul a c p.snd.fst).trans (by rw [h, one_smul]; rfl)
    · exact (smul_smul b d p.snd.snd).trans (by rw [h', one_smul]; rfl)
  have s₁₂ := isSymmetric_blockTerm s₁ s₂
  have s₃₄ := isSymmetric_blockTerm s₃ s₄
  have hG : greenSum (greenSum (a • timeGreen G₁) (b • timeGreen G₂))
      (greenSum (a • timeGreen G₃) (b • timeGreen G₄)) = (e a b).compLpL 2 volume ∘L
        timeGreen (blockTerm (blockTerm G₁ 0 0 G₂) 0 0 (blockTerm G₃ 0 0 G₄)) := by
    rw [← greenSum_timeGreen s₁₂ s₃₄, ← greenSum_timeGreen s₁ s₂, ← greenSum_timeGreen s₃ s₄]
    simp only [e, compLpL_comp_greenSum, smul_id_compLpL_comp]
  rw [hG] at hC ⊢
  refine exists_isInvertible_linear_comp (isSymmetric_blockTerm s₁₂ s₃₄)
    (isCompactOperator_blockTerm (isCompactOperator_blockTerm c₁ c₂)
      (isCompactOperator_blockTerm c₃ c₄)) (injective_blockTerm (injective_blockTerm i₁ i₂)
        (injective_blockTerm i₃ i₄)) hJ hJ' (he (mul_inv_cancel₀ ha) (mul_inv_cancel₀ hb))
          (he (inv_mul_cancel₀ ha) (inv_mul_cancel₀ hb))
            (ContinuousLinearMap.ext fun p => ?_) hC
  have h1 (s t : ℝ) (p : WithLp 2 (WithLp 2 (H₁ × H₂) × WithLp 2 (H₃ × H₄))) :
      e s t p = t • p + (s - t) • termSum (termSum (.id ℝ H₁) 0) (termSum (.id ℝ H₃) 0) p := by
    refine ofLp_injective 2 (Prod.ext (ofLp_injective 2 (Prod.ext ?_ ?_))
      (ofLp_injective 2 (Prod.ext ?_ ?_)))
    · change s • p.fst.fst = t • p.fst.fst + (s - t) • p.fst.fst
      module
    · change t • p.fst.snd = t • p.fst.snd + (s - t) • (0 : H₂)
      module
    · change s • p.snd.fst = t • p.snd.fst + (s - t) • p.snd.fst
      module
    · change t • p.snd.snd = t • p.snd.snd + (s - t) • (0 : H₄)
      module
  have h2 := DFunLike.congr_fun hε.eq p
  change e _ _ (J p) = J (e _ _ p)
  rw [h1, h1, map_add, map_smul, map_smul]
  exact congrArg (fun q => b⁻¹ • J p + (a⁻¹ - b⁻¹) • q) h2.symm

end FurtherProofs.InstantonKnot
