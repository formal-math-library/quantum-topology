/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.LineBott
import Canon.Lemmas.KTheory.Banach.OnePointSections
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# The line of a character and its Bott element

A continuous character `χ` lets a group act on `ℂ` by multiplication.  The one-point
compactification of this line is the quotient of the unit sphere of `ℂ²` by the phases, and the
projection to the line through a point of the sphere descends to an invariant idempotent of
functions on it for the representation `1 ⊕ χ`.  Its class less that of its value at infinity is
the Bott element.

## Main results

* `KTheory.WeightLine`: the line of a character.
* `KTheory.sphereToLine`: the quotient map from the sphere.
* `KTheory.lineData_sphereToLine`: functions on the compactified line as functions on the sphere.
* `KTheory.bottElement`: the Bott element.
-/

open Filter Matrix Topology
open scoped ComplexConjugate OnePoint

namespace KTheory

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The line of a continuous character: the complex numbers, acted on by multiplication. -/
def WeightLine (_χ : G →ₜ* Circle) : Type := ℂ

namespace WeightLine

variable (χ : G →ₜ* Circle)

instance : TopologicalSpace (WeightLine χ) := inferInstanceAs (TopologicalSpace ℂ)

instance : T2Space (WeightLine χ) := inferInstanceAs (T2Space ℂ)

instance : LocallyCompactSpace (WeightLine χ) := inferInstanceAs (LocallyCompactSpace ℂ)

instance : Nonempty (WeightLine χ) := inferInstanceAs (Nonempty ℂ)

/-- The line is the complex plane. -/
noncomputable def toComplex : WeightLine χ ≃ₜ ℂ := Homeomorph.refl ℂ

noncomputable instance : MulAction G (WeightLine χ) where
  smul g z := (toComplex χ).symm ((χ g : ℂ) * toComplex χ z)
  mul_smul g h z := (toComplex χ).injective <| by
    show (χ (g * h) : ℂ) * toComplex χ z = (χ g : ℂ) * ((χ h : ℂ) * toComplex χ z)
    rw [map_mul, Circle.coe_mul, mul_assoc]
  one_smul z := (toComplex χ).injective <| by
    show (χ 1 : ℂ) * toComplex χ z = toComplex χ z
    rw [map_one, Circle.coe_one, one_mul]

/-- The action is multiplication by the character. -/
@[simp]
theorem toComplex_smul (g : G) (z : WeightLine χ) :
    toComplex χ (g • z) = (χ g : ℂ) * toComplex χ z := rfl

instance : ContinuousSMul G (WeightLine χ) where
  continuous_smul := (toComplex χ).symm.continuous.comp
    ((continuous_subtype_val.comp (χ.continuous.comp continuous_fst)).mul
      ((toComplex χ).continuous.comp continuous_snd))

end WeightLine

variable (χ : G →ₜ* Circle)

/-- The point of the compactified line under a point of the sphere: the quotient of the two
coordinates. -/
noncomputable def lineProj (ξ : Bergman.Sphere) : OnePoint (WeightLine χ) :=
  if ξ.1 0 = 0 then ∞ else ((WeightLine.toComplex χ).symm (ξ.1 1 / ξ.1 0) : WeightLine χ)

/-- The quotient map from the sphere to the compactified line. -/
noncomputable def sphereToLine : C(Bergman.Sphere, OnePoint (WeightLine χ)) where
  toFun := lineProj χ
  continuous_toFun := by
    have hc : ∀ j : Fin 2, Continuous fun ξ : Bergman.Sphere => ξ.1 j := fun j =>
      (continuous_apply j).comp continuous_subtype_val
    refine continuous_iff_continuousAt.2 fun ξ₀ => ?_
    by_cases h₀ : ξ₀.1 0 = 0
    · rw [ContinuousAt, lineProj, if_pos h₀]
      refine OnePoint.hasBasis_nhds_infty.tendsto_right_iff.2 fun K ⟨_, hK⟩ => ?_
      obtain ⟨r, hr⟩ := ((hK.image (WeightLine.toComplex χ).continuous).isBounded).exists_norm_le
      have hev : ∀ᶠ ξ : Bergman.Sphere in 𝓝 ξ₀, (r ^ 2 + 1) * ‖ξ.1 0‖ ^ 2 < 1 :=
        ((continuous_const.mul ((hc 0).norm.pow 2)).tendsto' ξ₀ 0 (by simp [h₀])).eventually
          (gt_mem_nhds one_pos)
      filter_upwards [hev] with ξ hξ
      rw [lineProj]
      split_ifs with h
      · exact Or.inr rfl
      · refine Or.inl ⟨_, fun hK' => ?_, rfl⟩
        have h₁ := hr _ ⟨_, hK', (WeightLine.toComplex χ).apply_symm_apply _⟩
        rw [norm_div, div_le_iff₀ (norm_pos_iff.2 h)] at h₁
        have h₂ := ξ.2
        simp only [Bergman.sq] at h₂
        have h₃ := mul_self_le_mul_self (norm_nonneg _) h₁
        nlinarith
    · have hev : ∀ᶠ ξ : Bergman.Sphere in 𝓝 ξ₀, ξ.1 0 ≠ 0 :=
        (hc 0).continuousAt.eventually_ne h₀
      refine ContinuousAt.congr (f := fun ξ : Bergman.Sphere =>
        (((WeightLine.toComplex χ).symm (ξ.1 1 / ξ.1 0) : WeightLine χ) : OnePoint _)) ?_
        (hev.mono fun ξ hξ => (if_neg hξ).symm)
      exact OnePoint.continuous_coe.continuousAt.comp
        ((WeightLine.toComplex χ).symm.continuous.continuousAt.comp
          ((hc 1).continuousAt.div (hc 0).continuousAt h₀))

/-- The values of the quotient map. -/
theorem sphereToLine_apply (ξ : Bergman.Sphere) :
    sphereToLine χ ξ =
      if ξ.1 0 = 0 then ∞ else ((WeightLine.toComplex χ).symm (ξ.1 1 / ξ.1 0) : WeightLine χ) :=
  rfl

/-- Points of the sphere that differ by a phase lie over one point. -/
theorem sphereToLine_smul {ξ ξ' : Bergman.Sphere} {c : ℂ} (h : ξ'.1 = c • ξ.1) :
    sphereToLine χ ξ' = sphereToLine χ ξ := by
  have hc : c ≠ 0 := by
    rintro rfl
    have := ξ'.2
    simp [h, Bergman.sq] at this
  simp only [sphereToLine_apply, h, Pi.smul_apply, smul_eq_mul, mul_eq_zero, hc, false_or,
    mul_div_mul_left _ _ hc]

/-- The rotations lie over the translations. -/
theorem sphereToLine_rotate (g : G) (ξ : Bergman.Sphere) :
    sphereToLine χ (Bergman.rotate (χ g) ξ) =
      onePointTranslation (WeightLine χ) g (sphereToLine χ ξ) := by
  have h₀ : (Bergman.rotate (χ g) ξ).1 0 = ξ.1 0 := rfl
  have h₁ : (Bergman.rotate (χ g) ξ).1 1 = (χ g : ℂ) * ξ.1 1 := rfl
  rw [sphereToLine_apply, sphereToLine_apply]
  by_cases h : ξ.1 0 = 0
  · rw [if_pos (h₀.trans h), if_pos h, onePointTranslation_infty]
  · rw [if_neg (by rwa [h₀]), if_neg h, onePointTranslation_coe, h₀, h₁]
    refine congrArg _ ((WeightLine.toComplex χ).injective ?_)
    simp [mul_div_assoc]

/-- Functions on the compactified line pulled back to the sphere are data of quantisation. -/
theorem lineData_sphereToLine {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (σ : G →* (R →ₐ[ℂ] R)) (hσ : ∀ g, Continuous (σ g)) :
    LineData (onePointAction (WeightLine χ) σ hσ) σ χ.toMonoidHom
      (ContinuousMap.compRightAlgHom ℂ R (sphereToLine χ)) where
  continuous_action := hσ
  phase a _ _ _ h := congrArg a (sphereToLine_smul χ h)
  equivariant g a ξ :=
    congrArg (fun z => σ g (a z)) ((sphereToLine_rotate χ g⁻¹ ξ).symm.trans
      (congrArg (fun c => sphereToLine χ (Bergman.rotate c ξ)) (map_inv χ g)))

/-- A point of the sphere over a point of the compactified line. -/
noncomputable def lineLift : OnePoint (WeightLine χ) → Bergman.Sphere :=
  fun z => z.elim ⟨![0, 1], by simp [Bergman.sq]⟩
    fun x => Bergman.proj ![1, WeightLine.toComplex χ x]

/-- The lift of a point lies over it. -/
theorem sphereToLine_lineLift (z : OnePoint (WeightLine χ)) :
    sphereToLine χ (lineLift χ z) = z := by
  induction z using OnePoint.rec with
  | infty => simp [sphereToLine_apply, lineLift]
  | coe x =>
    have hne : (![1, WeightLine.toComplex χ x] : Fin 2 → ℂ) ≠ 0 := fun h => by
      simpa using congrFun h 0
    have hs : Real.sqrt (Bergman.sq ![1, WeightLine.toComplex χ x]) ≠ 0 :=
      (Real.sqrt_pos.2 (Bergman.sq_pos hne)).ne'
    have hs' : (Real.sqrt (Bergman.sq ![1, WeightLine.toComplex χ x]) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 hs
    simp [sphereToLine_apply, lineLift, Bergman.coe_proj hne, hs, Complex.real_smul]
    rw [mul_right_comm, inv_mul_cancel₀ hs', one_mul, Homeomorph.symm_apply_apply]

/-- The quotient map is a quotient map. -/
theorem isQuotientMap_sphereToLine : IsQuotientMap (sphereToLine χ) :=
  (sphereToLine χ).continuous.isClosedMap.isQuotientMap (sphereToLine χ).continuous
    fun z => ⟨lineLift χ z, sphereToLine_lineLift χ z⟩

/-- Two points of the sphere over one point differ by a scalar. -/
theorem exists_smul_of_sphereToLine_eq {ξ ξ' : Bergman.Sphere}
    (h : sphereToLine χ ξ' = sphereToLine χ ξ) : ∃ c : ℂ, ξ'.1 = c • ξ.1 := by
  have key : ∀ c : ℂ, ξ'.1 0 = c * ξ.1 0 → ξ'.1 1 = c * ξ.1 1 → ∃ c : ℂ, ξ'.1 = c • ξ.1 :=
    fun c h₀ h₁ => ⟨c, funext fun i => by fin_cases i <;> simp [h₀, h₁]⟩
  simp only [sphereToLine_apply] at h
  by_cases h₀ : ξ.1 0 = 0 <;> by_cases h₀' : ξ'.1 0 = 0
  · have h₁ : ξ.1 1 ≠ 0 := fun h₁ => by
      have := ξ.2
      simp [Bergman.sq, h₀, h₁] at this
    exact key (ξ'.1 1 / ξ.1 1) (by simp [h₀, h₀']) (by field_simp)
  · simp [h₀, h₀'] at h
  · simp [h₀, h₀'] at h
  · simp only [h₀, h₀', if_false, OnePoint.coe_eq_coe, EmbeddingLike.apply_eq_iff_eq] at h
    refine key (ξ'.1 0 / ξ.1 0) (by field_simp) ?_
    rw [div_eq_div_iff h₀' h₀] at h
    field_simp
    linear_combination h

/-- The action on the functions on the compactified line with scalar values. -/
noncomputable abbrev lineFunctionAction :
    G →* (C(OnePoint (WeightLine χ), ℂ) →ₐ[ℂ] C(OnePoint (WeightLine χ), ℂ)) :=
  onePointAction (WeightLine χ) 1 fun _ => continuous_id

/-- The translated functions with scalar values. -/
@[simp]
theorem lineFunctionAction_apply (g : G) (F : C(OnePoint (WeightLine χ), ℂ))
    (z : OnePoint (WeightLine χ)) :
    lineFunctionAction χ g F z = F (onePointTranslation (WeightLine χ) g⁻¹ z) := rfl

/-- The functions on the compactified line as functions on the sphere invariant under the
phases. -/
noncomputable def pullToInvariant :
    C(OnePoint (WeightLine χ), ℂ) →ₐ[ℂ] Bergman.phaseInvariant :=
  (ContinuousMap.compRightAlgHom ℂ ℂ (sphereToLine χ)).codRestrict Bergman.phaseInvariant
    fun F _ _ _ h => congrArg F (sphereToLine_smul χ h)

/-- The values of the pulled back functions. -/
@[simp]
theorem pullToInvariant_apply (F : C(OnePoint (WeightLine χ), ℂ)) (ξ : Bergman.Sphere) :
    (pullToInvariant χ F).1 ξ = F (sphereToLine χ ξ) := rfl

/-- Pulling back is injective. -/
theorem pullToInvariant_injective : Function.Injective (pullToInvariant χ) := fun F F' h =>
  ContinuousMap.ext fun z => by
    have := congrArg (fun a : Bergman.phaseInvariant => a.1 (lineLift χ z)) h
    simpa [sphereToLine_lineLift] using this

/-- Pulling back is equivariant. -/
theorem pullToInvariant_equivariant (g : G) (F : C(OnePoint (WeightLine χ), ℂ)) :
    pullToInvariant χ (lineFunctionAction χ g F) =
      Bergman.rotateAction χ.toMonoidHom g (pullToInvariant χ F) :=
  Subtype.ext (ContinuousMap.ext fun ξ => (lineData_sphereToLine χ
    (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id)).equivariant g F ξ)

/-- The tautological projection as a matrix of functions on the compactified line. -/
noncomputable def bottProjection :
    Matrix (Fin 2) (Fin 2) C(OnePoint (WeightLine χ), ℂ) :=
  Matrix.of fun i j => ⟨fun z => (Bergman.bottMatrix i j).1 (lineLift χ z), by
    rw [(isQuotientMap_sphereToLine χ).continuous_iff]
    refine (Bergman.bottMatrix i j).1.continuous.congr fun ξ => ?_
    obtain ⟨c, hc⟩ := exists_smul_of_sphereToLine_eq χ
      (sphereToLine_lineLift χ (sphereToLine χ ξ))
    exact ((Bergman.bottMatrix i j).2 _ _ c hc).symm⟩

/-- The tautological projection pulled back to the sphere. -/
theorem map_bottProjection : (bottProjection χ).map (pullToInvariant χ) = Bergman.bottMatrix := by
  refine Matrix.ext fun i j => Subtype.ext (ContinuousMap.ext fun ξ => ?_)
  obtain ⟨c, hc⟩ := exists_smul_of_sphereToLine_eq χ
    (sphereToLine_lineLift χ (sphereToLine χ ξ))
  exact (Bergman.bottMatrix i j).2 _ _ c hc

/-- The values of the tautological projection over a point of the sphere. -/
theorem bottProjection_sphereToLine (i j : Fin 2) (ξ : Bergman.Sphere) :
    bottProjection χ i j (sphereToLine χ ξ) = ξ.1 i * conj (ξ.1 j) :=
  congrArg (fun a : Bergman.phaseInvariant => a.1 ξ)
    (congrFun (congrFun (map_bottProjection χ) i) j)

/-- The representation `1 ⊕ χ`. -/
noncomputable abbrev bottRep : G →* Matrix (Fin 2) (Fin 2) ℂ :=
  powersRep χ.toMonoidHom fun i : Fin 2 => (i : ℕ)

/-- The representation `χ`. -/
noncomputable abbrev lineRep : G →* Matrix (Fin 1) (Fin 1) ℂ :=
  powersRep χ.toMonoidHom fun _ : Fin 1 => 1

/-- The representation `1 ⊕ χ` is continuous. -/
theorem continuous_bottRep : Continuous (bottRep χ) := continuous_powersRep χ.continuous _

/-- The representation `χ` is continuous. -/
theorem continuous_lineRep : Continuous (lineRep χ) := continuous_powersRep χ.continuous _

/-- The tautological projection is idempotent. -/
theorem isIdempotentElem_bottProjection : IsIdempotentElem (bottProjection χ) :=
  Matrix.map_injective (pullToInvariant_injective χ) <| by
    simp only [Matrix.map_mul, map_bottProjection, Bergman.isIdempotentElem_bottMatrix.eq]

/-- The tautological projection is invariant. -/
theorem intertwines_bottProjection :
    Intertwines (lineFunctionAction χ) (bottRep χ) (bottRep χ) (bottProjection χ) := fun g => by
  refine Matrix.map_injective (pullToInvariant_injective χ) ?_
  have h₁ : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      (M.map (algebraMap ℂ C(OnePoint (WeightLine χ), ℂ))).map (pullToInvariant χ) =
        M.map (algebraMap ℂ Bergman.phaseInvariant) := fun M => by
    ext1 i j
    exact (pullToInvariant χ).commutes _
  have h₂ : ((bottProjection χ).map (lineFunctionAction χ g)).map (pullToInvariant χ) =
      ((bottProjection χ).map (pullToInvariant χ)).map
        (Bergman.rotateAction χ.toMonoidHom g) := by
    ext1 i j
    exact pullToInvariant_equivariant χ g _
  simp only [Matrix.map_mul, h₁, h₂, map_bottProjection]
  exact Bergman.intertwines_bottMatrix χ.toMonoidHom g

/-- The endomorphism of the functions with scalar values that takes the value at infinity. -/
noncomputable def lineInfty :
    C(OnePoint (WeightLine χ), ℂ) →ₐ[ℂ] C(OnePoint (WeightLine χ), ℂ) :=
  (constAlgHom (X := WeightLine χ)).comp (evalHom (∞ : OnePoint (WeightLine χ)))

/-- The values of the value at infinity. -/
@[simp]
theorem lineInfty_apply (F : C(OnePoint (WeightLine χ), ℂ)) (z : OnePoint (WeightLine χ)) :
    lineInfty χ F z = F (∞ : OnePoint (WeightLine χ)) := rfl

/-- The value at infinity commutes with the action. -/
theorem lineInfty_equivariant (g : G) (F : C(OnePoint (WeightLine χ), ℂ)) :
    lineInfty χ (lineFunctionAction χ g F) = lineFunctionAction χ g (lineInfty χ F) :=
  ContinuousMap.ext fun _ => rfl

/-- The Bott element: the tautological projection less the trivial line of weight one, its value
at infinity. -/
noncomputable def bottElement : equivariantK0 (lineFunctionAction χ) :=
  idemClass _ (bottRep χ) (continuous_bottRep χ) (bottProjection χ)
      (isIdempotentElem_bottProjection χ) (intertwines_bottProjection χ) -
    idemClass _ (lineRep χ) (continuous_lineRep χ) 1 IsIdempotentElem.one intertwines_one

/-- The value at infinity takes the Bott element to zero. -/
theorem map_lineInfty_bottElement :
    equivariantK0.map (lineInfty χ) (lineInfty_equivariant χ) (bottElement χ) = 0 := by
  rw [bottElement, map_sub, map_idemClass, map_idemClass, sub_eq_zero]
  have hq : (bottProjection χ).map (lineInfty χ) =
      (Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ)).map (algebraMap ℂ _) := by
    refine Matrix.ext fun i j => ContinuousMap.ext fun z => ?_
    have h := bottProjection_sphereToLine χ i j
      (lineLift χ (∞ : OnePoint (WeightLine χ)))
    rw [sphereToLine_lineLift] at h
    rw [Matrix.map_apply, lineInfty_apply, h]
    fin_cases i <;> fin_cases j <;> simp [lineLift, Algebra.algebraMap_eq_smul_one]
  refine idemClass_congr _ _ _ _ _ _ ⟨
    (Matrix.single (0 : Fin 1) (1 : Fin 2) (1 : ℂ)).map (algebraMap ℂ _),
    (Matrix.single (1 : Fin 2) (0 : Fin 1) (1 : ℂ)).map (algebraMap ℂ _), ?_, ?_, ?_, ?_⟩
  · rw [hq, ← Matrix.map_mul, Matrix.single_mul_single_same, one_mul]
  · rw [Matrix.map_one _ (map_zero _) (map_one _), ← Matrix.map_mul,
      Matrix.single_mul_single_same, one_mul]
    ext1 i j
    fin_cases i
    fin_cases j
    simp
  · refine intertwines_map_algebraMap fun g => ?_
    ext i j
    fin_cases i
    fin_cases j <;> simp
  · refine intertwines_map_algebraMap fun g => ?_
    ext i j
    fin_cases j
    fin_cases i <;> simp

end KTheory
