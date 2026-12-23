/-
The signs of linear equations on the cylinder.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.PeriodicTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.JetValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.ComplexSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexUnknowns

/-!
# Signs of linear equations on the cylinder

A regular system of linear equations on the cylinder has an operator between its limits. So coherent
signs of these operators give signs of the systems: their products are relative signs, and complex
linear systems have the sign one.

## Main results

* `FarFloer.Taubes.CylinderSystem.IsRegular.periodicMap_mem`: the operator of a system.
* `FarFloer.Taubes.AreLoopSigns.signBy_mul_signBy`: products of signs.
* `FarFloer.Taubes.AreLoopSigns.signBy_eq_one`: complex linear systems.
* `FarFloer.Taubes.AreLoopSigns.natCast_n`: the parity of the number of equations.
-/

open Complex EmbeddedContact Manifold MeasureTheory FurtherProofs.InstantonKnot
open scoped ENNReal Manifold RealInnerProductSpace

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

/-- **The operator of a system** has its limits. -/
theorem CylinderSystem.IsRegular.periodicMap_mem {ℓ : CylinderSystem} (h : ℓ.IsRegular) :
    periodicMap ℓ.term ∈ loopOperators
      ⟨ℓ.limit 1, h.isSymmetricLoop 1, h.isNondegeneratePotential 1⟩
      ⟨ℓ.limit (-1), h.isSymmetricLoop (-1), h.isNondegeneratePotential (-1)⟩ := by
  obtain ⟨R, hR⟩ := h.exists_eq
  exact periodicMap_mem_loopOperators h.continuous h.contDiff h.periodic
    (fun s t hs => hR 1 s t (by simpa)) fun s t hs =>
      hR (-1) s t (by simpa using le_neg_of_le_neg hs)

/-- The system has an operator between its limits. -/
theorem CylinderSystem.IsRegular.corner_mem {ℓ : CylinderSystem} (h : ℓ.IsRegular)
    {A B : Loop} (hA : A.1 = ℓ.limit 1) (hB : B.1 = ℓ.limit (-1)) :
    corner ℓ.operator ∈ loopOperators A B := by
  obtain ⟨A, hA'⟩ := A
  obtain ⟨B, hB'⟩ := B
  subst hA hB
  rw [operator, corner_borderedBy]
  exact h.periodicMap_mem

theorem squareI_apply (f : CylinderSquare) :
    squareI circleMetric.cylinder f =ᵐ[circleMetric.cylinder.volume] fun p => I * f p := by
  filter_upwards [mulI.coeFn_compLpL f] with p hp
  exact hp.trans (by simp [mulI])

/-- Multiplication by `i` commutes with taking values. -/
theorem jetValue_jetsI (u : CylinderSobolev) :
    (MetricBundle.trivial circleMetric.cylinder ℂ).jetValue (jetsI circleMetric.cylinder u) =
      squareI circleMetric.cylinder ((MetricBundle.trivial circleMetric.cylinder ℂ).jetValue u) :=
  Lp.ext ((MetricBundle.coeFn_jetValue_mapJets (isParallel_mulI circleMetric.cylinder) u).trans
    (mulI.coeFn_compLpL _).symm)

private theorem inner_squareI (f g : CylinderSquare) :
    ⟪squareI circleMetric.cylinder f, squareI circleMetric.cylinder g⟫ = ⟪f, g⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [squareI_apply f, squareI_apply g] with p h1 h2
  rw [h1, h2, Complex.inner, Complex.inner]
  simp

private theorem cylinderVector_I_mul (f : ℝ × ℝ → ℂ) : cylinderVector (fun p => I * f p) =
    squareI circleMetric.cylinder (cylinderVector f) := by
  by_cases h : MemLp (onCylinder f) 2 circleMetric.cylinder.volume
  · have h' : MemLp (onCylinder fun p => I * f p) 2 circleMetric.cylinder.volume := h.const_mul I
    rw [cylinderVector, cylinderVector, dif_pos h, dif_pos h']
    refine Lp.ext ?_
    filter_upwards [h.coeFn_toLp, h'.coeFn_toLp, squareI_apply h.toLp] with p h1 h2 h3
    rw [h2, h3, h1]
    rfl
  · have h' : ¬MemLp (onCylinder fun p => I * f p) 2 circleMetric.cylinder.volume := fun h' =>
      h ((h'.const_mul (-I)).ae_eq (.of_forall fun p => by simp [onCylinder, ← mul_assoc]))
    rw [cylinderVector, cylinderVector, dif_neg h, dif_neg h', map_zero]

/-- Complex linear terms give complex linear operators. -/
theorem periodicMap_comp_jetsI {a : ℝ × ℝ → ℂ →L[ℝ] ℂ}
    (ha : ∀ p z, a p (I * z) = I * a p z) : periodicMap a ∘L jetsI circleMetric.cylinder =
      squareI circleMetric.cylinder ∘L periodicMap a := by
  set F := MetricBundle.trivial circleMetric.cylinder ℂ
  obtain ⟨B, hB, h1⟩ : ∃ B : CylinderSquare →L[ℝ] CylinderSquare,
      periodicMap a = F.diracOperator ![.id ℝ ℂ, mulI] B ∧ ∀ f,
        B (squareI circleMetric.cylinder f) = squareI circleMetric.cylinder (B f) := by
    by_cases h : MemLp (onCylinder a) ∞ circleMetric.cylinder.volume
    · refine ⟨fieldMulL _ _ h, by rw [periodicMap, dif_pos h], fun f => Lp.ext ?_⟩
      filter_upwards [coeFn_fieldMulL h (squareI circleMetric.cylinder f), coeFn_fieldMulL h f,
        squareI_apply f, squareI_apply (fieldMulL _ _ h f)] with p h1 h2 h3 h4
      rw [h1, h4, h2, h3]
      exact ha _ _
    · exact ⟨0, by rw [periodicMap, dif_neg h], fun f => (map_zero _).symm⟩
  refine ContinuousLinearMap.ext fun u => ?_
  have h2 : F.diracOperator ![.id ℝ ℂ, mulI] 0 (jetsI circleMetric.cylinder u) =
      squareI circleMetric.cylinder (F.diracOperator ![.id ℝ ℂ, mulI] 0 u) := by
    refine Lp.ext ?_
    filter_upwards [F.coeFn_diracOperator_zero (γ := ![.id ℝ ℂ, mulI])
        (jetsI circleMetric.cylinder u), F.coeFn_diracOperator_zero (γ := ![.id ℝ ℂ, mulI]) u,
      MetricBundle.coeFn_jetGradient_mapJets (isParallel_mulI circleMetric.cylinder) u,
      squareI_apply (F.diracOperator ![.id ℝ ℂ, mulI] 0 u)] with p h2 h3 h4 h5
    rw [h2, h5, h3, jetsI, h4]
    simp [mulI, Fin.sum_univ_two, mul_add]
    rfl
  have h4 (v : CylinderSobolev) :
      periodicMap a v = F.diracOperator ![.id ℝ ℂ, mulI] 0 v + B (F.jetValue v) :=
    (DFunLike.congr_fun hB v).trans (F.diracOperator_eq_add v)
  exact (h4 _).trans ((congrArg₂ (· + ·) h2 ((congrArg B (jetValue_jetsI u)).trans (h1 _))).trans
    ((map_add (squareI circleMetric.cylinder) _ _).symm.trans (congrArg _ (h4 u).symm)))

variable {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
  {d : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2} (h : AreLoopSigns σ₀ d) {ℓ ℓ' : CylinderSystem}

include h

namespace AreLoopSigns

/-- **Products of signs** are relative signs. -/
theorem signBy_mul_signBy (hℓ : ℓ.IsRegular) (hℓ' : ℓ'.IsRegular) (he : ℓ.limit = ℓ'.limit) :
    ℓ.signBy σ₀ * ℓ'.signBy σ₀ = sign ℓ.operator ℓ'.operator := by
  have h1 := (h.isNormalLine.orients
    ⟨ℓ.limit 1, hℓ.isSymmetricLoop 1, hℓ.isNondegeneratePotential 1⟩
    ⟨ℓ.limit (-1), hℓ.isSymmetricLoop (-1), hℓ.isNondegeneratePotential (-1)⟩).mul_eq_sign
      (hℓ.corner_mem rfl rfl) (hℓ'.corner_mem (congrFun he 1) (congrFun he (-1))) hℓ.isInvertible
        hℓ'.isInvertible
  rwa [CylinderSystem.signBy, CylinderSystem.signBy, ← he]

theorem signBy_mul_self (hℓ : ℓ.IsRegular) : ℓ.signBy σ₀ * ℓ.signBy σ₀ = 1 := by
  rw [h.signBy_mul_signBy hℓ hℓ rfl, sign_self]

/-- **Complex linear systems** have the sign one. -/
theorem signBy_eq_one (hℓ : ℓ.IsRegular) {b : ValueBorder (ℝ × ℝ)} (hb : ℓ.border = b.double)
    (hc : ∀ p z, ℓ.term p (I * z) = I * ℓ.term p z) : ℓ.signBy σ₀ = 1 := by
  obtain ⟨a, L, c⟩ := ℓ
  obtain rfl : c = b.double := hb
  obtain ⟨R, hR⟩ := hℓ.exists_eq
  have hL (σ : ℤˣ) (t : ℝ) (z : ℂ) : L σ t (I * z) = I * L σ t z := by
    have h1 : ((σ : ℤ) : ℝ) * ((σ : ℤ) * R) = R := by
      rw [← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul]
    have h2 : a ((σ : ℤ) * R, t) = L σ t := hR σ _ t h1.ge
    exact h2 ▸ hc _ z
  have h1 := h.isNormalLine.eq_given
    (s := ⟨L 1, hℓ.isSymmetricLoop 1, hℓ.isNondegeneratePotential 1⟩)
    (t := ⟨L (-1), hℓ.isSymmetricLoop (-1), hℓ.isNondegeneratePotential (-1)⟩) (hL 1) (hL (-1)) _
      (hℓ.corner_mem rfl rfl) hℓ.isInvertible
  have h2 : complexSigns (jetsI circleMetric.cylinder) (squareI circleMetric.cylinder)
      (CylinderSystem.operator ⟨a, L, b.double⟩) = 1 := by
    have h2 : mulI ∘L mulI = -.id ℝ ℂ := ContinuousLinearMap.ext fun z => by
      simp [mulI, ← mul_assoc]
    have h3 {n : ℕ} (f : Fin n → ℝ × ℝ → ℂ) (i : Fin n) :
        cylinderVector (fun p => I ^ ((finProdFinEquiv (i, (1 : Fin 2))).modNat : ℕ) *
            f (finProdFinEquiv (i, (1 : Fin 2))).divNat p) =
          squareI circleMetric.cylinder
            (cylinderVector fun p => I ^ ((finProdFinEquiv (i, (0 : Fin 2))).modNat : ℕ) *
              f (finProdFinEquiv (i, (0 : Fin 2))).divNat p) := by
      have h4 (x : Fin 2) : (finProdFinEquiv (i, x)).divNat = i :=
        congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, x))
      have h5 (x : Fin 2) : (finProdFinEquiv (i, x)).modNat = x :=
        congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, x))
      rw [← cylinderVector_I_mul]
      simp [h4, h5]
    refine complexSigns_borderedBy ?_ ?_ ?_ (fun i => ?_) (fun i => ?_) ?_
    · exact comp_self_of_jetValue h2 jetValue_jetsI
    · exact compLpL_comp_self h2
    · exact periodicMap_comp_jetsI hc
    · exact h3 b.unknown i
    · exact ContinuousLinearMap.ext fun u => (inner_squareI _ _).symm.trans (congrArg₂
        (fun f g : CylinderSquare => ⟪f, g⟫) (h3 b.equation i).symm (jetValue_jetsI u).symm)
    · exact hℓ.isInvertible
  exact (h1.trans (one_mul _)).symm.trans h2

/-- **The parity of the number of equations.** -/
theorem natCast_n (hℓ : ℓ.IsRegular) :
    (ℓ.border.n : ZMod 2) = d (ℓ.limit 1) + d (ℓ.limit (-1)) := by
  have h1 := h.hasParity ⟨ℓ.limit 1, hℓ.isSymmetricLoop 1, hℓ.isNondegeneratePotential 1⟩
    ⟨ℓ.limit (-1), hℓ.isSymmetricLoop (-1), hℓ.isNondegeneratePotential (-1)⟩
      (hℓ.corner_mem rfl rfl) hℓ.isInvertible
  rwa [Nat.cast_add, (ZMod.natCast_eq_zero_iff_even).2 hℓ.even, zero_add] at h1

end AreLoopSigns

end FarFloer.Taubes
