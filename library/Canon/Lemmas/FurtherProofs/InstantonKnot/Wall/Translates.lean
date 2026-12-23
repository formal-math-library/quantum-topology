/-
Translates of connections along the torus.
-/
import Canon.Lemmas.Manifold.FlatTorusPiCircle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMapCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMapFields
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Continuity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.CircleGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.ShiftForm

/-!
# Translates of connections along the torus

The translations of the torus carry anti-self-dual connections over its product with a sphere to
such connections.  The translation by two periods is a gauge transformation.

## Main definition

* `FurtherProofs.InstantonKnot.wallTranslate`: the translates.

## Main results

* `FurtherProofs.InstantonKnot.isSolution_wallTranslate`: they are anti-self-dual.
* `FurtherProofs.InstantonKnot.wallTranslate_add_single_zero`,
  `FurtherProofs.InstantonKnot.wallTranslate_add_single_one`: the periods.
* `FurtherProofs.InstantonKnot.isGaugeEquivalent_wallTranslate_add`: sums of translations.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Metric Real
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open FlatTorus

/-- **Exponentials of linear functions** on the torus, in the frames of the product. -/
theorem frameDeriv_torusPhase {r : ℝ} {g : FlatTorus 2 → Circle}
    {ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {c : ℝ} (hg : ∀ y, g (proj y) = Circle.exp (ℓ y + c)) :
    ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 => (g x.2 : ℂ)) ∧
    ∀ x i, frameDeriv (wallMetric r).frame i
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 => (g x.2 : ℂ)) x =
        ((![0, 0, exp r * (√π)⁻¹ * ℓ (EuclideanSpace.single 0 1),
          exp r * (√π)⁻¹ * ℓ (EuclideanSpace.single 1 1)] i : ℝ) : ℂ) * Complex.I * g x.2 := by
  have h1 : (fun q => (g q : ℂ)) ∘ proj = fun y => Complex.exp ((ℓ y + c : ℝ) * Complex.I) :=
    funext fun y => by rw [Function.comp_apply, hg, Circle.coe_exp]
  have h2 (y : EuclideanSpace ℝ (Fin 2)) : HasFDerivAt ((fun q => (g q : ℂ)) ∘ proj)
      (Complex.exp ((ℓ y + c : ℝ) * Complex.I) • ℓ.smulRight Complex.I) y := by
    rw [h1]
    refine HasFDerivAt.cexp (((ℓ.smulRight Complex.I).hasFDerivAt.add_const
      ((c : ℂ) * Complex.I)).congr_of_eventuallyEq (.of_forall fun y => ?_))
    simp [add_mul]
  have h3 : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun q => (g q : ℂ) := contMDiff_of_comp_proj (by
    rw [h1]
    exact ((Complex.ofRealCLM.contDiff.comp (ℓ.contDiff.add contDiff_const)).mul
      contDiff_const).cexp.contMDiff)
  have h4 := h3.comp (contMDiff_snd (I := 𝓡 2) (M := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  refine ⟨h4, fun x i => ?_⟩
  have h5 : frameDeriv wallFrame.frame i
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 => (g x.2 : ℂ)) x =
        Fin.append 0 (fun i => frameDeriv squareTorus.frame i (fun q => (g q : ℂ)) x.2) i :=
    frameDeriv_productFrame_comp_snd roundSphere.frame squareTorus.frame
      ((h3 x.2).mdifferentiableAt (by simp)) i
  have h6 (i : Fin 2) : frameDeriv squareTorus.frame i (fun q => (g q : ℂ)) x.2 =
      ((√π)⁻¹ * ℓ (EuclideanSpace.single i 1) : ℝ) * Complex.I * g x.2 := by
    obtain ⟨y, hy⟩ := proj_surjective x.2
    have h7 := congrFun h1 y
    rw [← hy, frameDeriv_squareTorus, (h2 y).fderiv, ← h7]
    simp
    ring
  have h7 (f : Fin 2 → ℂ) : (Fin.append 0 f : Fin 4 → ℂ) i = (![0, 0, f 0, f 1] : Fin 4 → ℂ) i := by
    fin_cases i <;> rfl
  rw [frameDeriv_wallMetric, h5, h7, h6, h6]
  fin_cases i <;> simp <;> ring

/-- The values of the reducible connections. -/
theorem wallForm_apply (θ : ℝ × ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2)
    (i : Fin 4) : wallForm θ x i =
      (![0, 0, θ.1, θ.2] : Fin 4 → ℝ) i • ((Complex.I : ℂ) : ℍ[ℝ]) := by
  fin_cases i <;> ext <;> simp [wallForm]

/-- **The translate of a connection** along the torus. -/
def wallTranslate (r : ℝ) (τ : EuclideanSpace ℝ (Fin 2))
    (A : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) : FormSpace :=
  shiftForm τ A x + wallForm (exp r * √π * τ 1, -(exp r * √π * τ 0)) x

/-- Connections which are carried by the translations. -/
private theorem carried_eq (r : ℝ) (τ : EuclideanSpace ℝ (Fin 2))
    (A : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace) :
    (fun x => formMap 1 ((lineTurn (shiftPhase τ x.2)).symm.symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (A ((wallShift τ).toOpenPartialHomeomorph x)) +
        wallForm (exp r * √π * τ 1, -(exp r * √π * τ 0)) x) = wallTranslate r τ A := by
  funext x
  refine congrArg (· + _) (PiLp.ext fun i => ?_)
  rw [formMap_apply_eq]
  simp [Matrix.one_apply, ite_smul]
  rfl

variable {r : ℝ} {τ : EuclideanSpace ℝ (Fin 2)}
  {A B : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace}

/-- Translates of connections are connections. -/
theorem isConnection_wallTranslate (hA : (wallLine r).toQuaternionBundle.IsConnection A) :
    (wallLine r).toQuaternionBundle.IsConnection (wallTranslate r τ A) := by
  rw [← carried_eq]
  exact (isBundleMap_wallShift r τ).isConnection rfl hA

/-- Translates of gauge equivalent connections are gauge equivalent. -/
theorem isGaugeEquivalent_wallTranslate
    (h : (wallLine r).toQuaternionBundle.IsGaugeEquivalent A B) :
    (wallLine r).toQuaternionBundle.IsGaugeEquivalent (wallTranslate r τ A)
      (wallTranslate r τ B) := by
  rw [← carried_eq, ← carried_eq]
  exact (isBundleMap_wallShift r τ).isGaugeEquivalent rfl h

/-- **Translates of anti-self-dual connections** are anti-self-dual. -/
theorem isSolution_wallTranslate (hA : (wallLine r).toQuaternionBundle.IsSolution 0 A) :
    (wallLine r).toQuaternionBundle.IsSolution 0 (wallTranslate r τ A) := by
  refine ⟨isConnection_wallTranslate hA.isConnection, fun i x => ?_⟩
  have h1 := (isBundleMap_wallShift r τ).selfDualCurvature_eq (fun _ _ => one_mem _) (mem_univ x)
    (hA.isConnection.1.isDiffAt _) i
  have h2 (k : Fin 3) := hA.selfDualCurvature_add k ((wallShift τ).toOpenPartialHomeomorph x)
  simp only [Pi.zero_apply, PiLp.zero_apply, add_zero] at h2 ⊢
  rw [carried_eq] at h1
  rw [h1, Finset.sum_eq_zero fun k _ => by rw [h2, smul_zero], map_zero]

/-- **Gauge transformations between translates** over the same translation of the torus. -/
private theorem gaugeTransform_wallTranslate (r : ℝ) {τ τ' : EuclideanSpace ℝ (Fin 2)}
    (h : proj τ' = proj τ) {g : FlatTorus 2 → Circle} {ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {c : ℝ}
    (hg : ∀ y, g (proj y) = Circle.exp (ℓ y + c))
    (hs : ∀ q, shiftPhase τ' q = (g q)⁻¹ ^ 2 * shiftPhase τ q)
    (h0 : ℓ (EuclideanSpace.single 0 1) = π * (τ' 1 - τ 1))
    (h1 : ℓ (EuclideanSpace.single 1 1) = -(π * (τ' 0 - τ 0)))
    (A : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace) :
    (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 => ((g x.2 : ℂ) : ℍ[ℝ])) ∈
      (wallLine r).toQuaternionBundle.gaugeGroup ∧
    wallTranslate r τ' A = (wallLine r).toQuaternionBundle.gaugeTransform
      (fun x => ((g x.2 : ℂ) : ℍ[ℝ])) (wallTranslate r τ A) := by
  obtain ⟨h2, h3⟩ := frameDeriv_torusPhase (r := r) hg
  refine ⟨(wallLine r).coe_mem_gaugeGroup h2, funext fun x => PiLp.ext fun i => ?_⟩
  rw [LineBundle.gaugeTransform_coe _ h2 (h3 x)]
  have h5 : (√π)⁻¹ * π = √π := by rw [inv_mul_eq_div, div_sqrt]
  have h6 : wallTranslate r τ' A x i = lineTurn ((g x.2)⁻¹ ^ 2) (shiftForm τ A x i) +
      wallForm (exp r * √π * τ' 1, -(exp r * √π * τ' 0)) x i := by
    show lineTurn (shiftPhase τ' x.2) (A (x.1, x.2 + proj τ') i) + _ =
      lineTurn _ (lineTurn (shiftPhase τ x.2) (A (x.1, x.2 + proj τ) i)) + _
    rw [lineTurn_lineTurn, hs, h]
    rfl
  rw [h6, h0, h1]
  show _ = lineTurn _ (shiftForm τ A x i + wallForm _ x i) + _
  rw [map_add, add_assoc]
  refine congrArg _ ?_
  rw [wallForm_apply, wallForm_apply, map_smul, lineTurn_coe, ← add_smul]
  refine congrArg (· • _) ?_
  fin_cases i
  · simp
  · simp
  · simp
    linear_combination -(exp r * (τ' 1 - τ 1)) * h5
  · simp
    linear_combination (exp r * (τ' 0 - τ 0)) * h5

private theorem proj_add_single_two (τ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    proj (τ + EuclideanSpace.single i (2 : ℝ)) = proj τ :=
  proj_eq_proj_iff.2 fun j => ⟨if j = i then -2 else 0, by by_cases h : j = i <;> simp [h]⟩

/-- **The period of the translates** in the first direction, up to a gauge transformation. -/
theorem wallTranslate_add_single_zero (r : ℝ) (τ : EuclideanSpace ℝ (Fin 2))
    (A : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace) :
    (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 =>
      ((((AddCircle.toCircle (T := (1 : ℝ)) (x.2 1))⁻¹ * Circle.exp (-(2 * π * τ 1)) : Circle) :
        ℂ) : ℍ[ℝ])) ∈ (wallLine r).toQuaternionBundle.gaugeGroup ∧
    wallTranslate r (τ + EuclideanSpace.single 0 2) A =
      (wallLine r).toQuaternionBundle.gaugeTransform
        (fun x => ((((AddCircle.toCircle (T := (1 : ℝ)) (x.2 1))⁻¹ *
          Circle.exp (-(2 * π * τ 1)) : Circle) : ℂ) : ℍ[ℝ])) (wallTranslate r τ A) := by
  refine gaugeTransform_wallTranslate r (proj_add_single_two τ 0)
    (g := fun q => (AddCircle.toCircle (T := (1 : ℝ)) (q 1))⁻¹ * Circle.exp (-(2 * π * τ 1)))
    (ℓ := -(2 * π) • EuclideanSpace.proj 1) (c := -(2 * π * τ 1)) (fun y => ?_) (fun q => ?_)
    ?_ ?_ A
  · rw [toCircle_proj, ← Circle.exp_neg, ← Circle.exp_add]
    simp
  · rw [(shiftPhase_add_single τ q).1]
    obtain ⟨y, rfl⟩ := proj_surjective q
    rw [← proj_add, toCircle_proj, toCircle_proj, ← Circle.exp_neg, ← Circle.exp_add,
      ← Circle.exp_neg]
    refine congrArg (fun t => Circle.exp t ^ 2 * _) ?_
    simp
    ring
  · simp
  · simp
    ring

/-- **The period of the translates** in the second direction, up to a gauge transformation. -/
theorem wallTranslate_add_single_one (r : ℝ) (τ : EuclideanSpace ℝ (Fin 2))
    (A : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace) :
    (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 =>
      ((AddCircle.toCircle (T := (1 : ℝ)) (x.2 0) : ℂ) : ℍ[ℝ])) ∈
      (wallLine r).toQuaternionBundle.gaugeGroup ∧
    wallTranslate r (τ + EuclideanSpace.single 1 2) A =
      (wallLine r).toQuaternionBundle.gaugeTransform
        (fun x => ((AddCircle.toCircle (T := (1 : ℝ)) (x.2 0) : ℂ) : ℍ[ℝ]))
        (wallTranslate r τ A) := by
  refine gaugeTransform_wallTranslate r (proj_add_single_two τ 1)
    (g := fun q => AddCircle.toCircle (T := (1 : ℝ)) (q 0))
    (ℓ := (2 * π) • EuclideanSpace.proj 0) (c := 0) (fun y => ?_)
    (fun q => (shiftPhase_add_single τ q).2) ?_ ?_ A
  · rw [toCircle_proj]
    simp
  · simp
    ring
  · simp

/-- **Translations one after the other.** -/
theorem isGaugeEquivalent_wallTranslate_add (r : ℝ) (σ τ : EuclideanSpace ℝ (Fin 2))
    (A : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace) :
    (wallLine r).toQuaternionBundle.IsGaugeEquivalent (wallTranslate r (σ + τ) A)
      (wallTranslate r σ (wallTranslate r τ A)) := by
  have h1 : ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
      fun _ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 =>
        ((Circle.exp (π * (σ 0 * τ 1)) : Circle) : ℂ) := contMDiff_const
  refine ⟨_, (wallLine r).coe_mem_gaugeGroup h1, funext fun x => PiLp.ext fun i => ?_⟩
  rw [LineBundle.gaugeTransform_coe _ h1 (ρ := 0) (fun i => ?_)]
  · have h2 : (Circle.exp (π * (σ 0 * τ 1)))⁻¹ ^ 2 = Circle.exp (-(2 * π * (σ 0 * τ 1))) := by
      rw [← Circle.exp_neg, pow_two, ← Circle.exp_add]
      ring_nf
    show lineTurn _ (lineTurn (shiftPhase (σ + τ) x.2) (A (x.1, x.2 + proj (σ + τ)) i) +
      wallForm _ x i) + _ = lineTurn (shiftPhase σ x.2) (lineTurn (shiftPhase τ (x.2 + proj σ))
        (A (x.1, x.2 + proj σ + proj τ) i) + wallForm _ (wallShift σ x) i) + wallForm _ x i
    rw [h2, wallForm_apply, wallForm_apply, wallForm_apply, map_add, map_add, map_smul, map_smul,
      lineTurn_coe, lineTurn_coe, lineTurn_lineTurn, lineTurn_lineTurn, shiftPhase_mul, proj_add,
      add_assoc x.2, add_assoc, add_assoc, ← add_smul, ← add_smul]
    refine congrArg (fun t : ℝ => _ + t • ((Complex.I : ℂ) : ℍ[ℝ])) ?_
    fin_cases i <;> simp <;> ring
  · rw [frameDeriv_fun_const]
    simp

theorem wallTranslate_zero (r : ℝ)
    (A : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace) :
    wallTranslate r 0 A = A := by
  have h : lineTurn 1 = .refl ℝ ℍ[ℝ] := by
    ext p <;> simp [lineTurn_apply, re_ofPair, imI_ofPair, imJ_ofPair, imK_ofPair]
  funext x
  refine PiLp.ext fun i => ?_
  show lineTurn (shiftPhase 0 x.2) (A (x.1, x.2 + proj 0) i) + wallForm _ x i = A x i
  rw [shiftPhase_zero, proj_zero, add_zero, wallForm_apply, h]
  fin_cases i <;> simp

/-- Each harmonic form is the translate of zero. -/
theorem exists_wallTranslate_eq (r : ℝ) (θ : ℝ × ℝ) :
    ∃ τ : EuclideanSpace ℝ (Fin 2), θ = (exp r * √π * τ 1, -(exp r * √π * τ 0)) := by
  have h : exp r * √π ≠ 0 := by positivity
  refine ⟨!₂[-(θ.2 / (exp r * √π)), θ.1 / (exp r * √π)], Prod.ext ?_ ?_⟩
  · exact (mul_div_cancel₀ _ h).symm
  · simp [mul_div_cancel₀ _ h]

/-- The harmonic forms are smooth. -/
theorem isConnection_wallForm (r : ℝ) (θ : ℝ × ℝ) :
    (wallLine r).toQuaternionBundle.IsConnection (wallForm θ) := by
  obtain ⟨τ, rfl⟩ := exists_wallTranslate_eq r θ
  have h := isConnection_wallTranslate (τ := τ) (wallLine r).toQuaternionBundle.isConnection_zero
  convert h using 1
  funext x
  refine PiLp.ext fun i => ?_
  show _ = lineTurn _ 0 + _
  rw [map_zero, zero_add]
  rfl

/-- **The translates of a smooth family of connections** form a smooth family. -/
theorem isSmoothFamily_wallTranslate {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {U : Set Q} {a : Q → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace}
    (ha : (wallLine r).toQuaternionBundle.forms.IsSmoothFamily U a)
    {τ : Q → EuclideanSpace ℝ (Fin 2)} (hτ : ContDiffOn ℝ ∞ τ U) :
    (wallLine r).toQuaternionBundle.forms.IsSmoothFamily U fun p =>
      wallTranslate r (τ p) (a p) := by
  have h1 (i : Fin 2) : ContDiffOn ℝ ∞ (fun p => τ p i) U :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp_contDiffOn hτ
  have h2 := ((isConnection_wallForm r (1, 0)).1.isSmoothFamily.smul
    ((contDiffOn_const (c := exp r * √π)).mul (h1 1))).add
      ((isConnection_wallForm r (0, 1)).1.isSmoothFamily.smul
        ((contDiffOn_const (c := exp r * √π)).mul (h1 0)).neg)
  refine ((isSmoothFamily_shiftForm ha hτ).add h2).congr fun p _ x => ?_
  refine congrArg (_ + ·) (PiLp.ext fun i => ?_)
  rw [wallForm_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, wallForm_apply,
    wallForm_apply]
  fin_cases i <;> simp

end FurtherProofs.InstantonKnot
