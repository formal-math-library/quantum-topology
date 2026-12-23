/-
Residues of matrix functions with given periods.
-/
import Canon.Lemmas.FurtherProofs.LaszloSection.PeriodPairing

/-!
# Residues of matrix functions

On the conjugate of the curve of a point of Teichmüller space two matrix functions are holomorphic
off the marked point and have the periods of two cocycles of a representation of the surface group.
The residue at the marked point of the trace of the first function with the differential of the
second is the pairing of the cocycles on the relator.

## Main results

* `FurtherProofs.LaszloSection.circleIntegral_eq_zero_of_generators`: the residue theorem.
* `FurtherProofs.LaszloSection.circleIntegral_trace_mul_deriv`: the pairing.
-/

open Complex MeasureTheory Metric Set Filter Topology FlatConnection QuantumRep.SUn
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups Matrix.Norms.L2Operator Real

noncomputable section

namespace FurtherProofs.LaszloSection

variable {g n : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- **The residue theorem on the conjugate curve.** -/
theorem circleIntegral_eq_zero_of_generators (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) {f : ℂ → ℂ}
    (hf : IsHolomorphicOffOrbit (mirrorMarking h) f)
    (hinv : ∀ (x : Fin g × Fin 2) (z : UpperHalfPlane), (z : ℂ) ∉ markedOrbit (mirrorMarking h) →
      f ((markedGenerator (mirrorMarking h) x • z : UpperHalfPlane) : ℂ) =
        automorphyFactor (markedGenerator (mirrorMarking h) x) z ^ 2 * f z) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∮ z in C(I, ε), f z = 0 := by
  have hO := offMarked_mirrorHom hg hh
  obtain ⟨r, hr⟩ := (eventually_isMarkedDisc_mirrorHom hg hh).exists
  have h1 : ∀ z ∈ upperHalfPlaneSet, deriv (moebius 1) z = 1 := fun z hz => by
    rw [(hasDerivAt_moebius 1 hz).deriv]
    simp
  let H : Subgroup (RelatorGroup g) :=
    { carrier := {γ | ∀ z ∈ offMarked (mirrorHom h),
        f (moebius (mirrorHom h γ) z) * deriv (moebius (mirrorHom h γ)) z = f z}
      one_mem' := fun z hz => by rw [map_one, moebius_one hz.1, h1 z hz.1, mul_one]
      mul_mem' := fun {γ δ} hγ hδ z hz => by
        rw [map_mul, moebius_mul _ _ hz.1, deriv_moebius_mul _ _ hz.1, ← mul_assoc,
          hγ _ (moebius_mem_offMarked δ hz), hδ z hz]
      inv_mem' := fun {γ} hγ z hz => by
        have h2 := hγ _ (moebius_mem_offMarked γ⁻¹ hz)
        have h3 := deriv_moebius_mul (mirrorHom h γ) (mirrorHom h γ⁻¹) hz.1
        rw [← map_mul, mul_inv_cancel, map_one, h1 z hz.1] at h3
        rw [← h2, ← moebius_mul _ _ hz.1, ← map_mul, mul_inv_cancel, map_one, moebius_one hz.1,
          mul_assoc, ← h3, mul_one] }
  have hH : ∀ γ, γ ∈ H := PresentedGroup.generated_by _ H fun x z hz => by
    have h2 := hinv x ⟨z, hz.1⟩ (by rw [hO] at hz; exact hz.2)
    rw [mirrorHom_of hg hh, (hasDerivAt_moebius _ hz.1).deriv]
    refine (congrArg (· * _) ((congrArg f (moebius_coe _ ⟨z, hz.1⟩)).trans h2)).trans ?_
    rw [mul_right_comm]
    exact (congrArg (· * f z) (mul_inv_cancel₀
      (pow_ne_zero 2 (denom_moebius_ne_zero _ hz.1)))).trans (one_mul _)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hr.pos)] with ε hε hεr
  exact hr.circleIntegral_eq_zero (isProperCocompact_mirrorHom hg hh) (by rw [hO]; exact hf) hH hε
    hεr

/-- On the conjugate of the curve of `h` the matrix function `α` is holomorphic off the marked point
and has the periods `c`, twisted by the matrices `R`. -/
structure HasPeriods (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (R c : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ) (α : ℂ → Matrix (Fin n) (Fin n) ℂ) : Prop where
  isHolomorphicOffOrbit : ∀ i j, IsHolomorphicOffOrbit (mirrorMarking h) fun z => α z i j
  map_generator : ∀ (x : Fin g × Fin 2) (z : UpperHalfPlane),
    (z : ℂ) ∉ markedOrbit (mirrorMarking h) →
      α ((markedGenerator (mirrorMarking h) x • z : UpperHalfPlane) : ℂ) =
        c x + R x * α z * star (R x)

variable (n) in
/-- The trace of the product of two matrices, given as vectors. -/
theorem exists_tracePairing : ∃ b : EuclideanSpace ℂ (Fin n × Fin n) →L[ℂ]
    EuclideanSpace ℂ (Fin n × Fin n) →L[ℂ] ℂ,
      ∀ x y, b x y = (toVec.symm x * toVec.symm y).trace :=
  ⟨LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    ((LinearMap.mul ℂ (Matrix (Fin n) (Fin n) ℂ)).compr₂
      (Matrix.traceLinearMap (Fin n) ℂ ℂ)).compl₁₂ toVec.symm.toLinearMap
        toVec.symm.toLinearMap), fun _ _ => rfl⟩

variable {U : FreeGroup (Fin g × Fin 2) →* Matrix.specialUnitaryGroup (Fin n) ℂ}
  {c c' : FreeGroup (Fin g × Fin 2) → Matrix (Fin n) (Fin n) ℂ}
  {α β : ℂ → Matrix (Fin n) (Fin n) ℂ}

/-- The surface group acts on the matrices by a representation with a central value at the
relator. -/
theorem exists_adjointHom (hU : ∀ A, (U (FreeGroup.mk (surfaceWord g))).1 * A =
      A * (U (FreeGroup.mk (surfaceWord g))).1) :
    ∃ R : RelatorGroup g →*
        (EuclideanSpace ℂ (Fin n × Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n × Fin n)),
      ∀ w A, R (PresentedGroup.mk _ w) (toVec A) = toVec ((U w).1 * A * star (U w).1) := by
  refine ⟨QuotientGroup.lift _ (adjointHom.comp U) fun w hw => ?_, fun w A => adjointIso_toVec _ _⟩
  have h1 : ({FreeGroup.mk (surfaceWord g)} : Set _) ⊆ (adjointHom.comp U).ker := by
    rintro _ rfl
    exact adjointHom_eq_one_of_commute _ hU
  exact Subgroup.normalClosure_le_normal h1 hw

/-- The periods of a matrix function are a cocycle of the surface group. -/
theorem HasPeriods.surfaceCocycle_eq (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hα : HasPeriods h (fun x => (U (.of x)).1) (fun x => c (.of x)) α)
    {R : RelatorGroup g →*
      (EuclideanSpace ℂ (Fin n × Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n × Fin n))}
    (hR : ∀ w A, R (PresentedGroup.mk _ w) (toVec A) = toVec ((U w).1 * A * star (U w).1))
    (hc : ∀ v w, c (v * w) = c v + (U v).1 * c w * star (U v).1)
    (hr : c (FreeGroup.mk (surfaceWord g)) = 0) :
    (∀ w, surfaceCocycle c (PresentedGroup.mk _ w) = toVec (c w)) ∧
      (∀ γ δ, surfaceCocycle c (γ * δ) = surfaceCocycle c γ + R γ (surfaceCocycle c δ)) ∧
      (∀ γ, ∀ z ∈ offMarked (mirrorHom h),
        toVec (α (moebius (mirrorHom h γ) z)) = surfaceCocycle c γ + R γ (toVec (α z))) ∧
      DifferentiableOn ℂ (fun z => toVec (α z)) (offMarked (mirrorHom h)) := by
  have h1 (w : FreeGroup (Fin g × Fin 2)) :
      surfaceCocycle c (PresentedGroup.mk _ w) = toVec (c w) :=
    eq_of_mk_eq (R := R) (c := fun w => toVec (c w)) (fun v w => by rw [hc, map_add, hR])
      (fun r h => by rw [Set.mem_singleton_iff.1 h, hr, map_zero])
      (Function.surjInv_eq (PresentedGroup.mk_surjective _) _)
  have h2 (γ δ : RelatorGroup g) :
      surfaceCocycle c (γ * δ) = surfaceCocycle c γ + R γ (surfaceCocycle c δ) := by
    obtain ⟨v, rfl⟩ := PresentedGroup.mk_surjective _ γ
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ δ
    rw [← map_mul, h1, h1, h1, hc, map_add, hR]
  refine ⟨h1, h2, apply_moebius_of_generators (α := fun z => toVec (α z)) h2
    fun x z hz => ?_, ?_⟩
  · rw [offMarked_mirrorHom hg hh] at hz
    rw [mirrorHom_of hg hh]
    refine (congrArg (fun z => toVec (α z)) (moebius_coe _ ⟨z, hz.1⟩)).trans ?_
    rw [hα.map_generator x ⟨z, hz.1⟩ hz.2, map_add]
    exact congrArg₂ (· + ·) (h1 _).symm (hR _ _).symm
  · rw [offMarked_mirrorHom hg hh]
    exact toVec.toContinuousLinearEquiv.differentiable.comp_differentiableOn
      (differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => hα.isHolomorphicOffOrbit i j)

/-- The transformation law of a function with the periods of a tangent cocycle. -/
theorem HasPeriods.apply_moebius (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) {d : ZMod n}
    {ρ : IrreducibleRep g n d} {c : ρ.tangentCocycles}
    (hα : HasPeriods h (fun x => ρ.holonomy (FreeGroup.of x)) (fun x => c.1 (FreeGroup.of x)) α)
    (γ : RelatorGroup g) {z : ℂ} (hz : z ∈ offMarked (mirrorHom h)) :
    toVec (α (moebius (mirrorHom h γ) z)) =
      surfaceCocycle c.1 γ + adjointRep ρ γ (toVec (α z)) :=
  (HasPeriods.surfaceCocycle_eq (U := FreeGroup.lift fun x => ρ.1.1 (some x)) hg hh hα
    (adjointRep_mk ρ) c.2.2.1 c.2.2.2).2.2.1 γ z hz

/-- **The residue of two matrix functions with the periods of two cocycles** of a representation is
the pairing of the cocycles on the relator. -/
theorem circleIntegral_trace_mul_deriv (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hU : ∀ A, (U (FreeGroup.mk (surfaceWord g))).1 * A = A * (U (FreeGroup.mk (surfaceWord g))).1)
    (hc : ∀ v w, c (v * w) = c v + (U v).1 * c w * star (U v).1)
    (hc' : ∀ v w, c' (v * w) = c' v + (U v).1 * c' w * star (U v).1)
    (hr : c (FreeGroup.mk (surfaceWord g)) = 0) (hr' : c' (FreeGroup.mk (surfaceWord g)) = 0)
    (hα : HasPeriods h (fun x => (U (.of x)).1) (fun x => c (.of x)) α)
    (hβ : HasPeriods h (fun x => (U (.of x)).1) (fun x => c' (.of x)) β) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∮ z in C(I, ε), (α z * deriv β z).trace =
      let P := fun l => FreeGroup.mk ((surfaceWord g).take l)
      1 / 2 * ∑ l ∈ Finset.range (surfaceWord g).length,
        (c' (P l) * c (P (l + 1)) - c (P l) * c' (P (l + 1))).trace := by
  obtain ⟨b, hb⟩ := exists_tracePairing n
  obtain ⟨R, hR⟩ := exists_adjointHom hU
  obtain ⟨hC, hm, hs, hd⟩ := hα.surfaceCocycle_eq hg hh hR hc hr
  obtain ⟨hC', hm', hs', hd'⟩ := hβ.surfaceCocycle_eq hg hh hR hc' hr'
  have h1 (z : ℂ) : deriv (fun z => toVec (β z)) z = toVec (deriv β z) :=
    congrArg (· 1) (toVec.toContinuousLinearEquiv.comp_fderiv (f := β) (x := z))
  filter_upwards [circleIntegral_eq_sum_relatorPrefix (b := b) hg hh hm hm' hs hs' hd hd'
    fun γ x y => by
      obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
      obtain ⟨A, rfl⟩ := toVec.surjective x
      obtain ⟨B, rfl⟩ := toVec.surjective y
      have h2 : star (U w).1 * (U w).1 = 1 := congrArg Subtype.val (inv_mul_cancel (U w))
      simp only [hR, hb, LinearEquiv.symm_apply_apply, mul_assoc]
      rw [← mul_assoc (star _) (U w).1, h2, one_mul, Matrix.trace_mul_comm]
      simp only [mul_assoc, h2, mul_one]] with ε h3
  simp only [h1, hb, LinearEquiv.symm_apply_apply, relatorPrefix, hC, hC'] at h3
  dsimp only
  rw [h3, Finset.sum_range, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  rw [Matrix.trace_sub, neg_sub,
    Matrix.trace_mul_comm (c _) (c' (FreeGroup.mk ((surfaceWord g).take l)))]

end FurtherProofs.LaszloSection
