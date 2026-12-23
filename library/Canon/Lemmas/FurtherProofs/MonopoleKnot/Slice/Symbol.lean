/-
The extended Hessian of the Chern-Simons-Dirac functional at a pair.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.Spinor
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Derivative
import Canon.MonopoleFloer.Orientation

/-!
# The extended Hessian of pairs

At a pair `x = (a, Φ)` of a connection and a spinor on a framed three-manifold the extended Hessian
acts on triples `(ξ, b, ψ)` of a function and a variation `h = (b, ψ)`: it sends them to `(S* h, D h
+ S ξ)`, where `D` is the derivative of the gradient, `S ξ = (-2 dξ, i ξ Φ)` the infinitesimal
action of the gauge group and `S*` its adjoint.  Triples are read as pairs of the quaternion
`-ξ + b / 2` and the spinor `ψ`.  For the unperturbed functional the operator is then a system of
Dirac type, whose symbol multiplies the quaternion from the left by the imaginary units and the
spinor by their negatives.

## Main definitions

* `FurtherProofs.MonopoleKnot.pairHessian he u q x`: the extended Hessian at `x`.
* `FurtherProofs.MonopoleKnot.sliceSymbol`: its symbol.

## Main results

* `FurtherProofs.MonopoleKnot.extendedSection_pairHessian`: the operator in terms of jets.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MonopoleFloer
open SeibergWitten (imQ imQ_add imQ_smul imQ_re imQ_imI imQ_imJ imQ_imK direction spinorSMul
  linearizationSymbol)

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The symbol of the extended Hessian: left multiplication by the imaginary units on the
quaternion and by their negatives on the spinor. -/
def sliceSymbol (k : Fin 3) : SpinorPair →L[ℝ] SpinorPair :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm : ℍ[ℝ] × ℍ[ℝ] →L[ℝ] SpinorPair) ∘L
    (sliceClifford k).prodMap (-sliceClifford k) ∘L
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ] : SpinorPair →L[ℝ] ℍ[ℝ] × ℍ[ℝ])

/-- The value of the symbol. -/
theorem sliceSymbol_apply (k : Fin 3) (v w : ℍ[ℝ]) :
    sliceSymbol k (WithLp.toLp 2 (v, w)) =
      WithLp.toLp 2 (sliceClifford k v, -sliceClifford k w) :=
  rfl

open FarTopology.InstantonClosed in
/-- The symbol is a Clifford system. -/
theorem isCliffordSystem_sliceSymbol : IsCliffordSystem sliceSymbol := by
  have h := isCliffordSystem_sliceClifford
  refine ⟨fun a p q => ?_, fun a b p => ?_⟩
  · obtain ⟨p, p'⟩ := p
    obtain ⟨q, q'⟩ := q
    rw [sliceSymbol_apply, sliceSymbol_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp only [inner_neg_left, inner_neg_right, h.skew a p q, h.skew a p' q']
    ring
  · obtain ⟨p, p'⟩ := p
    simp only [sliceSymbol_apply, map_neg, neg_neg]
    exact (WithLp.ofLp_injective 2) (Prod.ext (h.clifford a b _) (h.clifford a b _))

section Values

variable {Y : Type*}

/-- The triples `(ξ, b, ψ)` as pairs of the quaternion `-ξ + b / 2` and the spinor `ψ`. -/
def extendedSection : Extended Y ≃ₗ[ℝ] (Y → SpinorPair) where
  toFun w y := WithLp.toLp 2 ((1 / 2 : ℝ) • imQ (w.2.1 y) - (w.1 y : ℍ[ℝ]), w.2.2 y)
  invFun v := (fun y => -(v y).fst.re,
    (fun y => ![2 * (v y).fst.imI, 2 * (v y).fst.imJ, 2 * (v y).fst.imK], fun y => (v y).snd))
  map_add' w w' := funext fun y => (WithLp.ofLp_injective 2) (Prod.ext (by
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, imQ_add, Quaternion.coe_add, smul_add,
      WithLp.ofLp_add]
    abel) rfl)
  map_smul' c w := funext fun y => (WithLp.ofLp_injective 2) (Prod.ext (by
    simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, imQ_smul, smul_eq_mul,
      Quaternion.coe_mul, Quaternion.coe_mul_eq_smul, smul_comm c, RingHom.id_apply,
      WithLp.ofLp_smul, smul_sub]) rfl)
  left_inv w := by
    refine Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => funext fun k => ?_) rfl)
    · simp [imQ_re]
    · fin_cases k <;> simp [imQ_imI, imQ_imJ, imQ_imK]
  right_inv v := by
    funext y
    refine (WithLp.ofLp_injective 2) (Prod.ext ?_ rfl)
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- The section of a triple at a point. -/
theorem extendedSection_apply (w : Extended Y) (y : Y) : extendedSection w y =
    WithLp.toLp 2 ((1 / 2 : ℝ) • imQ (w.2.1 y) - (w.1 y : ℍ[ℝ]), w.2.2 y) :=
  rfl

/-- The values `(2 ψ, b, ξ)` of the pair of the quaternion `-ξ + b / 2` and the spinor `ψ`, as the
linearised Seiberg-Witten operator takes them. -/
def valueTriple : SpinorPair →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ((2 : ℝ) • v.snd, ![2 * v.fst.imI, 2 * v.fst.imJ, 2 * v.fst.imK], -v.fst.re)
      map_add' := fun v w => Prod.ext (by simp) (Prod.ext (funext fun k => by
        fin_cases k <;> simp [mul_add]) (by simp; ring))
      map_smul' := fun c v => Prod.ext (by simp [smul_comm c]) (Prod.ext (funext fun k => by
        fin_cases k <;> simp [mul_left_comm]) (by simp)) }

/-- The value of the linearised Seiberg-Witten operator as a pair of quaternions. -/
def tripleValue : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] SpinorPair :=
  LinearMap.toContinuousLinearMap
    { toFun := fun t => WithLp.toLp 2
        ((1 / 4 : ℝ) • (t.2.2 : ℍ[ℝ]) - (1 / 2 : ℝ) • imQ t.2.1, (-(1 / 2) : ℝ) • t.1)
      map_add' := fun v w => by
        simp only [Prod.snd_add, Prod.fst_add, Quaternion.coe_add, imQ_add, smul_add,
          ← WithLp.toLp_add, Prod.mk_add_mk]
        congr 2
        abel
      map_smul' := fun c v => by
        simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, Quaternion.coe_mul, imQ_smul,
          Quaternion.coe_mul_eq_smul, smul_comm c, RingHom.id_apply, ← WithLp.toLp_smul,
          Prod.smul_mk, smul_sub] }

/-- The value of the map to triples. -/
theorem valueTriple_apply (v : SpinorPair) : valueTriple v =
    ((2 : ℝ) • v.snd, ![2 * v.fst.imI, 2 * v.fst.imJ, 2 * v.fst.imK], -v.fst.re) :=
  rfl

/-- The value of the map from triples. -/
theorem tripleValue_apply (t : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) : tripleValue t = WithLp.toLp 2
    ((1 / 4 : ℝ) • (t.2.2 : ℍ[ℝ]) - (1 / 2 : ℝ) • imQ t.2.1, (-(1 / 2) : ℝ) • t.1) :=
  rfl

end Values

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The formal adjoint `(b, ψ) ↦ div b / 2 + ⟨i Φ, ψ⟩` of the infinitesimal action of the gauge
group at the pair `x = (a, Φ)`. -/
def orbitAdjoint (x h : MonopoleFloer.Field Y) (y : Y) : ℝ :=
  1 / 2 * ∑ i, (frameDeriv e i (fun z => h.1 z i) y + frameDivergence he i y * h.1 y i) +
    ⟪spinorSMul (direction he u y) Complex.I (x.2 y), h.2 y⟫

/-- The extended Hessian `(ξ, h) ↦ (S* h, D h + S ξ)` at the pair `x`. -/
def pairHessian (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y) (x : MonopoleFloer.Field Y)
    (w : Extended Y) : Extended Y :=
  (orbitAdjoint he u x w.2, fieldDerivative (gradient he u q) ![w.2] x + orbitDirection he u x w.1)

/-- The symbol of the linearised Seiberg-Witten operator. -/
theorem tripleValue_linearizationSymbol (y : Y) (φ : ℍ[ℝ]) (a : Fin 3 → ℝ)
    (v : Fin 3 → SpinorPair) :
    tripleValue (linearizationSymbol he u y φ a (0, fun k => valueTriple (v k))) =
      ∑ k, sliceSymbol k (v k) := by
  have h1 : linearizationSymbol he u y φ a (0, fun k => valueTriple (v k)) =
      ((2 : ℝ) • ∑ k, imQ (Pi.single k 1) * (v k).snd,
        fun k => -((valueTriple (v (k + 1))).2.1 (k + 2) - (valueTriple (v (k + 2))).2.1 (k + 1)) +
          2 * -(v k).fst.re, -2 * ∑ k, (valueTriple (v k)).2.1 k) := by
    refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
    · simp [linearizationSymbol, SeibergWitten.linearizationSpinor, SeibergWitten.dirac,
        SeibergWitten.spinorDeriv, SeibergWitten.clifford, valueTriple_apply,
        SeibergWitten.spinorSMul, Finset.smul_sum, show imQ 0 = 0 from by simpa using imQ_smul 0 0]
    · simp [linearizationSymbol, SeibergWitten.linearizationForm, SeibergWitten.quadraticPolar_im,
        valueTriple_apply, SeibergWitten.spinorInner, SeibergWitten.spinorSMul]
      try ring
    · simp [linearizationSymbol, SeibergWitten.linearizationFunction, SeibergWitten.spinorInner]
  rw [h1, tripleValue_apply]
  have h2 : ∑ k, sliceSymbol k (v k) = WithLp.toLp 2 (∑ k, imQ (Pi.single k 1) * (v k).fst,
      -∑ k, imQ (Pi.single k 1) * (v k).snd) := by
    simp only [Fin.sum_univ_three]
    refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
    · rfl
    · simp [sliceSymbol, sliceClifford_apply]
      abel
  rw [h2]
  congr 2
  · ext <;> simp [Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK, valueTriple_apply] <;> ring
  · simp [smul_smul]

variable {he u} {x : MonopoleFloer.Field Y}

/-- **The extended Hessian in terms of jets.** -/
theorem extendedSection_pairHessian (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hx : IsSmoothField x) {v : Y → SpinorPair} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ v)
    (y : Y) : extendedSection (pairHessian he u (fun _ => 0) x (extendedSection.symm v)) y =
      tripleValue (linearizationSymbol he u y ((2 : ℝ) • x.2 y) (x.1 y)
        (valueTriple (v y), fun k => valueTriple (frameDeriv e k v y))) := by
  have hT : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ∞ fun y => valueTriple (v y) :=
    valueTriple.contMDiff.comp hv
  have hh : IsSmoothField (extendedSection.symm v).2 :=
    ⟨(ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ ∘L
      ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)).contMDiff.comp hT,
      (WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hv⟩
  have hd : ∀ k, valueTriple (frameDeriv e k v y) = frameDeriv e k (fun y => valueTriple (v y)) y :=
    fun k => (frameDeriv_clm_apply e k valueTriple (hv.mdifferentiableAt (by simp))).symm
  set J : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :=
    (valueTriple (v y), fun k => valueTriple (frameDeriv e k v y)) with hJ
  have hpair : SeibergWitten.pairJetToTriple (doubledJet e (extendedSection.symm v).2 y) =
      ((J.1.1, J.1.2.1, 0), fun k => ((J.2 k).1, (J.2 k).2.1, 0)) := by
    rw [SeibergWitten.pairJetToTriple_apply]
    refine Prod.ext rfl (funext fun k => ?_)
    have h1 : (doubledJet e (extendedSection.symm v).2 y).2 k = ((J.2 k).1, (J.2 k).2.1) :=
      (frameDeriv_clm_apply e k SeibergWitten.tripleToPair
        (hT.mdifferentiableAt (x := y) (by simp))).trans (congrArg _ (hd k).symm)
    simp only [h1]
  have hD := fieldDerivative_gradient_jet hn hx hh y
  rw [hpair] at hD
  have hξ : ∀ k, frameDeriv e k (extendedSection.symm v).1 y = (J.2 k).2.2 := fun k => by
    have h1 := frameDeriv_clm_apply e k (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ ∘L
      ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)) (hT.mdifferentiableAt (x := y) (by simp))
    rw [← hd k] at h1
    exact h1
  have hb : ∀ k i, frameDeriv e k (fun z => (extendedSection.symm v).2.1 z i) y = (J.2 k).2.1 i :=
    fun k i => by
      have h1 := frameDeriv_clm_apply e k ((ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ) ∘L
        ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ ∘L ContinuousLinearMap.snd ℝ ℍ[ℝ]
          ((Fin 3 → ℝ) × ℝ)) (hT.mdifferentiableAt (x := y) (by simp))
      rw [← hd k] at h1
      exact h1
  have h1 := congrArg Prod.fst hD
  have h2 := congrArg Prod.snd hD
  have e1 : (pairHessian he u (fun _ => 0) x (extendedSection.symm v)).2.1 y =
      -(linearizationSymbol he u y ((2 : ℝ) • x.2 y) (x.1 y) J).2.1 := by
    refine (congrArg (· + (orbitDirection he u x (extendedSection.symm v).1).1 y) h2).trans
      (funext fun k => ?_)
    simp only [Pi.add_apply, Pi.neg_apply, orbitDirection, hξ, SeibergWitten.tripleToPair_apply,
      Prod.snd_neg, linearizationSymbol, SeibergWitten.linearizationForm]
    ring
  have e2 : (pairHessian he u (fun _ => 0) x (extendedSection.symm v)).1 y =
      -(1 / 4) * (linearizationSymbol he u y ((2 : ℝ) • x.2 y) (x.1 y) J).2.2 := by
    have hi : (J.1.1 * star (spinorSMul (direction he u y) Complex.I ((2 : ℝ) • x.2 y))).re =
        4 * ⟪spinorSMul (direction he u y) Complex.I (x.2 y), (extendedSection.symm v).2.2 y⟫ := by
      rw [← Quaternion.inner_def, SeibergWitten.spinorSMul_smul, real_inner_smul_right,
        real_inner_comm, show J.1.1 = (2 : ℝ) • (extendedSection.symm v).2.2 y from rfl,
        real_inner_smul_right]
      ring
    simp only [pairHessian, orbitAdjoint, hb, linearizationSymbol,
      SeibergWitten.linearizationFunction, SeibergWitten.spinorInner, hi]
    rw [show J.1.2.1 = (extendedSection.symm v).2.1 y from rfl]
    ring
  have e3 : (pairHessian he u (fun _ => 0) x (extendedSection.symm v)).2.2 y =
      (-(1 / 2) : ℝ) • (linearizationSymbol he u y ((2 : ℝ) • x.2 y) (x.1 y) J).1 := by
    have h3 : (fieldDerivative (gradient he u fun _ => 0) ![(extendedSection.symm v).2] x).2 y =
        (1 / 2 : ℝ) • ((2 : ℝ) • (fieldDerivative (gradient he u fun _ => 0)
          ![(extendedSection.symm v).2] x).2 y) := by
      simp [smul_smul]
    refine (congrArg (· + (orbitDirection he u x (extendedSection.symm v).1).2 y)
      (h3.trans (congrArg _ h1))).trans ?_
    simp only [orbitDirection, SeibergWitten.tripleToPair_apply, Prod.fst_neg, linearizationSymbol,
      SeibergWitten.linearizationSpinor, SeibergWitten.spinorSMul_smul]
    rw [show J.1.2.2 = (extendedSection.symm v).1 y from rfl]
    module
  rw [tripleValue_apply]
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ e3)
  simp only [extendedSection_apply, e1, e2, ← neg_one_smul ℝ (linearizationSymbol he u y
    ((2 : ℝ) • x.2 y) (x.1 y) J).2.1, imQ_smul, Quaternion.coe_mul, Quaternion.coe_mul_eq_smul]
  module

end FurtherProofs.MonopoleKnot
