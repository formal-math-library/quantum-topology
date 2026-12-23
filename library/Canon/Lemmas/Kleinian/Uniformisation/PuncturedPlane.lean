/-
The punctured plane as a quotient of the plane by translations.
-/
import Canon.Hyperbolic.CuspCompactification
import Canon.Lemmas.Hyperbolic.CuspBound
import Canon.Lemmas.Hyperbolic.DiscreteRealImage
import Canon.Lemmas.Kleinian.Uniformisation.DeckLifts
import Canon.Lemmas.Kleinian.Uniformisation.Cocompact
import Canon.Lemmas.Kleinian.Uniformisation.Unique.SphereMaps
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# The exponential covering of the punctured plane

The exponential map presents the punctured plane as the quotient of the plane by the translations
by multiples of `2 π i`, and the class of a loop acts as the translation by minus the change of a
logarithm along it.

## Main definitions

* `Kleinian.Uniformisation.Punctured`: the punctured plane.
* `Kleinian.Uniformisation.expProj`: the exponential on the sphere, the value at infinity unused.
* `Kleinian.Uniformisation.translationHom`: the representation of a period map by translations.
* `Kleinian.Uniformisation.puncturedProj`: the punctured plane over itself.
* `Kleinian.Uniformisation.circleLoop`: the positive loop around the puncture.

## Main results

* `Kleinian.Uniformisation.exists_periods`: the periods of the classes of loops.
* `Kleinian.Uniformisation.lift_sub_eq`: homotopic loops have lifts with the same period.
* `Kleinian.Uniformisation.sub_eq_of_circle`: the period of the positive circle.
* `Kleinian.Uniformisation.expProj_moebius`: the projection is holomorphic in every Möbius
  coordinate.
-/

open Set Function Topology Hyperbolic Complex Filter
open scoped Manifold ContDiff MatrixGroups unitInterval

noncomputable section

namespace Kleinian.Uniformisation

/-- The punctured plane, an open subset of the complex line. -/
abbrev Punctured : TopologicalSpace.Opens ℂ := ⟨{z | z ≠ 0}, isOpen_ne⟩

/-- The base point `1` of the punctured plane. -/
def puncturedBase : Punctured := ⟨1, one_ne_zero⟩

/-- The exponential covering of the punctured plane. -/
def expCover (z : ℂ) : Punctured := ⟨exp z, exp_ne_zero z⟩

/-- The exponential is a covering of the punctured plane. -/
theorem isCoveringMap_expCover : IsCoveringMap expCover := Complex.isCoveringMap_exp

/-- The exponential map on the sphere, with the base point as the value at infinity. -/
def expProj (y : OnePoint ℂ) : Punctured := Option.elim y puncturedBase expCover

/-- At a finite point the projection is the exponential. -/
@[simp]
theorem expProj_coe (z : ℂ) : expProj (z : OnePoint ℂ) = expCover z := rfl

/-- A translation moves a finite point by its vector. -/
theorem moebiusAtInfinity_translation_coe (c z : ℂ) :
    moebiusAtInfinity (translationMatrix c) (z : OnePoint ℂ) = ((z + c : ℂ) : OnePoint ℂ) := by
  rw [moebiusAtInfinity_coe_div (by simp [translationMatrix])]
  simp [translationMatrix]

/-- The identity of the punctured plane on the sphere, with the base point as the value at `0` and
at infinity. -/
def puncturedProj (y : OnePoint ℂ) : Punctured :=
  Option.elim y puncturedBase fun z => if h : z = 0 then puncturedBase else ⟨z, h⟩

/-- At a point of the punctured plane the projection is the point. -/
theorem puncturedProj_coe (z : ℂ) (hz : z ≠ 0) : puncturedProj (z : OnePoint ℂ) = ⟨z, hz⟩ :=
  dif_neg hz

/-- The projection is holomorphic in every Möbius coordinate, away from infinity. -/
theorem expProj_moebius (h : SL(2, ℂ)) (z : ℂ)
    (hz : moebiusAtInfinity h z ∈ range ((↑) : ℂ → OnePoint ℂ)) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w : ℂ => expProj (moebiusAtInfinity h w)) z ∧
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (fun w : ℂ => expProj (moebiusAtInfinity h w)) z := by
  have hden : h 1 0 * z + h 1 1 ≠ 0 := fun e => by
    obtain ⟨u, hu⟩ := hz
    exact OnePoint.coe_ne_infty u (hu.trans (moebiusAtInfinity_coe_pole e))
  set m : ℂ → ℂ := fun w => exp ((h 0 0 * w + h 0 1) / (h 1 0 * w + h 1 1))
  have hm : ContDiffAt ℂ ∞ m z :=
    contDiff_exp.contDiffAt.comp z (by fun_prop (disch := exact hden))
  have hev : (fun w : ℂ => ((expProj (moebiusAtInfinity h w) : Punctured) : ℂ)) =ᶠ[𝓝 z] m := by
    filter_upwards [(isOpen_ne.preimage (by fun_prop :
      Continuous fun w : ℂ => h 1 0 * w + h 1 1)).mem_nhds hden] with w hw
    rw [moebiusAtInfinity_coe_div hw]
    rfl
  exact ⟨(ContMDiffAt.subtypeVal_comp_iff Punctured _ z).1
      ((hm.restrict_scalars ℝ).contMDiffAt.congr_of_eventuallyEq hev),
    (ContMDiffAt.subtypeVal_comp_iff Punctured _ z).1
      (hm.contMDiffAt.congr_of_eventuallyEq hev)⟩

/-- The positive loop around the puncture. -/
def circleLoop : Path puncturedBase puncturedBase where
  toFun t := expCover (2 * Real.pi * Complex.I * (t : ℝ))
  continuous_toFun := by
    show Continuous fun t : I => (⟨_, exp_ne_zero _⟩ : Punctured)
    fun_prop
  source' := Subtype.ext (by simp [expCover, puncturedBase])
  target' := Subtype.ext (by simp [expCover, puncturedBase])

/-- Lifts to the plane of homotopic loops change by the same amount. -/
theorem lift_sub_eq {lp lp' : Path puncturedBase puncturedBase}
    (hlp : FundamentalGroup.fromPath ⟦lp⟧ = FundamentalGroup.fromPath ⟦lp'⟧) {Λ Λ' : I → ℂ}
    (hΛ : Continuous Λ) (hΛlp : ∀ t, expCover (Λ t) = lp t) (hΛ' : Continuous Λ')
    (hΛlp' : ∀ t, expCover (Λ' t) = lp' t) : Λ 1 - Λ 0 = Λ' 1 - Λ' 0 := by
  have hq : (⟦lp⟧ : Path.Homotopic.Quotient puncturedBase puncturedBase) = ⟦lp'⟧ :=
    congrArg FundamentalGroup.toPath hlp
  have h0 : expCover (Λ 0) = puncturedBase := (hΛlp 0).trans lp.source
  have h0' : expCover (Λ' 0) = puncturedBase := (hΛlp' 0).trans lp'.source
  have hexp : exp (Λ 0) = exp (Λ' 0) := congrArg Subtype.val (h0.trans h0'.symm)
  have h1 := isCoveringMap_expCover.monodromy_mk_eq_of_lift lp ⟨Λ 0, h0⟩ hΛ hΛlp rfl
  have h2 := isCoveringMap_expCover.monodromy_mk_eq_of_lift lp' ⟨Λ 0, h0⟩
    (Γ := fun t => Λ' t + (Λ 0 - Λ' 0)) (hΛ'.add continuous_const)
    (fun t => (Subtype.ext (by
      show exp (Λ' t + (Λ 0 - Λ' 0)) = exp (Λ' t)
      rw [exp_add, exp_sub, hexp, div_self (exp_ne_zero _), mul_one])).trans (hΛlp' t))
    (by simp)
  have h : Λ 1 = Λ' 1 + (Λ 0 - Λ' 0) := by
    rw [← h1, ← h2]
    exact congrArg (fun w : Path.Homotopic.Quotient puncturedBase puncturedBase =>
      (isCoveringMap_expCover.monodromy w ⟨Λ 0, h0⟩ : ℂ)) hq
  rw [h]; ring

/-- The finite sphere, on which the projection is used, is the plane. -/
def finiteHomeomorph : range ((↑) : ℂ → OnePoint ℂ) ≃ₜ ℂ :=
  OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph.symm

/-- The finite sphere is read back correctly. -/
theorem coe_finiteHomeomorph (y : range ((↑) : ℂ → OnePoint ℂ)) :
    ((finiteHomeomorph y : ℂ) : OnePoint ℂ) = y :=
  congrArg Subtype.val
    (OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph.apply_symm_apply y)

/-- On the finite sphere the projection is a covering. -/
theorem isCoveringMap_expProj :
    IsCoveringMap ((range ((↑) : ℂ → OnePoint ℂ)).domRestrict expProj) := by
  convert isCoveringMap_expCover.comp_homeomorph finiteHomeomorph using 1
  funext y
  show expProj y = expCover (finiteHomeomorph y)
  rw [← coe_finiteHomeomorph y, expProj_coe]

/-- A path of the finite sphere over a loop in the class of the positive circle rises by `2 π i`. -/
theorem sub_eq_of_circle {a b : ℂ} (c : Path (a : OnePoint ℂ) (b : OnePoint ℂ))
    (hc : ∀ t, c t ∈ range ((↑) : ℂ → OnePoint ℂ)) {lp : Path puncturedBase puncturedBase}
    (hlift : ∀ t, expProj (c t) = lp t)
    (hlp : FundamentalGroup.fromPath ⟦lp⟧ = FundamentalGroup.fromPath ⟦circleLoop⟧) :
    b - a = 2 * Real.pi * Complex.I := by
  set Λ : I → ℂ := fun t => finiteHomeomorph ⟨c t, hc t⟩
  have hΛ : ∀ t, (Λ t : OnePoint ℂ) = c t := fun t => coe_finiteHomeomorph _
  have h := lift_sub_eq hlp (finiteHomeomorph.continuous.comp (c.continuous.subtype_mk hc))
    (Λ := Λ) (fun t => by rw [← expProj_coe, hΛ, hlift])
    (Λ' := fun t : I => 2 * Real.pi * Complex.I * (t : ℝ)) (by fun_prop) (fun t => rfl)
  have h0 : Λ 0 = a := OnePoint.coe_injective ((hΛ 0).trans c.source)
  have h1 : Λ 1 = b := OnePoint.coe_injective ((hΛ 1).trans c.target)
  simpa [h0, h1] using h

/-- **The periods.**  Each class of loops at `1` has a period: the change of a logarithm along the
reversed loop.  The periods are additive and their range is the set of periods of the exponential. -/
theorem exists_periods :
    ∃ τ : FundamentalGroup Punctured puncturedBase → ℂ, (∀ a b, τ (a * b) = τ a + τ b) ∧
      (∀ y z : ℂ, expCover y = expCover z ↔ ∃ γ, y + τ γ = z) ∧
      (∀ γ, ∃ (lp : Path puncturedBase puncturedBase) (Λ : I → ℂ), Continuous Λ ∧
        (∀ t, expCover (Λ t) = lp t) ∧ Λ 0 = τ γ ∧ Λ 1 = 0 ∧
          FundamentalGroup.fromPath ⟦lp⟧ = γ) ∧
      τ (FundamentalGroup.fromPath ⟦circleLoop⟧) = -(2 * Real.pi * Complex.I) := by
  have hcov := isCoveringMap_expCover
  have h0 : expCover 0 = puncturedBase := Subtype.ext exp_zero
  obtain ⟨δ, -, hδp, -, hδtrans, -, hδmon⟩ := hcov.exists_deckAction ⟨(0 : ℂ), h0⟩
  have hadd : ∀ γ a, δ γ a = a + δ γ 0 := fun γ a => by
    refine congrFun (hcov.eq_of_comp_eq (δ γ).continuous (continuous_add_const (δ γ 0))
      (funext fun b => ?_) 0 (zero_add _).symm) a
    have h : exp (δ γ 0) = exp 0 := congrArg Subtype.val (hδp γ 0)
    simp only [Function.comp_apply, hδp]
    refine Subtype.ext ?_
    show exp b = exp (b + δ γ 0)
    rw [exp_add, h, exp_zero, mul_one]
  refine ⟨fun γ => δ γ 0, fun a b => ?_, fun y z => ⟨fun h => ?_, ?_⟩, fun γ => ?_, ?_⟩
  · show δ (a * b) 0 = δ a 0 + δ b 0
    rw [map_mul]
    show δ a (δ b 0) = _
    rw [hadd, add_comm]
  · obtain ⟨γ, hγ⟩ := hδtrans y z h
    exact ⟨γ, by rw [← hadd, hγ]⟩
  · rintro ⟨γ, rfl⟩
    rw [← hadd, hδp]
  · obtain ⟨lp, hlp⟩ := Quotient.exists_rep (FundamentalGroup.toPath γ)
    obtain rfl : FundamentalGroup.fromPath ⟦lp⟧ = γ := by rw [hlp]
    set Λ : I → ℂ := fun t =>
      hcov.liftPath lp.symm.toContinuousMap 0 (by simpa using h0.symm) (unitInterval.symm t)
    have hΛc : Continuous Λ := (ContinuousMap.continuous _).comp unitInterval.continuous_symm
    have hΛ : ∀ t, expCover (Λ t) = lp t := fun t =>
      (congrFun (hcov.liftPath_lifts _ _ _) _).trans (by simp)
    have hΛ1 : Λ 1 = 0 := by simp [Λ, hcov.liftPath_zero]
    refine ⟨lp, Λ, hΛc, hΛ, ?_, hΛ1, rfl⟩
    show Λ 0 = δ (FundamentalGroup.fromPath ⟦lp⟧) (0 : ℂ)
    refine Eq.trans ?_ (hδmon _).symm
    have h := hcov.monodromy_mk_eq_of_lift lp.symm ⟨(0 : ℂ), h0⟩ (Γ := Λ ∘ unitInterval.symm)
      (hΛc.comp unitInterval.continuous_symm) (fun t => by simp [hΛ]) (by simpa using hΛ1)
    exact (Eq.trans rfl (h.trans (by simp))).symm
  · refine (hδmon _).trans ?_
    refine (hcov.monodromy_mk_eq_of_lift circleLoop.symm ⟨(0 : ℂ), h0⟩
      (Γ := fun t : I => -(2 * Real.pi * Complex.I * (t : ℝ))) (by fun_prop) (fun t => Subtype.ext ?_)
      (by simp)).trans (by simp)
    show exp (-(2 * Real.pi * Complex.I * (t : ℝ))) = exp (2 * Real.pi * Complex.I * ((1 - t : ℝ) : ℂ))
    push_cast
    rw [mul_sub, mul_one, exp_sub, exp_two_pi_mul_I, exp_neg, one_div]

/-- The representation by translations given by an additive map. -/
def translationHom {G : Type*} [Group G] (τ : G → ℂ) (hτ : ∀ a b, τ (a * b) = τ a + τ b) :
    G →* PSL(2, ℂ) :=
  MonoidHom.mk' (fun γ => (translationMatrix (τ γ) : PSL(2, ℂ)))
    fun a b => by rw [hτ, translationMatrix_add_eq_mul, QuotientGroup.mk_mul]

/-- The Möbius transformations that fix `1` and `-1`. -/
def boost (a : ℂ) : SL(2, ℂ) :=
  ⟨!![Complex.cosh a, Complex.sinh a; Complex.sinh a, Complex.cosh a], by
    rw [Matrix.det_fin_two_of, ← sq, ← sq, Complex.cosh_sq_sub_sinh_sq]⟩

/-- A representation of the group of the punctured plane whose classes fix `1`, and which takes the
positive circle to the inversion. -/
theorem exists_inversion_hom :
    ∃ ρ : FundamentalGroup Punctured puncturedBase →* PSL(2, ℂ),
      (∃ h : SL(2, ℂ), (h : PSL(2, ℂ)) = ρ (FundamentalGroup.fromPath ⟦circleLoop⟧) ∧
        moebiusAtInfinity h ((2 : ℂ) : OnePoint ℂ) = (((2 : ℂ)⁻¹ : ℂ) : OnePoint ℂ)) ∧
      ∀ γ (h : SL(2, ℂ)), (h : PSL(2, ℂ)) = ρ γ →
        moebiusAtInfinity h ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
  obtain ⟨τ, hτ, -, -, hcirc⟩ := exists_periods
  refine ⟨MonoidHom.mk' (fun γ => (boost (τ γ / 4) : PSL(2, ℂ))) fun a b => ?_,
    ⟨boost (-(2 * Real.pi * Complex.I) / 4),
      congrArg (fun c => (boost (c / 4) : PSL(2, ℂ))) hcirc.symm, ?_⟩, fun γ h hh => ?_⟩
  · rw [← QuotientGroup.mk_mul]
    refine congrArg QuotientGroup.mk (Subtype.ext ?_)
    rw [hτ, add_div, Matrix.SpecialLinearGroup.coe_mul]
    simp only [boost, Complex.cosh_add, Complex.sinh_add, Matrix.mul_fin_two]
    congr 1 <;> ring_nf
  · have e : -(2 * Real.pi * Complex.I) / 4 = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hc : Complex.cosh (-(2 * Real.pi * Complex.I) / 4) = 0 := by
      rw [e, Complex.cosh_mul_I, ← Complex.ofReal_cos]; simp
    have hs : Complex.sinh (-(2 * Real.pi * Complex.I) / 4) = -Complex.I := by
      rw [e, Complex.sinh_mul_I, ← Complex.ofReal_sin]; simp
    rw [moebiusAtInfinity_coe_div (by simp [boost, hc, hs, Complex.I_ne_zero]),
      OnePoint.coe_eq_coe]
    simp [boost, hc, hs]
    field_simp
  · have hne : Complex.cosh (τ γ / 4) + Complex.sinh (τ γ / 4) ≠ 0 := by
      rw [Complex.cosh_add_sinh]; exact exp_ne_zero _
    rw [moebiusAtInfinity_eq_of_coe_eq (show (h : PSL(2, ℂ)) = boost (τ γ / 4) from hh),
      moebiusAtInfinity_coe_div (by simpa [boost, add_comm] using hne), OnePoint.coe_eq_coe]
    simp [boost]

end Kleinian.Uniformisation

end
