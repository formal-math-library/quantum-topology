/-
Two spin structures on the punctured complex line.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Examples.TwistSign
import Canon.Lemmas.FurtherTheory.LagrangianFloer.QuadricSheaf
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.PathConnected

/-!
# Two spin structures on the punctured complex line

The forms `dq` and `qˡ dq` on the punctured complex line are squares of sections of two square roots
of the canonical bundle.  For odd `l` their quotient has no square root, and so no complex with a
generating section of its cohomology is the perverse sheaf of the zero section taken twice with
these forms.

## Main results

* `FurtherTheory.LagrangianFloer.Cotangent.not_isPerverseSheafOfPair_line`
-/

open Set Manifold TopologicalSpace CategoryTheory Topology
open FarTopology.SkeinFloer (PairData IsCleanAt IsOrientingForm)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer.Cotangent

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard graphChartedSpace graph_isManifold

/-- The zero function is the quadric in no variables. -/
theorem differential_zeroOn {U : Opens (Coord 1)} (q : Coord 1) :
    differential (zeroOn U).1 q = quadricDeriv 1 0 q := by
  rw [quadricDeriv_eq_zero_iff.2 fun i => i.elim0]
  exact funext fun i => by simp [differential, zeroOn]

/-- The function `qˡ` is continuous on the punctured line. -/
theorem continuousOn_pow (l : ℕ) : ContinuousOn (fun q : Coord 1 => q 0 ^ l) puncturedLine := by
  fun_prop

/-- The function `qˡ` has no zeros on the punctured line. -/
theorem pow_ne_zero_of_mem (l : ℕ) : ∀ q ∈ puncturedLine, q 0 ^ l ≠ 0 :=
  fun _ h => pow_ne_zero l h

/-- The zero section over the punctured line, taken twice, with the volume forms `dq` and
`qˡ dq`. -/
abbrev lineData (l : ℕ) : PairData (Coord 1 × Coord 1) :=
  pairData (zeroOn puncturedLine) (continuousOn_pow l) (pow_ne_zero_of_mem l)

/-- Where the coordinate has a square root `r`, the form `rˡ` orients the Lagrangian. -/
theorem isOrientingForm_line (l : ℕ) {S : Set ℂ} {r : ℂ → ℂ} (hr : ContinuousOn r S)
    (hsq : ∀ q ∈ S, r q ^ 2 = q) {X : Set (lineData l).intersection}
    (hX : ∀ x ∈ X, x.1.1 0 ∈ S) : IsOrientingForm (lineData l) (splitFrame 1 0) (Subtype.val '' X)
      fun x => commonVolume 1 0 (r (x.1 0) ^ l) :=
  isOrientingForm_commonVolume (m := 1) (a := 0) (fun q _ => differential_zeroOn q) _ _
    (by rintro _ ⟨x, -, rfl⟩; exact x.2)
    ((hr.comp (f := fun x : Coord 1 × Coord 1 => x.1 0) (by fun_prop)
      (by rintro _ ⟨x, hx, rfl⟩; exact hX x hx)).pow l)
    (by rintro _ ⟨x, hx, rfl⟩; rw [pow_zero, mul_one, pow_right_comm, hsq _ (hX x hx)])

/-- The square roots of the coordinate on two slit planes agree at one point and are opposite at
another. -/
theorem sqrt_I : Complex.I * (-Complex.I) ^ (2⁻¹ : ℂ) = Complex.I ^ (2⁻¹ : ℂ) ∧
    Complex.I * Complex.I ^ (2⁻¹ : ℂ) = -(-Complex.I) ^ (2⁻¹ : ℂ) := by
  have h : Complex.I * (-Complex.I) ^ (2⁻¹ : ℂ) = Complex.I ^ (2⁻¹ : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.2 Complex.I_ne_zero),
      Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I, Complex.log_neg_I]
    calc _ = Complex.exp (Real.pi / 2 * Complex.I) *
          Complex.exp (-(Real.pi / 2) * Complex.I * 2⁻¹) := by rw [Complex.exp_pi_div_two_mul_I]
      _ = _ := by rw [← Complex.exp_add]; congr 1; ring
  refine ⟨h, ?_⟩
  rw [← h, ← mul_assoc, Complex.I_mul_I, neg_one_mul]

/-- For odd `l` the form `qˡ dq` has no square root on the punctured line, and so the perverse sheaf
of the pair has no generating section of its cohomology. -/
theorem not_isPerverseSheafOfPair_line (k : Type) [Field k] (h2 : (2 : k) ≠ 0) {l : ℕ} (hl : Odd l)
    (K : CochainComplex.Plus ((lineData l).intersection.Sheaf (ModuleCat.{0} k)))
    (s : (K.obj.homology (-((1 : ℕ) : ℤ))).presheaf.obj (.op ⊤))
    (hs : ∀ x, Function.Bijective fun a : k =>
      a • (K.obj.homology (-((1 : ℕ) : ℤ))).presheaf.germ ⊤ x (Opens.mem_top x) s) :
    ¬ FarTopology.SkeinFloer.IsPerverseSheafOfPair (lineData l) k K := by
  let H := isEmbeddedPair_rootOn (zeroOn puncturedLine) (continuousOn_pow l) (pow_ne_zero_of_mem l)
  let c := (chart (zeroOn puncturedLine) (linePair l).fst.spin
    (linePair l).snd.spin).toFamily.toChartFamily H
  have hc {q : Coord 1} (hq : q 0 ≠ 0) : (q, 0) ∈ (chart (zeroOn puncturedLine)
      (linePair l).fst.spin (linePair l).snd.spin).toChart.target :=
    (LZeroChart.mem_target_iff _).2 ⟨hq, Filter.Eventually.of_forall fun _ _ => rfl⟩
  let X : Opens (lineData l).intersection := ⟨{x | x.1.1 0 ∈ Complex.slitPlane},
    Complex.isOpen_slitPlane.preimage (by fun_prop)⟩
  let X' : Opens (lineData l).intersection := ⟨{x | -x.1.1 0 ∈ Complex.slitPlane},
    Complex.isOpen_slitPlane.preimage (by fun_prop)⟩
  have hν := isOrientingForm_line l (S := Complex.slitPlane) (r := fun q => q ^ (2⁻¹ : ℂ))
    (fun q hq => (continuousAt_cpow_const hq).continuousWithinAt)
    (fun q _ => Complex.cpow_nat_inv_pow q two_ne_zero) (X := X) fun x hx => hx
  have hν' := isOrientingForm_line l (S := {q | -q ∈ Complex.slitPlane})
    (r := fun q => Complex.I * (-q) ^ (2⁻¹ : ℂ))
    (fun q hq => (continuousAt_const.mul ((continuousAt_cpow_const hq).comp
      continuous_neg.continuousAt)).continuousWithinAt)
    (fun q _ => by
      rw [mul_pow, Complex.I_sq, neg_one_mul, neg_eq_iff_eq_neg]
      exact Complex.cpow_nat_inv_pow (-q) two_ne_zero)
    (X := X') fun x hx => hx
  have hclean (x : (lineData l).intersection) : IsCleanAt (lineData l) 1 x.1 :=
    isCleanAt_of_differential (m := 1) (a := 0) (fun q _ => differential_zeroOn q) _ _ x.2
  let pt : {q : ℂ // q ≠ 0} → c.crit := fun q => ⟨⟨((0 : Coord 0), fun _ => q.1), hc q.2⟩,
    funext fun j => by
      show fderiv ℂ (fun _ : Coord 0 × Coord 1 => (0 : ℂ)) _ _ = 0
      rw [fderiv_fun_const]
      rfl⟩
  have hpt : Continuous pt := by fun_prop
  have : PreconnectedSpace Complex.slitPlane := Subtype.preconnectedSpace
    (Complex.starConvex_one_slitPlane.isPathConnected
      Complex.one_mem_slitPlane).isConnected.isPreconnected
  have hI : Complex.I ∈ Complex.slitPlane := Or.inr (by simp)
  have hI' : -Complex.I ∈ Complex.slitPlane := Or.inr (by simp)
  exact FarTopology.SkeinFloer.not_isPerverseSheafOfPair_of_sign_change k (L := lineData l) (c := c)
    (e := splitFrame 1 0) (k := 1) (m := 0) (X := X) (X' := X') hν hν' (fun x _ => hclean x)
    (fun x _ => hclean x) h2
    (W := range fun q : Complex.slitPlane => pt ⟨q.1, Complex.slitPlane_ne_zero q.2⟩)
    (W' := range fun q : Complex.slitPlane => pt ⟨-q.1, neg_ne_zero.2
      (Complex.slitPlane_ne_zero q.2)⟩)
    (isPreconnected_range (hpt.comp (by fun_prop)))
    (isPreconnected_range (hpt.comp (by fun_prop)))
    (by rintro _ ⟨q, rfl⟩; exact q.2)
    (by
      rintro _ ⟨q, rfl⟩
      show - -q.1 ∈ Complex.slitPlane
      exact (neg_neg q.1).symm ▸ q.2)
    (p := pt ⟨Complex.I, Complex.I_ne_zero⟩) (q := pt ⟨-Complex.I, neg_ne_zero.2 Complex.I_ne_zero⟩)
    ⟨⟨⟨Complex.I, hI⟩, rfl⟩, ⟨⟨-Complex.I, hI'⟩, by simp⟩⟩
    ⟨⟨⟨-Complex.I, hI'⟩, rfl⟩, ⟨⟨Complex.I, hI⟩, rfl⟩⟩
    (congrArg (fun a => commonVolume 1 0 (a ^ l)) sqrt_I.1)
    ((congrArg (commonVolume 1 0) ((congrArg (· ^ l) ((congrArg (Complex.I * · ^ (2⁻¹ : ℂ))
      (neg_neg _)).trans sqrt_I.2)).trans (hl.neg_pow _))).trans (neg_smul _ _)) K s hs

end FurtherTheory.LagrangianFloer.Cotangent

end
