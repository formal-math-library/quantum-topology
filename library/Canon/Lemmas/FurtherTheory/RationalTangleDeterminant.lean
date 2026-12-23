/-
The determinant of a closed rational tangle.
-/
import Canon.LinkPoly.Determinant
import Canon.Lemmas.Diagram.RationalTangleJones
import Mathlib.Analysis.Complex.Norm

/-!
# The determinant of the numerator closure of a rational tangle

At `t ^ (1 / 2) = -i` a circle has the value zero, so only the states with one circle count.  Then
the state sums of the two closures of a rational tangle of fraction `x / y` are `u * x` and
`-i * u * y` for a complex number `u` of norm one, and the determinant of the numerator closure
is `|x|`.

## Main results

* `FurtherTheory.hasNegISums_rationalAux`
* `FurtherTheory.determinant_numerator_rationalTangle`
-/

open Diagram Diagram.RationalJones Complex
open Sum (inl inr)

namespace FurtherTheory

/-- The state sum of a closure of a tangle diagram at `t ^ (1 / 2) = -i`: the states with one
circle, weighted by `(-i) ^ b` for `b` smoothings of the kind `true`. -/
noncomputable def negISum (T : TangleB.PD 2 2) (b : Bool) : ℂ :=
  ∑ s : Fin T.numCrossings → Bool, (∏ c, if s c then -I else 1) * 0 ^ (circles T s b - 1)

/-- The sums of the two closures of `T` are those of the fraction `x / y`. -/
def HasNegISums (T : TangleB.PD 2 2) (x y : ℤ) : Prop :=
  ∃ u : ℂ, ‖u‖ = 1 ∧ negISum T true = u * x ∧ negISum T false = -I * u * y

/-- The sums of one crossing more, from those before. -/
theorem negISum_addCrossing (T : TangleB.PD 2 2) {κ : ZMod 4 → ZMod 4}
    {hκ : ∀ i, κ (κ i) = i} {hκ' : ∀ i, κ i ≠ i} {b₁ b₂ : Fin 2 ⊕ Fin 2} {i₁ i₂ : ZMod 4}
    (hb : b₁ ≠ b₂) (hi : i₁ ≠ i₂) (hκi : κ i₁ ≠ i₂) {pos : Bool} {hP} (h : Bool)
    (hloc : ∀ γ b, IsLocalContraction κ b₁ b₂ i₁ i₂ γ b (nextClosing h γ b) (extraCircles h γ b))
    (b : Bool) :
    negISum (addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP) b =
      0 ^ extraCircles h (pos == false) b * negISum T (nextClosing h (pos == false) b) +
        -I * 0 ^ extraCircles h (pos == true) b * negISum T (nextClosing h (pos == true) b) := by
  have hterm : ∀ β (s : Fin T.numCrossings → Bool),
      (∏ c, if Fin.snoc (α := fun _ => Bool) s β c then -I else 1) *
          0 ^ (circles (addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP) (Fin.snoc s β) b - 1) =
        (if β then -I else 1) * 0 ^ extraCircles h (pos == β) b *
          ((∏ c, if s c then -I else 1) *
            0 ^ (circles T s (nextClosing h (pos == β) b) - 1)) := by
    intro β s
    rw [Fin.prod_univ_castSucc, circles_addCrossing T hκ hκ' hb hi hκi s β b _ _ (hloc _ _),
      Nat.sub_add_comm (one_le_circles T s _), pow_add]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    ring
  unfold negISum
  refine ((Fin.snocEquiv fun _ : Fin (T.numCrossings + 1) => Bool).sum_comp _).symm.trans ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Finset.mul_sum, Finset.mul_sum, add_comm]
  congr 1 <;> refine Finset.sum_congr rfl fun s _ => (hterm _ s).trans ?_ <;> simp

/-- A horizontal twist adds the denominator to the numerator. -/
theorem HasNegISums.hTwist {T : TangleB.PD 2 2} {x y : ℤ} (h : HasNegISums T x y) (pos : Bool) :
    HasNegISums (hTwist pos T) (x + (if pos then 1 else -1) * y) y := by
  obtain ⟨u, hu, hN, hD⟩ := h
  have key : ∀ b, negISum (Diagram.hTwist pos T) b = _ := fun b =>
    negISum_addCrossing T (by decide) (by decide) (by decide) true
      (fun γ b => (isLocalContraction_twist γ b).1) b
  refine ⟨(if pos then -I else 1) * u, ?_, (key true).trans ?_, (key false).trans ?_⟩
  · cases pos <;> simp [hu]
  all_goals
    cases pos <;>
      simp [nextClosing, extraCircles, hN, hD] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring

/-- A vertical twist adds the numerator to the denominator. -/
theorem HasNegISums.vTwist {T : TangleB.PD 2 2} {x y : ℤ} (h : HasNegISums T x y) (pos : Bool) :
    HasNegISums (vTwist pos T) x (y + (if pos then 1 else -1) * x) := by
  obtain ⟨u, hu, hN, hD⟩ := h
  have key : ∀ b, negISum (Diagram.vTwist pos T) b = _ := fun b =>
    negISum_addCrossing T (by decide) (by decide) (by decide) false
      (fun γ b => (isLocalContraction_twist γ b).2) b
  refine ⟨(if pos then 1 else -I) * u, ?_, (key true).trans ?_, (key false).trans ?_⟩
  · cases pos <;> simp [hu]
  all_goals
    cases pos <;>
      simp [nextClosing, extraCircles, hN, hD] <;>
      ring_nf <;> simp [Complex.I_sq]

/-- A band of twists. -/
theorem HasNegISums.iterate {T : TangleB.PD 2 2} {x y : ℤ} (h : HasNegISums T x y) (pos : Bool) :
    ∀ m : ℕ,
    HasNegISums ((Diagram.hTwist pos)^[m] T) (x + (if pos then 1 else -1) * m * y) y ∧
      HasNegISums ((Diagram.vTwist pos)^[m] T) x (y + (if pos then 1 else -1) * m * x)
  | 0 => by simpa using h
  | m + 1 => by
    obtain ⟨h₁, h₂⟩ := h.iterate pos m
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨?_, ?_⟩
    · convert h₁.hTwist pos using 1
      push_cast; ring
    · convert h₂.vTwist pos using 1
      push_cast; ring

/-- The length of a band with its sign. -/
theorem sign_mul_natAbs (a : ℤ) :
    (if decide (0 < a) then 1 else -1) * (a.natAbs : ℤ) = a := by
  by_cases ha : 0 < a
  · simp [ha, abs_of_pos ha]
  · simp [ha, abs_of_nonpos (not_lt.1 ha)]

/-- The sums of the two closures of the tangle without crossings of the arcs `NW`-`SW`, `NE`-`SE`,
and of that of the arcs `NW`-`NE`, `SW`-`SE`. -/
theorem hasNegISums_nil : HasNegISums inftyTangle 1 0 ∧ HasNegISums zeroTangle 0 1 := by
  have circ : ∀ (T : TangleB.PD 2 2) (s : Fin T.numCrossings → Bool) (b : Bool) (c : ℕ)
      (f : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → Fin c)
      (g : Fin c → (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)),
      T.loops = 0 → (∀ i, f (g i) = i) → (∀ h, f (T.edge h) = f h) →
      (∀ h, f (Sum.map (smoothAt T.oddOver s) (closePair b) h) = f h) →
      (∀ h, g (f h) ∈ reach T.edge (Sum.map (smoothAt T.oddOver s) (closePair b)) 2 h) →
      circles T s b = c := fun T s b c f g hl h₁ h₂ h₃ h₄ => by
    rw [circles, hl, add_zero]; exact numCircles_eq_of_labels _ _ f g 2 h₁ h₂ h₃ h₄
  have key : ∀ (T : TangleB.PD 2 2), T.numCrossings = 0 → ∀ b c,
      (∀ s, circles T s b = c) → negISum T b = 0 ^ (c - 1) := by
    intro T h0 b c hc
    have : IsEmpty (Fin T.numCrossings) := by rw [h0]; infer_instance
    simp [negISum, hc]
  constructor
  · have ht : negISum inftyTangle true = 1 := by
      rw [key _ rfl true 1 fun s => circ inftyTangle s true 1 (fun _ => 0) (fun _ => inr endNW) rfl
        (by decide) (by decide) (by revert s; decide) (by revert s; decide)]
      simp
    have hf : negISum inftyTangle false = 0 := by
      rw [key _ rfl false 2 fun s => circ inftyTangle s false 2
        (Sum.elim (fun d => d.1.elim0) (Sum.elim id id)) (fun i => inr (inr i)) rfl (by decide)
        (by decide) (by revert s; decide) (by revert s; decide)]
      simp
    exact ⟨1, norm_one, by simp [ht], by simp [hf]⟩
  · have ht : negISum zeroTangle true = 0 := by
      rw [key _ rfl true 2 fun s => circ zeroTangle s true 2
        (Sum.elim (fun d => d.1.elim0) (Sum.elim (fun _ => 0) fun _ => 1))
        (fun i => inr (if i = 0 then endSW else endNW)) rfl (by decide) (by decide)
        (by revert s; decide) (by revert s; decide)]
      simp
    have hf : negISum zeroTangle false = 1 := by
      rw [key _ rfl false 1 fun s => circ zeroTangle s false 1 (fun _ => 0) (fun _ => inr endNW) rfl
        (by decide) (by decide) (by revert s; decide) (by revert s; decide)]
      simp
    exact ⟨I, norm_I, by simp [ht], by simp [hf]⟩

/-- The closures of a rational tangle have the sums of its fraction. -/
theorem hasNegISums_rationalAux : ∀ (b : Bool) (l : List ℤ),
    HasNegISums (rationalAux b l) (auxFraction b l).1 (auxFraction b l).2
  | true, [] => by simpa [rationalAux, auxFraction, fraction] using hasNegISums_nil.1
  | false, [] => by simpa [rationalAux, auxFraction, fraction] using hasNegISums_nil.2
  | true, a :: l => by
    have h := ((hasNegISums_rationalAux false l).iterate (decide (0 < a)) a.natAbs).1
    simp only [rationalAux, auxFraction, fraction, Prod.swap] at h ⊢
    rw [sign_mul_natAbs] at h
    rwa [add_comm (a * _)]
  | false, a :: l => by
    have h := ((hasNegISums_rationalAux true l).iterate (decide (0 < a)) a.natAbs).2
    simp only [rationalAux, auxFraction, fraction, Prod.swap] at h ⊢
    rw [sign_mul_natAbs] at h
    rwa [add_comm (a * _)]

/-- The determinant of the numerator closure of a rational tangle of fraction `x / y`, with
`x, y ≠ 0`, is `|x|`. -/
theorem determinant_numerator_rationalTangle {l : List ℤ} (hx : (fraction l).1 ≠ 0)
    (hy : (fraction l).2 ≠ 0) (o : (numerator (rationalTangle l)).Orientation) :
    LinkPoly.determinant (numerator (rationalTangle l)) o = |((fraction l).1 : ℝ)| := by
  obtain ⟨g, hg⟩ : ∃ g : Fin 2 ⊕ Fin 2 → Fin (rationalTangle l).numCrossings × ZMod 4,
      ∀ e, (rationalTangle l).edge (inr e) = inl (g e) := by
    have h : ∀ e, ∃ d, (rationalTangle l).edge (inr e) = inl d := fun e => by
      rcases hz : (rationalTangle l).edge (inr e) with d | e'
      · exact ⟨d, rfl⟩
      · rcases (rationalAux_arcs true l).2 e e' hz with ⟨-, h⟩ | ⟨-, h⟩
        exacts [absurd h hx, absurd h hy]
    choose g hg using h
    exact ⟨g, hg⟩
  have hcirc : ∀ s : (numerator (rationalTangle l)).State,
      (numerator (rationalTangle l)).numCircles s = circles (rationalTangle l) s true :=
    fun s => (PD.numCircles_eq _ s).trans (congrArg₂ (· + ·)
      (numCircles_closed (rationalTangle l).edge (numerator (rationalTangle l)).edge
        ((numerator (rationalTangle l)).smooth s) g hg (numerator_edge g hg)).symm
      ((loops_numerator_rationalTangle hx hy).trans (rationalAux_arcs true l).1.symm))
  obtain ⟨u, hu, hN, -⟩ := hasNegISums_rationalAux true l
  let z : ℂˣ := Units.mk0 (-I) (neg_ne_zero.2 I_ne_zero)
  have hzero : -(z : ℂ) - ((z⁻¹ : ℂˣ) : ℂ) = 0 := by simp [z, Complex.inv_I]
  have hv : LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z
      (LinkPoly.jones (numerator (rationalTangle l)) o) =
      LinkPoly.jonesAt z (numerator (rationalTangle l)) o := by
    simp [LinkPoly.jones, LinkPoly.jonesAt, mul_comm]
  have hsum : ∑ s : (numerator (rationalTangle l)).State,
      (z : ℂ) ^ (Finset.univ.filter fun c => s c = true).card *
        (-(z : ℂ) - ((z⁻¹ : ℂˣ) : ℂ)) ^ ((numerator (rationalTangle l)).numCircles s - 1) =
      negISum (rationalAux true l) true := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hzero, hcirc]
    refine congrArg₂ (· * ·) ?_ rfl
    exact (by
      intro m t
      simp [Finset.prod_ite, z] : ∀ {m : ℕ} (t : Fin m → Bool),
        (z : ℂ) ^ (Finset.univ.filter fun c => t c = true).card =
          ∏ c, if t c then -I else 1) s
  show ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z
    (LinkPoly.jones (numerator (rationalTangle l)) o)‖ = _
  rw [hv, LinkPoly.jonesAt, hsum, hN]
  simp [z, hu, auxFraction]

end FurtherTheory
