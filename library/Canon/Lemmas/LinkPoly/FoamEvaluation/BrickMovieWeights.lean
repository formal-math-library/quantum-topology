/-
The weights of stacks of steps at bricks.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickStepOddPart
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickStepTurns
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackHeights
import Canon.Lemmas.LinkPoly.FoamEvaluation.LevelParity

/-!
# The weights of stacks of steps

The sign and the powers of the differences of the variables in the evaluation of a closed coloured
foam are sums over the steps of which it is stacked.  Each step contributes what its heights round
the brick say.

* `GlFoam.Brick.HasExponents`: the exponents of a coloured foam between brick webs, with
  `GlFoam.Brick.HasExponents.stack` and `GlFoam.Brick.HasExponents.colourWeight_eq`.
* `GlFoam.Brick.HasWeights`: the matrix of a foam between brick webs on height families.
* `GlFoam.Brick.stepWeight`, `GlFoam.Brick.hasWeights_step`: the matrix of a step.
-/

namespace GlFoam

section Ends

variable {N : ℕ} {Γ₀ Γ₁ : PlaneWeb} {R : Type*} [CommRing R]

/-- The sum over the colourings of a foam that induce given colourings of the webs below and
above it. -/
noncomputable def FoamBetween.endsSum (F : FoamBetween Γ₀ Γ₁)
    (γ₀ : Fin Γ₀.numEdges → Finset (Fin N)) (γ₁ : Fin Γ₁.numEdges → Finset (Fin N))
    (f : Colouring N F.toFoam → R) : R :=
  ∑ c ∈ Finset.univ.filter (fun c => F.bottomPigments c = γ₀ ∧ F.topPigments c = γ₁), f c

/-- Without colourings with these ends the sum is zero. -/
theorem FoamBetween.endsSum_eq_zero (F : FoamBetween Γ₀ Γ₁) {γ₀ : Fin Γ₀.numEdges → Finset (Fin N)}
    {γ₁ : Fin Γ₁.numEdges → Finset (Fin N)} (f : Colouring N F.toFoam → R)
    (h : ∀ c : Colouring N F.toFoam, F.bottomPigments c = γ₀ → F.topPigments c ≠ γ₁) :
    F.endsSum γ₀ γ₁ f = 0 :=
  Finset.sum_eq_zero fun c hc =>
    absurd (Finset.mem_filter.1 hc).2.2 (h c (Finset.mem_filter.1 hc).2.1)

/-- If one colouring alone has these ends the sum is its term. -/
theorem FoamBetween.endsSum_eq (F : FoamBetween Γ₀ Γ₁) (f : Colouring N F.toFoam → R)
    (c : Colouring N F.toFoam) (h : ∀ c' : Colouring N F.toFoam,
      F.bottomPigments c' = F.bottomPigments c → F.topPigments c' = F.topPigments c → c' = c) :
    F.endsSum (F.bottomPigments c) (F.topPigments c) f = f c := by
  rw [endsSum, (Finset.ext fun c' => by simpa using ⟨fun e => h c' e.1 e.2, by rintro rfl; simp⟩ :
    Finset.univ.filter (fun c' => F.bottomPigments c' = F.bottomPigments c ∧
      F.topPigments c' = F.topPigments c) = {c}), Finset.sum_singleton]

end Ends

namespace Brick

open Finsupp (single)
open MvPolynomial (X)
open Triangulation FoamBetween

variable {N : ℕ} {H H' H'' : ℤ × ℤ →₀ ℤ}

/-- The product over the pairs of pigments of the differences of their variables to given
powers, with the sign of an exponent. -/
noncomputable def signedPower (s : ℤ) (q : Fin N → Fin N → ℤ) : RatFunInt N :=
  (-1) ^ s * ∏ x ∈ pigmentPairs N,
    algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N) (X x.1 - X x.2) ^ (-q x.1 x.2)

open Classical in
/-- The exponents of a coloured foam between brick webs, with the families `b` below and `a`
above. -/
structure HasExponents (F : FoamBetween (web H) (web H')) (c : Colouring N F.toFoam)
    (b a : Fin N → ℤ × ℤ →₀ ℤ) (s : ℤ) (q : Fin N → Fin N → ℤ) : Prop where
  sign : ∃ (η : Fin N → Fin F.numTriangles → ℤ) (r : Fin N → ℤ), (∀ j,
    c.IsLowerHeight j (η j) ∧
      (∀ e, η j (F.bottomSide e).1 = b j (lowerBrick H (segmentOf H e))) ∧
      ∀ e, η j (F.topSide e).1 = a j (lowerBrick H' (segmentOf H' e))) ∧
    (∀ i, 2 * r i = eulerChar F.vertex (c.monochrome i) + turning (a i) - turning (b i)) ∧
    s = ∑ i : Fin N, ((i : ℕ) + 1 : ℤ) * r i + ∑ x ∈ pigmentPairs N,
      (eulerChar F.vertex ((c.monochrome x.1).filter fun t => Odd (η x.2 t)) -
        (web H).eulerOf (Finset.univ.filter fun e => x.1 ∈ familyColouring H b e ∧
          Odd (b x.2 (lowerBrick H (segmentOf H e)))))
  pair : ∀ i j, 2 * q i j =
    eulerChar F.vertex (c.bichrome i j) + turning (a i - a j) - turning (b i - b j)

/-- The exponents of a stack are the sums of those of its parts. -/
theorem HasExponents.stack {F : FoamBetween (web H) (web H')} {G : FoamBetween (web H') (web H'')}
    {c : Colouring N (F.stack G).toFoam} {b m a : Fin N → ℤ × ℤ →₀ ℤ} {s s' : ℤ}
    {q q' : Fin N → Fin N → ℤ} (h : HasExponents F (F.lowerColouring G c) b m s q)
    (h' : HasExponents G (F.upperColouring G c) m a s' q')
    (hm : F.topPigments (F.lowerColouring G c) = familyColouring H' m) :
    HasExponents (F.stack G) c b a (s + s') (q + q') := by
  classical
  have hcol := F.isColouring_topPigments (F.lowerColouring G c)
  refine ⟨?_, fun i j => ?_⟩
  · obtain ⟨η, r, hη, hr, rfl⟩ := h.sign
    obtain ⟨θ, r', hθ, hr', rfl⟩ := h'.sign
    choose ζ hζ hb ht hodd using fun j => (hη j).1.exists_stack (hθ j).1 fun e => by
      rw [(hη j).2.2, (hθ j).2.1]
    refine ⟨ζ, r + r', fun j => ⟨hζ j, fun e => (hb j e).trans ((hη j).2.1 e),
      fun e => (ht j e).trans ((hθ j).2.2 e)⟩, fun i => ?_, ?_⟩
    · have := F.eulerChar_monochrome_stack G c i
      have h0 := hcol.eulerOf_monochrome i
      simp only [Pi.add_apply]
      rw [this, h0]
      linarith [hr i, hr' i]
    · simp only [hodd, Pi.add_apply, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, hm,
        (hη _).2.2]
      ring
  · have := F.eulerChar_bichrome_stack G c i j
    have h0 := PlaneWeb.eulerOf_bichrome hcol i j
    simp only [Pi.add_apply]
    rw [this, h0]
    linarith [h.pair i j, h'.pair i j]

/-- **Closing.**  The weight of a coloured foam without boundary. -/
theorem HasExponents.colourWeight_eq {F : FoamBetween (web 0) (web 0)} {c : Colouring N F.toFoam}
    {s : ℤ} {q : Fin N → Fin N → ℤ} (h : HasExponents F c 0 0 s q) :
    c.colourWeight = signedPower s q := by
  classical
  have hF : F.toFoam.IsClosed := by
    have : ∀ {Γ Γ' : PlaneWeb} (F : FoamBetween Γ Γ'), Γ = PlaneWeb.empty → Γ' = PlaneWeb.empty →
        F.toFoam.IsClosed := by
      rintro _ _ F rfl rfl
      exact F.isClosed_of_empty
    exact this F web_zero web_zero
  have hE : ∀ S, (web 0).eulerOf S = 0 := by
    have : ∀ {Γ : PlaneWeb}, Γ = PlaneWeb.empty → ∀ S, Γ.eulerOf S = 0 := by
      rintro _ rfl S
      have : S = ∅ := Finset.eq_empty_of_forall_notMem fun e => e.elim0
      simp [PlaneWeb.eulerOf, this]
    exact this web_zero
  obtain ⟨η, r, hη, hr, rfl⟩ := h.sign
  have hr' : ∀ i, eulerChar F.vertex (c.monochrome i) / 2 = r i := fun i => by
    have := hr i
    rw [add_sub_cancel_right] at this
    omega
  have hq : ∀ i j, eulerChar F.vertex (c.bichrome i j) / 2 = q i j := fun i j => by
    have := h.pair i j
    rw [add_sub_cancel_right] at this
    omega
  have hcount : (∑ x ∈ pigmentPairs N, eulerChar F.vertex
      ((c.monochrome x.1).filter fun t => Odd (η x.2 t))) % 2 =
        (∑ x ∈ pigmentPairs N, (c.positiveCircleCount x.1 x.2 : ℤ)) % 2 := by
    rw [Finset.sum_int_mod, Finset.sum_int_mod (f := fun x : Fin N × Fin N =>
      (c.positiveCircleCount x.1 x.2 : ℤ))]
    exact congrArg (· % 2) (Finset.sum_congr rfl fun x _ =>
      (hη x.2).1.eulerChar_odd_emod_two hF x.1)
  rw [Colouring.colourWeight, signedPower, div_eq_mul_inv, Colouring.sign]
  simp only [hE, sub_zero, hr']
  congr 1
  · rw [zpow_add₀ (neg_ne_zero.2 one_ne_zero), zpow_add₀ (neg_ne_zero.2 one_ne_zero)]
    congr 1
    rw [neg_one_zpow_eq_ite, neg_one_zpow_eq_ite]
    refine if_congr ?_ rfl rfl
    rw [Int.even_iff, Int.even_iff, hcount]
    rfl
  · rw [Colouring.denominator, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [hq, zpow_neg]

/-- Exponents add in products. -/
theorem signedPower_add (s s' : ℤ) (q q' : Fin N → Fin N → ℤ) :
    signedPower (s + s') (q + q') = signedPower s q * signedPower s' q' := by
  have : ∀ x ∈ pigmentPairs N, algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N)
      (X x.1 - X x.2) ^ (-(q + q') x.1 x.2) = algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N)
      (X x.1 - X x.2) ^ (-q x.1 x.2) * algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N)
      (X x.1 - X x.2) ^ (-q' x.1 x.2) := fun x hx => by
    rw [← zpow_add₀ (algebraMap_X_sub_X_ne_zero (Finset.mem_filter.1 hx).2.ne)]
    congr 1
    simp only [Pi.add_apply]
    ring
  rw [signedPower, signedPower, signedPower, zpow_add₀ (neg_ne_zero.2 one_ne_zero),
    Finset.prod_congr rfl this, Finset.prod_mul_distrib]
  ring

/-- A foam between brick webs has a matrix of weights: for families below and above, the sum over
the colourings with these ends of the decoration times the signed power of the exponents. -/
def HasWeights (F : FoamBetween (web H) (web H'))
    (W : Matrix (HeightFamily H N) (HeightFamily H' N) (RatFunInt N)) : Prop :=
  ∃ (s : Colouring N F.toFoam → ℤ) (q : Colouring N F.toFoam → Fin N → Fin N → ℤ),
    (∀ c (b : HeightFamily H N) (a : HeightFamily H' N),
      F.bottomPigments c = familyColouring H b.1 → F.topPigments c = familyColouring H' a.1 →
        HasExponents F c b.1 a.1 (s c) (q c)) ∧
    ∀ b a, W b a = F.endsSum (familyColouring H b.1) (familyColouring H' a.1) fun c =>
      algebraMap (MvPolynomial (Fin N) ℤ) _ (F.numerator c) * signedPower (s c) (q c)

/-- The height of a pigment changes by at most one across a segment. -/
theorem IsHeightFamily.natAbs_jump_le_one {h : Fin N → ℤ × ℤ →₀ ℤ} (hh : IsHeightFamily H h)
    (i : Fin N) (s : Segment) : (jump (h i) s).natAbs ≤ 1 := by
  rcases hh.2 i s with e | e
  · simp [e]
  · rw [e]
    rcases (jump H s).sign_trichotomy with e | e | e <;> simp [e]

/-- The exponent of the sign of a step: that of half the Euler characteristics of the surfaces of
the pigments, weighted by their numbers, and that of the positive circles. -/
noncomputable def stepSign (p : ℤ × ℤ) (b a : Fin N → ℤ × ℤ →₀ ℤ) : ℤ :=
  ∑ i : Fin N, ((i : ℕ) + 1 : ℤ) * stepTurn p (b i) (a i) +
    ∑ x ∈ pigmentPairs N, oddStepEuler p (b x.1) (b x.2) (a x.1) (a x.2)

/-- **The exponents of a coloured step.** -/
theorem hasExponents_step {p : ℤ × ℤ} {m : ℕ} {P : Fin 6 → ℝ × ℝ} {ε : ℤ}
    (h : IsPolygonStep (web H) (web H') m P (hexCentre p))
    (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ) {b : HeightFamily H N} {a : HeightFamily H' N}
    (hε : (P = hexPoint p ∧ ε = 1) ∨ (P = hexPoint p ∘ Fin.rev ∧ ε = -1))
    (hH : H' = H + single p (ε * m)) {c : Colouring N h.foam}
    (hb : (FoamBetween.polygonStep h D).bottomPigments c = familyColouring H b.1)
    (ha : (FoamBetween.polygonStep h D).topPigments c = familyColouring H' a.1) :
    HasExponents (FoamBetween.polygonStep h D) c b.1 a.1 (stepSign p b.1 a.1)
      fun i j => stepTurn p (b.1 i - b.1 j) (a.1 i - a.1 j) := by
  classical
  have hP : ∀ g u v, (web (g + single p ε)).netFlow u v =
      (web g).netFlow u v + polygonTurns P u v := fun g u v => by
    rcases hε with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [(netFlow_add_single g p u v).1, (netFlow_add_single g p u v).2]
  have hε₀ : ε ≠ 0 := by rcases hε with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have hrev : P = hexPoint p ∨ P = hexPoint p ∘ Fin.rev := hε.imp And.left And.left
  obtain ⟨-, hx⟩ := step_moved h D hP hε₀ b a c hb ha
  have hoff : ∀ x q, q ≠ p → a.1 x q = b.1 x q := fun x q hq => by
    rw [hx x]
    simp [hq.symm]
  have hp : ∀ x, a.1 x p = b.1 x p ∨ a.1 x p = b.1 x p + ε := fun x => by
    have := congrArg (fun g : ℤ × ℤ →₀ ℤ => g p) (hx x)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
    split_ifs at this <;> omega
  have hε₁ : ε = 1 ∨ ε = -1 := hε.imp And.right And.right
  choose η hη hbot htop hodd using exists_heights_step h D hε hH hb ha
  refine ⟨⟨η, fun i => stepTurn p (b.1 i) (a.1 i), fun j => ⟨hη j, hbot j, htop j⟩, fun i => ?_,
    ?_⟩, fun i j => ?_⟩
  · refine (two_mul_stepTurn (hoff i) ?_ (fun k => ?_) fun k => ?_).trans
      (congrArg (· + turning (a.1 i) - turning (b.1 i))
        (eulerChar_monochrome_step h D hP hε₀ b a hrev c hb ha i).symm)
    · rcases hp i with e | e <;> omega
    · rw [← natAbs_jump_hexSide]
      exact b.2.natAbs_jump_le_one i _
    · rw [← natAbs_jump_hexSide]
      exact a.2.natAbs_jump_le_one i _
  · rw [stepSign]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hodd, hb]
    simp only [hbot, add_sub_cancel_left]
  · refine (two_mul_stepTurn (p := p) (fun q hq => ?_) ?_ (fun k => ?_) fun k => ?_).trans
      (congrArg (· + turning (a.1 i - a.1 j) - turning (b.1 i - b.1 j))
        (Eq.trans ?_ (eulerChar_step h D hP hε₀ b a hrev c hb ha i j).symm))
    · simp [hoff _ _ hq]
    · simp only [Finsupp.sub_apply]
      rcases hp i with e | e <;> rcases hp j with e' | e' <;> omega
    · rw [← natAbs_jump_hexSide]
      exact b.2.natAbs_jump_sub_le i j _
    · rw [← natAbs_jump_hexSide]
      exact a.2.natAbs_jump_sub_le i j _
    · rw [stepEuler]
      refine if_congr ?_ rfl rfl
      simp only [Finsupp.sub_apply]
      rcases hp i with e | e <;> rcases hp j with e' | e' <;> constructor <;> intro h' <;> omega

/-- The weight of a step without its decoration. -/
noncomputable def stepWeight (p : ℤ × ℤ) (b a : Fin N → ℤ × ℤ →₀ ℤ) : RatFunInt N :=
  signedPower (stepSign p b a) fun i j => stepTurn p (b i - b j) (a i - a j)

open Classical in
/-- **The matrix of a step**: at families that differ by `ε` at the brick the decoration at the
moved pigments times the weight. -/
theorem hasWeights_step {p : ℤ × ℤ} {m : ℕ} {P : Fin 6 → ℝ × ℝ} {ε : ℤ}
    (h : IsPolygonStep (web H) (web H') m P (hexCentre p))
    (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ)
    (hε : (P = hexPoint p ∧ ε = 1) ∨ (P = hexPoint p ∘ Fin.rev ∧ ε = -1))
    (hH : H' = H + single p (ε * m)) :
    HasWeights (N := N) (FoamBetween.polygonStep h D) fun b a =>
      if ∀ x, a.1 x = b.1 x + single p (if a.1 x p ≠ b.1 x p then ε else 0) then
        algebraMap (MvPolynomial (Fin N) ℤ) _ (stepNumerator p b.1 a.1 D) * stepWeight p b.1 a.1
      else 0 := by
  have hP : ∀ g u v, (web (g + single p ε)).netFlow u v =
      (web g).netFlow u v + polygonTurns P u v := fun g u v => by
    rcases hε with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [(netFlow_add_single g p u v).1, (netFlow_add_single g p u v).2]
  have hε₀ : ε ≠ 0 := by rcases hε with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have hnum : ∀ S (hc : S.card = m) (b a : Fin N → ℤ × ℤ →₀ ℤ),
      S = Finset.univ.filter (fun x => a x p ≠ b x p) →
        MvPolynomial.rename (S.orderEmbOfFin hc) D.1 = stepNumerator p b a D := by
    intro S hc b a e
    subst e
    rw [stepNumerator, dif_pos hc]
  subst hH
  set F := FoamBetween.polygonStep h D
  choose bf hbf using fun c : Colouring N F.toFoam =>
    exists_familyColouring_eq (F.isColouring_bottomPigments c)
  choose tf htf using fun c : Colouring N F.toFoam =>
    exists_familyColouring_eq (F.isColouring_topPigments c)
  have hends : ∀ c (b : HeightFamily H N) (a : HeightFamily (H + single p (ε * m)) N),
      F.bottomPigments c = familyColouring H b.1 → F.topPigments c = familyColouring _ a.1 →
        bf c = b ∧ tf c = a := fun c b a hb ha =>
    ⟨familyColouring_injective ((hbf c).trans hb), familyColouring_injective ((htf c).trans ha)⟩
  refine ⟨fun c => stepSign p (bf c).1 (tf c).1, fun c i j => stepTurn p
    ((bf c).1 i - (bf c).1 j) ((tf c).1 i - (tf c).1 j), fun c b a hb ha => ?_, fun b a => ?_⟩
  · obtain ⟨rfl, rfl⟩ := hends c b a hb ha
    exact hasExponents_step h D hε rfl hb ha
  · beta_reduce
    split_ifs with hx
    · obtain ⟨c, hb, ha, -⟩ := exists_step h D hP b a (card_moved hε₀ b a hx) hx
      obtain ⟨hbc, hac⟩ := hends c b a hb ha
      rw [← hb, ← ha]
      refine (Eq.trans (F.endsSum_eq _ c fun c' hb' ha' => h.colouring_ext D hb' ha') ?_).symm
      rw [hbc, hac, h.numerator_polygonStep D c,
        hnum _ _ b.1 a.1 (step_moved h D hP hε₀ b a c hb ha).1]
      rfl
    · refine (F.endsSum_eq_zero _ fun c hb ha => hx ?_).symm
      exact (step_moved h D hP hε₀ b a c hb ha).2

end Brick

end GlFoam
