/-
The number of solutions on the double of a half is not zero for some numbers of letters.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.BlockLoops
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.BlockSums
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.ChainFormula
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.DoubleNet

/-!
# Numbers of solutions on the double of a half

The number of solutions on a net of parts with words in its necks is a sum of products of sums over
the words next to one part.  For the double of a half `P` with middle parts between the ends, the
sums of the half do not vanish if `P` has no other ends.  If the numbers of the middle parts which
are closed up are not zero, then neither is the number of the double for some numbers of letters.

## Main results

* `FurtherProofs.PropertyP.wordSum_eq_blockSum`: the number as a sum of products.
* `FurtherProofs.PropertyP.exists_wordSum_ne_zero`: the double.
-/

open scoped NNReal Manifold
open Function

namespace FurtherProofs.PropertyP

section Words

variable {ϑ K ι R : Type} [Fintype ι] [Fintype R] {N : ι → Type} {E : R → Type}
  [∀ r, Fintype (E r)] {η : (Σ r, E r) ≃ ι × ℤˣ}
  {p : ∀ r, MixedPiece ϑ (fun e : E r => N (η ⟨r, e⟩).1) K} {a : ∀ i, NetPiece ϑ (N i) ℤˣ K}

/-- The solutions with trivial limits on the torus ends. -/
abbrev MixedPiece.Trivial {E : Type} {N : E → Type} (p : MixedPiece ϑ N K) : Type :=
  {y : p.solutions // HasTrivialEnds p.half.toPiece.frame pairTwist p.half.time (p.value y).1}

open scoped Classical in
/-- If each word in a neck is cut at the critical point `o` and the signs are products over the
parts, then the number of solutions on the net is a sum of products over the parts. -/
theorem wordSum_eq_blockSum [DecidableEq ι] {o : K} {next : K → K}
    (hC : ∀ i z, (a i).point z (-1) = next ((a i).point z 1))
    (ho : ∀ i z, ∃! n : Fin 4, next^[n] ((a i).point z 1) = o)
    {S : (∀ r, (p r).solutions) → (∀ i, List (a i).solutions) → ℤ} {κ : ℂ}
    {g : ∀ r, (p r).solutions → (∀ e, List (a (η ⟨r, e⟩).1).solutions) → ℂ}
    (hS : ∀ (y : ∀ r, (p r).solutions) (u : ∀ j : ι × ℤˣ, List (a j.1).solutions),
      (∀ r e, IsWalk (fun z => (a (η ⟨r, e⟩).1).point z 1) (fun z => (a (η ⟨r, e⟩).1).point z (-1))
        (if (η ⟨r, e⟩).2 = 1 then (p r).point (y r) e else o) (u (η ⟨r, e⟩))
        (if (η ⟨r, e⟩).2 = 1 then o else (p r).point (y r) e)) →
      S y (fun i => u (i, 1) ++ u (i, -1)) = κ * ∏ r, g r (y r) fun e => u (η ⟨r, e⟩))
    {m : ι → ℕ} (hm : ∀ i, 3 ≤ m i) :
    (wordSum η p a S m : ℂ) = κ * ∑ b : ι → Fin 4, ∏ r,
      blockSum (fun e c => (a (η ⟨r, e⟩).1).point c 1) (fun e c => (a (η ⟨r, e⟩).1).point c (-1))
      (fun e => (η ⟨r, e⟩).2) o (fun y : (p r).Trivial => (p r).point y.1) (fun y => g r y.1)
        fun e => if (η ⟨r, e⟩).2 = 1 then (b (η ⟨r, e⟩).1 : ℕ)
          else m (η ⟨r, e⟩).1 - b (η ⟨r, e⟩).1 := by
  obtain rfl : ‹DecidableEq ι› = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  rw [← sum_words_eq_blockSum (start := fun i c => (a i).point c 1) (η := η)
    (stop := fun i c => (a i).point c (-1)) hC ho (S := fun y w => (S (fun r => (y r).1) w : ℂ))
    (fun y u hu => hS (fun r => (y r).1) u hu) hm]
  rw [wordSum, Finset.sum_subtype (p := fun y : ∀ r, (p r).solutions => ∀ r,
    HasTrivialEnds (p r).half.toPiece.frame pairTwist (p r).half.time ((p r).value (y r)).1)
    _ (fun y => by simp), Int.cast_sum]
  refine Fintype.sum_equiv (Equiv.subtypePiEquivPi (p := fun r (y : (p r).solutions) =>
    HasTrivialEnds (p r).half.toPiece.frame pairTwist (p r).half.time ((p r).value y).1)) _ _
      fun y => ?_
  push_cast
  exact Finset.sum_congr rfl fun z _ => if_congr Iff.rfl rfl rfl

end Words

section Double

variable {ϑ K L : Type} [Fintype L] {N : L → Type}
  {P : MixedPiece ϑ N K} {M M' : ∀ l, MixedPiece ϑ (fun _ : Bool => N l) K}
  {a : ∀ l, NetPiece ϑ (N l) ℤˣ K}
  {S : (∀ r, (doublePiece P M r).solutions) → (∀ i : L × Bool, List (a i.1).solutions) → ℤ}
  {S' : ∀ l, (∀ b : Bool, (cond b (M l) (M' l)).solutions) →
    (Bool → List (a l).solutions) → ℤ} {k₀ : K}

open scoped Classical in
/-- The sum of the signs `g` over the solutions on `P` with trivial limits on the torus ends and
over words of lengths `m e` between its ends and the critical point `k₀`. -/
private noncomputable def endSum {E : Type} [Fintype E] {N : E → Type}
    (P : MixedPiece ϑ N K) (a : ∀ e, NetPiece ϑ (N e) ℤˣ K) (σ : ℤˣ) (k₀ : K)
    (g : P.solutions → (∀ e, List (a e).solutions) → ℤˣ) (m : E → ℕ) : ℂ :=
  blockSum (fun e c => (a e).point c 1) (fun e c => (a e).point c (-1)) (fun _ => σ) k₀
    (fun y : P.Trivial => P.point y.1) (fun y w => ((g y.1 w : ℤ) : ℂ)) m

section

variable {κ : ℤˣ} {κ' : L → ℤˣ} {g : P.solutions → (∀ l, List (a l).solutions) → ℤˣ}
  {h : ∀ l, (M l).solutions → (Bool → List (a l).solutions) → ℤˣ}
  {h' : ∀ l, (M' l).solutions → (Bool → List (a l).solutions) → ℤˣ}
  (hS : IsBlockSign S S' k₀ κ κ' g h h')
  {next : K → K} (hC : ∀ l z, (a l).point z (-1) = next ((a l).point z 1))
  (ho : ∀ l z, ∃! n : Fin 4, next^[n] ((a l).point z 1) = k₀)

include hS hC ho

open scoped Classical in
/-- The number of solutions on the double as a sum of products. -/
private theorem IsBlockSign.wordSum_double_eq [DecidableEq L] {m : L × Bool → ℕ}
    (hm : ∀ i, 3 ≤ m i) :
    (wordSum (doubleJoint L) (doublePiece P M) (fun i => a i.1) S m : ℂ) =
      ((κ : ℤ) : ℂ) * ∑ b : L → Fin 4, ∑ c : L → Fin 4,
        endSum P a 1 k₀ g (fun l => b l) * endSum P a 1 k₀ g (fun l => c l) *
          ∏ l, endSum (M l) (fun _ => a l) (-1) k₀ (h l)
            fun i => cond i (m (l, true) - c l) (m (l, false) - b l) := by
  rw [wordSum_eq_blockSum (η := doubleJoint L) (p := doublePiece P M)
    (a := fun i : L × Bool => a i.1) (fun i => hC i.1) (fun i => ho i.1) (κ := ((κ : ℤ) : ℂ))
    (g := fun r => match r with
      | .inl _ => fun y w => ((g y w : ℤ) : ℂ)
      | .inr l => fun y w => ((h l y w : ℤ) : ℂ)) (fun y w hw => ?_) hm]
  · let e : (L × Bool → Fin 4) ≃ (L → Fin 4) × (L → Fin 4) :=
      { toFun := fun b => (fun l => b (l, false), fun l => b (l, true))
        invFun := fun b i => cond i.2 (b.2 i.1) (b.1 i.1)
        left_inv := fun b => funext fun ⟨l, i⟩ => by cases i <;> rfl
        right_inv := fun b => rfl }
    rw [← Fintype.sum_prod_type']
    refine congrArg (((κ : ℤ) : ℂ) * ·) (Fintype.sum_equiv e _ _ fun b => ?_)
    rw [Fintype.prod_sum_type, Fintype.prod_bool, mul_comm (blockSum _ _ _ _ _ _ _)]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) (Finset.prod_congr rfl fun l _ => ?_)
    · exact congrArg (blockSum _ _ _ _ _ _) (funext fun l => if_pos rfl)
    · exact congrArg (blockSum _ _ _ _ _ _) (funext fun l => if_pos rfl)
    · refine congrArg (blockSum _ _ _ _ _ _) (funext fun i => ?_)
      cases i <;> rfl
  · rw [hS.double_eq y w hw]
    push_cast
    rw [Fintype.prod_sum_type, Fintype.prod_bool]
    refine congrArg (((κ : ℤ) : ℂ) * ·) (congrArg (· * _) (mul_comm _ _))

open scoped Classical in
/-- The number of solutions on a middle part which is closed up as a sum of products. -/
private theorem IsBlockSign.wordSum_pair_eq (l : L) {i j : ℕ} (hi : 3 ≤ i) (hj : 3 ≤ j) :
    (wordSum pairJoint (fun b => cond b (M l) (M' l)) (fun _ => a l) (S' l)
      (fun b => cond b j i) : ℂ) =
      ∑ b : Fin 4, ∑ c : Fin 4, ((κ' l : ℤ) : ℂ) *
        endSum (M' l) (fun _ => a l) 1 k₀ (h' l) (fun e => cond e c b) *
          endSum (M l) (fun _ => a l) (-1) k₀ (h l) (fun e => cond e (j - c) (i - b)) := by
  let G : ∀ b : Bool, (cond b (M l) (M' l)).solutions → (Bool → List (a l).solutions) → ℂ
    | false => fun y w => ((h' l y w : ℤ) : ℂ)
    | true => fun y w => ((h l y w : ℤ) : ℂ)
  rw [wordSum_eq_blockSum (η := pairJoint) (p := fun b : Bool => cond b (M l) (M' l))
    (a := fun _ : Bool => a l) (fun _ => hC l) (fun _ => ho l) (κ := ((κ' l : ℤ) : ℂ))
    (g := G) (fun y w hw => ?_) (fun b => by cases b <;> assumption)]
  · rw [Finset.mul_sum, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Equiv.boolArrowEquivProd (Fin 4)) _ _ fun b => ?_
    rw [Fintype.prod_bool, mul_comm (blockSum _ _ _ _ _ _ _), ← mul_assoc]
    refine congrArg₂ (· * ·) (congrArg (((κ' l : ℤ) : ℂ) * ·) ?_) ?_
    · refine congrArg (blockSum _ _ _ _ _ _) (funext fun i => ?_)
      cases i <;> rfl
    · refine congrArg (blockSum _ _ _ _ _ _) (funext fun i => ?_)
      cases i <;> rfl
  · rw [hS.pair_eq l y w fun r e => ?_]
    · push_cast
      rw [Fintype.prod_bool]
      exact congrArg (((κ' l : ℤ) : ℂ) * ·) (mul_comm _ _)
    · have h1 := hw r e
      cases r
      · exact h1
      · exact h1

open scoped Classical in
omit ho in
/-- Four more letters at an end of a middle part multiply its sums by a constant, since this is
true for the middle part which is closed up. -/
private theorem IsBlockSign.exists_endSum_add_four (ho' : next^[4] k₀ = k₀) (l : L) {m : Bool → ℕ}
    (hm : endSum (M' l) (fun _ => a l) 1 k₀ (h' l) m ≠ 0) :
    ∃ χ : ℂ, ∀ i j, endSum (M l) (fun _ => a l) (-1) k₀ (h l) (fun e => cond e j (i + 4)) =
      χ * endSum (M l) (fun _ => a l) (-1) k₀ (h l) fun e => cond e j i := by
  obtain ⟨y', -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  obtain ⟨z, -, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  have h3 := by_contra fun h => h2 (if_neg h)
  set u' : Bool → List (a l).solutions := fun e => List.ofFn (z e)
  have h0 : ¬ (-1 : ℤˣ) = 1 := by decide
  refine ⟨_, fun i j => Eq.trans (congrArg (blockSum _ _ _ _ _ _) (funext fun e => ?_))
    (blockSum_update_add_four (e₀ := false) (hC l) ho' rfl (χ := fun c =>
      (((h' l y'.1 (update u' false (u' false ++ c)) * h' l y'.1 u' : ℤˣ) : ℤ) : ℂ))
        (fun y c u hc _ hu => ?_) fun e => cond e j i)⟩
  · cases e <;> rfl
  · let v : ∀ b : Bool, (cond b (M l) (M' l)).solutions
      | false => y'.1
      | true => y.1
    have h4 := hS.pair_eq l v (fun x => if x.2 = 1 then update u' false (u' false ++ c) x.1
      else u x.1) fun r e => ?_
    · have h5 := hS.pair_eq l v (fun x => if x.2 = 1 then u' x.1
        else update u false (c ++ u false) x.1) fun r e => ?_
      · have h6 : (fun b => (if ((b, 1) : Bool × ℤˣ).2 = 1 then
            update u' false (u' false ++ c) b else u b) ++ if ((b, -1) : Bool × ℤˣ).2 = 1 then
            update u' false (u' false ++ c) b else u b) = fun b =>
            (if ((b, 1) : Bool × ℤˣ).2 = 1 then u' b else update u false (c ++ u false) b) ++
            if ((b, -1) : Bool × ℤˣ).2 = 1 then u' b else update u false (c ++ u false) b := by
          funext b
          cases b <;> simp [h0]
        have h7 : h' l y'.1 (update u' false (u' false ++ c)) * h l y.1 u =
            h' l y'.1 u' * h l y.1 (update u false (c ++ u false)) := by
          simpa only [if_true, h0, if_false, mul_right_inj] using
            Units.ext (h4.symm.trans ((congrArg (S' l v) h6).trans h5))
        have h8 : h l y.1 (update u false (c ++ u false)) =
            h' l y'.1 (update u' false (u' false ++ c)) * h' l y'.1 u' * h l y.1 u := by
          rw [mul_right_comm, h7, mul_right_comm, Int.units_mul_self, one_mul]
        rw [h8]
        push_cast
        rfl
      · cases r
        · exact h3 e
        · cases e
          · exact hc.append (hu false)
          · exact hu true
    · cases r
      · cases e
        · exact (h3 false).append hc
        · exact h3 true
      · exact hu e

open scoped Classical in
omit hC ho in
/-- Without letters all solutions on `P` count with the same sign. -/
private theorem IsBlockSign.endSum_zero_ne_zero (hP : P.half.card = 0)
    (hP₀ : ∃ x, P.point x = fun _ => k₀) :
    endSum P a 1 k₀ g (fun _ => 0) ≠ 0 := by
  obtain ⟨x, hx⟩ := hP₀
  have h1 : endSum P a 1 k₀ g (fun _ => 0) = ∑ y : P.Trivial,
      if P.point y.1 = fun _ => k₀ then ((g x fun _ => [] : ℤ) : ℂ) else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_unique]
    refine ite_congr (propext ⟨fun h => funext fun l => h l, fun h l => congrFun h l⟩)
      (fun h => ?_) fun _ => rfl
    exact congrArg (fun z : ℤˣ => ((z : ℤ) : ℂ)) (hS.nil_eq y.1 x h hx)
  rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  refine mul_ne_zero (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨⟨x, ?_⟩, ?_⟩)) ?_
  · exact TwistedHalf.hasTrivialEnds_of_card_eq_zero hP _
  · simpa using hx
  · simp

end

/-- If each middle part can be closed up so that the number of solutions is not zero, then the
number of solutions on the double is not zero for some numbers of letters. -/
theorem exists_wordSum_ne_zero {κ : ℤˣ} {κ' : L → ℤˣ}
    {g : P.solutions → (∀ l, List (a l).solutions) → ℤˣ}
    {h : ∀ l, (M l).solutions → (Bool → List (a l).solutions) → ℤˣ}
    {h' : ∀ l, (M' l).solutions → (Bool → List (a l).solutions) → ℤˣ}
    (hS : IsBlockSign S S' k₀ κ κ' g h h')
    -- the letters
    {next : K → K} (hC : ∀ l z, (a l).point z (-1) = next ((a l).point z 1))
    (ho : ∀ l z, ∃! n : Fin 4, next^[n] ((a l).point z 1) = k₀) (ho' : next^[4] k₀ = k₀)
    -- the half `P`
    (hP : P.half.card = 0) (hP₀ : ∃ x, P.point x = fun _ => k₀)
    -- the middle parts which are closed up
    {ρ : L → ℕ → ℤ} (hρ : ∀ l m, (∀ b, 3 ≤ m b) →
      wordSum pairJoint (fun b => cond b (M l) (M' l)) (fun _ => a l) (S' l) m =
        ρ l (m false + m true))
    (hρ₄ : ∀ l m n, ρ l m ≠ 0 → ρ l n ≠ 0 → m ≡ n [MOD 4]) (hρ₀ : ∀ l, ∃ n ≥ 10, ρ l n ≠ 0) :
    ∃ m : L × Bool → ℕ, (∀ i, 3 ≤ m i) ∧
      wordSum (doubleJoint L) (doublePiece P M) (fun i => a i.1) S m ≠ 0 := by
  classical
  have h1 (l : L) {i j : ℕ} (hi : 3 ≤ i) (hj : 3 ≤ j) :=
    (hS.wordSum_pair_eq hC ho l hi hj).symm.trans
      (congrArg Int.cast (hρ l (fun b => cond b j i) fun b => by cases b <;> assumption))
  have h2 (l : L) : ∃ χ : ℂ, ∀ i j, endSum (M l) (fun _ => a l) (-1) k₀ (h l)
      (fun e => cond e j (i + 4)) =
        χ * endSum (M l) (fun _ => a l) (-1) k₀ (h l) fun e => cond e j i := by
    obtain ⟨n, hn, hn'⟩ := hρ₀ l
    have h3 := h1 l (i := 5) (j := n - 5) (by lia) (by lia)
    have h4 : 5 + (n - 5) = n := by lia
    dsimp only [cond_false, cond_true] at h3
    rw [h4] at h3
    obtain ⟨b, -, h5⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h3.trans_ne (Int.cast_ne_zero.2 hn'))
    obtain ⟨c, -, h6⟩ := Finset.exists_ne_zero_of_sum_ne_zero h5
    exact hS.exists_endSum_add_four hC ho' l (right_ne_zero_of_mul (left_ne_zero_of_mul h6))
  choose χ hχ using h2
  obtain ⟨i, j, hi, hj, hij⟩ := exists_blockSum_ne_zero (c := χ)
    (A := fun l p q => endSum (M l) (fun _ => a l) (-1) k₀ (h l) fun e => cond e q p) hχ
    (G := fun l b c => ((κ' l : ℤ) : ℂ) * endSum (M' l) (fun _ => a l) 1 k₀ (h' l)
      fun e => cond e c b) (ρ := fun l n => ρ l n) (fun l i j hi hj => h1 l hi hj)
    (fun l m n hm hn => hρ₄ l m n (Int.cast_ne_zero.1 hm) (Int.cast_ne_zero.1 hn))
    (fun l => (hρ₀ l).imp fun n hn => ⟨hn.1, Int.cast_ne_zero.2 hn.2⟩)
    (B := fun b => endSum P a 1 k₀ g fun l => b l)
    fun h0 => hS.endSum_zero_ne_zero hP hP₀ (congrFun h0 0)
  refine ⟨fun x => cond x.2 (j x.1) (i x.1), fun ⟨l, b⟩ => ?_, fun h0 => hij ?_⟩
  · cases b
    exacts [hi l, hj l]
  · have h3 := hS.wordSum_double_eq hC ho (m := fun x => cond x.2 (j x.1) (i x.1)) fun ⟨l, b⟩ => by
      cases b
      exacts [hi l, hj l]
    rw [h0, Int.cast_zero, eq_comm, mul_eq_zero] at h3
    exact h3.resolve_left (by simp)

end Double

end FurtherProofs.PropertyP
