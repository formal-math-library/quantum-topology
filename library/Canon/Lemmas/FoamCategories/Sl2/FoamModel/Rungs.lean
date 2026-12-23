/-
The relations between two rungs in the model of foams.
-/
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Isotopy

/-!
# Relations between two rungs

The model kills the bubbles in a rung labelled `2`, the neck-cutting relation between two equal
rungs and the saddles between neighbouring rungs.
-/

noncomputable section

namespace FoamCat.Sl2.Colouring

open PresentedBicategory

variable {m : ℕ} {K : Type*} [Field K] {x : Bool → K} {a b : Step m} {p q : Bool}
  {R : Colouring m} {B : Option (Labels m)} {s : List (Colouring m)}

variable (x) in
/-- The operator of closing and opening a rung labelled `2` between other labels. -/
def mergeSplitOp (u v : ℕ) (a : Step m) : Module.End K (List (Colouring m) →₀ K) :=
  labelOp (pieceOp x) u v (.split a) ∘ₗ labelOp (pieceOp x) u v (.merge a)

/-- Closing and opening a rung labelled `2` acts as its operator. -/
theorem ActsAs.mergeSplit (u : List (Rung m)) (a : Step m) (v : List (Rung m))
    {w₁ w₂ : List (Rung m)} (h₁ : u ++ [Rung.single a, .single a] ++ v = w₁)
    (h₂ : u ++ [Rung.single a, .single a] ++ v = w₂) :
    ActsAs x B w₁ w₂ (Sl2.mergeSplit B u a v) (mergeSplitOp x u.length v.length a) :=
  (ActsAs.foamCell' u (Piece.merge a) v h₁ rfl).mul (ActsAs.foamCell' u (Piece.split a) v rfl h₂)

/-- The path of two equal rungs is one of two pigments, each once. -/
theorem mergeSplitOp_apply {u v : ℕ} {pre post : List (Colouring m)} {M N : Colouring m}
    (hq : CanMove a q R) (hM : M = move a q R) (hp : CanMove a (!q) M)
    (hN : N = move a (!q) M) (hpre : pre.length = u) (hpost : post.length = v) :
    mergeSplitOp x u v a (Finsupp.single (pre ++ [N, M, R] ++ post) 1) =
      (((a.1 : ℤ) : K) * (diff x q)⁻¹) • Finsupp.single (pre ++ [N, M, R] ++ post) 1 +
        (diff x q)⁻¹ • Finsupp.single (pre ++ [N, move a (!q) R, R] ++ post) 1 :=
  labelOp_mergeSplit hq hM hp hN hpre hpost

/-- The scalar of a bubble in a rung labelled `2`. -/
theorem split_mul_merge (a : Step m) (q : Bool) :
    splitCoeff x a q * mergeCoeff x a q = ((a.1 : ℤ) : K) * (diff x q)⁻¹ := by
  rcases Int.units_eq_one_or a.1 with h | h <;>
    simp [splitCoeff, mergeCoeff, h, show (-1 : ℤˣ) ≠ 1 by decide]

/-- Both pigments can move, whichever moves first. -/
theorem canMove_both (hq : CanMove a q R) (hq' : CanMove a (!q) R) (r : Bool) : CanMove a r R := by
  cases r <;> cases q <;> simp_all

/-- The colouring above a rung labelled `2` does not depend on the order. -/
theorem move_both (r : Bool) :
    move a (!q) (move a q R) = move a (!r) (move a r R) := by
  cases r <;> cases q <;> first | rfl | exact move_comm_of_ne (by decide)

/-- An undotted bubble in a rung labelled `2`. -/
theorem pathOp_split_merge (hs : IsPath fits rungMove B [.double a] s) :
    pathOp ℤ (genOp x)
      (foamCell B [] (.split a) [] * foamCell B [] (.merge a) []) (Finsupp.single s 1) = 0 := by
  refine ((ActsAs.foamCell [] (Piece.split a) []).mul
    (ActsAs.foamCell [] (Piece.merge a) [])).eq_zero hs ?_
  obtain ⟨q, R, hq, hq', rfl⟩ := isChain_double_iff.1 hs.1
  simp only [LinearMap.comp_apply, List.length_nil]
  rw [show labelOp (pieceOp x) 0 0 (.split a)
      (Finsupp.single [move a (!q) (move a q R), R] 1) = _ from
    labelOp_split (pre := []) (post := []) hq hq' rfl rfl rfl, map_sum]
  have key : ∀ r, labelOp (pieceOp x) 0 0 (.merge a) (splitCoeff x a r • Finsupp.single
      ([] ++ [move a (!q) (move a q R), move a r R, R] ++ []) 1) =
      (((a.1 : ℤ) : K) * (diff x r)⁻¹) •
        Finsupp.single [move a (!q) (move a q R), R] 1 := by
    intro r
    simp only [map_smul, List.cons_append, List.nil_append]
    rw [move_both r, show labelOp (pieceOp x) 0 0 (.merge a)
        (Finsupp.single [move a (!r) (move a r R), move a r R, R] 1) = _ from
      labelOp_merge (pre := []) (post := []) (canMove_both hq hq' r) (canMove_both hq hq' _) rfl
        rfl rfl rfl, smul_smul, split_mul_merge]
    rfl
  simp only [key, ← Finset.sum_smul]
  refine smul_eq_zero_of_left ?_ _
  rw [Fintype.sum_bool, show diff x true = -diff x false from diff_not false, inv_neg]
  ring

/-- A bubble in a rung labelled `2` with one dot. -/
theorem pathOp_split_dot_merge (hx : x false ≠ x true)
    (hs : IsPath fits rungMove B [.double a] s) :
    pathOp ℤ (genOp x)
      (foamCell B [] (.split a) [] * foamCell B [.single a] (.rungDot a) [] *
        foamCell B [] (.merge a) [] - (a.1 : ℤ) • 1) (Finsupp.single s 1) = 0 := by
  refine ((((ActsAs.foamCell [] (Piece.split a) []).mul
    (ActsAs.foamCell [Rung.single a] (Piece.rungDot a) [])).mul
    (ActsAs.foamCell [] (Piece.merge a) [])).sub (ActsAs.smul_one _)).eq_zero hs ?_
  obtain ⟨q, R, hq, hq', rfl⟩ := isChain_double_iff.1 hs.1
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    List.length_nil, List.length_cons, zero_add]
  rw [show labelOp (pieceOp x) 0 0 (.split a)
      (Finsupp.single [move a (!q) (move a q R), R] 1) = _ from
    labelOp_split (pre := []) (post := []) hq hq' rfl rfl rfl, map_sum, map_sum]
  have key : ∀ r, labelOp (pieceOp x) 0 0 (.merge a) (labelOp (pieceOp x) 1 0 (.rungDot a)
      (splitCoeff x a r • Finsupp.single
        ([] ++ [move a (!q) (move a q R), move a r R, R] ++ []) 1)) =
      (((a.1 : ℤ) : K) * (diff x r)⁻¹ * x r) •
        Finsupp.single [move a (!q) (move a q R), R] 1 := by
    intro r
    simp only [List.cons_append, List.nil_append, map_smul]
    rw [show labelOp (pieceOp x) 1 0 (.rungDot a)
        (Finsupp.single [move a (!q) (move a q R), move a r R, R] 1) = _ from
      labelOp_rungDot (pre := [move a (!q) (move a q R)]) (post := []) (canMove_both hq hq' r)
        rfl rfl rfl, map_smul, move_both r]
    simp only [List.cons_append, List.nil_append]
    rw [show labelOp (pieceOp x) 0 0 (.merge a)
        (Finsupp.single [move a (!r) (move a r R), move a r R, R] 1) = _ from
      labelOp_merge (pre := []) (post := []) (canMove_both hq hq' r) (canMove_both hq hq' _) rfl
        rfl rfl rfl, smul_smul, smul_smul, mul_right_comm, split_mul_merge]
    rfl
  simp only [key, ← Finset.sum_smul, ← sub_smul]
  refine smul_eq_zero_of_left ?_ _
  have hd : x false - x true ≠ 0 := sub_ne_zero.2 hx
  rw [Fintype.sum_bool, show diff x true = -diff x false from diff_not false,
    show diff x false = x false - x true from rfl]
  field_simp
  ring

/-- The neck-cutting relation between two equal rungs. -/
theorem pathOp_neck_rungs (hx : x false ≠ x true)
    (hs : IsPath fits rungMove B [.single a, .single a] s) :
    pathOp ℤ (genOp x)
      (foamCell B [.single a] (.rungDot a) [] * Sl2.mergeSplit B [] a [] -
        Sl2.mergeSplit B [] a [] * foamCell B [] (.rungDot a) [.single a] - (a.1 : ℤ) • 1)
      (Finsupp.single s 1) = 0 := by
  refine ((((ActsAs.foamCell [Rung.single a] (Piece.rungDot a) []).mul
    (ActsAs.mergeSplit [] a [] rfl rfl)).sub
    ((ActsAs.mergeSplit [] a [] rfl rfl).mul
      (ActsAs.foamCell [] (Piece.rungDot a) [Rung.single a]))).sub
    (ActsAs.smul_one _)).eq_zero hs ?_
  obtain ⟨p, q, R, hq, hp, rfl⟩ := isChain_pair_iff.1 hs.1
  obtain rfl : p = !q := Bool.eq_not_of_ne (ne_of_canMove_move hp)
  have hq' := (canMove_move_of_ne (Bool.not_ne_self q)).1 hp
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    List.length_nil, List.length_cons, zero_add]
  rw [show labelOp (pieceOp x) 1 0 (.rungDot a)
      (Finsupp.single [move a (!q) (move a q R), move a q R, R] 1) = _ from
    labelOp_rungDot (pre := [move a (!q) (move a q R)]) (post := []) hq rfl rfl rfl, map_smul]
  simp only [List.cons_append, List.nil_append]
  rw [show mergeSplitOp x 0 0 a
      (Finsupp.single [move a (!q) (move a q R), move a q R, R] 1) = _ from
    mergeSplitOp_apply (pre := []) (post := []) hq rfl hp rfl rfl rfl, map_add, map_smul,
    map_smul]
  simp only [List.cons_append, List.nil_append]
  rw [show labelOp (pieceOp x) 0 1 (.rungDot a)
      (Finsupp.single [move a (!q) (move a q R), move a q R, R] 1) = _ from
    labelOp_rungDot (pre := []) (post := [R]) hp rfl rfl rfl,
    show labelOp (pieceOp x) 0 1 (.rungDot a)
      (Finsupp.single [move a (!q) (move a q R), move a (!q) R, R] 1) = _ from
    labelOp_rungDot (pre := []) (post := [R])
      ((canMove_move_of_ne (Bool.not_ne_self q).symm).2 hq)
      (move_comm_of_ne (Bool.not_ne_self q)) rfl rfl]
  simp only [List.cons_append, List.nil_append]
  have hd := diff_ne_zero hx q
  have hd' : x q - x (!q) ≠ 0 := hd
  match_scalars
  · simp only [diff]
    field_simp
    ring
  · ring

/-- The two exchanges of neighbouring rungs with one direction. -/
theorem exchangeCoeff_saddle (h : a.1 = b.1) (hb : (b.2 : ℕ) = a.2 + 1) :
    exchangeCoeff x a b p q * exchangeCoeff x b a q p = x q - x p ∧
      exchangeCoeff x b a p q * exchangeCoeff x a b q p = x p - x q := by
  obtain ⟨e, i⟩ := a
  obtain ⟨e', j⟩ := b
  obtain rfl : e = e' := h
  simp only at hb
  rcases Int.units_eq_one_or e with rfl | rfl <;>
    simp [exchangeCoeff, hb, show ¬ (i : ℕ) = i + 1 + 1 by omega,
      show (-1 : ℤˣ) ≠ 1 by decide]

/-- The saddles between neighbouring rungs, with either rung above. -/
theorem pathOp_saddle_rungs (hab : a.2 ≠ b.2) (hnear : a.Near b) (r : K)
    (hprod : ∀ p q, p ≠ q → exchangeCoeff x a b p q * exchangeCoeff x b a q p = r * (x q - x p))
    {c d : Cell m} {f g : Module.End K (List (Colouring m) →₀ K)}
    (hc : ActsAs x B [.single a, .single b] [.single a, .single b] c f)
    (hd : ActsAs x B [.single a, .single b] [.single a, .single b] d g)
    (hfg : ∀ p q R, CanMove b q R → CanMove a p (move b q R) →
      (f - g) (Finsupp.single [move a p (move b q R), move b q R, R] 1) =
        (r * (x q - x p)) • Finsupp.single [move a p (move b q R), move b q R, R] 1)
    (hs : IsPath fits rungMove B [.single a, .single b] s) :
    pathOp ℤ (genOp x)
      (foamCell B [] (.exchange a b) [] * foamCell B [] (.exchange b a) [] - (c - d))
      (Finsupp.single s 1) = 0 := by
  refine (((ActsAs.foamCell [] (Piece.exchange a b) []).mul
    (ActsAs.foamCell [] (Piece.exchange b a) [])).sub (hc.sub hd)).eq_zero hs ?_
  obtain ⟨p, q, R, hq, hp, rfl⟩ := isChain_pair_iff.1 hs.1
  rw [LinearMap.sub_apply, hfg p q R hq hp, LinearMap.comp_apply]
  simp only [List.length_nil]
  rw [show labelOp (pieceOp x) 0 0 (.exchange a b)
      (Finsupp.single [move a p (move b q R), move b q R, R] 1) = _ from
    labelOp_exchange (pre := []) (post := []) hab hq rfl hp rfl rfl rfl]
  by_cases hi : IndepMove a p b q
  · have hpq : p ≠ q := hi.resolve_right fun h => h hnear
    rw [if_pos hi, map_smul]
    simp only [List.cons_append, List.nil_append]
    rw [show labelOp (pieceOp x) 0 0 (.exchange b a)
        (Finsupp.single [move a p (move b q R), move a p R, R] 1) = _ from
      labelOp_exchange (pre := []) (post := []) hab.symm ((canMove_move_iff hab hi).1 hp) rfl
        ((canMove_move_iff hab.symm hi.symm).2 hq) (move_comm hab hi) rfl rfl, if_pos hi.symm,
      smul_smul, hprod p q hpq]
    exact sub_self _
  · obtain rfl : p = q := by
      by_contra hne
      exact hi (Or.inl hne)
    rw [if_neg hi, map_zero, sub_self, mul_zero, zero_smul, sub_zero]

/-- The difference of the dots on two rungs. -/
theorem rungDot_diff_apply (hq : CanMove b q R) (hp : CanMove a p (move b q R)) :
    (labelOp (pieceOp x) 1 0 (.rungDot b) - labelOp (pieceOp x) 0 1 (.rungDot a))
        (Finsupp.single [move a p (move b q R), move b q R, R] 1) =
      (x q - x p) • Finsupp.single [move a p (move b q R), move b q R, R] 1 := by
  rw [LinearMap.sub_apply,
    show labelOp (pieceOp x) 1 0 (.rungDot b)
      (Finsupp.single [move a p (move b q R), move b q R, R] 1) = _ from
      labelOp_rungDot (pre := [move a p (move b q R)]) (post := []) hq rfl rfl rfl,
    show labelOp (pieceOp x) 0 1 (.rungDot a)
      (Finsupp.single [move a p (move b q R), move b q R, R] 1) = _ from
      labelOp_rungDot (pre := []) (post := [R]) hp rfl rfl rfl, sub_smul]
  rfl

/-- The saddles between a rung and its right neighbour below it. -/
theorem pathOp_saddle_rungs_right (h : a.1 = b.1) (hb : (b.2 : ℕ) = a.2 + 1)
    (hs : IsPath fits rungMove B [.single a, .single b] s) :
    pathOp ℤ (genOp x)
      (foamCell B [] (.exchange a b) [] * foamCell B [] (.exchange b a) [] -
        (foamCell B [.single a] (.rungDot b) [] - foamCell B [] (.rungDot a) [.single b]))
      (Finsupp.single s 1) = 0 :=
  pathOp_saddle_rungs (fun e => by rw [e] at hb; omega) (Or.inr hb) 1
    (fun p q _ => by rw [one_mul, (exchangeCoeff_saddle h hb).1])
    (ActsAs.foamCell [Rung.single a] (Piece.rungDot b) [])
    (ActsAs.foamCell [] (Piece.rungDot a) [Rung.single b])
    (fun p q R hq hp => by rw [one_mul]; exact rungDot_diff_apply hq hp) hs

/-- The saddles between a rung and its left neighbour below it. -/
theorem pathOp_saddle_rungs_left (h : a.1 = b.1) (hb : (a.2 : ℕ) = b.2 + 1)
    (hs : IsPath fits rungMove B [.single a, .single b] s) :
    pathOp ℤ (genOp x)
      (foamCell B [] (.exchange a b) [] * foamCell B [] (.exchange b a) [] -
        (foamCell B [] (.rungDot a) [.single b] - foamCell B [.single a] (.rungDot b) []))
      (Finsupp.single s 1) = 0 :=
  pathOp_saddle_rungs (fun e => by rw [e] at hb; omega) (Or.inl hb) (-1)
    (fun p q _ => by rw [(exchangeCoeff_saddle h.symm hb).2]; ring)
    (ActsAs.foamCell [] (Piece.rungDot a) [Rung.single b])
    (ActsAs.foamCell [Rung.single a] (Piece.rungDot b) [])
    (fun p q R hq hp => by
      simp only [List.length_nil, List.length_cons, zero_add]
      rw [neg_mul, one_mul, neg_smul, ← rungDot_diff_apply hq hp, LinearMap.sub_apply,
        LinearMap.sub_apply, neg_sub])
    hs

end FoamCat.Sl2.Colouring
