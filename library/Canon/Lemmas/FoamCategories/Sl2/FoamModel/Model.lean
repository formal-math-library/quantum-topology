/-
The two-pigment model of sl2 foams.
-/
import Canon.FoamCategories.Sl2.Foam
import Canon.Lemmas.Bicategory.PresentedPathModel
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Move
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The model of foams

Let `x false`, `x true` be two elements of a field. A region of a foam is labelled by a colouring
with the labels of the region, and an elementary foam acts on such colourings as the evaluation of
its facets does: a dot is the variable of the pigment of its facet, the seams and saddles are
powers of the difference of the two variables and signs.

* `FoamCat.Sl2.Colouring.pieceOp`: the operator of an elementary foam.
* `FoamCat.Sl2.Colouring.pieceOp_mem`: it sends paths to paths with the same ends.
-/

namespace FoamCat.Sl2.Colouring

open PresentedBicategory

variable {m : ℕ} {K : Type*} [Field K] (x : Bool → K)

/-- The two variables differ. -/
theorem genericVar_ne : genericVar false ≠ genericVar true := fun h => by
  simp only [genericVar, Bool.false_eq_true, if_false, if_true] at h
  exact RatFunc.X_ne_zero (by linear_combination (-1 / 2 : RatFunc ℚ) * h)

/-- The two variables are opposite. -/
theorem genericVar_add : genericVar false + genericVar true = 0 := by
  simp [genericVar]

/-- The difference of the variable of a pigment and of the other one. -/
def diff (p : Bool) : K := x p - x (!p)

/-- The scalar of a dot on the upright `j`: the variable of the pigment, if it is alone there. -/
def dotValue (R : Colouring m) (j : Fin m) : K :=
  if number R j = 1 then (if R false j = true then x false else x true) else 0

/-- The scalar of the creation of a rung and its opposite, for the pigment `p` that moves. -/
noncomputable def createCoeff (a : Step m) (p : Bool) (R : Colouring m) : K :=
  if a.1 = 1 then (-1) ^ number R a.right else diff x p ^ pigmentWeight R (!p) a.2

/-- The scalar of the annihilation of a rung and its opposite, for the pigment `p` that moves. -/
noncomputable def annihilateCoeff (a : Step m) (p : Bool) (R : Colouring m) : K :=
  if a.1 = 1 then diff x p ^ (-pigmentWeight R (!p) a.2) else -(-1) ^ number R a.right

/-- The scalar of opening a rung labelled `2`, for the pigment `q` of the lower new rung. -/
noncomputable def splitCoeff (a : Step m) (q : Bool) : K :=
  if a.1 = 1 then 1 else -(diff x q)⁻¹

/-- The scalar of closing a rung labelled `2`, for the pigment `q` of the lower old rung. -/
noncomputable def mergeCoeff (a : Step m) (q : Bool) : K :=
  if a.1 = 1 then (diff x q)⁻¹ else 1

/-- The scalar of the exchange of the rung `a` above the rung `b`, of the pigments `p` and
`q`. -/
noncomputable def exchangeCoeff (a b : Step m) (p q : Bool) : K :=
  if a.1 = 1 then
    if (a.2 : ℕ) = b.2 + 1 then (if b.1 = 1 then x p - x q else (x q - x p)⁻¹) else 1
  else
    if b.1 = 1 then (if (b.2 : ℕ) = a.2 + 1 then x p - x q else 1)
    else if (b.2 : ℕ) = a.2 + 1 then -1 else if (a.2 : ℕ) = b.2 + 1 then x q - x p else 1

/-- The operator of an elementary foam on the colourings of its regions. -/
noncomputable def pieceOp {s t : List (Rung m)} :
    Piece m s t → List (Colouring m) → (List (Colouring m) →₀ K)
  | .param, [R] => x false ^ 2 • Finsupp.single [R] 1
  | .dot j, [R] => dotValue x R j • Finsupp.single [R] 1
  | .rungDot a, [L, R] =>
      ∑ p, if CanMove a p R ∧ L = move a p R then x p • Finsupp.single [L, R] 1 else 0
  | .create a, [R] =>
      ∑ p, if CanMove a.reverse p R then
        createCoeff x a p R • Finsupp.single [R, move a.reverse p R, R] 1 else 0
  | .annihilate a, [L, M, R] =>
      ∑ p, if CanMove a.reverse p R ∧ M = move a.reverse p R ∧ L = R then
        annihilateCoeff x a p R • Finsupp.single [R] 1 else 0
  | .split a, [L, R] =>
      ∑ q, if CanMove a q R ∧ CanMove a (!q) R ∧ L = move a (!q) (move a q R) then
        splitCoeff x a q • Finsupp.single [L, move a q R, R] 1 else 0
  | .merge a, [L, M, R] =>
      ∑ q, if CanMove a q R ∧ M = move a q R ∧ CanMove a (!q) R ∧ L = move a (!q) M then
        mergeCoeff x a q • Finsupp.single [L, R] 1 else 0
  | .exchange a b, [L, M, R] =>
      if a.2 = b.2 then 0 else
      ∑ p, ∑ q, if CanMove b q R ∧ M = move b q R ∧ CanMove a p M ∧ L = move a p M ∧
          IndepMove a p b q then
        exchangeCoeff x a b p q • Finsupp.single [L, move a p R, R] 1 else 0
  | _, _ => 0

variable {x} {a b : Step m} {p q : Bool} {R L M : Colouring m}

/-- A sum over the pigments with at most one term that is not zero. -/
theorem sum_eq_single_pigment {N : Type*} [AddCommMonoid N] {f : Bool → N} (p : Bool)
    (h : ∀ q, q ≠ p → f q = 0) : ∑ q, f q = f p :=
  Finset.sum_eq_single p (fun q _ hq => h q hq) fun h => absurd (Finset.mem_univ p) h

/-- The operator of a dot on a rung. -/
theorem pieceOp_rungDot (h : CanMove a p R) :
    pieceOp x (.rungDot a) [move a p R, R] = x p • Finsupp.single [move a p R, R] 1 := by
  rw [pieceOp, sum_eq_single_pigment p, if_pos ⟨h, rfl⟩]
  exact fun q hq => if_neg fun e => hq (move_inj_pigment h e.2).symm

/-- The operator of an annihilation on a pigment that moves back. -/
theorem pieceOp_annihilate (h : CanMove a.reverse p R) :
    pieceOp x (.annihilate a) [R, move a.reverse p R, R] =
      annihilateCoeff x a p R • Finsupp.single [R] 1 := by
  rw [pieceOp, sum_eq_single_pigment p, if_pos ⟨h, rfl, rfl⟩]
  exact fun q hq => if_neg fun e => hq (move_inj_pigment h e.2.1).symm

/-- An annihilation needs equal colourings outside. -/
theorem pieceOp_annihilate_ne (h : L ≠ R) : pieceOp x (.annihilate a) [L, M, R] = 0 :=
  Finset.sum_eq_zero fun _ _ => if_neg fun e => h e.2.2

/-- The operator of opening a rung labelled `2`. -/
theorem pieceOp_split (h : CanMove a q R) (h' : CanMove a (!q) R) :
    pieceOp x (.split a) [move a (!q) (move a q R), R] =
      ∑ r, splitCoeff x a r •
        Finsupp.single [move a (!q) (move a q R), move a r R, R] 1 := by
  rw [pieceOp]
  refine Finset.sum_congr rfl fun r _ => if_pos ?_
  cases r <;> cases q <;> simp_all [move_comm_of_ne]

/-- The operator of closing a rung labelled `2`. -/
theorem pieceOp_merge (h : CanMove a q R) (h' : CanMove a (!q) R) :
    pieceOp x (.merge a) [move a (!q) (move a q R), move a q R, R] =
      mergeCoeff x a q • Finsupp.single [move a (!q) (move a q R), R] 1 := by
  rw [pieceOp, sum_eq_single_pigment q, if_pos ⟨h, rfl, h', rfl⟩]
  exact fun r hr => if_neg fun e => hr (move_inj_pigment h e.2.1).symm

/-- The operator of an exchange. -/
theorem pieceOp_exchange (hab : a.2 ≠ b.2) (hq : CanMove b q R)
    (hp : CanMove a p (move b q R)) :
    pieceOp x (.exchange a b) [move a p (move b q R), move b q R, R] =
      if IndepMove a p b q then exchangeCoeff x a b p q •
        Finsupp.single [move a p (move b q R), move a p R, R] 1 else 0 := by
  rw [pieceOp, if_neg hab, sum_eq_single_pigment p, sum_eq_single_pigment q]
  · exact if_congr ⟨fun e => e.2.2.2.2, fun e => ⟨hq, rfl, hp, rfl, e⟩⟩ rfl rfl
  · exact fun r hr => if_neg fun e => hr (move_inj_pigment hq e.2.1).symm
  · refine fun r hr => Finset.sum_eq_zero fun s _ => if_neg fun e => hr ?_
    exact (move_inj_pigment hp e.2.2.2.1).symm

/-- The chains of one rung labelled `1`. -/
theorem isChain_single_iff {s : List (Colouring m)} :
    IsChain rungMove [Rung.single a] s ↔
      ∃ p R, CanMove a p R ∧ s = [move a p R, R] := by
  constructor
  · rintro ⟨c, d, s', rfl, h, R, e⟩
    obtain ⟨rfl, rfl⟩ : d = R ∧ s' = [] := by simpa using e
    obtain ⟨p, hp, rfl⟩ := h
    exact ⟨p, d, hp, rfl⟩
  · rintro ⟨p, R, hp, rfl⟩
    exact ⟨_, _, [], rfl, ⟨p, hp, rfl⟩, R, rfl⟩

/-- The chains of one rung labelled `2`. -/
theorem isChain_double_iff {s : List (Colouring m)} :
    IsChain rungMove [Rung.double a] s ↔
      ∃ p R, CanMove a p R ∧ CanMove a (!p) R ∧ s = [move a (!p) (move a p R), R] := by
  constructor
  · rintro ⟨c, d, s', rfl, h, R, e⟩
    obtain ⟨rfl, rfl⟩ : d = R ∧ s' = [] := by simpa using e
    obtain ⟨p, hp, hp', rfl⟩ := h
    exact ⟨p, d, hp, hp', rfl⟩
  · rintro ⟨p, R, hp, hp', rfl⟩
    exact ⟨_, _, [], rfl, ⟨p, hp, hp', rfl⟩, R, rfl⟩

/-- The chains of two rungs labelled `1`. -/
theorem isChain_pair_iff {s : List (Colouring m)} :
    IsChain rungMove [Rung.single a, Rung.single b] s ↔
      ∃ p q R, CanMove b q R ∧ CanMove a p (move b q R) ∧
        s = [move a p (move b q R), move b q R, R] := by
  constructor
  · rintro ⟨c, d, s', rfl, h, h'⟩
    obtain ⟨p, hp, rfl⟩ := h
    obtain ⟨q, R, hq, e⟩ := isChain_single_iff.1 h'
    obtain ⟨rfl, rfl⟩ : d = move b q R ∧ s' = [R] := by simpa using e
    exact ⟨p, q, R, hq, hp, rfl⟩
  · rintro ⟨p, q, R, hq, hp, rfl⟩
    exact ⟨_, _, [R], rfl, ⟨p, hp, rfl⟩, isChain_single_iff.2 ⟨q, R, hq, rfl⟩⟩

/-- The chains of a word of rungs whose first rung is labelled `1`. -/
theorem isChain_cons_single_iff {w : List (Rung m)} {s : List (Colouring m)} :
    IsChain rungMove (Rung.single a :: w) s ↔
      ∃ p R s', CanMove a p R ∧ IsChain rungMove w (R :: s') ∧
        s = move a p R :: R :: s' := by
  constructor
  · rintro ⟨c, d, s', rfl, h, h'⟩
    obtain ⟨p, hp, rfl⟩ := h
    exact ⟨p, d, s', hp, h', rfl⟩
  · rintro ⟨p, R, s', hp, h', rfl⟩
    exact ⟨_, _, s', rfl, ⟨p, hp, rfl⟩, h'⟩

/-- A path of a piece goes to a combination of paths of its other side with the same ends. -/
theorem pieceOp_mem {lo hi : List (Rung m)} (g : Piece m lo hi) {s : List (Colouring m)}
    (hs : IsChain rungMove g.dom s) :
    pieceOp x g s ∈ Finsupp.supported K K
      {t | IsChain rungMove g.cod t ∧ t.head? = s.head? ∧ t.getLast? = s.getLast?} := by
  cases g with
  | param =>
    obtain ⟨R, rfl⟩ := hs
    exact Submodule.smul_mem _ _ (Finsupp.single_mem_supported K 1 ⟨⟨R, rfl⟩, rfl, rfl⟩)
  | dot j =>
    obtain ⟨R, rfl⟩ := hs
    exact Submodule.smul_mem _ _ (Finsupp.single_mem_supported K 1 ⟨⟨R, rfl⟩, rfl, rfl⟩)
  | rungDot a =>
    obtain ⟨p, R, hp, rfl⟩ := isChain_single_iff.1 hs
    rw [pieceOp_rungDot hp]
    exact Submodule.smul_mem _ _ (Finsupp.single_mem_supported K 1 ⟨hs, rfl, rfl⟩)
  | create a =>
    obtain ⟨R, rfl⟩ := hs
    rw [pieceOp]
    refine Submodule.sum_mem _ fun p _ => ?_
    split_ifs with hp
    · refine Submodule.smul_mem _ _ (Finsupp.single_mem_supported K 1 ⟨?_, rfl, rfl⟩)
      exact isChain_pair_iff.2 ⟨p, p, R, hp, canMove_move_reverse, by rw [move_move_reverse hp]⟩
    · exact zero_mem _
  | annihilate a =>
    obtain ⟨p, q, R, hq, hp, rfl⟩ := isChain_pair_iff.1 hs
    rcases eq_or_ne (move a p (move a.reverse q R)) R with h | h
    · rw [h, pieceOp_annihilate hq]
      exact Submodule.smul_mem _ _ (Finsupp.single_mem_supported K 1 ⟨⟨R, rfl⟩, rfl, rfl⟩)
    · rw [pieceOp_annihilate_ne h]
      exact zero_mem _
  | split a =>
    obtain ⟨q, R, hq, hq', rfl⟩ := isChain_double_iff.1 hs
    rw [pieceOp_split hq hq']
    refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _
      (Finsupp.single_mem_supported K 1 ⟨isChain_pair_iff.2 ?_, rfl, rfl⟩)
    have hne : (!r) ≠ r := Bool.not_ne_self r
    refine ⟨!r, r, R, ?_, ?_, ?_⟩
    · cases r <;> cases q <;> simp_all
    · refine (canMove_move_of_ne hne).2 ?_
      cases r <;> cases q <;> simp_all
    · cases r <;> cases q <;> simp_all [move_comm_of_ne]
  | merge a =>
    obtain ⟨p, q, R, hq, hp, rfl⟩ := isChain_pair_iff.1 hs
    obtain rfl : p = !q := Bool.eq_not_of_ne (ne_of_canMove_move hp)
    have hp' := (canMove_move_of_ne (Bool.not_ne_self q)).1 hp
    rw [pieceOp_merge hq hp']
    exact Submodule.smul_mem _ _
      (Finsupp.single_mem_supported K 1 ⟨isChain_double_iff.2 ⟨q, R, hq, hp', rfl⟩, rfl, rfl⟩)
  | exchange a b =>
    obtain ⟨p, q, R, hq, hp, rfl⟩ := isChain_pair_iff.1 hs
    rcases eq_or_ne a.2 b.2 with hab | hab
    · rw [pieceOp, if_pos hab]
      exact zero_mem _
    rw [pieceOp_exchange hab hq hp]
    split_ifs with hi
    · refine Submodule.smul_mem _ _ (Finsupp.single_mem_supported K 1
        ⟨isChain_pair_iff.2 ⟨q, p, R, (canMove_move_iff hab hi).1 hp,
          (canMove_move_iff hab.symm hi.symm).2 hq, by rw [move_comm hab hi]⟩, rfl, rfl⟩)
    · exact zero_mem _

variable (x) in
/-- The operators of the generating foams. -/
noncomputable def genOp : Gen m → List (Colouring m) → (List (Colouring m) →₀ K) :=
  fun g => pieceOp x g.1.2.2.2

/-- The operators of the generating foams send paths to paths with the same ends. -/
theorem genOp_mem (g : Gen m) (s : List (Colouring m))
    (hs : IsPath fits rungMove g.reg g.dom s) :
    genOp x g s ∈ Finsupp.supported K K
      {t | IsChain rungMove g.cod t ∧ t.head? = s.head? ∧ t.getLast? = s.getLast?} :=
  pieceOp_mem g.1.2.2.2 hs.1

end FoamCat.Sl2.Colouring
