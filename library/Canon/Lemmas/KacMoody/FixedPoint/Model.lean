/-
The fixed-point model of Rouquier's 2-category of `sl₂`.
-/
import Canon.KacMoody.TwoCategory
import Canon.Lemmas.Bicategory.PresentedPathModel
import Canon.Lemmas.KacMoody.FixedPoint.Matrix

/-!
# The fixed-point model of Rouquier's 2-category of `sl₂`

Let `t` be a family of points of a field `K`, indexed by a finite type `ι` with `N` elements.
Rouquier's 2-category of `sl₂` (one index, weights `ℤ`, simple root `2`, simple coroot the
identity, `Q = 0`) has a path model (`Canon.Lemmas.Bicategory.PresentedPathModel`) with
coefficients in `K`, which describes the action on the torus-fixed points of the Grassmannians
of an `N`-dimensional space: a region of weight `lam` is labelled by a subset `S` of `ι` with
`2 |S| - N = lam`, the letter `E` adds an element to the subset on its right and the letter `F`
removes one. The local operators are:

* a dot on a strand `E` that adds `a` is the scalar `t_a`;
* the crossing of two strands `E E` that add `a` (on the left) and `b` sends the path to the
  sum of the path and of the path with `a` and `b` exchanged, divided by `t_a - t_b`;
* the unit `η` sends the subset `S` to the sum of the paths `S, S ∪ {a}, S` of `F E`, and the
  counit `ε` sends a path `S, S ∖ {j}, S'` of `E F` to `S` if `S = S'` and to zero otherwise;
* `ψ`, `φ_n` and `χ_n` have the entries of the inverse of the matrix
  `KacMoody.FixedPoint.rhoMatrix` as coefficients, and `ψ` sends the path `C, C ∪ A, A` of
  `F E` with `C ≠ A` to `t_j - t_a` times the path `C, C ∩ A, A` of `E F`, where `a` is the
  element of `C` not in `A` and `j` the element of `A` not in `C`.

This file defines the model and shows that the local operators send paths to combinations of
chains with the same first and last subset.
-/

namespace KacMoody.FixedPoint

open PresentedBicategory

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] (t : ι → K)

/-- The simple root of `sl₂` in the weight lattice `ℤ`, for the index type `Fin 1`. -/
abbrev root : Fin 1 → ℤ := fun _ => 2

/-- The simple coroot of `sl₂`, for the index type `Fin 1`: the identity of `ℤ`. -/
abbrev coroot : Fin 1 → ℤ →+ ℤ := fun _ => AddMonoidHom.id ℤ

/-- The labels of a region of weight `lam`: the subsets `S` of `ι` with `2 |S| - |ι| = lam`. -/
def okLabel (lam : ℤ) (S : Finset ι) : Prop := 2 * (S.card : ℤ) - Fintype.card ι = lam

/-- The labels `c` on the left and `d` on the right of a letter: `E` adds an element to `d`,
and `F` removes one. -/
def stepLabel (l : Letter (Fin 1)) (c d : Finset ι) : Prop :=
  if l.1 = 1 then ∃ a, a ∉ d ∧ c = insert a d else ∃ a, a ∉ c ∧ d = insert a c

omit [Fintype ι] in
/-- The subset on the left of a letter `E` is the subset on its right with one more element. -/
theorem stepLabel_E (i : Fin 1) (c d : Finset ι) :
    stepLabel ((1 : ℤˣ), i) c d ↔ ∃ a, a ∉ d ∧ c = insert a d := by
  simp [stepLabel]

omit [Fintype ι] in
/-- The subset on the right of a letter `F` is the subset on its left with one more element. -/
theorem stepLabel_F (i : Fin 1) (c d : Finset ι) :
    stepLabel ((-1 : ℤˣ), i) c d ↔ ∃ a, a ∉ c ∧ d = insert a c := by
  have h : ((-1 : ℤˣ) = 1) = False := by decide
  simp [stepLabel, h]

/-- The letters carry the labels of a weight to the labels of the weight they lead to. -/
theorem okLabel_step (l : Letter (Fin 1)) (lam : ℤ) (c d : Finset ι) (h : stepLabel l c d)
    (hd : okLabel lam d) : okLabel (act root l lam) c := by
  obtain ⟨e, i⟩ := l
  rcases Int.units_eq_one_or e with rfl | rfl
  · obtain ⟨a, ha, rfl⟩ := (stepLabel_E i c d).1 h
    simp only [okLabel, act, root, Finset.card_insert_of_notMem ha] at hd ⊢
    push_cast
    simp
    omega
  · obtain ⟨a, ha, rfl⟩ := (stepLabel_F i c d).1 h
    simp only [okLabel, act, root, Finset.card_insert_of_notMem ha] at hd ⊢
    push_cast at hd ⊢
    simp
    omega

section Paths

variable {lam : ℤ} {s : List (Finset ι)} {i j l : Fin 1}

/-- The paths of the empty word: one subset of the weight. -/
theorem exists_of_isPath_nil
    (h : IsPath okLabel stepLabel lam ([] : List (Letter (Fin 1))) s) :
    ∃ S : Finset ι, okLabel lam S ∧ s = [S] := by
  obtain ⟨⟨c, rfl⟩, S, hS, hok⟩ := h
  simp only [List.getLast?_singleton, Option.some.injEq] at hS
  subst hS
  exact ⟨c, hok, rfl⟩

/-- The paths of the word `E`: a subset of the weight and an element added to it. -/
theorem exists_of_isPath_E (h : IsPath okLabel stepLabel lam [((1 : ℤˣ), i)] s) :
    ∃ (S : Finset ι) (a : ι), a ∉ S ∧ okLabel lam S ∧ s = [insert a S, S] := by
  obtain ⟨⟨c, d, s', rfl, h1, c', e'⟩, S, hS, hok⟩ := h
  obtain ⟨rfl, rfl⟩ : d = c' ∧ s' = [] := by simpa using e'
  obtain rfl : d = S := by simpa using hS
  obtain ⟨a, ha, rfl⟩ := (stepLabel_E i c d).1 h1
  exact ⟨d, a, ha, hok, rfl⟩

/-- The paths of the word `F`: a subset of the weight and an element removed from it. -/
theorem exists_of_isPath_F (h : IsPath okLabel stepLabel lam [((-1 : ℤˣ), i)] s) :
    ∃ (B : Finset ι) (x : ι), x ∉ B ∧ okLabel lam (insert x B) ∧ s = [B, insert x B] := by
  obtain ⟨⟨c, d, s', rfl, h1, c', e'⟩, S, hS, hok⟩ := h
  obtain ⟨rfl, rfl⟩ : d = c' ∧ s' = [] := by simpa using e'
  obtain rfl : d = S := by simpa using hS
  obtain ⟨a, ha, rfl⟩ := (stepLabel_F i c d).1 h1
  exact ⟨c, a, ha, hok, rfl⟩

/-- The paths of the word `E E`: a subset of the weight and two different elements added to
it, first `b` and then `a`. -/
theorem exists_of_isPath_EE
    (h : IsPath okLabel stepLabel lam [((1 : ℤˣ), i), ((1 : ℤˣ), j)] s) :
    ∃ (S : Finset ι) (a b : ι), a ∉ S ∧ b ∉ S ∧ a ≠ b ∧ okLabel lam S ∧
      s = [insert a (insert b S), insert b S, S] := by
  obtain ⟨⟨c, d, s', rfl, h1, c', d', s'', e', h2, c'', e''⟩, S, hS, hok⟩ := h
  obtain ⟨rfl, rfl⟩ : d' = c'' ∧ s'' = [] := by simpa using e''
  obtain ⟨rfl, rfl⟩ : d = c' ∧ s' = [d'] := by simpa using e'
  obtain rfl : d' = S := by simpa using hS
  obtain ⟨a, ha, rfl⟩ := (stepLabel_E i c d).1 h1
  obtain ⟨b, hb, rfl⟩ := (stepLabel_E j d d').1 h2
  rw [Finset.mem_insert, not_or] at ha
  exact ⟨d', a, b, ha.2, hb, ha.1, hok, rfl⟩

/-- The paths of the word `E E E`: a subset of the weight and three different elements added
to it, first `c`, then `b` and then `a`. -/
theorem exists_of_isPath_EEE
    (h : IsPath okLabel stepLabel lam [((1 : ℤˣ), i), ((1 : ℤˣ), j), ((1 : ℤˣ), l)] s) :
    ∃ (S : Finset ι) (a b c : ι), a ∉ S ∧ b ∉ S ∧ c ∉ S ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ okLabel lam S ∧
      s = [insert a (insert b (insert c S)), insert b (insert c S), insert c S, S] := by
  obtain ⟨⟨c₀, d, s', rfl, h1, c', d', s'', e', h2, c'', d'', s''', e'', h3, c''', e'''⟩,
    S, hS, hok⟩ := h
  obtain ⟨rfl, rfl⟩ : d'' = c''' ∧ s''' = [] := by simpa using e'''
  obtain ⟨rfl, rfl⟩ : d' = c'' ∧ s'' = [d''] := by simpa using e''
  obtain ⟨rfl, rfl⟩ : d = c' ∧ s' = [d', d''] := by simpa using e'
  obtain rfl : d'' = S := by simpa using hS
  obtain ⟨a, ha, rfl⟩ := (stepLabel_E i c₀ d).1 h1
  obtain ⟨b, hb, rfl⟩ := (stepLabel_E j d d').1 h2
  obtain ⟨c, hc, rfl⟩ := (stepLabel_E l d' d'').1 h3
  simp only [Finset.mem_insert, not_or] at ha hb
  exact ⟨d'', a, b, c, ha.2.2, hb.2, hc, ha.1, ha.2.1, hb.1, hok, rfl⟩

/-- The paths of the word `E F`: a subset, an element `y` added to it to give the subset of the
weight, and an element `x` added to it. -/
theorem exists_of_isPath_EF
    (h : IsPath okLabel stepLabel lam [((1 : ℤˣ), i), ((-1 : ℤˣ), j)] s) :
    ∃ (B : Finset ι) (x y : ι), x ∉ B ∧ y ∉ B ∧ okLabel lam (insert y B) ∧
      s = [insert x B, B, insert y B] := by
  obtain ⟨⟨c, d, s', rfl, h1, c', d', s'', e', h2, c'', e''⟩, S, hS, hok⟩ := h
  obtain ⟨rfl, rfl⟩ : d' = c'' ∧ s'' = [] := by simpa using e''
  obtain ⟨rfl, rfl⟩ : d = c' ∧ s' = [d'] := by simpa using e'
  obtain rfl : d' = S := by simpa using hS
  obtain ⟨x, hx, rfl⟩ := (stepLabel_E i c d).1 h1
  obtain ⟨y, hy, rfl⟩ := (stepLabel_F j d d').1 h2
  exact ⟨d, x, y, hx, hy, hok, rfl⟩

/-- The paths of the word `F E`: either a subset `A` of the weight and an element added to it
and removed again, or a subset `B` with an element `y` added to give the subset of the weight,
then `x` added and `y` removed. -/
theorem exists_of_isPath_FE
    (h : IsPath okLabel stepLabel lam [((-1 : ℤˣ), j), ((1 : ℤˣ), i)] s) :
    (∃ (A : Finset ι) (a : ι), a ∉ A ∧ okLabel lam A ∧ s = [A, insert a A, A]) ∨
      ∃ (B : Finset ι) (x y : ι), x ≠ y ∧ x ∉ B ∧ y ∉ B ∧ okLabel lam (insert y B) ∧
        s = [insert x B, insert y (insert x B), insert y B] := by
  obtain ⟨⟨c, d, s', rfl, h1, c', d', s'', e', h2, c'', e''⟩, S, hS, hok⟩ := h
  obtain ⟨rfl, rfl⟩ : d' = c'' ∧ s'' = [] := by simpa using e''
  obtain ⟨rfl, rfl⟩ : d = c' ∧ s' = [d'] := by simpa using e'
  obtain rfl : d' = S := by simpa using hS
  obtain ⟨y, hy, rfl⟩ := (stepLabel_F j c d).1 h1
  obtain ⟨a, ha, e⟩ := (stepLabel_E i _ d').1 h2
  by_cases hya : y = a
  · subst hya
    have hcd : c = d' := by
      rw [← Finset.erase_insert hy, e, Finset.erase_insert ha]
    subst hcd
    exact Or.inl ⟨c, y, hy, hok, rfl⟩
  · right
    have hyd : y ∈ d' := by
      have : y ∈ insert a d' := e ▸ Finset.mem_insert_self y c
      exact (Finset.mem_insert.1 this).resolve_left hya
    have hac : a ∈ c := by
      have : a ∈ insert y c := e ▸ Finset.mem_insert_self a d'
      exact (Finset.mem_insert.1 this).resolve_left (Ne.symm hya)
    have hc : c = insert a (c.erase a) := (Finset.insert_erase hac).symm
    have hd : d' = insert y (c.erase a) := by
      have h3 : d' = (insert y c).erase a := by rw [e, Finset.erase_insert ha]
      rw [h3, Finset.erase_insert_of_ne hya]
    refine ⟨c.erase a, a, y, Ne.symm hya, Finset.notMem_erase a c, ?_, hd ▸ hok, ?_⟩
    · exact fun hy' => hy (Finset.mem_of_mem_erase hy')
    · rw [← hc, ← hd]

end Paths

section Chains

omit [Fintype ι]

/-- A subset is a chain of the empty word. -/
theorem isChain_nil (S : Finset ι) :
    IsChain (stepLabel (ι := ι)) ([] : List (Letter (Fin 1))) [S] := ⟨S, rfl⟩

/-- A subset and a further element give a chain of `E`. -/
theorem isChain_E (i : Fin 1) {S : Finset ι} {a : ι} (ha : a ∉ S) :
    IsChain stepLabel [((1 : ℤˣ), i)] [insert a S, S] :=
  ⟨_, _, [], rfl, (stepLabel_E i _ _).2 ⟨a, ha, rfl⟩, S, rfl⟩

/-- A subset and two further elements give a chain of `E E`. -/
theorem isChain_EE (i j : Fin 1) {S : Finset ι} {a b : ι} (ha : a ∉ S) (hb : b ∉ S)
    (hab : a ≠ b) :
    IsChain stepLabel [((1 : ℤˣ), i), ((1 : ℤˣ), j)] [insert a (insert b S), insert b S, S] :=
  ⟨_, _, [S], rfl, (stepLabel_E i _ _).2 ⟨a, by simp [ha, hab], rfl⟩, isChain_E j hb⟩

/-- A subset with an element added and removed again is a chain of `F E`. -/
theorem isChain_FE_self (i j : Fin 1) {A : Finset ι} {a : ι} (ha : a ∉ A) :
    IsChain stepLabel [((-1 : ℤˣ), j), ((1 : ℤˣ), i)] [A, insert a A, A] :=
  ⟨_, _, [A], rfl, (stepLabel_F j _ _).2 ⟨a, ha, rfl⟩, isChain_E i ha⟩

/-- A subset with an element removed and added again is a chain of `E F`. -/
theorem isChain_EF_self (i j : Fin 1) {A : Finset ι} {x : ι} (hx : x ∈ A) :
    IsChain stepLabel [((1 : ℤˣ), i), ((-1 : ℤˣ), j)] [A, A.erase x, A] :=
  ⟨_, _, [A], rfl,
    (stepLabel_E i _ _).2 ⟨x, Finset.notMem_erase x A, (Finset.insert_erase hx).symm⟩,
    _, _, [], rfl,
    (stepLabel_F j _ _).2 ⟨x, Finset.notMem_erase x A, (Finset.insert_erase hx).symm⟩, A, rfl⟩

/-- A subset and two further elements give a chain of `E F`. -/
theorem isChain_EF (i j : Fin 1) {B : Finset ι} {x y : ι} (hx : x ∉ B) (hy : y ∉ B) :
    IsChain stepLabel [((1 : ℤˣ), i), ((-1 : ℤˣ), j)] [insert x B, B, insert y B] :=
  ⟨_, _, [insert y B], rfl, (stepLabel_E i _ _).2 ⟨x, hx, rfl⟩,
    _, _, [], rfl, (stepLabel_F j _ _).2 ⟨y, hy, rfl⟩, _, rfl⟩

/-- Two subsets that differ by exchanging an element meet in their common part. -/
theorem insert_inter_insert {B : Finset ι} {x y : ι} (hxy : x ≠ y) (hx : x ∉ B) (hy : y ∉ B) :
    insert x B ∩ insert y B = B := by
  ext z
  simp only [Finset.mem_inter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | h, rfl | h'⟩
    · exact absurd rfl hxy
    · exact h'
    · exact h
    · exact h
  · exact fun h => ⟨Or.inr h, Or.inr h⟩

/-- The elements of a subset with a new element that are not in the subset. -/
theorem insert_sdiff_self' {S : Finset ι} {a : ι} (ha : a ∉ S) : insert a S \ S = {a} := by
  rw [Finset.insert_sdiff_of_notMem _ ha, Finset.sdiff_self]
  rfl

/-- The elements of a subset with a new element that are not in the subset with another new
element. -/
theorem insert_sdiff_insert {B : Finset ι} {x y : ι} (hxy : x ≠ y) (hx : x ∉ B) :
    insert x B \ insert y B = {x} := by
  ext z
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
  constructor
  · rintro ⟨rfl | h, -, h'⟩
    · rfl
    · exact absurd h h'
  · rintro rfl
    exact ⟨Or.inl rfl, hxy, hx⟩

end Chains

section Local

/-- The local operator of a dot: the scalar `t_a` on the strand `E` that adds `a`. -/
noncomputable def locDot : List (Finset ι) → (List (Finset ι) →₀ K)
  | [C, A] => ∑ a ∈ C \ A, t a • Finsupp.single [C, A] 1
  | _ => 0

/-- The local operator of a crossing of two strands `E E` that add `a` and then `b`: the sum of
the path and of the path that adds `b` and then `a`, divided by `t_a - t_b`. -/
noncomputable def locCross : List (Finset ι) → (List (Finset ι) →₀ K)
  | [C, B, A] => ∑ a ∈ C \ B, ∑ b ∈ B \ A,
      (t a - t b)⁻¹ • (Finsupp.single [C, B, A] 1 + Finsupp.single [C, insert a A, A] 1)
  | _ => 0

/-- The local operator of the unit `η`: the sum of the paths of `F E` that add an element and
remove it again. -/
noncomputable def locUnit : List (Finset ι) → (List (Finset ι) →₀ K)
  | [A] => ∑ a ∈ Aᶜ, Finsupp.single [A, insert a A, A] 1
  | _ => 0

/-- The local operator of the counit `ε`: the paths of `E F` that remove an element and add it
again go to their subset, and the other paths to zero. -/
noncomputable def locCounit : List (Finset ι) → (List (Finset ι) →₀ K)
  | [C, _, A] => if C = A then Finsupp.single [A] 1 else 0
  | _ => 0

/-- The local operator of the generator `ψ` at the weight `lam`, from `F E` to `E F`. -/
noncomputable def locPsi (lam : ℤ) : List (Finset ι) → (List (Finset ι) →₀ K)
  | [C, B, A] =>
    if C = A then
      ∑ a ∈ B \ A, ∑ j ∈ A, psiCoeff t A lam j a • Finsupp.single [A, A.erase j, A] 1
    else ∑ a ∈ C \ A, ∑ j ∈ A \ C, (t j - t a) • Finsupp.single [C, C ∩ A, A] 1
  | _ => 0

/-- The local operator of the generator `φ_n` at the weight `lam`, from the empty word to
`E F`. -/
noncomputable def locPhi (lam : ℤ) (n : ℕ) : List (Finset ι) → (List (Finset ι) →₀ K)
  | [A] => ∑ j ∈ A, phiCoeff t A lam j n • Finsupp.single [A, A.erase j, A] 1
  | _ => 0

/-- The local operator of the generator `χ_n` at the weight `lam`, from `F E` to the empty
word. -/
noncomputable def locChi (lam : ℤ) (n : ℕ) : List (Finset ι) → (List (Finset ι) →₀ K)
  | [C, B, A] => if C = A then ∑ a ∈ B \ A, chiCoeff t A lam n a • Finsupp.single [A] 1 else 0
  | _ => 0

/-- The local operators of the fixed-point model of Rouquier's 2-category of `sl₂`. -/
noncomputable def loc : Gen (Fin 1) ℤ (InvGen coroot) → List (Finset ι) →
    (List (Finset ι) →₀ K)
  | Sum.inl _ => locDot t
  | Sum.inr (Sum.inl _) => locCross t
  | Sum.inr (Sum.inr (Sum.inl _)) => locUnit
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => locCounit
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, _, lam))))) => locPsi t lam
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(_, lam), n⟩))))) => locPhi t lam n
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(_, lam), n⟩))))) => locChi t lam n

end Local

section Apply

variable {t}

omit [Fintype ι] in
/-- The local operator of a dot on the strand that adds `a`. -/
theorem locDot_apply {S : Finset ι} {a : ι} (ha : a ∉ S) :
    locDot t [insert a S, S] = t a • Finsupp.single [insert a S, S] 1 := by
  rw [locDot, insert_sdiff_self' ha, Finset.sum_singleton]

omit [Fintype ι] in
/-- The local operator of a crossing on the strands that add `a` and `b`. -/
theorem locCross_apply {S : Finset ι} {a b : ι} (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) :
    locCross t [insert a (insert b S), insert b S, S] =
      (t a - t b)⁻¹ • (Finsupp.single [insert a (insert b S), insert b S, S] 1 +
        Finsupp.single [insert b (insert a S), insert a S, S] 1) := by
  rw [locCross, insert_sdiff_self' (by simp [ha, hab]), insert_sdiff_self' hb,
    Finset.sum_singleton, Finset.sum_singleton, Finset.insert_comm a b S]

/-- The local operator of the unit on a subset. -/
theorem locUnit_apply (A : Finset ι) :
    (locUnit [A] : List (Finset ι) →₀ K) = ∑ a ∈ Aᶜ, Finsupp.single [A, insert a A, A] 1 :=
  rfl

omit [Fintype ι] in
/-- The local operator of the counit on three subsets. -/
theorem locCounit_apply (C B A : Finset ι) :
    (locCounit [C, B, A] : List (Finset ι) →₀ K) = if C = A then Finsupp.single [A] 1 else 0 :=
  rfl

/-- The local operator of `ψ` on a path that adds `a` and removes it again. -/
theorem locPsi_self {A : Finset ι} {a : ι} (ha : a ∉ A) (lam : ℤ) :
    locPsi t lam [A, insert a A, A] =
      ∑ j ∈ A, psiCoeff t A lam j a • Finsupp.single [A, A.erase j, A] 1 := by
  rw [locPsi, if_pos rfl, insert_sdiff_self' ha, Finset.sum_singleton]

omit [Fintype ι] in
/-- Two subsets that differ by exchanging an element are different. -/
theorem insert_ne_insert {B : Finset ι} {x y : ι} (hxy : x ≠ y) (hx : x ∉ B) :
    insert x B ≠ insert y B := fun h =>
  hx ((Finset.mem_insert.1 (h ▸ Finset.mem_insert_self x B)).resolve_left hxy)

/-- The local operator of `ψ` on a path that adds `y` and removes `x`. -/
theorem locPsi_ne {B : Finset ι} {x y : ι} (hxy : x ≠ y) (hx : x ∉ B) (hy : y ∉ B) (lam : ℤ) :
    locPsi t lam [insert x B, insert y (insert x B), insert y B] =
      (t y - t x) • Finsupp.single [insert x B, B, insert y B] 1 := by
  rw [locPsi, if_neg (insert_ne_insert hxy hx), insert_sdiff_insert hxy hx,
    insert_sdiff_insert hxy.symm hy, Finset.sum_singleton, Finset.sum_singleton,
    insert_inter_insert hxy hx hy]

/-- The local operator of `φ_n` on a subset. -/
theorem locPhi_apply (A : Finset ι) (lam : ℤ) (n : ℕ) :
    locPhi t lam n [A] = ∑ j ∈ A, phiCoeff t A lam j n • Finsupp.single [A, A.erase j, A] 1 :=
  rfl

/-- The local operator of `χ_n` on a path that adds `a` and removes it again. -/
theorem locChi_self {A : Finset ι} {a : ι} (ha : a ∉ A) (lam : ℤ) (n : ℕ) :
    locChi t lam n [A, insert a A, A] = chiCoeff t A lam n a • Finsupp.single [A] 1 := by
  rw [locChi, if_pos rfl, insert_sdiff_self' ha, Finset.sum_singleton]

/-- The local operator of `χ_n` vanishes on a path that adds `y` and removes `x`. -/
theorem locChi_ne {B : Finset ι} {x y : ι} (hxy : x ≠ y) (hx : x ∉ B) (lam : ℤ) (n : ℕ) :
    locChi t lam n [insert x B, insert y (insert x B), insert y B] = 0 := by
  rw [locChi, if_neg (insert_ne_insert hxy hx)]

variable (t) in
/-- The local operators send a path of the source of a generator to a combination of chains of
its target with the same first and last subset. -/
theorem loc_mem (g : Gen (Fin 1) ℤ (InvGen coroot)) (s : List (Finset ι))
    (hs : IsPath okLabel stepLabel (Gen.reg (invReg coroot) g) (Gen.dom (invDom coroot) g) s) :
    loc t g s ∈ Finsupp.supported K K
      {s' | IsChain stepLabel (Gen.cod (invCod coroot) g) s' ∧ s'.head? = s.head? ∧
        s'.getLast? = s.getLast?} := by
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨⟨i, lam⟩, n⟩ |
    ⟨⟨i, lam⟩, n⟩
  · simp only [Gen.reg, Gen.dom, Gen.cod] at hs ⊢
    obtain ⟨S, a, ha, -, rfl⟩ := exists_of_isPath_E hs
    rw [show loc t (Sum.inl (i, lam)) = locDot t from rfl, locDot_apply ha]
    exact Submodule.smul_mem _ _ (Finsupp.single_mem_supported K 1 ⟨isChain_E i ha, rfl, rfl⟩)
  · simp only [Gen.reg, Gen.dom, Gen.cod] at hs ⊢
    obtain ⟨S, a, b, ha, hb, hab, -, rfl⟩ := exists_of_isPath_EE hs
    rw [show loc t (Sum.inr (Sum.inl (i, j, lam))) = locCross t from rfl,
      locCross_apply ha hb hab]
    refine Submodule.smul_mem _ _ (Submodule.add_mem _
      (Finsupp.single_mem_supported K 1 ⟨isChain_EE j i ha hb hab, rfl, rfl⟩)
      (Finsupp.single_mem_supported K 1 ⟨isChain_EE j i hb ha hab.symm, ?_, rfl⟩))
    rw [Finset.insert_comm]
    rfl
  · simp only [Gen.reg, Gen.dom, Gen.cod] at hs ⊢
    obtain ⟨A, -, rfl⟩ := exists_of_isPath_nil hs
    rw [show loc t (Sum.inr (Sum.inr (Sum.inl (i, lam)))) = locUnit from rfl, locUnit_apply]
    refine Submodule.sum_mem _ fun a ha => ?_
    exact Finsupp.single_mem_supported K 1
      ⟨isChain_FE_self i i (Finset.mem_compl.1 ha), rfl, rfl⟩
  · simp only [Gen.reg, Gen.dom, Gen.cod] at hs ⊢
    obtain ⟨B, x, y, hx, hy, -, rfl⟩ := exists_of_isPath_EF hs
    rw [show loc t (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, lam))))) = locCounit from rfl,
      locCounit_apply]
    split_ifs with h
    · refine Finsupp.single_mem_supported K 1 ⟨isChain_nil _, ?_, rfl⟩
      simp [h]
    · exact zero_mem _
  · simp only [Gen.reg, Gen.dom, Gen.cod, invReg, invDom, invCod] at hs ⊢
    rw [show loc t (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j, lam)))))) =
      locPsi t lam from rfl]
    rcases exists_of_isPath_FE hs with ⟨A, a, ha, -, rfl⟩ | ⟨B, x, y, hxy, hx, hy, -, rfl⟩
    · rw [locPsi_self ha]
      refine Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ ?_
      exact Finsupp.single_mem_supported K 1 ⟨isChain_EF_self i j hx, rfl, rfl⟩
    · rw [locPsi_ne hxy hx hy]
      exact Submodule.smul_mem _ _
        (Finsupp.single_mem_supported K 1 ⟨isChain_EF i j hx hy, rfl, rfl⟩)
  · simp only [Gen.reg, Gen.dom, Gen.cod, invReg, invDom, invCod] at hs ⊢
    obtain ⟨A, -, rfl⟩ := exists_of_isPath_nil hs
    rw [show loc t (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(i, lam), n⟩)))))) =
      locPhi t lam n from rfl, locPhi_apply]
    refine Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ ?_
    exact Finsupp.single_mem_supported K 1 ⟨isChain_EF_self i i hx, rfl, rfl⟩
  · simp only [Gen.reg, Gen.dom, Gen.cod, invReg, invDom, invCod] at hs ⊢
    rw [show loc t (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(i, lam), n⟩)))))) =
      locChi t lam n from rfl]
    rcases exists_of_isPath_FE hs with ⟨A, a, ha, -, rfl⟩ | ⟨B, x, y, hxy, hx, hy, -, rfl⟩
    · rw [locChi_self ha]
      exact Submodule.smul_mem _ _
        (Finsupp.single_mem_supported K 1 ⟨isChain_nil _, rfl, rfl⟩)
    · rw [locChi_ne hxy hx]
      exact zero_mem _

end Apply

end KacMoody.FixedPoint
