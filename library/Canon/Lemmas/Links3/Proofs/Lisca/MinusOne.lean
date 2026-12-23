/-
The shapes of excess minus one are the standard subsets with Lisca's invariant `-1`.
-/
import Canon.Lemmas.Knot.SliceRibbon.Lisca.Standard
import Canon.Lemmas.Links3.Proofs.Lisca.Pairs

/-!
# The shapes of excess minus one

The proof of Lisca's theorem finds three shapes of single paths of excess `-1`.  In a suitable order
the rows of such a configuration form a standard subset of the diagonal lattice of one of Lisca's
three types with `I(S) = -1`, and every such subset arises.  The shapes also record the places of
the two basis vectors that occur in exactly two of the vectors; by the classification of the
configurations of excess `-1` the string determines them.

## Main results

* `Published3.Links.LiscaMinusOne.isShapeThree_iff`, `isShapeFour_iff`, `isShapeFive_iff`: the three
  types.
* `Published3.Links.LiscaMinusOne.isShapeMinusOne_iff`: all of them.
-/

namespace Published3.Links.LiscaMinusOne

open Finset Knot.SliceRibbon Published3.Links.LiscaSubset

variable {n : ℕ} {v : ℕ → ℕ → ℤ} {R C : Finset ℕ}

/-- The rows along a single path, numbered. -/
private theorem exists_ofFn_eq (h : Lisca.IsConfig v R C) (γ : Fin n ≃ C) {Z : List ℕ}
    (hZ : Lisca.IsStd v R C Z) : ∃ ρ : Fin n ≃ R, (List.ofFn fun i => (ρ i : ℕ)) = Z := by
  have hn : n = Z.length := by
    rw [← List.toFinset_card_of_nodup hZ.nodup, hZ.rows, h.card_eq, ← Fintype.card_coe,
      ← Fintype.card_congr γ, Fintype.card_fin]
  subst hn
  exact ⟨(hZ.nodup.getEquiv Z).trans
    (Equiv.subtypeEquivRight fun x => by rw [← hZ.rows, List.mem_toFinset]), List.ofFn_get Z⟩

variable (ρ : Fin n ≃ R) (γ : Fin n ≃ C)

/-- The string consists of the squares of the rows. -/
private theorem string_eq : Published3.Lisca.string (vectors v ρ γ) =
    Lisca.wts v C (List.ofFn fun i => (ρ i : ℕ)) := by
  rw [Lisca.wts, List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => (γ.sum_comp fun k => v (ρ i) k * v (ρ i) k).trans
    (Finset.sum_coe_sort C fun k => v (ρ i) k * v (ρ i) k))

/-- The excess can be read off the string. -/
private theorem configExcess_eq_string : Lisca.configExcess v R C =
    Knot.SliceRibbon.Lisca.excess (Published3.Lisca.string (vectors v ρ γ)) := by
  rw [configExcess_eq ρ γ, Published3.Lisca.excess, Knot.SliceRibbon.Lisca.excess,
    Published3.Lisca.string, List.map_ofFn, List.sum_ofFn]
  rfl

/-- A right grown path of excess `-1`, by its string and by the places of the two columns. -/
theorem isRightGrown_iff (h : Lisca.IsConfig v R C) {Pl Pr N : List ℕ} {T x y i j : ℕ} {w : ℤ}
    {p q : List ℤ} (hZ : (List.ofFn fun i => (ρ i : ℕ)) = Pl ++ T :: (Pr ++ N))
    (hp : p.length = Pl.length) (hq : q.length = Pr.length)
    (he : Knot.SliceRibbon.Lisca.excess (p ++ q) + w = 2)
    (hi : (Pl ++ T :: (Pr ++ N))[i]? = some x) (hj : (Pl ++ T :: (Pr ++ N))[j]? = some y)
    (hij : i < j) (hil : i ≠ Pl.length) (hPr : Pr ≠ []) :
    (Published3.Lisca.IsStandardSubset (vectors v ρ γ) ∧
      Published3.Lisca.string (vectors v ρ γ) =
        p ++ (w + N.length) :: (q ++ List.replicate N.length 2) ∧
      pairs (vectors v ρ γ) = {{Pl.length + 1, n}, {i + 1, j + 1}}) ↔
      (∃ cl co, Lisca.IsRightGrown v R C Pl T Pr N w cl co x y) ∧
        Lisca.wts v C Pl = p ∧ Lisca.wts v C Pr = q := by
  have hn := congrArg List.length hZ
  rw [List.length_ofFn, List.length_append, List.length_cons, List.length_append] at hn
  have hPr' := List.length_pos_of_ne_nil hPr
  have hstr : Published3.Lisca.string (vectors v ρ γ) =
      p ++ (w + N.length) :: (q ++ List.replicate N.length 2) ↔
      (Lisca.wts v C Pl = p ∧ Lisca.wts v C Pr = q) ∧ Lisca.ip v C T T = w + N.length ∧
        ∀ x ∈ N, Lisca.ip v C x x = 2 := by
    rw [string_eq, hZ, Lisca.wts_append, Lisca.wts_cons, Lisca.wts_append]
    constructor
    · intro e
      obtain ⟨e1, e2⟩ := List.append_inj e (by simp [Lisca.wts, hp])
      obtain ⟨e2, e3⟩ := List.cons.inj e2
      obtain ⟨e3, e4⟩ := List.append_inj e3 (by simp [Lisca.wts, hq])
      exact ⟨⟨e1, e3⟩, e2, List.map_eq_replicate_iff.1 e4⟩
    · rintro ⟨⟨e1, e3⟩, e2, e4⟩
      rw [e1, e2, e3, Lisca.wts, List.map_eq_replicate_iff.2 e4]
  have hI : Published3.Lisca.string (vectors v ρ γ) =
      p ++ (w + N.length) :: (q ++ List.replicate N.length 2) → Lisca.configExcess v R C = -1 := by
    intro e
    rw [configExcess_eq_string ρ γ, e]
    simp only [Lisca.excess_append, Lisca.excess_cons] at he ⊢
    have : Knot.SliceRibbon.Lisca.excess (List.replicate N.length 2) = -N.length := by
      simp [Knot.SliceRibbon.Lisca.excess]
    omega
  rw [← hZ, List.getElem?_eq_some_iff] at hi hj
  obtain ⟨hi, rfl⟩ := hi
  obtain ⟨hj, rfl⟩ := hj
  rw [List.getElem_ofFn, List.getElem_ofFn]
  rw [List.length_ofFn] at hi hj
  obtain ⟨a, ha⟩ : ∃ a : Fin n, (a : ℕ) = Pl.length := ⟨⟨_, by omega⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin n, (b : ℕ) + 1 = n := ⟨⟨n - 1, by omega⟩, by simp; omega⟩
  have hT' : (ρ a : ℕ) = T := by
    have := List.getElem_of_eq hZ (i := a) (by simp)
    rw [List.getElem_ofFn, Fin.eta] at this
    simp [this, ha]
  have hlast : (T :: (Pr ++ N)).getLast? = some (ρ b : ℕ) := by
    rw [← Lisca.getLast?_append_cons Pl, ← hZ, List.getLast?_eq_getElem?, List.length_ofFn,
      show n - 1 = b by omega]
    simp
  have hne : ({(a : ℕ) + 1, (b : ℕ) + 1} : Finset ℕ) ≠ {i + 1, j + 1} := fun e => by
    have := e ▸ mem_insert_self (i + 1) {j + 1}
    rw [mem_insert, mem_singleton] at this
    omega
  have key := fun hI hstd => pairs_eq_iff_isPairCol ρ γ h hstd (m := 2) hI (by norm_num)
    (i := ![a, ⟨i, hi⟩]) (j := ![b, ⟨j, hj⟩]) (Fin.forall_fin_two.2 ⟨fun e => by
      have : (a : ℕ) = b := congrArg Fin.val e
      omega, fun e => hij.ne (congrArg Fin.val e)⟩) fun c d e => by
        fin_cases c <;> fin_cases d
        exacts [rfl, absurd e hne, absurd e.symm hne, rfl]
  rw [show univ.val.map (fun c : Fin 2 =>
      ({(![a, ⟨i, hi⟩] c : ℕ) + 1, (![b, ⟨j, hj⟩] c : ℕ) + 1} : Finset ℕ)) =
    {{(a : ℕ) + 1, (b : ℕ) + 1}, {i + 1, j + 1}} from rfl, ha, hb] at key
  rw [← isStd_iff ρ γ h]
  constructor
  · rintro ⟨hstd, hs, hp⟩
    obtain ⟨c, hc, hall⟩ := (key (hI hs) hstd).1 hp
    obtain ⟨hpq, hT, hN⟩ := hstr.1 hs
    refine ⟨⟨c 0, c 1, hZ ▸ hstd, hN, hT, fun x hx => ?_, hc 1, fun k x y hk =>
      (Fin.exists_fin_two.1 (hall k x y hk)).imp Eq.symm Eq.symm⟩, hpq⟩
    rw [hlast, Option.mem_some_iff] at hx
    rw [← hx, ← hT']
    exact hc 0
  · rintro ⟨⟨cl, co, hG⟩, hpq⟩
    have hstd := hZ.symm ▸ hG.isStd
    have hs := hstr.2 ⟨hpq, hG.weight, hG.twos⟩
    exact ⟨hstd, hs, (key (hI hs) hstd).2 ⟨![cl, co], Fin.forall_fin_two.2
      ⟨hT' ▸ hG.pairLast _ hlast, hG.pairOther⟩, fun k x y hp => Fin.exists_fin_two.2
        ((hG.only k x y hp).imp Eq.symm Eq.symm)⟩⟩

/-- The places of the basis vectors that occur in exactly two of the vectors, for each type. -/
private def places (k : Fin 3) (s t : ℕ) : Multiset (Finset ℕ) :=
  ![{{2, s + t + 4}, {3, t + 4}}, {{2, t + 4}, {3, s + t + 4}}, {{2, 4}, {3, s + t + 5}}] k

/-- A list with three first entries, cut at a place. -/
private theorem exists_split {Z : List ℕ} {s t : ℕ} (h : Z.length = s + t + 4) :
    ∃ A B Cc M E N, Z = A :: B :: Cc :: (M ++ E :: N) ∧ M.length = t ∧ N.length = s := by
  obtain _ | ⟨A, _ | ⟨B, _ | ⟨Cc, Z⟩⟩⟩ := Z
  iterate 3 exact absurd h (by simp only [List.length_nil, List.length_cons]; omega)
  obtain ⟨E, N, hE⟩ := List.exists_cons_of_length_pos (l := Z.drop t) (by simp at h ⊢; omega)
  refine ⟨A, B, Cc, Z.take t, E, N, by rw [← hE, List.take_append_drop], ?_, ?_⟩
  · simp at h ⊢
    omega
  · have := congrArg List.length hE
    simp at h this
    omega

/-- The squares of a string of twos with a last entry. -/
private theorem wts_concat_iff {M : List ℕ} {E : ℕ} {c : ℤ} :
    Lisca.wts v C (M ++ [E]) = List.replicate M.length 2 ++ [c] ↔
      Lisca.ip v C E E = c ∧ ∀ x ∈ M, Lisca.ip v C x x = 2 := by
  rw [Lisca.wts_append, ← List.map_eq_replicate_iff, and_comm]
  simp [Lisca.wts]

/-- The first shape with given rows. -/
private theorem three_iff (h : Lisca.IsConfig v R C) {A B Cc E : ℕ} {M N : List ℕ}
    (hZ : (List.ofFn fun i => (ρ i : ℕ)) = [A] ++ B :: (Cc :: (M ++ [E]) ++ N)) :
    Published3.Lisca.IsMinusOneType 0 N.length M.length (vectors v ρ γ) ∧
      pairs (vectors v ρ γ) = places 0 N.length M.length ↔
      (∃ cl co, Lisca.IsRightGrown v R C [A] B (Cc :: (M ++ [E])) N 2 cl co Cc E) ∧
        Lisca.ip v C A A = M.length + 2 ∧ Lisca.ip v C Cc Cc = 3 ∧ Lisca.ip v C E E = 4 ∧
          ∀ x ∈ M, Lisca.ip v C x x = 2 := by
  have hn : n = N.length + M.length + 4 := by
    have := congrArg List.length hZ
    simp at this
    omega
  have key := isRightGrown_iff ρ γ h hZ (w := 2) (p := [(M.length + 2 : ℤ)])
    (q := 3 :: (List.replicate M.length 2 ++ [4])) (i := 2) (j := M.length + 3) (x := Cc) (y := E)
    rfl (by simp) (by simp [Knot.SliceRibbon.Lisca.excess]; ring) rfl (by simp) (by omega) (by simp)
    (by simp)
  simp only [Lisca.wts_cons (x := Cc), List.cons.injEq, wts_concat_iff] at key
  rw [Published3.Lisca.IsMinusOneType, and_assoc]
  simpa [places, add_comm (2 : ℤ), ← hn] using key

/-- The second shape with given rows. -/
private theorem four_iff (h : Lisca.IsConfig v R C) {A B Cc E : ℕ} {M N : List ℕ}
    (hZ : (List.ofFn fun i => (ρ i : ℕ)) = [A, B] ++ Cc :: (M ++ [E] ++ N)) :
    Published3.Lisca.IsMinusOneType 1 N.length M.length (vectors v ρ γ) ∧
      pairs (vectors v ρ γ) = places 1 N.length M.length ↔
      (∃ cl co, Lisca.IsRightGrown v R C [A, B] Cc (M ++ [E]) N 3 cl co B E) ∧
        Lisca.ip v C A A = M.length + 2 ∧ Lisca.ip v C B B = 2 ∧ Lisca.ip v C E E = 4 ∧
          ∀ x ∈ M, Lisca.ip v C x x = 2 := by
  have hn : n = N.length + M.length + 4 := by
    have := congrArg List.length hZ
    simp at this
    omega
  have key := isRightGrown_iff ρ γ h hZ (w := 3) (p := [(M.length + 2 : ℤ), 2])
    (q := List.replicate M.length 2 ++ [4]) (i := 1) (j := M.length + 3) (x := B) (y := E)
    rfl (by simp) (by simp [Knot.SliceRibbon.Lisca.excess]; ring) rfl (by simp) (by omega) (by simp)
    (by simp)
  simp only [wts_concat_iff] at key
  rw [Published3.Lisca.IsMinusOneType, and_assoc]
  simpa [places, add_comm (3 : ℤ), ← hn, and_assoc, Multiset.pair_comm {3, n}] using key

/-- The third shape with given rows. -/
private theorem five_iff (h : Lisca.IsConfig v R C) {A B Cc D E : ℕ} {M N : List ℕ}
    (hZ : (List.ofFn fun i => (ρ i : ℕ)) = [A, B] ++ Cc :: (D :: (M ++ [E]) ++ N)) :
    Published3.Lisca.IsMinusOneType 2 N.length M.length (vectors v ρ γ) ∧
      pairs (vectors v ρ γ) = places 2 N.length M.length ↔
      (∃ cl co, Lisca.IsRightGrown v R C [A, B] Cc (D :: (M ++ [E])) N 3 cl co B D) ∧
        Lisca.ip v C A A = M.length + 3 ∧ Lisca.ip v C B B = 2 ∧ Lisca.ip v C D D = 3 ∧
          Lisca.ip v C E E = 3 ∧ ∀ x ∈ M, Lisca.ip v C x x = 2 := by
  have hn : n = N.length + M.length + 5 := by
    have := congrArg List.length hZ
    simp at this
    omega
  have key := isRightGrown_iff ρ γ h hZ (w := 3) (p := [(M.length + 3 : ℤ), 2])
    (q := 3 :: (List.replicate M.length 2 ++ [3])) (i := 1) (j := 3) (x := B) (y := D)
    rfl (by simp) (by simp [Knot.SliceRibbon.Lisca.excess]) rfl rfl (by omega) (by simp) (by simp)
  simp only [Lisca.wts_cons (x := D), List.cons.injEq, wts_concat_iff] at key
  rw [Published3.Lisca.IsMinusOneType, and_assoc]
  simpa [places, add_comm (3 : ℤ), ← hn, and_assoc, Multiset.pair_comm {3, n}] using key

/-- The number of rows of a type. -/
private theorem length_eq {k : Fin 3} {s t : ℕ}
    (hT : Published3.Lisca.IsMinusOneType k s t (vectors v ρ γ)) :
    (List.ofFn fun i => (ρ i : ℕ)).length = s + t + ![4, 4, 5] k := by
  have := congrArg List.length hT.2
  rw [List.length_ofFn]
  fin_cases k <;> simp [Published3.Lisca.string, -List.ofFn_succ] at this ⊢ <;> omega

omit ρ

/-- The first shape, with the places of the two basis vectors. -/
private theorem shapeThree_iff (h : Lisca.IsConfig v R C) : Lisca.IsShapeThree v R C ↔
    ∃ s t, ∃ ρ : Fin n ≃ R, Published3.Lisca.IsMinusOneType 0 s t (vectors v ρ γ) ∧
      pairs (vectors v ρ γ) = places 0 s t := by
  constructor
  · rintro ⟨A, B, Cc, E, M, N, cl, co, hG, hw⟩
    obtain ⟨ρ, hρ⟩ := exists_ofFn_eq h γ hG.isStd
    exact ⟨_, _, ρ, (three_iff ρ γ h hρ).2 ⟨⟨cl, co, hG⟩, hw⟩⟩
  · rintro ⟨s, t, ρ, hT⟩
    obtain ⟨A, B, Cc, M, E, N, hZ, rfl, rfl⟩ := exists_split (length_eq ρ γ hT.1)
    obtain ⟨⟨cl, co, hG⟩, hw⟩ := (three_iff ρ γ h (A := A) (B := B) (Cc := Cc) (E := E) (M := M)
      (N := N) (by simpa using hZ)).1 hT
    exact ⟨A, B, Cc, E, M, N, cl, co, hG, hw⟩

/-- The second shape, with the places of the two basis vectors. -/
private theorem shapeFour_iff (h : Lisca.IsConfig v R C) : Lisca.IsShapeFour v R C ↔
    ∃ s t, ∃ ρ : Fin n ≃ R, Published3.Lisca.IsMinusOneType 1 s t (vectors v ρ γ) ∧
      pairs (vectors v ρ γ) = places 1 s t := by
  constructor
  · rintro ⟨A, B, Cc, E, M, N, cl, co, hG, hw⟩
    obtain ⟨ρ, hρ⟩ := exists_ofFn_eq h γ hG.isStd
    exact ⟨_, _, ρ, (four_iff ρ γ h hρ).2 ⟨⟨cl, co, hG⟩, hw⟩⟩
  · rintro ⟨s, t, ρ, hT⟩
    obtain ⟨A, B, Cc, M, E, N, hZ, rfl, rfl⟩ := exists_split (length_eq ρ γ hT.1)
    obtain ⟨⟨cl, co, hG⟩, hw⟩ := (four_iff ρ γ h (A := A) (B := B) (Cc := Cc) (E := E) (M := M)
      (N := N) (by simpa using hZ)).1 hT
    exact ⟨A, B, Cc, E, M, N, cl, co, hG, hw⟩

/-- The third shape, with the places of the two basis vectors. -/
private theorem shapeFive_iff (h : Lisca.IsConfig v R C) : Lisca.IsShapeFive v R C ↔
    ∃ s t, ∃ ρ : Fin n ≃ R, Published3.Lisca.IsMinusOneType 2 s t (vectors v ρ γ) ∧
      pairs (vectors v ρ γ) = places 2 s t := by
  constructor
  · rintro ⟨A, B, Cc, D, E, M, N, cl, co, hG, hw⟩
    obtain ⟨ρ, hρ⟩ := exists_ofFn_eq h γ hG.isStd
    exact ⟨_, _, ρ, (five_iff ρ γ h hρ).2 ⟨⟨cl, co, hG⟩, hw⟩⟩
  · rintro ⟨s, t, ρ, hT⟩
    obtain ⟨A, B, Cc, M, E, N, hZ, hM, rfl⟩ := exists_split (s := s) (t := t + 1)
      ((length_eq ρ γ hT.1).trans (by simp; omega))
    obtain ⟨D, M, rfl⟩ := List.exists_cons_of_length_eq_add_one hM
    obtain rfl : M.length = t := by simpa using hM
    obtain ⟨⟨cl, co, hG⟩, hw⟩ := (five_iff ρ γ h (A := A) (B := B) (Cc := Cc) (D := D) (E := E)
      (M := M) (N := N) (by simpa using hZ)).1 hT
    exact ⟨A, B, Cc, D, E, M, N, cl, co, hG, hw⟩

/-- The strings of the three types. -/
private def str (k : Fin 3) (s t : ℕ) : List ℤ :=
  ![[(t + 2 : ℤ), s + 2, 3], [t + 2, 2, s + 3], [t + 3, 2, s + 3, 3]] k ++
    List.replicate t 2 ++ ![4, 4, 3] k :: List.replicate s 2

/-- The strings of the three types, reversed. -/
private theorem str_reverse (k : Fin 3) (s t : ℕ) : (str k s t).reverse = List.replicate s 2 ++
    ![4, 4, 3] k :: (List.replicate t 2 ++
      ![[3, (s + 2 : ℤ), t + 2], [s + 3, 2, t + 2], [3, s + 3, 2, t + 3]] k) := by
  fin_cases k <;> simp [str]

/-- Different types have different strings, except for the first two types with `s = 0`. -/
private theorem eq_or_of_str_eq {k k' : Fin 3} {s t s' t' : ℕ} (h : str k s t = str k' s' t') :
    k = k' ∨ s' = 0 ∧ k ≠ 2 ∧ k' ≠ 2 := by
  unfold str at h
  fin_cases k <;> fin_cases k' <;> rcases t with _ | t <;> rcases t' with _ | t' <;>
    simp [List.replicate_succ] at h ⊢ <;> omega

/-- The strings of different types are not reverse to each other, for small parameters. -/
private theorem eq_of_str_eq_reverse_small : ∀ k k' s t s' t' : Fin 3,
    str k s t = (str k' s' t').reverse → k = k' := by
  decide +kernel

/-- The strings of different types are not reverse to each other. -/
private theorem eq_of_str_eq_reverse {k k' : Fin 3} {s t s' t' : ℕ}
    (h : str k s t = (str k' s' t').reverse) : k = k' := by
  by_contra hk
  have key : ∀ {k k' : Fin 3} {s t s' t' : ℕ}, str k s t = (str k' s' t').reverse → k ≠ k' →
      (s' = 0 ∧ t ≤ 2 ∨ s' ≤ 2 ∧ t = 0 ∧ k ≠ 2) := by
    intro k k' s t s' t' h hk
    rw [str_reverse, str] at h
    rcases s' with _ | _ | _ | s' <;> fin_cases k <;> fin_cases k' <;>
      simp [List.replicate_succ] at h hk ⊢ <;> omega
  have ha := key h hk
  have hb := key (List.reverse_eq_iff.1 h.symm) (Ne.symm hk)
  obtain ⟨hs, ht, hs', ht'⟩ : s < 3 ∧ t < 3 ∧ s' < 3 ∧ t' < 3 := by omega
  exact hk (eq_of_str_eq_reverse_small k k' ⟨s, hs⟩ ⟨t, ht⟩ ⟨s', hs'⟩ ⟨t', ht'⟩ h)

/-- The rows along a single path can be listed in two orders only. -/
private theorem eq_or_eq_reverse {Z Z' : List ℕ} (hZ : Lisca.IsStd v R C Z)
    (hZ' : Lisca.IsStd v R C Z') : Z' = Z ∨ Z' = Z.reverse := by
  obtain ⟨b, hb⟩ := Lisca.eq_range'_of_isChain hZ.nodup
    (hZ.chain.imp fun _ _ ha => ha.imp (fun e => e.1) fun e => e.1)
  obtain ⟨b', hb'⟩ := Lisca.eq_range'_of_isChain hZ'.nodup
    (hZ'.chain.imp fun _ _ ha => ha.imp (fun e => e.1) fun e => e.1)
  have hlen : Z'.length = Z.length := by
    rw [← List.toFinset_card_of_nodup hZ'.nodup, ← List.toFinset_card_of_nodup hZ.nodup, hZ.rows,
      hZ'.rows]
  have hmem : ∀ x, x ∈ List.range' b' Z.length ↔ x ∈ List.range' b Z.length := fun x => by
    have h1 : x ∈ Z' ↔ x ∈ Z := by
      rw [← List.mem_toFinset, hZ'.rows, ← hZ.rows, List.mem_toFinset]
    have h2 : x ∈ Z ↔ x ∈ List.range' b Z.length := by
      rcases hb with e | e <;> conv_lhs => rw [e]
      exact List.mem_reverse
    have h3 : x ∈ Z' ↔ x ∈ List.range' b' Z.length := by
      rw [← hlen]
      rcases hb' with e | e <;> conv_lhs => rw [e]
      exact List.mem_reverse
    rw [← h2, ← h3, h1]
  have hbb : List.range' b' Z.length = List.range' b Z.length := by
    rcases Nat.eq_zero_or_pos Z.length with h0 | h0
    · rw [h0]; rfl
    · have h1 := (hmem b').1 (List.mem_range'_1.2 ⟨le_rfl, by omega⟩)
      have h2 := (hmem b).2 (List.mem_range'_1.2 ⟨le_rfl, by omega⟩)
      rw [List.mem_range'_1] at h1 h2
      rw [show b' = b by omega]
  rw [hlen, hbb] at hb'
  rcases hb with e | e <;> rcases hb' with e' | e'
  · exact .inl (e'.trans e.symm)
  · exact .inr (by rw [e', ← e])
  · exact .inr (by rw [e', e, List.reverse_reverse, List.length_reverse, List.length_range'])
  · exact .inl (e'.trans e.symm)

/-- **The string determines the places** of the basis vectors that occur in exactly two of the
vectors, by the classification of the configurations of excess `-1`. -/
private theorem exists_places (h : Lisca.IsConfig v R C) {k : Fin 3} {s t : ℕ} {ρ : Fin n ≃ R}
    (hT : Published3.Lisca.IsMinusOneType k s t (vectors v ρ γ)) :
    ∃ s t, ∃ ρ : Fin n ≃ R, Published3.Lisca.IsMinusOneType k s t (vectors v ρ γ) ∧
      pairs (vectors v ρ γ) = places k s t := by
  have hstd := (isStd_iff ρ γ h).2 hT.1
  have hI : Lisca.configExcess v R C = -1 := by
    rw [configExcess_eq_string ρ γ, hT.2]
    have hrep : ∀ k : ℕ, Knot.SliceRibbon.Lisca.excess (List.replicate k 2) = -k := fun k => by
      simp [Knot.SliceRibbon.Lisca.excess]
    fin_cases k <;> simp [Lisca.excess_append, Lisca.excess_cons, hrep] <;> ring
  obtain ⟨k', s', t', ρ', hT', hP⟩ : ∃ k s t, ∃ ρ : Fin n ≃ R,
      Published3.Lisca.IsMinusOneType k s t (vectors v ρ γ) ∧
        pairs (vectors v ρ γ) = places k s t := by
    rcases Lisca.levelOne h hstd.irreducible hstd (hstd.bridges_eq_empty h (by omega)) hI with
      hS | hS | hS
    exacts [⟨0, (shapeThree_iff γ h).1 hS⟩, ⟨1, (shapeFour_iff γ h).1 hS⟩,
      ⟨2, (shapeFive_iff γ h).1 hS⟩]
  have hs : str k s t = str k' s' t' ∨ str k s t = (str k' s' t').reverse := by
    have e : str k s t = _ := hT.2.symm.trans (string_eq ρ γ)
    have e' : str k' s' t' = _ := hT'.2.symm.trans (string_eq ρ' γ)
    rw [e, e', ← Lisca.wts_reverse]
    exact (eq_or_eq_reverse ((isStd_iff ρ' γ h).2 hT'.1) hstd).imp (congrArg _) (congrArg _)
  rcases hs.imp eq_or_of_str_eq eq_of_str_eq_reverse with (rfl | ⟨rfl, hk, hk'⟩) | rfl
  · exact ⟨s', t', ρ', hT', hP⟩
  · refine ⟨0, t', ρ', ?_⟩
    fin_cases k <;> fin_cases k' <;> simp_all [Published3.Lisca.IsMinusOneType, places]
  · exact ⟨s', t', ρ', hT', hP⟩

/-- **The first shape** of a single path of excess `-1` is the first of Lisca's types of standard
subsets with `I(S) = -1`, for the rows in a suitable order. -/
theorem isShapeThree_iff (h : Lisca.IsConfig v R C) : Lisca.IsShapeThree v R C ↔
    ∃ s t, ∃ ρ : Fin n ≃ R, Published3.Lisca.IsMinusOneType 0 s t (vectors v ρ γ) :=
  (shapeThree_iff γ h).trans ⟨fun ⟨s, t, ρ, hT, _⟩ => ⟨s, t, ρ, hT⟩,
    fun ⟨_, _, _, hT⟩ => exists_places γ h hT⟩

/-- **The second shape** of a single path of excess `-1` is the second of Lisca's types of standard
subsets with `I(S) = -1`, for the rows in a suitable order. -/
theorem isShapeFour_iff (h : Lisca.IsConfig v R C) : Lisca.IsShapeFour v R C ↔
    ∃ s t, ∃ ρ : Fin n ≃ R, Published3.Lisca.IsMinusOneType 1 s t (vectors v ρ γ) :=
  (shapeFour_iff γ h).trans ⟨fun ⟨s, t, ρ, hT, _⟩ => ⟨s, t, ρ, hT⟩,
    fun ⟨_, _, _, hT⟩ => exists_places γ h hT⟩

/-- **The third shape** of a single path of excess `-1` is the third of Lisca's types of standard
subsets with `I(S) = -1`, for the rows in a suitable order. -/
theorem isShapeFive_iff (h : Lisca.IsConfig v R C) : Lisca.IsShapeFive v R C ↔
    ∃ s t, ∃ ρ : Fin n ≃ R, Published3.Lisca.IsMinusOneType 2 s t (vectors v ρ γ) :=
  (shapeFive_iff γ h).trans ⟨fun ⟨s, t, ρ, hT, _⟩ => ⟨s, t, ρ, hT⟩,
    fun ⟨_, _, _, hT⟩ => exists_places γ h hT⟩

/-- **The shapes of a single path of excess `-1`** are Lisca's three types of standard subsets with
`I(S) = -1`, for the rows in a suitable order. -/
theorem isShapeMinusOne_iff (h : Lisca.IsConfig v R C) : Lisca.IsShapeMinusOne v R C ↔
    ∃ k s t, ∃ ρ : Fin n ≃ R, Published3.Lisca.IsMinusOneType k s t (vectors v ρ γ) := by
  rw [Lisca.IsShapeMinusOne, isShapeThree_iff γ h, isShapeFour_iff γ h, isShapeFive_iff γ h]
  exact ⟨fun h => h.elim (fun h => ⟨0, h⟩) fun h => h.elim (fun h => ⟨1, h⟩) fun h => ⟨2, h⟩,
    fun ⟨k, h⟩ => by fin_cases k; exacts [.inl h, .inr (.inl h), .inr (.inr h)]⟩

end Published3.Links.LiscaMinusOne
