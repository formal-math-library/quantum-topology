/-
The grid diagram of a valid list of real events, and the grid moves as changes of the list.
-/
import Canon.Lemmas.Grid.EventList
import Canon.Lemmas.Grid.JumpWordOrder
import Canon.Lemmas.Grid.Transpose

/-!
# Grid moves as changes of a list of events

A valid list of real events is the list of the columns of exactly one grid diagram.  The grid
moves become changes of the list: the exchange of two neighbouring events that are not
interleaved (commutation of columns), the rotation of the list (cyclic permutation of the
columns), and the splitting of an event in two at a new height (stabilization and
commutations).
-/

namespace Grid

namespace Diagram

variable {n n' : ℕ}

/-- The heights of the rows of a diagram are the heights left by the events of its list of
columns. -/
theorem range_eq_of_eq_ofFn {D : Diagram n} {β : Fin n → ℝ} {E : List (ℝ × ℝ)}
    (hE : E = List.ofFn fun j => (β (D.X j), β (D.O j))) :
    Set.range β = {y | y ∈ E.map Prod.fst} := by
  subst hE
  ext y
  simp only [Set.mem_range, Set.mem_ofPred_eq, List.map_ofFn, List.mem_ofFn, Function.comp]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨D.X.symm r, by simp⟩
  · rintro ⟨j, rfl⟩
    exact ⟨_, rfl⟩

/-- Two increasing families of heights with the same values are equal. -/
theorem heights_eq_of_eq_ofFn {D D' : Diagram n} {β β' : Fin n → ℝ} (hβ : StrictMono β)
    (hβ' : StrictMono β') {E E' : List (ℝ × ℝ)}
    (hE : E = List.ofFn fun j => (β (D.X j), β (D.O j)))
    (hE' : E' = List.ofFn fun j => (β' (D'.X j), β' (D'.O j)))
    (h : ∀ y, y ∈ E.map Prod.fst ↔ y ∈ E'.map Prod.fst) : β = β' := by
  refine (StrictMono.range_inj hβ hβ').1 ?_
  rw [range_eq_of_eq_ofFn hE, range_eq_of_eq_ofFn hE']
  ext y
  exact h y

/-- The event of the column `k` in the list of the columns of a diagram, as an optional
value. -/
theorem getElem?_of_eq_ofFn {D : Diagram n} {β : Fin n → ℝ} {E : List (ℝ × ℝ)}
    (hE : E = List.ofFn fun j => (β (D.X j), β (D.O j))) (k : Fin n) :
    E[(k : ℕ)]? = some (β (D.X k), β (D.O k)) := by
  subst hE
  simp

/-- If the heights of a diagram of grid number `n + 1` are those of a diagram of grid number
`n` and one new height, then the heights of the larger diagram are those of the smaller one
with the new height inserted at its rank. -/
theorem exists_succAbove_of_eq_ofFn {D : Diagram n} {D' : Diagram (n + 1)} {β : Fin n → ℝ}
    {β' : Fin (n + 1) → ℝ} (hβ : StrictMono β) (hβ' : StrictMono β') {E E' : List (ℝ × ℝ)}
    (hE : E = List.ofFn fun j => (β (D.X j), β (D.O j)))
    (hE' : E' = List.ofFn fun j => (β' (D'.X j), β' (D'.O j))) {h : ℝ}
    (hh : h ∉ E.map Prod.fst)
    (hmem : ∀ y, y ∈ E'.map Prod.fst ↔ y = h ∨ y ∈ E.map Prod.fst) :
    ∃ q : Fin (n + 1), β' q = h ∧ ∀ r, β' (q.succAbove r) = β r := by
  have hr := range_eq_of_eq_ofFn hE
  have hr' := range_eq_of_eq_ofFn hE'
  obtain ⟨q, hq⟩ : h ∈ Set.range β' := by
    rw [hr']
    exact (hmem h).2 (Or.inl rfl)
  refine ⟨q, hq, ?_⟩
  have hcomp : β' ∘ q.succAbove = β := by
    refine (StrictMono.range_inj (hβ'.comp (Fin.strictMono_succAbove q)) hβ).1 ?_
    ext y
    constructor
    · rintro ⟨r, rfl⟩
      have h1 : β' (q.succAbove r) ∈ Set.range β' := ⟨_, rfl⟩
      rw [hr'] at h1
      rcases (hmem _).1 h1 with h2 | h2
      · exact absurd (hβ'.injective (h2.trans hq.symm)) (Fin.succAbove_ne q r)
      · rw [hr]
        exact h2
    · intro hy
      rw [hr] at hy
      have h1 : y ∈ Set.range β' := by
        rw [hr']
        exact (hmem y).2 (Or.inr hy)
      obtain ⟨s, rfl⟩ := h1
      have hsq : s ≠ q := by
        rintro rfl
        exact hh (hq ▸ hy)
      obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hsq
      exact ⟨r, rfl⟩
  exact fun r => congrFun hcomp r

/-- A diagram whose list of columns arises from the list of another diagram by replacing one
event by two events through a new height arises from that diagram by splitting a column. -/
theorem exists_isColSplit_of_eq_ofFn {D : Diagram n} {D' : Diagram (n + 1)} {β : Fin n → ℝ}
    {β' : Fin (n + 1) → ℝ} (hβ : StrictMono β) (hβ' : StrictMono β') {E E' : List (ℝ × ℝ)}
    (hE : E = List.ofFn fun j => (β (D.X j), β (D.O j)))
    (hE' : E' = List.ofFn fun j => (β' (D'.X j), β' (D'.O j))) {x o h : ℝ}
    (hh : h ∉ E.map Prod.fst)
    (hmem : ∀ y, y ∈ E'.map Prod.fst ↔ y = h ∨ y ∈ E.map Prod.fst) (c : Fin n)
    (cO cX : Fin (n + 1))
    (hc : (cO = c.castSucc ∧ cX = c.succ) ∨ (cO = c.succ ∧ cX = c.castSucc))
    (hEc : E[(c : ℕ)]? = some (x, o)) (hX : E'[(cX : ℕ)]? = some (x, h))
    (hO : E'[(cO : ℕ)]? = some (h, o))
    (hrest : ∀ a : Fin n, a ≠ c →
      E'[if (a : ℕ) < c then (a : ℕ) else a + 1]? = E[(a : ℕ)]?) :
    ∃ q, D.IsColSplit D' c q cO cX := by
  obtain ⟨q, hq, hβq⟩ := exists_succAbove_of_eq_ofFn hβ hβ' hE hE' hh hmem
  rw [getElem?_of_eq_ofFn hE c] at hEc
  rw [getElem?_of_eq_ofFn hE' cX] at hX
  rw [getElem?_of_eq_ofFn hE' cO] at hO
  have hEc' := Option.some.inj hEc
  have hX' := Option.some.inj hX
  have hO' := Option.some.inj hO
  have hrest' : ∀ (t : Fin (n + 1)) (a : Fin n), a ≠ c →
      (β' (D'.X (splitRow c t a)), β' (D'.O (splitRow c t a))) = (β (D.X a), β (D.O a)) := by
    intro t a ha
    have h1 := hrest a ha
    rw [← val_splitRow_of_ne t ha, getElem?_of_eq_ofFn hE' (splitRow c t a),
      getElem?_of_eq_ofFn hE a] at h1
    exact Option.some.inj h1
  refine ⟨q, hc, fun a => ?_, fun a => ?_, ?_, ?_⟩
  · apply hβ'.injective
    rw [hβq]
    by_cases ha : a = c
    · subst ha
      rw [splitRow_self]
      exact (congrArg Prod.snd hO').trans (congrArg Prod.snd hEc').symm
    · exact congrArg Prod.snd (hrest' cO a ha)
  · apply hβ'.injective
    rw [hβq]
    by_cases ha : a = c
    · subst ha
      rw [splitRow_self]
      exact (congrArg Prod.fst hX').trans (congrArg Prod.fst hEc').symm
    · exact congrArg Prod.fst (hrest' cX a ha)
  · exact hβ'.injective ((congrArg Prod.snd hX').trans hq.symm)
  · exact hβ'.injective ((congrArg Prod.fst hO').trans hq.symm)

/-- The list of the columns of a grid diagram is valid. -/
theorem IsDiagOf.valid {D : Diagram n} {E : List (ℝ × ℝ)} (h : D.IsDiagOf E) :
    Events.Valid E := by
  obtain ⟨β, hβ, rfl⟩ := h
  have hfst : (List.ofFn fun j => (β (D.X j), β (D.O j))).map Prod.fst =
      List.ofFn fun j => β (D.X j) := by
    simp only [List.map_ofFn]; rfl
  have hsnd : (List.ofFn fun j => (β (D.X j), β (D.O j))).map Prod.snd =
      List.ofFn fun j => β (D.O j) := by
    simp only [List.map_ofFn]; rfl
  refine ⟨?_, ?_, fun y => ?_, fun e he => ?_⟩
  · rw [hfst]
    exact List.nodup_ofFn.2 (hβ.injective.comp D.X.injective)
  · rw [hsnd]
    exact List.nodup_ofFn.2 (hβ.injective.comp D.O.injective)
  · rw [hfst, hsnd]
    simp only [List.mem_ofFn]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨D.O.symm (D.X j), by simp⟩
    · rintro ⟨j, rfl⟩
      exact ⟨D.X.symm (D.O j), by simp⟩
  · rw [List.mem_ofFn] at he
    obtain ⟨j, rfl⟩ := he
    exact fun h => D.O_ne_X j (hβ.injective h).symm

/-- A list of real events is the list of the columns of at most one diagram. -/
theorem IsDiagOf.sigma_eq {D : Diagram n} {D' : Diagram n'} {E : List (ℝ × ℝ)}
    (h : D.IsDiagOf E) (h' : D'.IsDiagOf E) :
    (⟨n, D⟩ : (k : ℕ) × Diagram k) = ⟨n', D'⟩ := by
  have hn : n = n' := by rw [← h.length_eq, ← h'.length_eq]
  subst hn
  obtain ⟨β, hβ, hE⟩ := h
  obtain ⟨β', hβ', hE'⟩ := h'
  have hββ' : β = β' := heights_eq_of_eq_ofFn hβ hβ' hE hE' fun _ => Iff.rfl
  subst hββ'
  have hfun : (fun j => (β (D.X j), β (D.O j))) = fun j => (β (D'.X j), β (D'.O j)) :=
    List.ofFn_injective (hE.symm.trans hE')
  have hD : D = D' :=
    Diagram.ext (Equiv.ext fun j => hβ.injective (congrArg Prod.snd (congrFun hfun j)))
      (Equiv.ext fun j => hβ.injective (congrArg Prod.fst (congrFun hfun j)))
  rw [hD]

end Diagram

namespace Events

/-- Every valid list of real events is the list of the columns of a grid diagram. -/
theorem Valid.exists_isDiagOf {E : List (ℝ × ℝ)} (h : Valid E) :
    ∃ D : Diagram E.length, D.IsDiagOf E := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  set S : Finset ℝ := (E.map Prod.fst).toFinset with hS
  have hcard : S.card = E.length := by
    rw [hS, List.toFinset_card_of_nodup h1, List.length_map]
  have hrange : ∀ y, y ∈ S ↔ ∃ r, S.orderEmbOfFin hcard r = y := by
    intro y
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S hcard]
    rfl
  have hX : ∀ j : Fin E.length, ∃ r, S.orderEmbOfFin hcard r = E[j].1 := fun j =>
    (hrange _).1 (by
      rw [hS, List.mem_toFinset]
      exact List.mem_map.2 ⟨E[j], List.getElem_mem _, rfl⟩)
  have hO : ∀ j : Fin E.length, ∃ r, S.orderEmbOfFin hcard r = E[j].2 := fun j =>
    (hrange _).1 (by
      rw [hS, List.mem_toFinset, h3]
      exact List.mem_map.2 ⟨E[j], List.getElem_mem _, rfl⟩)
  choose fX hfX using hX
  choose fO hfO using hO
  have hXinj : Function.Injective fX := by
    intro a b hab
    have hab' : E[a].1 = E[b].1 := by rw [← hfX a, ← hfX b, hab]
    have ha : (a : ℕ) < (E.map Prod.fst).length := by simp
    have hb : (b : ℕ) < (E.map Prod.fst).length := by simp
    have := (h1.getElem_inj_iff (hi := ha) (hj := hb)).1 (by simpa using hab')
    exact Fin.ext this
  have hOinj : Function.Injective fO := by
    intro a b hab
    have hab' : E[a].2 = E[b].2 := by rw [← hfO a, ← hfO b, hab]
    have ha : (a : ℕ) < (E.map Prod.snd).length := by simp
    have hb : (b : ℕ) < (E.map Prod.snd).length := by simp
    have := (h2.getElem_inj_iff (hi := ha) (hj := hb)).1 (by simpa using hab')
    exact Fin.ext this
  refine ⟨⟨Equiv.ofBijective fO (Finite.injective_iff_bijective.1 hOinj),
    Equiv.ofBijective fX (Finite.injective_iff_bijective.1 hXinj), fun i hi => ?_⟩,
    S.orderEmbOfFin hcard, (S.orderEmbOfFin hcard).strictMono, ?_⟩
  · refine h4 E[i] (List.getElem_mem _) ?_
    rw [← hfX i, ← hfO i]
    exact congrArg _ hi.symm
  · refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
    simp only [List.getElem_ofFn, Equiv.ofBijective_apply]
    rw [hfX, hfO]
    rfl

variable {l : ℕ} {χ : ℝ → Fin l}

/-- A list of real events is joined to itself by labelled grid moves. -/
theorem MoveEquiv.refl (E : List (ℝ × ℝ)) : MoveEquiv χ E E := by
  intro n n' D D' h h'
  have hn : n = n' := by rw [← h.length_eq, ← h'.length_eq]
  subst hn
  have hD : D = D' := eq_of_heq (Sigma.mk.inj (h.sigma_eq h')).2
  subst hD
  exact Diagram.LMoveEquiv.refl _ _

/-- The relation of being joined by labelled grid moves is symmetric. -/
theorem MoveEquiv.symm {E E' : List (ℝ × ℝ)} (h : MoveEquiv χ E E') : MoveEquiv χ E' E :=
  fun n n' D D' hD hD' => (h n' n D' D hD' hD).symm

/-- The relation of being joined by labelled grid moves is transitive, through a valid list. -/
theorem MoveEquiv.trans {E E' E'' : List (ℝ × ℝ)} (hE' : Valid E') (h : MoveEquiv χ E E')
    (h' : MoveEquiv χ E' E'') : MoveEquiv χ E E'' := by
  intro n n'' D D'' hD hD''
  obtain ⟨D', hD'⟩ := hE'.exists_isDiagOf
  exact (h _ _ D D' hD hD').trans (h' _ _ D' D'' hD' hD'')

/-- A list with the events of a valid list in another order is valid. -/
theorem Valid.perm {H : Type*} [LinearOrder H] {E E' : List (H × H)} (hv : Valid E)
    (hp : E.Perm E') : Valid E' := by
  obtain ⟨h1, h2, h3, h4⟩ := hv
  refine ⟨(hp.map Prod.fst).nodup_iff.1 h1, (hp.map Prod.snd).nodup_iff.1 h2, fun y => ?_,
    fun e he => h4 e (hp.mem_iff.2 he)⟩
  rw [← (hp.map Prod.fst).mem_iff, ← (hp.map Prod.snd).mem_iff]
  exact h3 y

/-- A list whose heights are those of a valid list and one new height, reached once and left
once, is valid if none of its events stays in its row. -/
theorem Valid.of_perm_cons {H : Type*} [LinearOrder H] {E E' : List (H × H)} {h : H}
    (hv : Valid E) (hh : h ∉ E.map Prod.fst)
    (hf : (E'.map Prod.fst).Perm (h :: E.map Prod.fst))
    (hs : (E'.map Prod.snd).Perm (h :: E.map Prod.snd)) (hne : ∀ e ∈ E', e.1 ≠ e.2) :
    Valid E' := by
  obtain ⟨h1, h2, h3, -⟩ := hv
  refine ⟨hf.nodup_iff.2 (List.nodup_cons.2 ⟨hh, h1⟩),
    hs.nodup_iff.2 (List.nodup_cons.2 ⟨fun hm => hh ((h3 h).2 hm), h2⟩), fun y => ?_, hne⟩
  rw [hf.mem_iff, hs.mem_iff, List.mem_cons, List.mem_cons, h3 y]

/-- Exchanging two neighbouring events of a valid list gives a valid list. -/
theorem Valid.swap {H : Type*} [LinearOrder H] {L₁ L₂ : List (H × H)} {e f : H × H}
    (hv : Valid (L₁ ++ e :: f :: L₂)) : Valid (L₁ ++ f :: e :: L₂) :=
  hv.perm (List.Perm.append_left L₁ (List.Perm.swap f e L₂))

/-- Moving the first events of a valid list to its end gives a valid list. -/
theorem Valid.rotate {H : Type*} [LinearOrder H] {L₁ L₂ : List (H × H)}
    (hv : Valid (L₁ ++ L₂)) : Valid (L₂ ++ L₁) :=
  hv.perm List.perm_append_comm

/-- Exchanging two neighbouring entries of a list: the entries of the new list in terms of
those of the old one. -/
theorem getElem?_swap_middle {α : Type*} (L₁ L₂ : List α) (e f : α) (k : ℕ) :
    (L₁ ++ f :: e :: L₂)[k]? = (L₁ ++ e :: f :: L₂)[if k = L₁.length then L₁.length + 1
      else if k = L₁.length + 1 then L₁.length else k]? := by
  rcases lt_trichotomy k L₁.length with hk | hk | hk
  · rw [if_neg (by omega), if_neg (by omega), List.getElem?_append_left hk,
      List.getElem?_append_left hk]
  · subst hk
    simp
  · by_cases hk' : k = L₁.length + 1
    · subst hk'
      simp
    · rw [if_neg (by omega), if_neg hk', List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega)]
      obtain ⟨m, hm⟩ : ∃ m, k - L₁.length = m + 2 := ⟨k - L₁.length - 2, by omega⟩
      rw [hm]
      rfl

/-- Replacing one entry of a list by two entries: the other entries of the new list in terms
of those of the old one. -/
theorem getElem?_insert_two {α : Type*} (L₁ L₂ : List α) (w u v : α) (a : ℕ)
    (ha : a ≠ L₁.length) :
    (L₁ ++ u :: v :: L₂)[if a < L₁.length then a else a + 1]? = (L₁ ++ w :: L₂)[a]? := by
  by_cases hk : a < L₁.length
  · rw [if_pos hk, List.getElem?_append_left hk, List.getElem?_append_left hk]
  · rw [if_neg hk, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    obtain ⟨m, hm⟩ : ∃ m, a - L₁.length = m + 1 := ⟨a - L₁.length - 1, by omega⟩
    have hm' : a + 1 - L₁.length = m + 2 := by omega
    rw [hm, hm']
    rfl

/-- **Commutation of columns.**  Two neighbouring events that are not interleaved may be
exchanged. -/
theorem moveEquiv_swap {L₁ L₂ : List (ℝ × ℝ)} {e f : ℝ × ℝ}
    (_hv : Valid (L₁ ++ e :: f :: L₂)) (h : Apart e f) :
    MoveEquiv χ (L₁ ++ e :: f :: L₂) (L₁ ++ f :: e :: L₂) := by
  intro n n' D D' hD hD'
  have hlen : n = L₁.length + (L₂.length + 2) := by rw [← hD.length_eq]; simp
  have hn : n = n' := by rw [← hD.length_eq, ← hD'.length_eq]; simp
  subst hn
  obtain ⟨β, hβ, hE⟩ := hD
  obtain ⟨β', hβ', hE'⟩ := hD'
  have hββ' : β = β' := Diagram.heights_eq_of_eq_ofFn hβ hβ' hE hE' fun y => by
    simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons]
    tauto
  subst hββ'
  set i : Fin n := ⟨L₁.length, by omega⟩ with hi
  set j : Fin n := ⟨L₁.length + 1, by omega⟩ with hj
  have hget : ∀ k : Fin n, (L₁ ++ f :: e :: L₂)[(k : ℕ)]? =
      (L₁ ++ e :: f :: L₂)[((Equiv.swap i j k : Fin n) : ℕ)]? := by
    intro k
    rw [getElem?_swap_middle]
    congr 1
    rw [Equiv.swap_apply_def]
    by_cases h1 : k = i
    · rw [if_pos h1, if_pos (by rw [h1])]
    · have h1' : (k : ℕ) ≠ L₁.length := fun h => h1 (Fin.ext h)
      rw [if_neg h1, if_neg h1']
      by_cases h2 : k = j
      · rw [if_pos h2, if_pos (by rw [h2])]
      · have h2' : (k : ℕ) ≠ L₁.length + 1 := fun h => h2 (Fin.ext h)
        rw [if_neg h2, if_neg h2']
  have hk : ∀ k, (β (D'.X k), β (D'.O k)) =
      (β (D.X (Equiv.swap i j k)), β (D.O (Equiv.swap i j k))) := by
    intro k
    have h1 := hget k
    rw [Diagram.getElem?_of_eq_ofFn hE' k, Diagram.getElem?_of_eq_ofFn hE (Equiv.swap i j k)]
      at h1
    exact Option.some.inj h1
  have hO' : D'.O = D.O * Equiv.swap i j :=
    Equiv.ext fun k => hβ.injective (congrArg Prod.snd (hk k))
  have hX' : D'.X = D.X * Equiv.swap i j :=
    Equiv.ext fun k => hβ.injective (congrArg Prod.fst (hk k))
  have he : e = (β (D.X i), β (D.O i)) := by
    have h1 : (L₁ ++ e :: f :: L₂)[L₁.length]? = some (β (D.X i), β (D.O i)) :=
      Diagram.getElem?_of_eq_ofFn hE i
    have h2 : (L₁ ++ e :: f :: L₂)[L₁.length]? = some e := by simp
    rw [h2] at h1
    exact Option.some.inj h1
  have hf : f = (β (D.X j), β (D.O j)) := by
    have h1 : (L₁ ++ e :: f :: L₂)[L₁.length + 1]? = some (β (D.X j), β (D.O j)) :=
      Diagram.getElem?_of_eq_ofFn hE j
    have h2 : (L₁ ++ e :: f :: L₂)[L₁.length + 1]? = some f := by simp
    rw [h2] at h1
    exact Option.some.inj h1
  have harc : Diagram.OnOneArc (D.O i) (D.X i) (D.O j) (D.X j) := by
    rw [he, hf] at h
    simp only [Apart, max_lt_iff, lt_min_iff, min_lt_iff, lt_max_iff, hβ.lt_iff_lt] at h
    have h1 := D.O_ne_X i
    have h2 := D.O_ne_X j
    simp only [ne_eq, Fin.ext_iff] at h1 h2
    simp only [Diagram.OnOneArc, InOpenArc, Fin.lt_def] at h ⊢
    omega
  refine Diagram.LMoveEquiv.of_commutation (Or.inl ⟨i, j, Fin.lt_def.2 (by simp [hi, hj]),
    by simp [hi, hj], harc, hO', hX', fun k => ?_⟩)
  show χ ((L₁ ++ f :: e :: L₂).getD ((Equiv.swap i j k : Fin n) : ℕ) 0).1 =
    χ ((L₁ ++ e :: f :: L₂).getD (k : ℕ) 0).1
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hget, Equiv.swap_apply_self]

/-- **Cyclic permutation of columns.**  The first events of a list may be moved to its end. -/
theorem moveEquiv_rotate {L₁ L₂ : List (ℝ × ℝ)} (_hv : Valid (L₁ ++ L₂)) :
    MoveEquiv χ (L₁ ++ L₂) (L₂ ++ L₁) := by
  by_cases h2 : L₂ = []
  · subst h2
    simpa using MoveEquiv.refl (χ := χ) L₁
  intro n n' D D' hD hD'
  have hlen : n = L₁.length + L₂.length := by rw [← hD.length_eq]; simp
  have hn : n = n' := by rw [← hD.length_eq, ← hD'.length_eq]; simp [add_comm]
  subst hn
  have hpos : L₁.length < n := by
    have := List.length_pos_iff.2 h2
    omega
  obtain ⟨β, hβ, hE⟩ := hD
  obtain ⟨β', hβ', hE'⟩ := hD'
  have hββ' : β = β' := Diagram.heights_eq_of_eq_ofFn hβ hβ' hE hE' fun y => by
    simp only [List.map_append, List.mem_append]
    tauto
  subst hββ'
  have : NeZero n := ⟨by omega⟩
  set b : Fin n := ⟨L₁.length, hpos⟩ with hb
  have hget : ∀ k : Fin n, (L₂ ++ L₁)[(k : ℕ)]? = (L₁ ++ L₂)[((k + b : Fin n) : ℕ)]? := by
    intro k
    have hval : ((k + b : Fin n) : ℕ) = ((k : ℕ) + L₁.length) % n := Fin.val_add k b
    rw [hval]
    have hk := k.isLt
    by_cases hk2 : (k : ℕ) < L₂.length
    · rw [List.getElem?_append_left hk2, Nat.mod_eq_of_lt (by omega),
        List.getElem?_append_right (by omega)]
      congr 1
      omega
    · have hmod : ((k : ℕ) + L₁.length) % n = k - L₂.length := by
        have h1 : (k : ℕ) + L₁.length = (k - L₂.length) + n := by omega
        rw [h1, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod, List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]
  have hk : ∀ k, (β (D'.X k), β (D'.O k)) = (β (D.X (k + b)), β (D.O (k + b))) := by
    intro k
    have h1 := hget k
    rw [Diagram.getElem?_of_eq_ofFn hE' k, Diagram.getElem?_of_eq_ofFn hE (k + b)] at h1
    exact Option.some.inj h1
  refine Diagram.LMoveEquiv.of_cyclicPermutation ⟨0, b, ?_, ?_, fun k => ?_⟩
  · refine Equiv.ext fun k => ?_
    have h1 : D'.O k = D.O (k + b) := hβ.injective (congrArg Prod.snd (hk k))
    rw [h1]
    simp [finCycle]
  · refine Equiv.ext fun k => ?_
    have h1 : D'.X k = D.X (k + b) := hβ.injective (congrArg Prod.fst (hk k))
    rw [h1]
    simp [finCycle]
  · show χ ((L₂ ++ L₁).getD (k : ℕ) 0).1 =
      χ ((L₁ ++ L₂).getD ((finCycle b k : Fin n) : ℕ) 0).1
    have h1 : finCycle b k = k + b := by simp [finCycle]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hget, h1]

/-- Splitting an event of a valid list at a new height gives a valid list. -/
theorem Valid.split_fwd {H : Type*} [LinearOrder H] {L₁ L₂ : List (H × H)} {x o h : H}
    (hv : Valid (L₁ ++ (x, o) :: L₂)) (hh : h ∉ (L₁ ++ (x, o) :: L₂).map Prod.fst) :
    Valid (L₁ ++ (x, h) :: (h, o) :: L₂) := by
  have hh' : h ∉ (L₁ ++ (x, o) :: L₂).map Prod.snd := fun hm => hh ((hv.2.2.1 h).2 hm)
  refine hv.of_perm_cons hh ?_ ?_ ?_
  · simp only [List.map_append, List.map_cons]
    have := List.perm_middle (a := h) (l₁ := L₁.map Prod.fst ++ [x]) (l₂ := L₂.map Prod.fst)
    simpa using this
  · simp only [List.map_append, List.map_cons]
    exact List.perm_middle
  · intro e he
    simp only [List.mem_append, List.mem_cons] at he
    simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons, List.mem_map,
      not_or] at hh hh'
    rcases he with he | rfl | rfl | he
    · exact hv.2.2.2 e (by simp [he])
    · exact fun h0 => hh.2.1 h0.symm
    · exact hh'.2.1
    · exact hv.2.2.2 e (by simp [he])

/-- Splitting an event of a valid list at a new height, the second half first, gives a valid
list. -/
theorem Valid.split_bwd {H : Type*} [LinearOrder H] {L₁ L₂ : List (H × H)} {x o h : H}
    (hv : Valid (L₁ ++ (x, o) :: L₂)) (hh : h ∉ (L₁ ++ (x, o) :: L₂).map Prod.fst) :
    Valid (L₁ ++ (h, o) :: (x, h) :: L₂) := by
  have hh' : h ∉ (L₁ ++ (x, o) :: L₂).map Prod.snd := fun hm => hh ((hv.2.2.1 h).2 hm)
  refine hv.of_perm_cons hh ?_ ?_ ?_
  · simp only [List.map_append, List.map_cons]
    exact List.perm_middle
  · simp only [List.map_append, List.map_cons]
    have := List.perm_middle (a := h) (l₁ := L₁.map Prod.snd ++ [o]) (l₂ := L₂.map Prod.snd)
    simpa using this
  · intro e he
    simp only [List.mem_append, List.mem_cons] at he
    simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons, List.mem_map,
      not_or] at hh hh'
    rcases he with he | rfl | rfl | he
    · exact hv.2.2.2 e (by simp [he])
    · exact hh'.2.1
    · exact fun h0 => hh.2.1 h0.symm
    · exact hv.2.2.2 e (by simp [he])

/-- The labels of the columns of the diagrams of a coloured list are constant along the
components of the link. -/
theorem Coloured.lab_next {E : List (ℝ × ℝ)} (hcol : Coloured χ E) {n : ℕ} {D : Diagram n}
    (hD : D.IsDiagOf E) (a : Fin n) :
    χ (E.getD ((D.next a : Fin n) : ℕ) 0).1 = χ (E.getD (a : ℕ) 0).1 := by
  obtain ⟨β, -, hE⟩ := hD
  have hget : ∀ k : Fin n, E.getD (k : ℕ) 0 = (β (D.X k), β (D.O k)) := fun k => by
    rw [List.getD_eq_getElem?_getD, Diagram.getElem?_of_eq_ofFn hE k]
    rfl
  have hmem : (β (D.X a), β (D.O a)) ∈ E := by
    rw [hE]
    exact List.mem_ofFn.2 ⟨a, rfl⟩
  rw [hget, hget]
  show χ (β (D.X (D.X.symm (D.O a)))) = χ (β (D.X a))
  rw [Equiv.apply_symm_apply]
  exact (hcol _ hmem).symm

/-- The labels of the columns of two lists of which the second arises from the first by
replacing one event by two events that leave heights of the colour of the height that the event
leaves: the two new columns carry the label of the old one, the others keep theirs. -/
private theorem lab_insert_two {L₁ L₂ : List (ℝ × ℝ)} {w u v : ℝ × ℝ} (hu : χ u.1 = χ w.1)
    (hv : χ v.1 = χ w.1) {n : ℕ} (hlen : n = L₁.length + (L₂.length + 1)) (t : Fin (n + 1)) :
    (∀ a : Fin n, a ≠ (⟨L₁.length, by omega⟩ : Fin n) →
        χ ((L₁ ++ u :: v :: L₂).getD
          ((Diagram.splitRow ⟨L₁.length, by omega⟩ t a : Fin (n + 1)) : ℕ) 0).1 =
            χ ((L₁ ++ w :: L₂).getD (a : ℕ) 0).1) ∧
      χ ((L₁ ++ u :: v :: L₂).getD L₁.length 0).1 = χ ((L₁ ++ w :: L₂).getD L₁.length 0).1 ∧
      χ ((L₁ ++ u :: v :: L₂).getD (L₁.length + 1) 0).1 =
        χ ((L₁ ++ w :: L₂).getD L₁.length 0).1 := by
  have e0 : (L₁ ++ w :: L₂).getD L₁.length 0 = w := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self]
    rfl
  refine ⟨fun a ha => ?_, ?_, ?_⟩
  · have ha' : (a : ℕ) ≠ L₁.length := fun h0 => ha (Fin.ext h0)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, Diagram.val_splitRow_of_ne t ha,
      getElem?_insert_two L₁ L₂ w u v a ha']
  · rw [e0, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self]
    exact hu
  · rw [e0, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      show L₁.length + 1 - L₁.length = 1 by omega]
    exact hv

/-- **Splitting a column.**  An event of a valid coloured list may be split in two at any new
height of its colour: the strand first goes to the new row and from there to the row of the
`O`. -/
theorem moveEquiv_split_fwd {L₁ L₂ : List (ℝ × ℝ)} {x o h : ℝ}
    (_hv : Valid (L₁ ++ (x, o) :: L₂)) (hcol : Coloured χ (L₁ ++ (x, o) :: L₂))
    (hh : h ∉ (L₁ ++ (x, o) :: L₂).map Prod.fst) (hch : χ h = χ x) :
    MoveEquiv χ (L₁ ++ (x, o) :: L₂) (L₁ ++ (x, h) :: (h, o) :: L₂) := by
  intro n n' D D' hD hD'
  have hlen : n = L₁.length + (L₂.length + 1) := by rw [← hD.length_eq]; simp
  have hn : n' = n + 1 := by
    have h1 := hD'.length_eq
    simp only [List.length_append, List.length_cons] at h1
    omega
  subst hn
  have hnext := hcol.lab_next hD
  obtain ⟨β, hβ, hE⟩ := hD
  obtain ⟨β', hβ', hE'⟩ := hD'
  set c₀ : Fin n := ⟨L₁.length, by omega⟩ with hc₀
  obtain ⟨q, hq⟩ := Diagram.exists_isColSplit_of_eq_ofFn (x := x) (o := o) hβ hβ' hE hE' hh
    (fun y => by
      simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons]
      tauto)
    c₀ c₀.succ c₀.castSucc (Or.inr ⟨rfl, rfl⟩) (by simp [hc₀]) (by simp [hc₀]) (by simp [hc₀])
    (fun a ha => by
      have ha' : (a : ℕ) ≠ L₁.length := fun h0 => ha (Fin.ext h0)
      exact getElem?_insert_two L₁ L₂ (x, o) (x, h) (h, o) a ha')
  obtain ⟨h1, h2, h3⟩ := lab_insert_two (χ := χ) (L₁ := L₁) (L₂ := L₂) (w := (x, o))
    (u := (x, h)) (v := (h, o)) rfl hch hlen c₀.succ
  exact hq.lMoveEquiv hnext h1 h3 h2

/-- **Splitting a column, the second half first.**  An event of a valid coloured list may be
split in two at any new height of its colour, the column that reaches the `O` standing on the
left of the column that leaves the `X`: the new row then carries a new strand all around the
cylinder. -/
theorem moveEquiv_split_bwd {L₁ L₂ : List (ℝ × ℝ)} {x o h : ℝ}
    (_hv : Valid (L₁ ++ (x, o) :: L₂)) (hcol : Coloured χ (L₁ ++ (x, o) :: L₂))
    (hh : h ∉ (L₁ ++ (x, o) :: L₂).map Prod.fst) (hch : χ h = χ x) :
    MoveEquiv χ (L₁ ++ (x, o) :: L₂) (L₁ ++ (h, o) :: (x, h) :: L₂) := by
  intro n n' D D' hD hD'
  have hlen : n = L₁.length + (L₂.length + 1) := by rw [← hD.length_eq]; simp
  have hn : n' = n + 1 := by
    have h1 := hD'.length_eq
    simp only [List.length_append, List.length_cons] at h1
    omega
  subst hn
  have hnext := hcol.lab_next hD
  obtain ⟨β, hβ, hE⟩ := hD
  obtain ⟨β', hβ', hE'⟩ := hD'
  set c₀ : Fin n := ⟨L₁.length, by omega⟩ with hc₀
  obtain ⟨q, hq⟩ := Diagram.exists_isColSplit_of_eq_ofFn (x := x) (o := o) hβ hβ' hE hE' hh
    (fun y => by
      simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons]
      tauto)
    c₀ c₀.castSucc c₀.succ (Or.inl ⟨rfl, rfl⟩) (by simp [hc₀]) (by simp [hc₀]) (by simp [hc₀])
    (fun a ha => by
      have ha' : (a : ℕ) ≠ L₁.length := fun h0 => ha (Fin.ext h0)
      exact getElem?_insert_two L₁ L₂ (x, o) (h, o) (x, h) a ha')
  obtain ⟨h1, h2, h3⟩ := lab_insert_two (χ := χ) (L₁ := L₁) (L₂ := L₂) (w := (x, o))
    (u := (h, o)) (v := (x, h)) hch rfl hlen c₀.castSucc
  exact hq.lMoveEquiv hnext h1 h2 h3

end Events

end Grid
