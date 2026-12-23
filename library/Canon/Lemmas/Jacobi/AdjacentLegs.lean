import Canon.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.SetLegs
import Canon.Lemmas.Jacobi.SymmetrizationValue

/-!
# Exchanging and merging neighbouring legs

For a diagram with its legs on one component of the skeleton, listed along it, the two operations
of the STU relation at a place of the list: the diagram `U_i D` in which the legs at the places
`i` and `i + 1` have exchanged their places, and the diagram `S_i D` in which they are merged at a
new trivalent vertex. A word in the places acts by the exchanges of its letters, and this is the
action of the permutation of the places that the word presents.

## Main definitions

* `Jacobi.TangleDiagram.swapAt`: the diagram `U_i D`.
* `Jacobi.TangleDiagram.fuseAt`: the diagram `S_i D`.
* `Jacobi.TangleDiagram.actWord`: the diagram `U_{i_1} ⋯ U_{i_μ} D` for a word `i_1 … i_μ`.

## Main statements

* `Jacobi.TangleSpace.of_fuseAt`: `S_i D = D - U_i D` on a component of the skeleton.
* `Jacobi.TangleDiagram.actWord_eq_permLegs`, `Jacobi.TangleDiagram.legPerm_getElem`: the
  diagram `U_{i_1} ⋯ U_{i_μ} D` has at the place `π j` the leg that `D` has at the place `j`,
  for the product `π` of the transpositions of the letters.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

/-- Two neighbouring places of the list of legs hold different legs. -/
theorem getElem_legs_ne (D : TangleDiagram Unit) {i : ℕ} (h : i + 1 < (D.legs ()).length) :
    (D.legs ())[i] ≠ (D.legs ())[i + 1] := fun e =>
  absurd ((D.legs_nodup ()).getElem_inj_iff.mp e) (Nat.ne_of_lt (Nat.lt_succ_self i))

/-- The diagram `U_i D`, for a diagram `D` with its legs on one component of the skeleton: the
legs at the places `i` and `i + 1` of the list of legs, counted from `0`, have exchanged their
places, and the graph is unchanged. If the list has no place `i + 1` the diagram is `D`. -/
def swapAt (D : TangleDiagram Unit) (i : ℕ) : TangleDiagram Unit :=
  if h : i + 1 < (D.legs ()).length then
    D.permLegs (Equiv.swap ((D.legs ())[i]) ((D.legs ())[i + 1]))
  else D

/-- The diagram `S_i D`, for a diagram `D` with its legs on one component of the skeleton: the
legs at the places `i` and `i + 1` of the list of legs, counted from `0`, are merged into one leg
at the place `i`, at a new trivalent vertex. If the list has no place `i + 1` the diagram is
`D`. -/
def fuseAt (D : TangleDiagram Unit) (i : ℕ) : TangleDiagram Unit :=
  if h : i + 1 < (D.legs ()).length then
    D.fuse ((D.legs ())[i]) ((D.legs ())[i + 1]) (D.getElem_legs_ne h)
  else D

/-- The diagram `U_{i_1} ⋯ U_{i_μ} D` for the word `i_1 … i_μ`, given as the list of its letters:
the exchange `U_{i_μ}` of the last letter is applied first. -/
def actWord (D : TangleDiagram Unit) : List ℕ → TangleDiagram Unit
  | [] => D
  | i :: w => (D.actWord w).swapAt i

theorem swapAt_of_lt (D : TangleDiagram Unit) {i : ℕ} (h : i + 1 < (D.legs ()).length) :
    D.swapAt i = D.permLegs (Equiv.swap ((D.legs ())[i]) ((D.legs ())[i + 1])) :=
  dif_pos h

theorem fuseAt_of_lt (D : TangleDiagram Unit) {i : ℕ} (h : i + 1 < (D.legs ()).length) :
    D.fuseAt i = D.fuse ((D.legs ())[i]) ((D.legs ())[i + 1]) (D.getElem_legs_ne h) :=
  dif_pos h

theorem actWord_nil (D : TangleDiagram Unit) : D.actWord [] = D :=
  rfl

theorem actWord_cons (D : TangleDiagram Unit) (i : ℕ) (w : List ℕ) :
    D.actWord (i :: w) = (D.actWord w).swapAt i :=
  rfl

/-- The word `u v` acts as `v` followed by `u`. -/
theorem actWord_append (D : TangleDiagram Unit) (u v : List ℕ) :
    D.actWord (u ++ v) = (D.actWord v).actWord u := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [List.cons_append, actWord_cons, ih, actWord_cons]

/-- Exchanging two neighbouring legs keeps the number of legs. -/
theorem numLegs_swapAt (D : TangleDiagram Unit) (i : ℕ) :
    (D.swapAt i).numLegs () = D.numLegs () := by
  unfold swapAt
  split_ifs with h
  · exact List.length_map _
  · rfl

/-- Exchanging two neighbouring legs keeps the number of trivalent vertices. -/
theorem card_V_swapAt (D : TangleDiagram Unit) (i : ℕ) :
    Fintype.card (D.swapAt i).V = Fintype.card D.V := by
  unfold swapAt
  split_ifs with h <;> rfl

/-- The action of a word keeps the number of legs. -/
theorem numLegs_actWord (D : TangleDiagram Unit) (w : List ℕ) :
    (D.actWord w).numLegs () = D.numLegs () := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [actWord_cons, numLegs_swapAt, ih]

/-- Merging two neighbouring legs leaves one leg less. -/
theorem numLegs_fuseAt (D : TangleDiagram Unit) {i : ℕ} (h : i + 1 < D.numLegs ()) :
    (D.fuseAt i).numLegs () + 1 = D.numLegs () := by
  rw [fuseAt_of_lt D h]
  exact TangleSpace.numLegs_fuse_add_one D _ _ _ (List.getElem_mem _)

/-- The action of a word keeps the number of trivalent vertices. -/
theorem card_V_actWord (D : TangleDiagram Unit) (w : List ℕ) :
    Fintype.card (D.actWord w).V = Fintype.card D.V := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [actWord_cons, card_V_swapAt, ih]

/-- Merging two neighbouring legs adds one trivalent vertex. -/
theorem card_V_fuseAt (D : TangleDiagram Unit) {i : ℕ} (h : i + 1 < D.numLegs ()) :
    Fintype.card (D.fuseAt i).V = Fintype.card D.V + 1 := by
  rw [fuseAt_of_lt D h]
  exact Fintype.card_option

/-- The list of legs is cut at the places `i` and `i + 1`. -/
theorem legs_eq_append (D : TangleDiagram Unit) {i : ℕ} (h : i + 1 < (D.legs ()).length) :
    D.legs () = (D.legs ()).take i ++
      (D.legs ())[i] :: (D.legs ())[i + 1] :: (D.legs ()).drop (i + 1 + 1) := by
  rw [← List.drop_eq_getElem_cons, ← List.drop_eq_getElem_cons, List.take_append_drop]

/-- Renaming the legs by the identity changes nothing. -/
theorem permLegs_one (D : TangleDiagram Unit) : D.permLegs 1 = D := by
  obtain ⟨V, L, graph, legs, h1, h2, h3, h4⟩ := D
  refine mk_legs_congr graph (funext fun s => ?_) ..
  exact List.map_id _

/-- Renaming the legs twice is renaming them by the composite. -/
theorem permLegs_permLegs (D : TangleDiagram Unit) (σ τ : Equiv.Perm D.L) :
    (D.permLegs τ).permLegs σ = D.permLegs (σ * τ) := by
  obtain ⟨V, L, graph, legs, h1, h2, h3, h4⟩ := D
  refine mk_legs_congr graph (funext fun s => ?_) ..
  exact List.map_map

/-- Exchanging two neighbouring legs after a renaming of the legs is the renaming composed with
the transposition of the two legs. -/
theorem swapAt_permLegs (D : TangleDiagram Unit) (τ : Equiv.Perm D.L) {i : ℕ}
    (h : i + 1 < (D.legs ()).length) :
    (D.permLegs τ).swapAt i =
      D.permLegs (τ * Equiv.swap ((D.legs ())[i]) ((D.legs ())[i + 1])) := by
  have h' : i + 1 < ((D.permLegs τ).legs ()).length :=
    (List.length_map (as := D.legs ()) τ).symm ▸ h
  rw [swapAt_of_lt _ h']
  refine mk_legs_congr _ (funext fun s => ?_) ..
  cases s
  change List.map (Equiv.swap (((D.legs ()).map τ)[i]'(by simpa using Nat.lt_of_succ_lt h))
      (((D.legs ()).map τ)[i + 1]'(by simpa using h))) (List.map τ (D.legs ())) =
    List.map (τ * Equiv.swap ((D.legs ())[i]) ((D.legs ())[i + 1])) (D.legs ())
  rw [List.map_map, List.getElem_map, List.getElem_map]
  refine List.map_congr_left fun x _ => ?_
  exact (congrArg (fun σ : Equiv.Perm D.L => σ x) (Equiv.mul_swap_eq_swap_mul τ _ _)).symm

/-- Without a place `i + 1`, nothing is exchanged after a renaming of the legs either. -/
theorem swapAt_permLegs_of_not_lt (D : TangleDiagram Unit) (τ : Equiv.Perm D.L) {i : ℕ}
    (h : ¬ i + 1 < (D.legs ()).length) : (D.permLegs τ).swapAt i = D.permLegs τ :=
  dif_neg fun h' => h ((List.length_map (as := D.legs ()) τ) ▸ h')

/-- Exchanging the same two neighbouring legs twice gives the diagram back. -/
theorem swapAt_swapAt (D : TangleDiagram Unit) (i : ℕ) : (D.swapAt i).swapAt i = D := by
  by_cases h : i + 1 < (D.legs ()).length
  · rw [swapAt_of_lt D h, swapAt_permLegs D _ h, Equiv.swap_mul_self]
    exact permLegs_one D
  · have h1 : D.swapAt i = D := dif_neg h
    rw [h1, h1]

/-- The renaming of the legs by which a word acts: the product, in the order opposite to that of
the word, of the transpositions of the legs that `D` has at the places `i` and `i + 1`, for the
letters `i` of the word. A letter without a place `i + 1` gives the identity. -/
def legPerm (D : TangleDiagram Unit) : List ℕ → Equiv.Perm D.L
  | [] => 1
  | i :: w =>
    D.legPerm w * if h : i + 1 < (D.legs ()).length then
      Equiv.swap ((D.legs ())[i]) ((D.legs ())[i + 1]) else 1

/-- The action of a word is a renaming of the legs. -/
theorem actWord_eq_permLegs (D : TangleDiagram Unit) (w : List ℕ) :
    D.actWord w = D.permLegs (D.legPerm w) := by
  induction w with
  | nil => exact (permLegs_one D).symm
  | cons i w ih =>
    rw [actWord_cons, ih]
    by_cases h : i + 1 < (D.legs ()).length
    · rw [swapAt_permLegs D _ h, legPerm, dif_pos h]
    · rw [swapAt_permLegs_of_not_lt D _ h, legPerm, dif_neg h, mul_one]

/-- The product of the transpositions of neighbouring places that a word in the places presents,
as a permutation of the places `0, …, n`. -/
def placePerm {n : ℕ} (w : List (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  (w.map fun i => Equiv.swap i.castSucc i.succ).prod

theorem placePerm_nil {n : ℕ} : placePerm ([] : List (Fin n)) = 1 :=
  rfl

theorem placePerm_cons {n : ℕ} (i : Fin n) (w : List (Fin n)) :
    placePerm (i :: w) = Equiv.swap i.castSucc i.succ * placePerm w := by
  rw [placePerm, List.map_cons, List.prod_cons]
  rfl

/-- The renaming by which a word acts carries the leg at the place `j` to the leg that `D` has at
the place `π⁻¹ j`, where `π` is the permutation of the places presented by the word: the leg at
the place `j` of `D` is at the place `π j` of the new diagram. -/
theorem legPerm_getElem (D : TangleDiagram Unit) {n : ℕ} (hD : (D.legs ()).length = n + 1)
    (w : List (Fin n)) (j : Fin (n + 1)) :
    D.legPerm (w.map Fin.val) ((D.legs ())[(j : ℕ)]'(lt_of_lt_of_eq j.2 hD.symm)) =
      (D.legs ())[(((placePerm w)⁻¹ j : Fin (n + 1)) : ℕ)]'(lt_of_lt_of_eq ((placePerm w)⁻¹ j).2 hD.symm) := by
  induction w generalizing j with
  | nil => rfl
  | cons i w ih =>
    have hi : (i : ℕ) + 1 < (D.legs ()).length := by
      rw [hD]
      exact Nat.succ_lt_succ i.2
    rw [List.map_cons, legPerm, dif_pos hi, Equiv.Perm.mul_apply, placePerm_cons, mul_inv_rev,
      Equiv.Perm.mul_apply, Equiv.swap_inv]
    have key : Equiv.swap ((D.legs ())[(i : ℕ)]) ((D.legs ())[(i : ℕ) + 1])
        ((D.legs ())[(j : ℕ)]'(lt_of_lt_of_eq j.2 hD.symm)) =
        (D.legs ())[((Equiv.swap i.castSucc i.succ j : Fin (n + 1)) : ℕ)]'
          (lt_of_lt_of_eq (Equiv.swap i.castSucc i.succ j).2 hD.symm) := by
      by_cases h1 : j = i.castSucc
      · subst h1
        rw [Equiv.swap_apply_left]
        exact Equiv.swap_apply_left _ _
      · by_cases h2 : j = i.succ
        · subst h2
          rw [Equiv.swap_apply_right]
          exact Equiv.swap_apply_right _ _
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          refine Equiv.swap_apply_of_ne_of_ne (fun e => h1 ?_) (fun e => h2 ?_)
          · exact Fin.ext ((D.legs_nodup ()).getElem_inj_iff.mp e)
          · exact Fin.ext ((D.legs_nodup ()).getElem_inj_iff.mp e)
    rw [key]
    exact ih _

end TangleDiagram

namespace TangleSpace

open TangleDiagram Finsupp

variable {k : Type*} [CommRing k] {κ : Unit → SiteKind}

/-- The STU relation at the places `i` and `i + 1` of a component of the skeleton, as an element
of the set of relators: `S_i D - D + U_i D`. -/
theorem fuseAt_sub_add_swapAt_mem_relators
    (hκ : κ () = SiteKind.interval ∨ κ () = SiteKind.circle) (D : TangleDiagram Unit) {i : ℕ}
    (h : i + 1 < D.numLegs ()) :
    single (D.fuseAt i) (1 : k) - single D 1 + single (D.swapAt i) 1 ∈ relators k κ := by
  rw [fuseAt_of_lt D h, swapAt_of_lt D h]
  exact Or.inl (Or.inr ⟨D, (), _, _, _, _, D.getElem_legs_ne h, hκ, D.legs_eq_append h, rfl⟩)

/-- The STU relation at the places `i` and `i + 1` of a component of the skeleton:
`S_i D = D - U_i D`. -/
theorem of_fuseAt (hκ : κ () = SiteKind.interval ∨ κ () = SiteKind.circle)
    (D : TangleDiagram Unit) {i : ℕ} (h : i + 1 < D.numLegs ()) :
    of k κ (D.fuseAt i) = of k κ D - of k κ (D.swapAt i) := by
  rw [fuseAt_of_lt D h, swapAt_of_lt D h]
  exact of_stu D (D.getElem_legs_ne h) hκ (D.legs_eq_append h)

end TangleSpace

end Jacobi

end
