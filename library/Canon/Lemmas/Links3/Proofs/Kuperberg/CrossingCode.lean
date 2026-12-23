/-
Planar crossing codes and Heegaard diagrams.
-/
import Canon.Lemmas.Graph.PlanarEdgeList
import Canon.Lemmas.Links3.Proofs.CombinatorialMap.PlanarWords
import Canon.Published3.Kuperberg.CrossingCode

/-!
# Planar crossing codes and Heegaard diagrams

The proofs record two families of circles on a surface by lists of crossings and call the record
simple when every crossing is once on one circle of each family.  The simple codes are the official
crossing codes whose crossings are numbered.  A simple code is planar, which is said there by
colourings of the faces, if and only if its lower circles form a handlebody diagram.

## Main results

* `Published3.Links.CrossingCodes.codeEquiv`: the simple codes are the official codes.
* `Published3.Links.CrossingCodes.isPlanar_iff`, `Published3.Links.CrossingCodes.isPlanarPair_iff`:
  planar codes and handlebody diagrams, planar pairs and Heegaard diagrams.
-/

noncomputable section

open CombinatorialMapB

namespace Published3.Links.CrossingCodes

variable {g g' n : ℕ}

theorem nodup_flatten_ofFn {m : ℕ} {l : Fin m → List (Fin n)} (hl : ∀ i, (l i).Nodup)
    (hu : ∀ p, ∃! i, p ∈ l i) : (List.ofFn l).flatten.Nodup := by
  refine List.nodup_flatten.2 ⟨fun w hw => ?_, List.pairwise_ofFn.2 fun i j hij p hi hj =>
    hij.ne ((hu p).unique hi hj)⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hw
  exact hl i

/-- The official code of a simple code. -/
def ofSimple (c : Canon.CrossingCode g g' n) (h : c.IsSimple) : CrossingCode g' g (Fin n) where
  lower := c.lower
  upper := c.upper
  sign p := bif c.isPositive p then 1 else -1
  nodup_lower := nodup_flatten_ofFn h.nodup_lower h.existsUnique_lower
  nodup_upper := nodup_flatten_ofFn h.nodup_upper h.existsUnique_upper
  exists_lower p := (h.existsUnique_lower p).exists
  exists_upper p := (h.existsUnique_upper p).exists

theorem existsUnique_of_nodup_flatten {m : ℕ} {l : Fin m → List (Fin n)}
    (hl : (List.ofFn l).flatten.Nodup) (he : ∀ p, ∃ i, p ∈ l i) (p : Fin n) : ∃! i, p ∈ l i := by
  obtain ⟨i, hi⟩ := he p
  refine ⟨i, hi, fun j hj => ?_⟩
  have h := List.pairwise_ofFn.1 (List.nodup_flatten.1 hl).2
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact (h hij hi hj).elim
  · rfl
  · exact (h hij hj hi).elim

/-- The simple codes are the official codes with numbered crossings. -/
def codeEquiv : {c : Canon.CrossingCode g g' n // c.IsSimple} ≃ CrossingCode g' g (Fin n) where
  toFun c := ofSimple c.1 c.2
  invFun C := ⟨⟨C.upper, C.lower, fun p => C.sign p = 1⟩,
    fun i => (List.nodup_flatten.1 C.nodup_upper).1 _ (List.mem_ofFn.2 ⟨i, rfl⟩),
    fun i => (List.nodup_flatten.1 C.nodup_lower).1 _ (List.mem_ofFn.2 ⟨i, rfl⟩),
    existsUnique_of_nodup_flatten C.nodup_upper C.exists_upper,
    existsUnique_of_nodup_flatten C.nodup_lower C.exists_lower⟩
  left_inv c := by
    obtain ⟨⟨u, l, s⟩, h⟩ := c
    have : ∀ b : Bool, decide ((bif b then (1 : ℤˣ) else -1) = 1) = b := by decide
    exact Subtype.ext (congrArg (Canon.CrossingCode.mk u l) (funext fun p => this (s p)))
  right_inv C := by
    obtain ⟨l, u, s, _, _, _, _⟩ := C
    have : ∀ e : ℤˣ, (bif decide (e = 1) then (1 : ℤˣ) else -1) = e := by decide
    simp only [ofSimple, this]

variable {c : Canon.CrossingCode g g' n}

/-- The next crossing on the lower circles. -/
theorem nextLower_apply (h : c.IsSimple) {j : Fin g'} {p : Fin n} (hp : p ∈ c.lower j) :
    (ofSimple c h).nextLower p = (c.lower j).formPerm p :=
  h.swap.nextUpper_apply hp

/-- The next crossing on the upper circles. -/
theorem swap_nextLower (h : c.IsSimple) : (ofSimple c h).swap.nextLower = c.nextUpper :=
  rfl

/-- The half-segment at an end of the official code. -/
def toEnd (c : Canon.CrossingCode g g' n) (d : Fin n × ℤˣ) : Canon.TangleEnd (Fin n) :=
  c.sideEnd (d.2 = 1) d.1

theorem toEnd_bijective (c : Canon.CrossingCode g g' n) : Function.Bijective (toEnd c) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b hab => ?_, by simp⟩
  obtain ⟨h1, h2⟩ := Canon.CrossingCode.sideEnd_inj.1 hab
  refine Prod.ext h2 ?_
  have : ∀ x y : ℤˣ, decide (x = 1) = decide (y = 1) → x = y := by decide
  exact this _ _ h1

/-- The half-segment on the side of the lower circle to which the upper circle leaves. -/
theorem sideEnd_isPositive (c : Canon.CrossingCode g g' n) (p : Fin n) :
    c.sideEnd (c.isPositive p) p = (p, true) := by
  simp [Canon.CrossingCode.sideEnd]

/-- The half-segment on the side of the lower circle from which the upper circle arrives. -/
theorem sideEnd_not_isPositive (c : Canon.CrossingCode g g' n) (p : Fin n) :
    c.sideEnd (!c.isPositive p) p = (c.nextUpper.symm p, false) := by
  simp [Canon.CrossingCode.sideEnd]

theorem toEnd_otherEnd (h : c.IsSimple) (d : Fin n × ℤˣ) :
    toEnd c ((ofSimple c h).otherEnd d) = (toEnd c d).flip := by
  obtain ⟨p, s⟩ := d
  have e1 : ∀ b : Bool, decide (-(1 * bif b then (1 : ℤˣ) else -1) = 1) = !b := by decide
  have e2 : ∀ b : Bool, decide (-(-1 * bif b then (1 : ℤˣ) else -1) = 1) = b := by decide
  have e3 : ∀ (s : ℤˣ) (b : Bool), (s * bif b then 1 else -1) = 1 → decide (s = 1) = b := by decide
  have e4 : ∀ (s : ℤˣ) (b : Bool), (s * bif b then 1 else -1) = -1 → decide (s = 1) = !b := by
    decide
  change (fun t : ℤˣ => c.sideEnd
    (-(t * bif c.isPositive ((c.nextUpper ^ (t : ℤ)) p) then (1 : ℤˣ) else -1) = 1)
      ((c.nextUpper ^ (t : ℤ)) p)) (s * bif c.isPositive p then 1 else -1) =
        (c.sideEnd (s = 1) p).flip
  rcases Int.units_eq_one_or (s * bif c.isPositive p then 1 else -1) with hs | hs
  · rw [hs, e3 s _ hs, sideEnd_isPositive]
    change c.sideEnd (-(1 * bif c.isPositive (c.nextUpper p) then (1 : ℤˣ) else -1) = 1)
      (c.nextUpper p) = _
    rw [e1, sideEnd_not_isPositive, Equiv.symm_apply_apply]
    rfl
  · rw [hs, e4 s _ hs, sideEnd_not_isPositive]
    change c.sideEnd (-(-1 * bif c.isPositive (c.nextUpper.symm p) then (1 : ℤˣ) else -1) = 1)
      (c.nextUpper.symm p) = _
    rw [e2, sideEnd_isPositive]
    rfl

theorem formPerm_map {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {l : List α} (hl : l.Nodup) {a : α} (ha : a ∈ l) :
    (l.map f).formPerm (f a) = f (l.formPerm a) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hi' : i < (l.map f).length := by simpa using hi
  rw [List.formPerm_apply_getElem l hl i hi, ← List.getElem_map f (h := hi'),
    List.formPerm_apply_getElem _ (hl.map hf) i hi', List.getElem_map]
  simp only [List.length_map]

theorem next_toEnd_nextEnd (h : c.IsSimple) (d : Fin n × ℤˣ) :
    PlanarWords.next c.sideWords (toEnd c ((ofSimple c h).nextEnd d)) = toEnd c d := by
  have hinj : ∀ left, Function.Injective (c.sideEnd left) := fun left a b hab =>
    (Canon.CrossingCode.sideEnd_inj.1 hab).2
  have hside : ∀ {j left q}, q ∈ c.lower j → PlanarWords.next c.sideWords (c.sideEnd left q) =
      (c.sideWord j left).formPerm (c.sideEnd left q) := fun {j left q} hq =>
    PlanarWords.next_apply h.nodup_flatten_sideWords
      (Canon.CrossingCode.mem_sideWords_iff.2 ⟨j, left, rfl⟩)
      (Canon.CrossingCode.mem_sideWord.2 ⟨q, hq, rfl⟩)
  obtain ⟨p, s⟩ := d
  rcases Int.units_eq_one_or s with rfl | rfl
  · obtain ⟨j, hj, -⟩ := h.existsUnique_lower p
    change PlanarWords.next c.sideWords (c.sideEnd true ((ofSimple c h).nextLower p)) =
      c.sideEnd true p
    have hq := List.formPerm_apply_mem_of_mem hj
    rw [nextLower_apply h hj, hside hq, Canon.CrossingCode.sideWord, cond_true,
      formPerm_map (hinj true) (List.nodup_reverse.2 (h.nodup_lower j)) (List.mem_reverse.2 hq),
      List.formPerm_reverse, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  · obtain ⟨q, rfl⟩ := (ofSimple c h).nextLower.surjective p
    obtain ⟨j, hj, -⟩ := h.existsUnique_lower q
    change PlanarWords.next c.sideWords (c.sideEnd false
      ((ofSimple c h).nextLower.symm ((ofSimple c h).nextLower q))) = c.sideEnd false _
    rw [Equiv.symm_apply_apply, nextLower_apply h hj, hside hj, Canon.CrossingCode.sideWord,
      cond_false, formPerm_map (hinj false) (h.nodup_lower j) hj]

/-- A simple code is planar if and only if its lower circles form a handlebody diagram. -/
theorem isPlanar_iff (h : c.IsSimple) : c.IsPlanar ↔ (ofSimple c h).IsHandlebodyDiagram := by
  let e : Fin n × ℤˣ ≃ Canon.TangleEnd (Fin n) := Equiv.ofBijective _ (toEnd_bijective c)
  have h1 : e.permCongr (ofSimple c h).nextEnd = (PlanarWords.next c.sideWords)⁻¹ := by
    refine Equiv.ext fun a => ?_
    obtain ⟨d, rfl⟩ := e.surjective a
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.Perm.eq_inv_iff_eq]
    exact next_toEnd_nextEnd h d
  have h2 : e.permCongr (ofSimple c h).otherEnd = PlanarWords.flipPerm (Fin n) := by
    refine Equiv.ext fun a => ?_
    obtain ⟨d, rfl⟩ := e.surjective a
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact toEnd_otherEnd h d
  rw [Canon.CrossingCode.IsPlanar,
    PlanarWords.isPlanar_iff_isGenusZero h.nodup_flatten_sideWords h.mem_sideWords,
    CrossingCode.IsHandlebodyDiagram, ← isGenusZero_permCongr_iff e, h1, h2]

/-- A simple code is a planar pair if and only if it is the code of a Heegaard diagram. -/
theorem isPlanarPair_iff (h : c.IsSimple) :
    c.IsPlanarPair ↔ (ofSimple c h).IsHeegaardDiagram :=
  and_congr (isPlanar_iff h) (isPlanar_iff h.swap)

end Published3.Links.CrossingCodes
