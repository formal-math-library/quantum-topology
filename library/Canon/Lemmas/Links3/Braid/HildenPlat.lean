/-
Braids of Hilden's subgroup do not change plat closures.
-/
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Braid.PlatMoves.Descent
import Canon.Lemmas.Checks.CodeMoves.Reidemeister
import Canon.Lemmas.Links3.Braid.PlatCaps
import Canon.Lemmas.Links3.Braid.PlatRotation
import Canon.Published3.Braid.HildenSubgroup
import Canon.Published3.Braid.PlatClosureOf

/-!
# Hilden's subgroup and plat closures

A braid of Hilden's subgroup, put above or below a braid, does not change the plat closure.

The braids that may be put above every braid form a subgroup, `Published3.Braid.capSubgroup`. It
contains the twists of the single caps and the exchanges of neighbouring caps, in which each leg of
one cap passes over both legs of the other or under both; these generate the braids of Hilden's
subgroup and their images under the rotation of the plane by half a turn. As the rotation exchanges
the caps with the cups, the braids of Hilden's subgroup may also be put below.

## Main result

* `Published3.Braid.isPlatClosure_mul_mul_iff`: the plat closures of `g * β * h` are those of `β` if
  `g` and `h` are in Hilden's subgroup.
-/

open scoped Manifold

namespace Published3.Braid

open _root_.Braid BraidGroup PlatModel Diagram

variable {n : ℕ}

/-- A word of the trivial braid in which a letter touches every position. -/
def coveringWord (n : ℕ) : List (Fin (2 * n - 1) × Bool) :=
  (List.finRange n).flatMap fun i => [(⟨2 * i.val, by lia⟩, true), (⟨2 * i.val, by lia⟩, false)]

/-- The covering word represents the trivial braid. -/
theorem mk_coveringWord (n : ℕ) : mk (2 * n) (FreeGroup.mk (coveringWord n)) = 1 := by
  have : FreeGroup.mk (coveringWord n) = 1 := by
    rw [coveringWord]
    induction List.finRange n with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons, ← FreeGroup.mul_mk, ih, mul_one]
      exact Quot.sound (FreeGroup.Red.Step.not (L₁ := []) (L₂ := []))
  rw [this, map_one]

/-- A word that contains the covering word touches every position. -/
theorem exists_platTouches (u v : List (Fin (2 * n - 1) × Bool)) {p : ℕ} (hp : p < 2 * n) :
    ∃ l, PlatModel.platTouches (u ++ (coveringWord n ++ v)) l p = true := by
  have hmem : ((⟨2 * (p / 2), by omega⟩, true) : Fin (2 * n - 1) × Bool) ∈
      u ++ (coveringWord n ++ v) := by
    refine List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2
      ⟨⟨p / 2, by omega⟩, List.mem_finRange _, List.mem_cons_self⟩))
  obtain ⟨l, hl⟩ := List.mem_iff_getElem?.1 hmem
  refine ⟨l, ?_⟩
  rw [PlatModel.platTouches, hl]
  simp
  omega

/-- Every braid is represented by a word. -/
theorem exists_mk_eq (β : BraidGroup (2 * n)) :
    ∃ w : List (Fin (2 * n - 1) × Bool), mk _ (FreeGroup.mk w) = β := by
  obtain ⟨z, rfl⟩ := PresentedGroup.mk_surjective (artinRelators (2 * n)) β
  obtain ⟨w, rfl⟩ := Quot.exists_rep z
  exact ⟨w, rfl⟩

/-- The plat closures of a word do not change when the covering word is inserted. -/
theorem reidemeisterEquivalent_insert (u v : List (Fin (2 * n - 1) × Bool)) :
    (platClosure n (u ++ v)).ReidemeisterEquivalent (platClosure n (u ++ (coveringWord n ++ v))) :=
  platClosure_reidemeisterEquivalent_of_mk_eq (by
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul, map_mul,
      mk_coveringWord, one_mul])

/-- The braids that may be put above every braid without changing the plat closure. -/
def capSubgroup (n : ℕ) : Subgroup (BraidGroup (2 * n)) where
  carrier := {g | ∀ w w' : List (Fin (2 * n - 1) × Bool),
    mk _ (FreeGroup.mk w') = g * mk _ (FreeGroup.mk w) →
      (platClosure n w').ReidemeisterEquivalent (platClosure n w)}
  one_mem' w w' h := platClosure_reidemeisterEquivalent_of_mk_eq (by rw [h, one_mul])
  mul_mem' {x y} hx hy w w' h := by
    obtain ⟨w'', hw''⟩ := exists_mk_eq (y * mk _ (FreeGroup.mk w))
    exact (hx w'' w' (by rw [h, hw'', mul_assoc])).trans (hy w w'' hw'')
  inv_mem' {x} hx w w' h := (hx w' w (by rw [h, mul_inv_cancel_left])).symm

/-- It suffices to put a word above the words in which a letter touches every position. -/
theorem mk_mem_capSubgroup {t : List (Fin (2 * n - 1) × Bool)}
    (h : ∀ v : List (Fin (2 * n - 1) × Bool),
      (∀ p < 2 * n, ∃ l, PlatModel.platTouches v l p = true) →
        (platClosure n (t ++ v)).ReidemeisterEquivalent (platClosure n v)) :
    mk _ (FreeGroup.mk t) ∈ capSubgroup n := fun w w' hw => by
  have h1 : (platClosure n w').ReidemeisterEquivalent (platClosure n (t ++ w)) :=
    platClosure_reidemeisterEquivalent_of_mk_eq (by rw [hw, ← FreeGroup.mul_mk, map_mul])
  exact h1.trans ((reidemeisterEquivalent_insert t w).trans
    ((h _ fun p hp => exists_platTouches [] w hp).trans (reidemeisterEquivalent_insert [] w).symm))

variable {x y z : Fin (2 * n - 1)} {i : ℕ}

/-- The twist of a cap. -/
theorem twist_mem (hx : x.val = 2 * i) : σ x ∈ capSubgroup n :=
  mk_mem_capSubgroup (t := [(x, true)]) fun _ hv => reidemeisterEquivalent_twist hx true hv

/-- The exchange of two neighbouring caps, one of which passes over the other. -/
theorem exchange_mem (hx : x.val = 2 * i + 1) (hy : y.val = 2 * i) (hz : z.val = 2 * i + 2) :
    σ x * σ y * σ z * σ x ∈ capSubgroup n :=
  mk_mem_capSubgroup (t := [(x, true), (y, true), (z, true), (x, true)]) fun _ hv =>
    reidemeisterEquivalent_exchange hx hy hz true true hv

/-- The passage of a cap through the neighbouring one. -/
theorem through_mem (hx : x.val = 2 * i + 1) (hy : y.val = 2 * i) (hz : z.val = 2 * i + 2) :
    σ x * σ y * (σ z)⁻¹ * (σ x)⁻¹ ∈ capSubgroup n :=
  mk_mem_capSubgroup (t := [(x, true), (y, true), (z, false), (x, false)]) fun _ hv =>
    reidemeisterEquivalent_exchange hx hy hz true false hv

/-- A strand carried from the right around a cap. -/
theorem slide_mem (hx : x.val = 2 * i + 1) (hy : y.val = 2 * i) (hz : z.val = 2 * i + 2) :
    σ x * σ y ^ 2 * σ x ∈ capSubgroup n := by
  have h := mul_mem (through_mem hx hy hz) (exchange_mem hx hy hz)
  have hc : σ y * σ z = σ z * σ y := σ_comm (by omega)
  have : σ x * σ y * (σ z)⁻¹ * (σ x)⁻¹ * (σ x * σ y * σ z * σ x) = σ x * σ y ^ 2 * σ x := by
    rw [mul_assoc (σ x) (σ y) (σ z), hc, pow_two]
    group
  rwa [this] at h

/-- A strand carried from the left around a cap. -/
theorem slide_mem' (hx : x.val = 2 * i + 1) (hy : y.val = 2 * i) (hz : z.val = 2 * i + 2) :
    σ x * σ z ^ 2 * σ x ∈ capSubgroup n := by
  have h := mul_mem (inv_mem (through_mem hx hy hz)) (exchange_mem hx hy hz)
  have : (σ x * σ y * (σ z)⁻¹ * (σ x)⁻¹)⁻¹ * (σ x * σ y * σ z * σ x) = σ x * σ z ^ 2 * σ x := by
    rw [pow_two]
    group
  rwa [this] at h

/-- A word may be put below every braid if the rotated word may be put above. -/
theorem reidemeisterEquivalent_of_rotateWord {t : List (Fin (2 * n - 1) × Bool)}
    (ht : mk _ (FreeGroup.mk (rotateWord t)) ∈ capSubgroup n)
    {w w' : List (Fin (2 * n - 1) × Bool)}
    (h : mk _ (FreeGroup.mk w') = mk _ (FreeGroup.mk w) * mk _ (FreeGroup.mk t)) :
    (platClosure n w').ReidemeisterEquivalent (platClosure n w) := by
  have h1 : (platClosure n w').ReidemeisterEquivalent (platClosure n (w ++ t)) :=
    platClosure_reidemeisterEquivalent_of_mk_eq (by rw [h, ← FreeGroup.mul_mk, map_mul])
  have h2 : ∀ v : List (Fin (2 * n - 1) × Bool),
      (platClosure n (w ++ (coveringWord n ++ v))).ReidemeisterEquivalent
        (platClosure n (rotateWord (w ++ (coveringWord n ++ v)))) := fun v =>
    .single (Or.inl (PlatModel.iso_rotateWord _ fun _ hp => exists_platTouches w v hp))
  have h3 := ht (rotateWord (w ++ (coveringWord n ++ []))) (rotateWord (w ++ (coveringWord n ++ t)))
    (by simp only [rotateWord_append, ← FreeGroup.mul_mk, map_mul, List.append_nil, mul_assoc])
  have h4 := reidemeisterEquivalent_insert w ([] : List (Fin (2 * n - 1) × Bool))
  rw [List.append_nil] at h4
  exact h1.trans ((reidemeisterEquivalent_insert w t).trans
    ((h2 t).trans (h3.trans ((h2 []).symm.trans h4.symm))))

/-- The braids that may be put below every braid without changing the plat closure. -/
def cupSubgroup (n : ℕ) : Subgroup (BraidGroup (2 * n)) where
  carrier := {g | ∀ w w' : List (Fin (2 * n - 1) × Bool),
    mk _ (FreeGroup.mk w') = mk _ (FreeGroup.mk w) * g →
      (platClosure n w').ReidemeisterEquivalent (platClosure n w)}
  one_mem' w w' h := platClosure_reidemeisterEquivalent_of_mk_eq (by rw [h, mul_one])
  mul_mem' {x y} hx hy w w' h := by
    obtain ⟨w'', hw''⟩ := exists_mk_eq (mk _ (FreeGroup.mk w) * x)
    exact (hy w'' w' (by rw [h, hw'', mul_assoc])).trans (hx w w'' hw'')
  inv_mem' {x} hx w w' h := (hx w' w (by rw [h, inv_mul_cancel_right])).symm

/-- The braids of Hilden's subgroup may be put above every braid. -/
theorem hildenSubgroup_le_capSubgroup : hildenSubgroup n ≤ capSubgroup n := by
  rw [hildenSubgroup, Subgroup.closure_le]
  rintro g ((⟨h, rfl⟩ | ⟨h, rfl⟩) | ⟨i, h, rfl⟩)
  · exact twist_mem (i := 0) rfl
  · exact slide_mem (i := 0) (z := ⟨2, by omega⟩) rfl rfl rfl
  · exact exchange_mem (i := i) rfl rfl rfl

/-- The braids of Hilden's subgroup may be put below every braid. -/
theorem hildenSubgroup_le_cupSubgroup : hildenSubgroup n ≤ cupSubgroup n := by
  rw [hildenSubgroup, Subgroup.closure_le]
  rintro g ((⟨h, rfl⟩ | ⟨h, rfl⟩) | ⟨i, h, rfl⟩)
  · refine fun w w' hw => reidemeisterEquivalent_of_rotateWord (t := [(⟨0, h⟩, true)]) ?_ hw
    exact twist_mem (i := n - 1) (by simp [Fin.val_rev]; omega)
  · refine fun w w' hw => reidemeisterEquivalent_of_rotateWord
      (t := [(⟨1, h⟩, true), (⟨0, by omega⟩, true), (⟨0, by omega⟩, true), (⟨1, h⟩, true)]) ?_ hw
    exact slide_mem' (i := n - 2) (y := ⟨2 * (n - 2), by omega⟩) (by simp [Fin.val_rev]; omega) rfl
      (by simp [Fin.val_rev]; omega)
  · refine fun w w' hw => reidemeisterEquivalent_of_rotateWord
      (t := [(⟨2 * i + 1, by omega⟩, true), (⟨2 * i, by omega⟩, true), (⟨2 * i + 2, h⟩, true),
        (⟨2 * i + 1, by omega⟩, true)]) ?_ hw
    exact exchange_mem (i := n - 2 - i) (by simp [Fin.val_rev]; omega)
      (by simp [Fin.val_rev]; omega) (by simp [Fin.val_rev]; omega)

/-- **Hilden's subgroup keeps plat closures**: the plat closures of `g * β * h` are those of `β`,
for all braids `g` and `h` of Hilden's subgroup. -/
theorem isPlatClosure_mul_mul_iff {g h β : BraidGroup (2 * n)} (hg : g ∈ hildenSubgroup n)
    (hh : h ∈ hildenSubgroup n) {k : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k} :
    IsPlatClosure (g * β * h) L ↔ IsPlatClosure β L := by
  have key : ∀ w w' : List (Fin (2 * n - 1) × Bool),
      mk _ (FreeGroup.mk w') = g * mk _ (FreeGroup.mk w) * h →
        ((∃ o, (platClosure n w').IsDiagramOf o L) ↔ ∃ o, (platClosure n w).IsDiagramOf o L) := by
    intro w w' hw
    obtain ⟨w'', hw''⟩ := exists_mk_eq (g * mk _ (FreeGroup.mk w))
    exact Checks.CodeMoves.exists_isDiagramOf_iff_of_reidemeisterEquivalent
      ((hildenSubgroup_le_cupSubgroup hh w'' w' (by rw [hw, hw''])).trans
        (hildenSubgroup_le_capSubgroup hg w w'' hw''))
  constructor
  · rintro ⟨w', hw', hL⟩
    obtain ⟨w, rfl⟩ := exists_mk_eq β
    exact ⟨w, rfl, (key w w' hw').1 hL⟩
  · rintro ⟨w, rfl, hL⟩
    obtain ⟨w', hw'⟩ := exists_mk_eq (g * mk _ (FreeGroup.mk w) * h)
    exact ⟨w', hw', (key w w' hw').2 hL⟩

end Published3.Braid
