import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.FlagSphere

/-!
# Flags glued class by class

Flags with three changes that reverse a sign glue one closed oriented surface for each class of
flags that changes join. Summed over the classes, twice the number of the classes of corners is
at most the number of flags and four times the number of classes, and when it is equal every
surface is a sphere.

## Main results

* `LatticeConjectures.SimplexGluing.changeSetoid_comp`: changes renamed.
* `LatticeConjectures.FlagSurface.two_mul_card_corners_le`: the genus is not negative.
* `LatticeConjectures.FlagSurface.sum_two_mul_card_corners_le`: the same for all classes.
* `LatticeConjectures.FlagSurface.nonempty_sphere_of_sum`: equality makes every class a sphere.
-/

namespace LatticeConjectures

open Function Metric

namespace SimplexGluing

variable {ι ι' Φ : Type*} (c : ι → Φ → Φ)

/-- Classes for renamed changes are those for the changes they name. -/
theorem changeSetoid_comp (e : ι' → ι) (S : Set ι') :
    changeSetoid (c ∘ e) S = changeSetoid c (e '' S) :=
  congrArg Relation.EqvGen.setoid <| funext fun _ => funext fun _ =>
    propext ⟨fun ⟨i, hi, hg⟩ => ⟨e i, ⟨i, hi, rfl⟩, hg⟩,
      fun ⟨_, ⟨i, hi, rfl⟩, hg⟩ => ⟨i, hi, hg⟩⟩

/-- The flags of one class under the changes in `S`. -/
abbrev ClassFlag (S : Set ι) (K : Quotient (changeSetoid c S)) : Type _ :=
  {f : Φ // Quotient.mk (changeSetoid c S) f = K}

/-- The changes in `S`, renamed, on the flags of one class. -/
def classChange (S : Set ι) (K : Quotient (changeSetoid c S)) (e : ι' → ι) (he : ∀ i, e i ∈ S)
    (i : ι') (f : ClassFlag c S K) : ClassFlag c S K :=
  ⟨c (e i) f.1,
    (Quotient.sound (changeSetoid_change c (he i) f.1)).symm.trans f.2⟩

variable {c} {S : Set ι} {K : Quotient (changeSetoid c S)} {e : ι' → ι} {he : ∀ i, e i ∈ S}

/-- Changes in a subset of `S` join two flags of a class only through flags of this class. -/
theorem changeSetoid_classChange_iff (T : Set ι') (f g : ClassFlag c S K) :
    changeSetoid (classChange c S K e he) T f g ↔ changeSetoid c (e '' T) f.1 g.1 := by
  classical
  constructor
  · intro h
    exact Quotient.exact (changeSetoid_induction (classChange c S K e he)
      (fun a => Quotient.mk (changeSetoid c (e '' T)) a.1)
      (fun i hi a =>
        (Quotient.sound (changeSetoid_change c (S := e '' T) ⟨i, hi, rfl⟩ a.1)).symm) h)
  · intro h
    let q : Φ → Option (Quotient (changeSetoid (classChange c S K e he) T)) := fun a =>
      if ha : Quotient.mk (changeSetoid c S) a = K then some (Quotient.mk _ ⟨a, ha⟩) else none
    have hq : q f.1 = q g.1 := by
      refine changeSetoid_induction c q ?_ h
      rintro _ ⟨i, hi, rfl⟩ a
      have hmk : Quotient.mk (changeSetoid c S) (c (e i) a) = Quotient.mk _ a :=
        (Quotient.sound (changeSetoid_change c (he i) a)).symm
      simp only [q]
      by_cases ha : Quotient.mk (changeSetoid c S) a = K
      · rw [dif_pos ha, dif_pos (hmk.trans ha)]
        exact congrArg some
          (Quotient.sound (changeSetoid_change (classChange c S K e he) hi ⟨a, ha⟩)).symm
      · rw [dif_neg ha, dif_neg (fun h' => ha (hmk.symm.trans h'))]
    simp only [q, dif_pos f.2, dif_pos g.2, Option.some.injEq] at hq
    exact Quotient.exact hq

/-- The classes of a finer relation, counted class by class. -/
theorem card_quotient_eq_sum (c : ι → Φ → Φ) (S : Set ι) (e : ι' → ι) (he : ∀ i, e i ∈ S)
    (T : Set ι') [Finite Φ] [Fintype (Quotient (changeSetoid c S))] :
    Nat.card (Quotient (changeSetoid c (e '' T))) =
      ∑ K, Nat.card (Quotient (changeSetoid (classChange c S K e he) T)) := by
  rw [← Nat.card_sigma]
  refine (Nat.card_congr (Equiv.ofBijective (Sigma.rec fun K => Quotient.lift
    (fun f : ClassFlag c S K => Quotient.mk (changeSetoid c (e '' T)) f.1)
    fun f g h => Quotient.sound ((changeSetoid_classChange_iff T f g).1 h)) ⟨?_, ?_⟩)).symm
  · rintro ⟨K, a⟩ ⟨K', b⟩ hab
    induction a using Quotient.inductionOn with
    | h f =>
      induction b using Quotient.inductionOn with
      | h g =>
        have hfg : changeSetoid c (e '' T) f.1 g.1 := Quotient.exact hab
        have hKK : K = K' := f.2.symm.trans <|
          (Quotient.sound (changeSetoid_mono c (by rintro _ ⟨i, -, rfl⟩; exact he i) hfg)).trans g.2
        subst hKK
        exact congrArg (Sigma.mk K) (Quotient.sound ((changeSetoid_classChange_iff T f g).2 hfg))
  · intro y
    induction y using Quotient.inductionOn with
    | h f => exact ⟨⟨_, Quotient.mk _ ⟨f, rfl⟩⟩, rfl⟩

end SimplexGluing

namespace FlagSurface

open SimplexGluing

variable {Φ : Type*}

/-- **The genus is not negative.** -/
theorem two_mul_card_corners_le {c : Fin 3 → Φ → Φ} {ε : Φ → Bool}
    (hinv : ∀ i, Involutive (c i)) (hε : ∀ i f, ε (c i f) = !ε f) [Finite Φ] [Nonempty Φ]
    (hconn : ∀ f g, changeSetoid c Set.univ f g) :
    2 * Nat.card (Σ i : Fin 3, Quotient (changeSetoid c {j | j ≠ i})) ≤ Nat.card Φ + 4 := by
  obtain ⟨g, -, hg⟩ := exists_isOfType_side hinv hε hconn
  omega

variable {ι : Type*} {c : ι → Φ → Φ} {ε : Φ → Bool} (e : Fin 3 → ι) {S : Set ι}

/-- The flags of a class under three changes are joined by them. -/
theorem changeSetoid_classChange_univ (he : e '' Set.univ = S)
    (K : Quotient (changeSetoid c S)) (f g : ClassFlag c S K) :
    changeSetoid (classChange c S K e fun i => he ▸ ⟨i, trivial, rfl⟩) Set.univ f g := by
  rw [changeSetoid_classChange_iff, he]
  exact Quotient.exact (f.2.trans g.2.symm)

section Classes

variable [Finite Φ] (he : e '' Set.univ = S) (hinv : ∀ i, Involutive (c (e i)))
  (hε : ∀ i f, ε (c (e i) f) = !ε f)

include hinv hε in
/-- Twice the classes of corners of one class of flags. -/
theorem two_mul_card_corners_class_le (K : Quotient (changeSetoid c S)) :
    2 * (∑ i, Nat.card (Quotient
        (changeSetoid (classChange c S K e fun i => he ▸ ⟨i, trivial, rfl⟩) {j | j ≠ i}))) ≤
      Nat.card (ClassFlag c S K) + 4 := by
  obtain ⟨f₀, hf₀⟩ := Quotient.exists_rep K
  have : Nonempty (ClassFlag c S K) := ⟨⟨f₀, hf₀⟩⟩
  rw [← Nat.card_sigma]
  exact two_mul_card_corners_le (ε := fun f : ClassFlag c S K => ε f.1)
    (fun i f => Subtype.ext (hinv i f.1)) (fun i f => hε i f.1)
    (changeSetoid_classChange_univ e he K)

include he hinv hε in
/-- Summed over the classes, twice the classes of corners are at most the flags and four times
the classes. -/
theorem sum_two_mul_card_corners_le :
    2 * ∑ i, Nat.card (Quotient (changeSetoid c (e '' {j | j ≠ i}))) ≤
      Nat.card Φ + 4 * Nat.card (Quotient (changeSetoid c S)) := by
  classical
  have := Fintype.ofFinite (Quotient (changeSetoid c S))
  simp only [card_quotient_eq_sum c S e fun i => he ▸ ⟨i, trivial, rfl⟩]
  rw [Finset.sum_comm, Finset.mul_sum,
    ← Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk (changeSetoid c S))), Nat.card_sigma,
    Nat.card_eq_fintype_card, ← Finset.card_univ, mul_comm 4, ← smul_eq_mul (a := Finset.card _),
    ← Finset.sum_const, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun K _ => two_mul_card_corners_class_le e he hinv hε K

include he hinv hε in
/-- When twice the classes of corners reach the bound, each class glues a sphere. -/
theorem nonempty_sphere_of_sum
    (hsum : Nat.card Φ + 4 * Nat.card (Quotient (changeSetoid c S)) ≤
      2 * ∑ i, Nat.card (Quotient (changeSetoid c (e '' {j | j ≠ i}))))
    (K : Quotient (changeSetoid c S)) :
    Nonempty (Space (classChange c S K e fun i => he ▸ ⟨i, trivial, rfl⟩) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  classical
  have := Fintype.ofFinite (Quotient (changeSetoid c S))
  simp only [card_quotient_eq_sum c S e fun i => he ▸ ⟨i, trivial, rfl⟩] at hsum
  rw [Finset.sum_comm, Finset.mul_sum,
    ← Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk (changeSetoid c S))), Nat.card_sigma,
    Nat.card_eq_fintype_card, ← Finset.card_univ, mul_comm 4, ← smul_eq_mul (a := Finset.card _),
    ← Finset.sum_const, ← Finset.sum_add_distrib] at hsum
  have hle := fun K (_ : K ∈ (Finset.univ : Finset (Quotient (changeSetoid c S)))) =>
    two_mul_card_corners_class_le e he hinv hε K
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1
    (le_antisymm (Finset.sum_le_sum hle) hsum) K (Finset.mem_univ K)
  obtain ⟨f₀, hf₀⟩ := Quotient.exists_rep K
  have : Nonempty (ClassFlag c S K) := ⟨⟨f₀, hf₀⟩⟩
  rw [← Nat.card_sigma] at heq
  exact nonempty_homeomorph_sphere (ε := fun f : ClassFlag c S K => ε f.1)
    (fun i f => Subtype.ext (hinv i f.1)) (fun i f => hε i f.1)
    (changeSetoid_classChange_univ e he K) heq

end Classes

end FlagSurface

end LatticeConjectures
