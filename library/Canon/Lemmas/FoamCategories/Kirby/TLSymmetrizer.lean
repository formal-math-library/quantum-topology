import Canon.Lemmas.Coxeter.SymmetricGroup
import Canon.Lemmas.FoamCategories.Kirby.TLElements
import Canon.Lemmas.FoamCategories.Kirby.TLTwo.Relations
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Abel

/-!
# The symmetric group inside a Temperley–Lieb algebra at loop value two

Let `A` be a ring with elements `e i` satisfying the Temperley–Lieb relations with loop value `2`.
The elements `1 - e i` satisfy the Coxeter relations of type `A`, so they define a homomorphism
from the symmetric group. Over a field of characteristic zero its average is the symmetrizing
idempotent, the Jones–Wenzl projector at this loop value: it absorbs all permutations and is
annihilated by every `e i`.

This is used for the symmetric powers of the essential circle in the annular Bar-Natan category
(Hogancamp–Rose–Wedrich, §3.2).

## Main results

* `FoamCat.Kirby.TLElements.permHom`: the homomorphism from the symmetric group.
* `FoamCat.Kirby.TLElements.symmetrizer`: the symmetrizing idempotent, with
  `TLElements.symmetrizer_mul_e`, `TLElements.e_mul_symmetrizer` and
  `TLElements.mul_symmetrizer_of_mul_e`.
-/

namespace FoamCat.Kirby

open Equiv

variable {A : Type*} [Ring A] {n : ℕ}

namespace TLElements

variable {e : Fin n → A}

/-- `1 - e i` is an involution. -/
theorem reflection_mul_self (he : TLElements e) (i : Fin n) : (1 - e i) * (1 - e i) = 1 := by
  simp only [sub_mul, mul_sub, mul_one, one_mul, he.sq, two_mul]
  abel

/-- The unit `1 - e i`, the image of an adjacent transposition. -/
def reflection (he : TLElements e) (i : Fin n) : Aˣ :=
  ⟨1 - e i, 1 - e i, he.reflection_mul_self i, he.reflection_mul_self i⟩

/-- The braid relation for `1 - e i` and `1 - e j` follows from the two zigzags. -/
theorem reflection_braid (he : TLElements e) {i j : Fin n} (h : (i : ℕ) + 1 = j) :
    (1 - e i) * (1 - e j) * (1 - e i) = (1 - e j) * (1 - e i) * (1 - e j) := by
  have expand : ∀ a b : A, a * a = 2 * a → a * b * a = a →
      (1 - a) * (1 - b) * (1 - a) = 1 - a - b + a * b + b * a := by
    intro a b ha hab
    simp only [sub_mul, mul_sub, one_mul, mul_one, ha, hab, two_mul]
    abel
  rw [expand _ _ (he.sq i) (he.zigzag_right i j h), expand _ _ (he.sq j) (he.zigzag_left i j h)]
  abel

/-- Temperley–Lieb generators at loop value `2` give an action of the symmetric group. -/
theorem exists_permHom (he : TLElements e) :
    ∃ φ : Perm (Fin (n + 1)) →* A, ∀ i : Fin n, φ (swap i.castSucc i.succ) = 1 - e i := by
  obtain ⟨φ, hφ⟩ := Perm.exists_lift_of_coxeter_relations he.reflection
    (fun i => Units.ext (he.reflection_mul_self i))
    (fun i j h => Units.ext <| by
      change (1 - e i) * (1 - e j) = (1 - e j) * (1 - e i)
      simp only [sub_mul, mul_sub, one_mul, mul_one, he.comm i j h]
      abel)
    (fun i j h => Units.ext (he.reflection_braid h))
  exact ⟨(Units.coeHom A).comp φ, fun i => by simp [hφ, reflection]⟩

/-- The homomorphism from the symmetric group that sends an adjacent transposition to
`1 - e i`. -/
noncomputable def permHom (he : TLElements e) : Perm (Fin (n + 1)) →* A :=
  he.exists_permHom.choose

/-- The defining values of `permHom`. -/
theorem permHom_swap (he : TLElements e) (i : Fin n) :
    he.permHom (swap i.castSucc i.succ) = 1 - e i :=
  he.exists_permHom.choose_spec i

/-- A homomorphism from the symmetric group is determined by the adjacent transpositions. -/
theorem permHom_unique (he : TLElements e) (ψ : Perm (Fin (n + 1)) →* A)
    (hψ : ∀ i : Fin n, ψ (swap i.castSucc i.succ) = 1 - e i) : ψ = he.permHom := by
  refine MonoidHom.eq_of_eqOn_denseM (Perm.mclosure_swap_castSucc_succ n) ?_
  rintro _ ⟨i, rfl⟩
  rw [hψ, he.permHom_swap]

variable (k : Type*) [Field k] [Algebra k A]

/-- The symmetrizing idempotent: the average of the symmetric group. -/
noncomputable def symmetrizer (he : TLElements e) : A :=
  ((Nat.factorial (n + 1) : k)⁻¹) • ∑ w : Perm (Fin (n + 1)), he.permHom w

/-- The symmetrizer absorbs a permutation from the right. -/
theorem symmetrizer_mul_permHom (he : TLElements e) (w : Perm (Fin (n + 1))) :
    he.symmetrizer k * he.permHom w = he.symmetrizer k := by
  rw [symmetrizer, smul_mul_assoc, Finset.sum_mul]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight w) _ _ fun v => (map_mul _ _ _).symm

/-- The symmetrizer absorbs a permutation from the left. -/
theorem permHom_mul_symmetrizer (he : TLElements e) (w : Perm (Fin (n + 1))) :
    he.permHom w * he.symmetrizer k = he.symmetrizer k := by
  rw [symmetrizer, mul_smul_comm, Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft w) _ _ fun v => (map_mul _ _ _).symm

/-- The symmetrizer kills a turnback on the right. -/
theorem symmetrizer_mul_e (he : TLElements e) (i : Fin n) : he.symmetrizer k * e i = 0 := by
  have h := he.symmetrizer_mul_permHom k (swap i.castSucc i.succ)
  rwa [he.permHom_swap, mul_sub, mul_one, sub_eq_self] at h

/-- The symmetrizer kills a turnback on the left. -/
theorem e_mul_symmetrizer (he : TLElements e) (i : Fin n) : e i * he.symmetrizer k = 0 := by
  have h := he.permHom_mul_symmetrizer k (swap i.castSucc i.succ)
  rwa [he.permHom_swap, sub_mul, one_mul, sub_eq_self] at h

/-- An element killed by every turnback on the right is fixed by every permutation. -/
theorem mul_permHom_of_mul_e (he : TLElements e) {a : A} (ha : ∀ i, a * e i = 0)
    (w : Perm (Fin (n + 1))) : a * he.permHom w = a := by
  have hw : w ∈ Submonoid.closure (Set.range fun i : Fin n => swap i.castSucc i.succ) := by
    rw [Perm.mclosure_swap_castSucc_succ]
    exact Submonoid.mem_top w
  induction hw using Submonoid.closure_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    rw [he.permHom_swap, mul_sub, mul_one, ha, sub_zero]
  | one => rw [map_one, mul_one]
  | mul u v _ _ hu hv => rw [map_mul, ← mul_assoc, hu, hv]

variable [CharZero k]

/-- An element killed by every turnback on the right absorbs the symmetrizer. -/
theorem mul_symmetrizer_of_mul_e (he : TLElements e) {a : A} (ha : ∀ i, a * e i = 0) :
    a * he.symmetrizer k = a := by
  have hne : (Nat.factorial (n + 1) : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [symmetrizer, mul_smul_comm, Finset.mul_sum,
    Finset.sum_congr rfl fun w _ => he.mul_permHom_of_mul_e ha w, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul k,
    smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- The symmetrizer is idempotent. -/
theorem isIdempotentElem_symmetrizer (he : TLElements e) : IsIdempotentElem (he.symmetrizer k) :=
  he.mul_symmetrizer_of_mul_e k (he.symmetrizer_mul_e k)

end TLElements

namespace TLTwo

variable {e : Fin n → A}

/-- Temperley–Lieb generators at loop value `2` give an action of the symmetric group. -/
theorem exists_permHom (he : TLTwo e) :
    ∃ φ : Perm (Fin (n + 1)) →* A, ∀ i : Fin n, φ (swap i.castSucc i.succ) = 1 - e i :=
  he.elements.exists_permHom

/-- The homomorphism from the symmetric group that sends an adjacent transposition to
`1 - e i`. -/
noncomputable def permHom (he : TLTwo e) : Perm (Fin (n + 1)) →* A :=
  he.exists_permHom.choose

/-- The defining values of `permHom`. -/
theorem permHom_swap (he : TLTwo e) (i : Fin n) :
    he.permHom (swap i.castSucc i.succ) = 1 - e i :=
  he.exists_permHom.choose_spec i

/-- A homomorphism from the symmetric group is determined by the adjacent transpositions. -/
theorem permHom_unique (he : TLTwo e) (ψ : Perm (Fin (n + 1)) →* A)
    (hψ : ∀ i : Fin n, ψ (swap i.castSucc i.succ) = 1 - e i) : ψ = he.permHom :=
  he.elements.permHom_unique ψ hψ

variable (k : Type*) [Field k] [Algebra k A]

/-- The symmetrizing idempotent: the average of the symmetric group. -/
noncomputable def symmetrizer (he : TLTwo e) : A :=
  ((Nat.factorial (n + 1) : k)⁻¹) • ∑ w : Perm (Fin (n + 1)), he.permHom w

/-- The symmetrizer absorbs a permutation from the right. -/
theorem symmetrizer_mul_permHom (he : TLTwo e) (w : Perm (Fin (n + 1))) :
    he.symmetrizer k * he.permHom w = he.symmetrizer k :=
  he.elements.symmetrizer_mul_permHom k w

/-- The symmetrizer absorbs a permutation from the left. -/
theorem permHom_mul_symmetrizer (he : TLTwo e) (w : Perm (Fin (n + 1))) :
    he.permHom w * he.symmetrizer k = he.symmetrizer k :=
  he.elements.permHom_mul_symmetrizer k w

/-- The symmetrizer kills a generator on the right. -/
theorem symmetrizer_mul_e (he : TLTwo e) (i : Fin n) : he.symmetrizer k * e i = 0 :=
  he.elements.symmetrizer_mul_e k i

/-- The symmetrizer kills a generator on the left. -/
theorem e_mul_symmetrizer (he : TLTwo e) (i : Fin n) : e i * he.symmetrizer k = 0 :=
  he.elements.e_mul_symmetrizer k i

variable [CharZero k]

/-- An element killed by every generator on the right absorbs the symmetrizer. -/
theorem mul_symmetrizer_of_mul_e (he : TLTwo e) {a : A} (ha : ∀ i, a * e i = 0) :
    a * he.symmetrizer k = a :=
  he.elements.mul_symmetrizer_of_mul_e k ha

/-- The symmetrizer is idempotent. -/
theorem isIdempotentElem_symmetrizer (he : TLTwo e) : IsIdempotentElem (he.symmetrizer k) :=
  he.elements.isIdempotentElem_symmetrizer k

end TLTwo

end FoamCat.Kirby
