import Canon.KLR.Concat
import Canon.Lemmas.KLR.Basic

/-!
# Lemmas on concatenation of sequences and on diagrams placed side by side

The images `juxtGenFirst`, `juxtGenSecond` of the generators of `R(ν)` and `R(ν')` in `R(ν + ν')`
satisfy the defining relations after multiplication by `splitIdem`, and the images of the two
sides commute with each other.
-/

universe u v

open Finset

namespace KLRAlgebra

variable {I : Type u} {ν ν' : Multiset I}

@[simp] theorem posLeft_val (a : Fin (Multiset.card ν)) : (posLeft ν ν' a).1 = a.1 := rfl

@[simp] theorem posRight_val (b : Fin (Multiset.card ν')) :
    (posRight ν ν' b).1 = Multiset.card ν + b.1 := rfl

@[simp] theorem crossLeft_val (a : Fin (Multiset.card ν - 1)) : (crossLeft ν ν' a).1 = a.1 := rfl

@[simp] theorem crossRight_val (b : Fin (Multiset.card ν' - 1)) :
    (crossRight ν ν' b).1 = Multiset.card ν + b.1 := rfl

theorem posLeft_injective : Function.Injective (posLeft ν ν') := fun a b h =>
  Fin.ext (by simpa using congrArg Fin.val h)

theorem posRight_injective : Function.Injective (posRight ν ν') := fun a b h =>
  Fin.ext (by simpa using congrArg Fin.val h)

theorem posLeft_ne_posRight (a : Fin (Multiset.card ν)) (b : Fin (Multiset.card ν')) :
    posLeft ν ν' a ≠ posRight ν ν' b := fun h => by
  have := congrArg Fin.val h
  simp only [posLeft_val, posRight_val] at this
  omega

theorem lo_crossLeft (a : Fin (Multiset.card ν - 1)) :
    lo (crossLeft ν ν' a) = posLeft ν ν' (lo a) := rfl

theorem hi_crossLeft (a : Fin (Multiset.card ν - 1)) :
    hi (crossLeft ν ν' a) = posLeft ν ν' (hi a) := rfl

theorem lo_crossRight (b : Fin (Multiset.card ν' - 1)) :
    lo (crossRight ν ν' b) = posRight ν ν' (lo b) := rfl

theorem hi_crossRight (b : Fin (Multiset.card ν' - 1)) :
    hi (crossRight ν ν' b) = posRight ν ν' (hi b) := Fin.ext (by simp [hi, add_assoc])

/-- Every position of a sequence of content `ν + ν'` lies in its first or in its second part. -/
theorem pos_cases (c : Fin (Multiset.card (ν + ν'))) :
    (∃ a, c = posLeft ν ν' a) ∨ ∃ b, c = posRight ν ν' b := by
  by_cases h : c.1 < Multiset.card ν
  · exact Or.inl ⟨⟨c.1, h⟩, Fin.ext rfl⟩
  · have hc : c.1 < Multiset.card ν + Multiset.card ν' := (Multiset.card_add ν ν') ▸ c.2
    exact Or.inr ⟨⟨c.1 - Multiset.card ν, by omega⟩, Fin.ext (by simp only [posRight_val]; omega)⟩

namespace Seq

@[simp]
theorem append_posLeft (i : Seq ν) (j : Seq ν') (a : Fin (Multiset.card ν)) :
    i.append j (posLeft ν ν' a) = i a := by
  have h : Fin.cast (Multiset.card_add ν ν') (posLeft ν ν' a) = Fin.castAdd _ a := Fin.ext rfl
  change Fin.append i.1 j.1 (Fin.cast (Multiset.card_add ν ν') (posLeft ν ν' a)) = i.1 a
  rw [h, Fin.append_left]

@[simp]
theorem append_posRight (i : Seq ν) (j : Seq ν') (b : Fin (Multiset.card ν')) :
    i.append j (posRight ν ν' b) = j b := by
  have h : Fin.cast (Multiset.card_add ν ν') (posRight ν ν' b) = Fin.natAdd _ b := Fin.ext rfl
  change Fin.append i.1 j.1 (Fin.cast (Multiset.card_add ν ν') (posRight ν ν' b)) = j.1 b
  rw [h, Fin.append_right]

theorem append_inj {i i' : Seq ν} {j j' : Seq ν'} (h : i.append j = i'.append j') :
    i = i' ∧ j = j' := by
  refine ⟨Seq.ext fun a => ?_, Seq.ext fun b => ?_⟩
  · have := congrArg (fun s : Seq (ν + ν') => s (posLeft ν ν' a)) h
    simpa using this
  · have := congrArg (fun s : Seq (ν + ν') => s (posRight ν ν' b)) h
    simpa using this

theorem swap_crossLeft_append (a : Fin (Multiset.card ν - 1)) (i : Seq ν) (j : Seq ν') :
    (i.append j).swap (crossLeft ν ν' a) = (i.swap a).append j := by
  ext c
  rcases pos_cases c with ⟨a', rfl⟩ | ⟨b', rfl⟩
  · rw [swap_apply, lo_crossLeft, hi_crossLeft, posLeft_injective.swap_apply, append_posLeft,
      append_posLeft, swap_apply]
  · rw [swap_apply, lo_crossLeft, hi_crossLeft,
      Equiv.swap_apply_of_ne_of_ne (posLeft_ne_posRight _ _).symm (posLeft_ne_posRight _ _).symm,
      append_posRight, append_posRight]

theorem swap_crossRight_append (b : Fin (Multiset.card ν' - 1)) (i : Seq ν) (j : Seq ν') :
    (i.append j).swap (crossRight ν ν' b) = i.append (j.swap b) := by
  ext c
  rcases pos_cases c with ⟨a', rfl⟩ | ⟨b', rfl⟩
  · rw [swap_apply, lo_crossRight, hi_crossRight,
      Equiv.swap_apply_of_ne_of_ne (posLeft_ne_posRight _ _) (posLeft_ne_posRight _ _),
      append_posLeft, append_posLeft]
  · rw [swap_apply, lo_crossRight, hi_crossRight, posRight_injective.swap_apply, append_posRight,
      append_posRight, swap_apply]

end Seq

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

theorem juxtGenFirst_eq : juxtGenFirst Q ν ν' =
    subGen Q (fun (i : Seq ν) (j : Seq ν') => i.append j) (posLeft ν ν') (crossLeft ν ν') := by
  funext y
  rcases y with i | ⟨a, i⟩ | ⟨a, i⟩
  · rfl
  · simp only [juxtGenFirst, subGen, genMap, Finset.mul_sum, dotSum_mul_idem]
  · simp only [juxtGenFirst, subGen, genMap, Finset.mul_sum, crossSum_mul_idem]

theorem juxtGenSecond_eq : juxtGenSecond Q ν ν' =
    subGen Q (fun (j : Seq ν') (i : Seq ν) => i.append j) (posRight ν ν') (crossRight ν ν') := by
  funext y
  rcases y with i | ⟨a, i⟩ | ⟨a, i⟩
  · rfl
  · simp only [juxtGenSecond, subGen, genMap, Finset.mul_sum, dotSum_mul_idem]
  · simp only [juxtGenSecond, subGen, genMap, Finset.mul_sum, crossSum_mul_idem]

theorem splitIdem_eq_sum_comm :
    splitIdem Q ν ν' = ∑ j : Seq ν', ∑ i : Seq ν, idem Q (i.append j) :=
  Finset.sum_comm

/-- `1_{ν,ν'}` is an idempotent. -/
theorem splitIdem_mul_self : splitIdem Q ν ν' * splitIdem Q ν ν' = splitIdem Q ν ν' :=
  sum_mul_sum_of_orthogonal _
    (subDiagram_idem Q (fun (i : Seq ν) (j : Seq ν') => i.append j)
      fun _ _ _ _ h => Seq.append_inj h)
    (subDiagram_orthogonal Q (fun (i : Seq ν) (j : Seq ν') => i.append j)
      fun _ _ _ _ h => Seq.append_inj h)

/-- The defining relations of `R(ν)` hold for `juxtGenFirst`, after multiplication by
`1_{ν,ν'}`. -/
theorem juxtGenFirst_rel ⦃p q : FreeAlgebra k (Gen ν)⦄ (h : Rel Q ν p q) :
    FreeAlgebra.lift k (juxtGenFirst Q ν ν') p * splitIdem Q ν ν' =
      FreeAlgebra.lift k (juxtGenFirst Q ν ν') q * splitIdem Q ν ν' := by
  rw [juxtGenFirst_eq]
  exact subDiagram_rel Q _ _ _ (fun _ _ _ _ h => Seq.append_inj h) posLeft_injective lo_crossLeft
    hi_crossLeft (fun a b => by simp only [crossLeft_val]; omega)
    (fun i j a => Seq.append_posLeft i j a) (fun i j a => Seq.swap_crossLeft_append a i j) h

theorem juxtGenFirst_comm (y : Gen ν) :
    juxtGenFirst Q ν ν' y * splitIdem Q ν ν' = splitIdem Q ν ν' * juxtGenFirst Q ν ν' y := by
  rw [juxtGenFirst_eq]
  exact subDiagram_comm Q _ _ _ (fun _ _ _ _ h => Seq.append_inj h)
    (fun i j a => Seq.swap_crossLeft_append a i j) y

/-- The defining relations of `R(ν')` hold for `juxtGenSecond`, after multiplication by
`1_{ν,ν'}`. -/
theorem juxtGenSecond_rel ⦃p q : FreeAlgebra k (Gen ν')⦄ (h : Rel Q ν' p q) :
    FreeAlgebra.lift k (juxtGenSecond Q ν ν') p * splitIdem Q ν ν' =
      FreeAlgebra.lift k (juxtGenSecond Q ν ν') q * splitIdem Q ν ν' := by
  rw [juxtGenSecond_eq, splitIdem_eq_sum_comm]
  exact subDiagram_rel Q _ _ _ (fun _ _ _ _ h => (Seq.append_inj h).symm) posRight_injective
    lo_crossRight hi_crossRight (fun a b => by simp only [crossRight_val]; omega)
    (fun j i b => Seq.append_posRight i j b) (fun j i b => Seq.swap_crossRight_append b i j) h

theorem juxtGenSecond_comm (y : Gen ν') :
    juxtGenSecond Q ν ν' y * splitIdem Q ν ν' = splitIdem Q ν ν' * juxtGenSecond Q ν ν' y := by
  rw [juxtGenSecond_eq, splitIdem_eq_sum_comm]
  exact subDiagram_comm Q _ _ _ (fun _ _ _ _ h => (Seq.append_inj h).symm)
    (fun j i b => Seq.swap_crossRight_append b i j) y

theorem juxtGenFirst_mul_splitIdem (y : Gen ν) :
    juxtGenFirst Q ν ν' y * splitIdem Q ν ν' = juxtGenFirst Q ν ν' y := by
  rw [juxtGenFirst_eq]
  exact subGen_mul_sum Q _ _ _ (fun _ _ _ _ h => Seq.append_inj h) y

theorem juxtGenSecond_mul_splitIdem (y : Gen ν') :
    juxtGenSecond Q ν ν' y * splitIdem Q ν ν' = juxtGenSecond Q ν ν' y := by
  rw [juxtGenSecond_eq, splitIdem_eq_sum_comm]
  exact subGen_mul_sum Q _ _ _ (fun _ _ _ _ h => (Seq.append_inj h).symm) y

section Commute

theorem leftIdem_mul_rightIdem (i : Seq ν) (j : Seq ν') :
    (∑ j' : Seq ν', idem Q (i.append j')) * ∑ i' : Seq ν, idem Q (i'.append j) =
      idem Q (i.append j) := by
  classical
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · exact sum_idem_mul_idem_self Q (fun (i : Seq ν) (j : Seq ν') => i.append j)
      (fun _ _ _ _ h => Seq.append_inj h) i j
  · intro i' _ hi'
    exact sum_idem_mul_idem_ne Q (fun (i : Seq ν) (j : Seq ν') => i.append j)
      (fun _ _ _ _ h => Seq.append_inj h) (Ne.symm hi') j
  · intro h; exact absurd (Finset.mem_univ i) h

theorem rightIdem_mul_leftIdem (i : Seq ν) (j : Seq ν') :
    (∑ i' : Seq ν, idem Q (i'.append j)) * ∑ j' : Seq ν', idem Q (i.append j') =
      idem Q (i.append j) := by
  classical
  rw [Finset.mul_sum, Finset.sum_eq_single j]
  · exact sum_idem_mul_idem_self Q (fun (j : Seq ν') (i : Seq ν) => i.append j)
      (fun _ _ _ _ h => (Seq.append_inj h).symm) j i
  · intro j' _ hj'
    exact sum_idem_mul_idem_ne Q (fun (j : Seq ν') (i : Seq ν) => i.append j)
      (fun _ _ _ _ h => (Seq.append_inj h).symm) (Ne.symm hj') i
  · intro h; exact absurd (Finset.mem_univ j) h

theorem commute_dotSum_sum_idem {μ : Multiset I} {J : Type*} (t : Finset J) (f : J → Seq μ)
    (c : Fin (Multiset.card μ)) : Commute (dotSum Q c) (∑ j ∈ t, idem Q (f j)) := by
  change dotSum Q c * _ = _ * dotSum Q c
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => dotSum_mul_idem_comm Q _ _

theorem commute_crossRight_leftIdem (b : Fin (Multiset.card ν' - 1)) (i : Seq ν) :
    Commute (crossSum Q (crossRight ν ν' b)) (∑ j : Seq ν', idem Q (i.append j)) := by
  change crossSum Q _ * _ = _ * crossSum Q _
  rw [Finset.mul_sum, Finset.sum_mul,
    ← Equiv.sum_comp (Function.Involutive.toPerm (Seq.swap b) (Seq.swap_swap b))
      (fun j => idem Q (i.append j) * crossSum Q (crossRight ν ν' b))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [crossSum_mul_idem_comm, Seq.swap_crossRight_append]
  rfl

theorem commute_crossLeft_rightIdem (a : Fin (Multiset.card ν - 1)) (j : Seq ν') :
    Commute (crossSum Q (crossLeft ν ν' a)) (∑ i : Seq ν, idem Q (i.append j)) := by
  change crossSum Q _ * _ = _ * crossSum Q _
  rw [Finset.mul_sum, Finset.sum_mul,
    ← Equiv.sum_comp (Function.Involutive.toPerm (Seq.swap a) (Seq.swap_swap a))
      (fun i => idem Q (i.append j) * crossSum Q (crossLeft ν ν' a))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [crossSum_mul_idem_comm, Seq.swap_crossLeft_append]
  rfl

/-- The images of the generators of `R(ν)` commute with the images of the generators of
`R(ν')`. -/
theorem juxtGen_commute (y : Gen ν) (z : Gen ν') :
    Commute (juxtGenFirst Q ν ν' y) (juxtGenSecond Q ν ν' z) := by
  have hEE : ∀ (i : Seq ν) (j : Seq ν'),
      Commute (∑ j' : Seq ν', idem Q (i.append j')) (∑ i' : Seq ν, idem Q (i'.append j)) :=
    fun i j => (leftIdem_mul_rightIdem Q i j).trans (rightIdem_mul_leftIdem Q i j).symm
  have hXE : ∀ (a : Fin (Multiset.card ν)) (j : Seq ν'),
      Commute (dotSum Q (posLeft ν ν' a)) (∑ i' : Seq ν, idem Q (i'.append j)) :=
    fun a j => commute_dotSum_sum_idem Q _ _ _
  have hEX : ∀ (i : Seq ν) (b : Fin (Multiset.card ν')),
      Commute (∑ j' : Seq ν', idem Q (i.append j')) (dotSum Q (posRight ν ν' b)) :=
    fun i b => (commute_dotSum_sum_idem Q _ _ _).symm
  have hXX : ∀ (a : Fin (Multiset.card ν)) (b : Fin (Multiset.card ν')),
      Commute (dotSum Q (posLeft ν ν' a)) (dotSum Q (posRight ν ν' b)) :=
    fun a b => dotSum_comm Q _ _
  have hET : ∀ (i : Seq ν) (b : Fin (Multiset.card ν' - 1)),
      Commute (∑ j' : Seq ν', idem Q (i.append j')) (crossSum Q (crossRight ν ν' b)) :=
    fun i b => (commute_crossRight_leftIdem Q b i).symm
  have hTE : ∀ (a : Fin (Multiset.card ν - 1)) (j : Seq ν'),
      Commute (crossSum Q (crossLeft ν ν' a)) (∑ i' : Seq ν, idem Q (i'.append j)) :=
    fun a j => commute_crossLeft_rightIdem Q a j
  have hXT : ∀ (a : Fin (Multiset.card ν)) (b : Fin (Multiset.card ν' - 1)),
      Commute (dotSum Q (posLeft ν ν' a)) (crossSum Q (crossRight ν ν' b)) := fun a b =>
    (crossSum_mul_dotSum_far Q (by rw [lo_crossRight]; exact posLeft_ne_posRight _ _)
      (by rw [hi_crossRight]; exact posLeft_ne_posRight _ _)).symm
  have hTX : ∀ (a : Fin (Multiset.card ν - 1)) (b : Fin (Multiset.card ν')),
      Commute (crossSum Q (crossLeft ν ν' a)) (dotSum Q (posRight ν ν' b)) := fun a b =>
    crossSum_mul_dotSum_far Q (by rw [lo_crossLeft]; exact (posLeft_ne_posRight _ _).symm)
      (by rw [hi_crossLeft]; exact (posLeft_ne_posRight _ _).symm)
  have hTT : ∀ (a : Fin (Multiset.card ν - 1)) (b : Fin (Multiset.card ν' - 1)),
      Commute (crossSum Q (crossLeft ν ν' a)) (crossSum Q (crossRight ν ν' b)) := fun a b =>
    crossSum_comm_far Q (by simp only [crossLeft_val, crossRight_val]; omega)
  rw [juxtGenFirst_eq, juxtGenSecond_eq]
  rcases y with i | ⟨a, i⟩ | ⟨a, i⟩ <;> rcases z with j | ⟨b, j⟩ | ⟨b, j⟩ <;>
    simp only [subGen, genMap]
  · exact hEE i j
  · exact (hEX i b).mul_right (hEE i j)
  · exact (hET i b).mul_right (hEE i j)
  · exact (hXE a j).mul_left (hEE i j)
  · exact ((hXX a b).mul_right (hXE a j)).mul_left ((hEX i b).mul_right (hEE i j))
  · exact ((hXT a b).mul_right (hXE a j)).mul_left ((hET i b).mul_right (hEE i j))
  · exact (hTE a j).mul_left (hEE i j)
  · exact ((hTX a b).mul_right (hTE a j)).mul_left ((hEX i b).mul_right (hEE i j))
  · exact ((hTT a b).mul_right (hTE a j)).mul_left ((hET i b).mul_right (hEE i j))

end Commute

section FreeCommute

variable {X Y B : Type*} [Semiring B] [Algebra k B]

/-- Homomorphisms out of free algebras whose values on the generators commute have commuting
values. -/
theorem freeLift_commute (g : X → B) (g' : Y → B) (h : ∀ x y, Commute (g x) (g' y))
    (p : FreeAlgebra k X) (q : FreeAlgebra k Y) :
    Commute (FreeAlgebra.lift k g p) (FreeAlgebra.lift k g' q) := by
  induction p using FreeAlgebra.induction with
  | grade0 c => rw [AlgHom.commutes]; exact Algebra.commutes c _
  | grade1 x =>
    rw [FreeAlgebra.lift_ι_apply]
    induction q using FreeAlgebra.induction with
    | grade0 c => rw [AlgHom.commutes]; exact (Algebra.commutes c _).symm
    | grade1 y => rw [FreeAlgebra.lift_ι_apply]; exact h x y
    | mul q q' hq hq' => rw [map_mul]; exact hq.mul_right hq'
    | add q q' hq hq' => rw [map_add]; exact hq.add_right hq'
  | mul p p' hp hp' => rw [map_mul]; exact hp.mul_left hp'
  | add p p' hp hp' => rw [map_add]; exact hp.add_left hp'

end FreeCommute

end KLRAlgebra
