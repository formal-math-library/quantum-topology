import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Abel

/-!
# Potentials on the orderings of a list

Let `τ u x y v` be a quantity attached to the exchange of two neighbours `x`, `y` of an ordering
`u ++ x :: y :: v` of a list `a` without repetitions. A *potential* of `τ` is a function `Φ` on
the orderings of `a` that changes by `τ u x y v` under this exchange. A potential exists as soon
as `τ` is compatible with the three relations between exchanges of neighbours: an exchange done
twice, two exchanges far from each other, and the braid relation on three neighbours. It is
unique up to a constant, and over a field of characteristic zero it is normalised by asking that
its values on the orderings add up to zero.

## Main definitions

* `Jacobi.IsPotential τ a Φ`: `Φ` is a potential of `τ` on the orderings of `a`.
* `Jacobi.potentialValue k τ a`: the value at `a` of the normalised potential of `τ`.

## Main results

* `Jacobi.exists_isPotential`: the existence of a potential.
* `Jacobi.IsPotential.sub_eq`: two potentials differ by a constant.
* `Jacobi.sum_potentialValue`: the normalised values add up to zero.
-/

namespace Jacobi

variable {α β M : Type*} [AddCommGroup M]

/-- `Φ` is a potential of `τ` on the orderings of the list `a`: when two neighbours `x`, `y` of
an ordering of `a` are exchanged, `Φ` changes by `τ u x y v`, where `u` and `v` are the entries
before and after the two. -/
def IsPotential (τ : List α → α → α → List α → M) (a : List α) (Φ : List α → M) : Prop :=
  ∀ u x y v, (u ++ x :: y :: v).Perm a → τ u x y v = Φ (u ++ x :: y :: v) - Φ (u ++ y :: x :: v)

/-- Let `F x` be a potential of `τ` on the orderings of `a` that begin with `x`, for every entry
`x` of `a`. The defect of these potentials at the exchange of the first two entries `x`, `y` of
an ordering does not depend on the order of the entries that follow. -/
theorem headDefect_congr [DecidableEq α] {τ : List α → α → α → List α → M} {a : List α}
    (h_far : ∀ u x y w x' y' v, (u ++ x :: y :: (w ++ x' :: y' :: v)).Perm a →
      τ u x y (w ++ x' :: y' :: v) + τ (u ++ y :: x :: w) x' y' v =
        τ (u ++ x :: y :: w) x' y' v + τ u x y (w ++ y' :: x' :: v))
    {F : α → List α → M}
    (hF : ∀ x ∈ a, IsPotential (fun u p q v => τ (x :: u) p q v) (a.erase x) (F x))
    {x y : α} {v v' : List α} (hv : (x :: y :: v).Perm a) (hv' : v.Perm v') :
    τ [] x y v - F x (y :: v) + F y (x :: v) = τ [] x y v' - F x (y :: v') + F y (x :: v') := by
  have hx : x ∈ a := hv.subset (by simp)
  have hy : y ∈ a := hv.subset (by simp)
  have key : ∀ l l' : List α, l.Perm l' → ∀ w : List α, (x :: y :: (w ++ l)).Perm a →
      τ [] x y (w ++ l) - F x (y :: (w ++ l)) + F y (x :: (w ++ l)) =
        τ [] x y (w ++ l') - F x (y :: (w ++ l')) + F y (x :: (w ++ l')) := by
    intro l l' h
    induction h with
    | nil => intro w _; rfl
    | cons c _ ih =>
      intro w hw
      have := ih (w ++ [c]) (by simpa using hw)
      simpa using this
    | swap p q l =>
      intro w hw
      have h1 : ((y :: w) ++ q :: p :: l).Perm (a.erase x) :=
        (List.cons_perm_iff_perm_erase.mp hw).2
      have h2 : ((x :: w) ++ q :: p :: l).Perm (a.erase y) :=
        (List.cons_perm_iff_perm_erase.mp ((List.Perm.swap x y _).trans hw)).2
      have hFx := hF x hx (y :: w) q p l h1
      have hFy := hF y hy (x :: w) q p l h2
      have hfar := h_far [] x y w q p l hw
      simp only [List.nil_append, List.cons_append] at hfar hFx hFy
      rw [hFx, hFy] at hfar
      rw [eq_sub_of_add_eq hfar]
      abel
    | trans h₁ _ ih₁ ih₂ =>
      intro w hw
      exact (ih₁ w hw).trans
        (ih₂ w ((((h₁.append_left w).cons y).cons x).symm.trans hw))
  simpa using key v v' hv' [] (by simpa using hv)

/-- The step of the induction on the length for the existence of a potential: potentials on the
orderings that begin with a given entry, one for every entry, are put together, after a shift
by a constant each, to a potential on all the orderings. -/
theorem exists_isPotential_of_erase [DecidableEq α] (τ : List α → α → α → List α → M)
    (a : List α) (ha : a.Nodup)
    (h_as : ∀ u x y v, (u ++ x :: y :: v).Perm a → τ u x y v + τ u y x v = 0)
    (h_far : ∀ u x y w x' y' v, (u ++ x :: y :: (w ++ x' :: y' :: v)).Perm a →
      τ u x y (w ++ x' :: y' :: v) + τ (u ++ y :: x :: w) x' y' v =
        τ (u ++ x :: y :: w) x' y' v + τ u x y (w ++ y' :: x' :: v))
    (h_braid : ∀ u x y z v, (u ++ x :: y :: z :: v).Perm a →
      τ u x y (z :: v) + τ (u ++ [y]) x z v + τ u y z (x :: v) =
        τ (u ++ [x]) y z v + τ u x z (y :: v) + τ (u ++ [z]) x y v)
    (F : α → List α → M)
    (hF : ∀ x ∈ a, IsPotential (fun u p q v => τ (x :: u) p q v) (a.erase x) (F x)) :
    ∃ Φ, IsPotential τ a Φ := by
  -- orderings that begin with two given entries
  have hperm : ∀ {x y : α}, x ∈ a → y ∈ a → x ≠ y →
      (x :: y :: (a.erase x).erase y).Perm a := fun {x y} hx hy hxy =>
    ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm hxy)).mpr hy)).cons x).symm.trans
      (List.perm_cons_erase hx).symm
  have hne : ∀ {x y : α} {v : List α}, (x :: y :: v).Perm a → x ≠ y := fun {x y v} h hxy => by
    have := (h.nodup_iff.mpr ha)
    rw [List.nodup_cons] at this
    exact this.1 (hxy ▸ List.mem_cons_self)
  -- the defect at the first two entries
  obtain ⟨D, hD, hD0⟩ : ∃ D : α → α → M, (∀ x y v, (x :: y :: v).Perm a →
      D x y = τ [] x y v - F x (y :: v) + F y (x :: v)) ∧ ∀ x, D x x = 0 := by
    refine ⟨fun x y => if x = y then 0 else
      τ [] x y ((a.erase x).erase y) - F x (y :: (a.erase x).erase y) +
        F y (x :: (a.erase x).erase y), fun x y v h => ?_, fun x => if_pos rfl⟩
    have hxy := hne h
    have hx : x ∈ a := h.subset (by simp)
    have hy : y ∈ a := h.subset (by simp)
    dsimp only
    rw [if_neg hxy]
    exact headDefect_congr h_far hF (hperm hx hy hxy)
      (((hperm hx hy hxy).trans h.symm).cons_inv.cons_inv)
  have hD_as : ∀ x y, x ∈ a → y ∈ a → D x y + D y x = 0 := by
    intro x y hx hy
    by_cases hxy : x = y
    · rw [hxy, hD0, add_zero]
    · have h1 := hperm hx hy hxy
      have h2 := (List.Perm.swap x y _).trans h1
      rw [hD x y _ h1, hD y x _ h2, ← h_as [] x y _ h1]
      abel
  have hD_tr : ∀ x y z, x ∈ a → y ∈ a → z ∈ a → D x y + D y z = D x z := by
    intro x y z hx hy hz
    by_cases hxy : x = y
    · rw [hxy, hD0, zero_add]
    by_cases hyz : y = z
    · rw [hyz, hD0, add_zero]
    by_cases hxz : x = z
    · rw [← hxz, hD0]
      exact hD_as x y hx hy
    have hz' : z ∈ (a.erase x).erase y :=
      (List.mem_erase_of_ne (Ne.symm hyz)).mpr ((List.mem_erase_of_ne (Ne.symm hxz)).mpr hz)
    have h1 : (x :: y :: z :: ((a.erase x).erase y).erase z).Perm a :=
      (((List.perm_cons_erase hz').cons y).cons x).symm.trans (hperm hx hy hxy)
    generalize ((a.erase x).erase y).erase z = v at h1
    have h2 : (y :: z :: x :: v).Perm a :=
      (((List.Perm.swap x z v).cons y).trans (List.Perm.swap x y _)).trans h1
    have h3 : (x :: z :: y :: v).Perm a := ((List.Perm.swap y z v).cons x).trans h1
    have hFx := hF x hx [] y z v (List.cons_perm_iff_perm_erase.mp h1).2
    have hFy := hF y hy [] x z v
      (List.cons_perm_iff_perm_erase.mp ((List.Perm.swap x y _).trans h1)).2
    have hFz := hF z hz [] x y v
      (List.cons_perm_iff_perm_erase.mp ((List.Perm.swap x z _).trans h3)).2
    have hb := h_braid [] x y z v h1
    simp only [List.nil_append] at hb hFx hFy hFz
    rw [hFx, hFy, hFz] at hb
    rw [hD x y _ h1, hD y z _ h2, hD x z _ h3, eq_sub_of_add_eq (eq_sub_of_add_eq hb)]
    abel
  -- the potential
  by_cases ha0 : a = []
  · refine ⟨fun _ => 0, fun u x y v h => ?_⟩
    have := h.length_eq
    simp [ha0] at this
  obtain ⟨x0, hx0⟩ := List.exists_mem_of_ne_nil a ha0
  refine ⟨fun b => match b with
    | [] => 0
    | x :: b => F x b + D x x0, fun u p q v h => ?_⟩
  cases u with
  | nil =>
    have hp : p ∈ a := h.subset (by simp)
    have hq : q ∈ a := h.subset (by simp)
    have e1 := hD p q v h
    have e2 := hD_tr p x0 q hp hx0 hq
    have e3 := hD_as q x0 hq hx0
    show τ [] p q v = F p (q :: v) + D p x0 - (F q (p :: v) + D q x0)
    rw [eq_neg_of_add_eq_zero_left e3, eq_sub_of_add_eq (e2.trans e1)]
    abel
  | cons x u =>
    have hx : x ∈ a := h.subset (by simp)
    have h' : (u ++ p :: q :: v).Perm (a.erase x) := (List.cons_perm_iff_perm_erase.mp h).2
    have e : τ (x :: u) p q v = F x (u ++ p :: q :: v) - F x (u ++ q :: p :: v) :=
      hF x hx u p q v h'
    show τ (x :: u) p q v = F x (u ++ p :: q :: v) + D x x0 - (F x (u ++ q :: p :: v) + D x x0)
    rw [e]
    abel

/-- A potential exists when `τ` changes sign when the two neighbours are exchanged back, when
exchanges of two pairs of neighbours far from each other commute, and when the two ways of
reversing three neighbours by three exchanges agree. -/
theorem exists_isPotential [DecidableEq α] (τ : List α → α → α → List α → M) (a : List α)
    (ha : a.Nodup)
    (h_as : ∀ u x y v, (u ++ x :: y :: v).Perm a → τ u x y v + τ u y x v = 0)
    (h_far : ∀ u x y w x' y' v, (u ++ x :: y :: (w ++ x' :: y' :: v)).Perm a →
      τ u x y (w ++ x' :: y' :: v) + τ (u ++ y :: x :: w) x' y' v =
        τ (u ++ x :: y :: w) x' y' v + τ u x y (w ++ y' :: x' :: v))
    (h_braid : ∀ u x y z v, (u ++ x :: y :: z :: v).Perm a →
      τ u x y (z :: v) + τ (u ++ [y]) x z v + τ u y z (x :: v) =
        τ (u ++ [x]) y z v + τ u x z (y :: v) + τ (u ++ [z]) x y v) :
    ∃ Φ, IsPotential τ a Φ := by
  suffices H : ∀ (n : ℕ) (a : List α) (τ : List α → α → α → List α → M), a.length = n →
      a.Nodup → (∀ u x y v, (u ++ x :: y :: v).Perm a → τ u x y v + τ u y x v = 0) →
      (∀ u x y w x' y' v, (u ++ x :: y :: (w ++ x' :: y' :: v)).Perm a →
        τ u x y (w ++ x' :: y' :: v) + τ (u ++ y :: x :: w) x' y' v =
          τ (u ++ x :: y :: w) x' y' v + τ u x y (w ++ y' :: x' :: v)) →
      (∀ u x y z v, (u ++ x :: y :: z :: v).Perm a →
        τ u x y (z :: v) + τ (u ++ [y]) x z v + τ u y z (x :: v) =
          τ (u ++ [x]) y z v + τ u x z (y :: v) + τ (u ++ [z]) x y v) →
      ∃ Φ, IsPotential τ a Φ from H _ a τ rfl ha h_as h_far h_braid
  intro n
  induction n with
  | zero =>
    intro a τ hlen _ _ _ _
    refine ⟨fun _ => 0, fun u x y v h => ?_⟩
    have := h.length_eq
    simp [hlen] at this
  | succ n ih =>
    intro a τ hlen ha h_as h_far h_braid
    have key : ∀ x ∈ a, ∃ Φ,
        IsPotential (fun u p q v => τ (x :: u) p q v) (a.erase x) Φ := by
      intro x hx
      have hp : ∀ l : List α, l.Perm (a.erase x) → (x :: l).Perm a := fun l hl =>
        (hl.cons x).trans (List.perm_cons_erase hx).symm
      refine ih (a.erase x) _ (by rw [List.length_erase_of_mem hx, hlen]; rfl) (ha.erase x)
        ?_ ?_ ?_
      · intro u p q v h
        exact h_as (x :: u) p q v (hp _ h)
      · intro u p q w p' q' v h
        exact h_far (x :: u) p q w p' q' v (hp _ h)
      · intro u p q r v h
        exact h_braid (x :: u) p q r v (hp _ h)
    choose! F hF using key
    exact exists_isPotential_of_erase τ a ha h_as h_far h_braid F hF

/-- A potential on the orderings of a list is one on the orderings of any reordering of it. -/
theorem IsPotential.congr_perm {τ : List α → α → α → List α → M} {a b : List α} {Φ : List α → M}
    (hΦ : IsPotential τ a Φ) (h : a.Perm b) : IsPotential τ b Φ :=
  fun u x y v huv => hΦ u x y v (huv.trans h.symm)

/-- A potential of `τ` is a potential of any function that agrees with `τ` at the orderings. -/
theorem IsPotential.congr {τ τ' : List α → α → α → List α → M} {a : List α} {Φ : List α → M}
    (hΦ : IsPotential τ a Φ)
    (h : ∀ u x y v, (u ++ x :: y :: v).Perm a → τ u x y v = τ' u x y v) : IsPotential τ' a Φ :=
  fun u x y v huv => (h u x y v huv).symm.trans (hΦ u x y v huv)

/-- Two potentials differ by a constant on the orderings. -/
theorem IsPotential.sub_eq {τ : List α → α → α → List α → M} {a : List α} {Φ Ψ : List α → M}
    (hΦ : IsPotential τ a Φ) (hΨ : IsPotential τ a Ψ) {b : List α} (hb : b.Perm a) :
    Φ b - Ψ b = Φ a - Ψ a := by
  have key : ∀ l l' : List α, l.Perm l' → ∀ u : List α, (u ++ l).Perm a →
      Φ (u ++ l) - Ψ (u ++ l) = Φ (u ++ l') - Ψ (u ++ l') := by
    intro l l' h
    induction h with
    | nil => intro u _; rfl
    | cons x _ ih =>
      intro u hu
      have := ih (u ++ [x]) (by simpa using hu)
      simpa using this
    | swap x y l =>
      intro u hu
      have h1 := hΦ u y x l hu
      have h2 := hΨ u y x l hu
      rw [sub_eq_sub_iff_sub_eq_sub, ← h1, ← h2]
    | trans h₁ _ ih₁ ih₂ =>
      intro u hu
      exact (ih₁ u hu).trans (ih₂ u ((h₁.symm.append_left u).trans hu))
  simpa using key b a hb [] (by simpa using hb)

section value

variable (k : Type*) [Field k] [CharZero k] [Module k M]

open Classical in
/-- The value at `a` of the potential of `τ` on the orderings of `a` whose values on these
orderings add up to zero; it is zero when `τ` has no potential. -/
noncomputable def potentialValue (τ : List α → α → α → List α → M) (a : List α) : M :=
  if h : ∃ Φ, IsPotential τ a Φ then
    Classical.choose h a -
      (a.length.factorial : k)⁻¹ • (a.permutations.map (Classical.choose h)).sum
  else 0

variable {k}

/-- Dividing by `n!` undoes adding `n!` copies. -/
theorem factorial_inv_smul_nsmul (n : ℕ) (x : M) :
    (n.factorial : k)⁻¹ • (n.factorial • x) = x := by
  rw [← Nat.cast_smul_eq_nsmul k, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]

/-- The sum of the values of a function plus a constant over a list. -/
theorem sum_map_add_const {ι : Type*} (l : List ι) (f : ι → M) (c : M) :
    (l.map fun i => f i + c).sum = (l.map f).sum + l.length • c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.length_cons,
      succ_nsmul]
    abel

/-- The normalised value, computed from any potential. -/
theorem potentialValue_eq {τ : List α → α → α → List α → M} {a : List α} {Φ : List α → M}
    (hΦ : IsPotential τ a Φ) :
    potentialValue k τ a =
      Φ a - (a.length.factorial : k)⁻¹ • (a.permutations.map Φ).sum := by
  have h : ∃ Φ, IsPotential τ a Φ := ⟨Φ, hΦ⟩
  have hΨ := Classical.choose_spec h
  rw [potentialValue, dif_pos h]
  set Ψ := Classical.choose h
  have hc : ∀ b ∈ a.permutations, Φ b = Ψ b + (Φ a - Ψ a) := fun b hb => by
    rw [← hΦ.sub_eq hΨ (List.mem_permutations.mp hb)]
    abel
  rw [List.map_congr_left hc, sum_map_add_const, List.length_permutations, smul_add,
    factorial_inv_smul_nsmul]
  abel

/-- The normalised value at another ordering. -/
theorem potentialValue_of_perm {τ : List α → α → α → List α → M} {a b : List α}
    {Φ : List α → M} (hΦ : IsPotential τ a Φ) (hb : b.Perm a) :
    potentialValue k τ b =
      Φ b - (a.length.factorial : k)⁻¹ • (a.permutations.map Φ).sum := by
  rw [potentialValue_eq (hΦ.congr_perm hb.symm), hb.length_eq, (hb.permutations.map Φ).sum_eq]

/-- The normalised potential is a potential. -/
theorem potentialValue_sub_swap {τ : List α → α → α → List α → M} {a : List α}
    (h : ∃ Φ, IsPotential τ a Φ) {u v : List α} {x y : α}
    (huv : (u ++ x :: y :: v).Perm a) :
    potentialValue k τ (u ++ x :: y :: v) - potentialValue k τ (u ++ y :: x :: v) =
      τ u x y v := by
  obtain ⟨Φ, hΦ⟩ := h
  have huv' : (u ++ y :: x :: v).Perm a := ((List.Perm.swap x y v).append_left u).trans huv
  rw [potentialValue_of_perm hΦ huv, potentialValue_of_perm hΦ huv', hΦ u x y v huv]
  abel

/-- The normalised values on the orderings add up to zero. -/
theorem sum_potentialValue (τ : List α → α → α → List α → M) (a : List α) :
    (a.permutations.map (potentialValue k τ)).sum = 0 := by
  by_cases h : ∃ Φ, IsPotential τ a Φ
  · obtain ⟨Φ, hΦ⟩ := h
    have h1 : ∀ b ∈ a.permutations, potentialValue k τ b =
        Φ b + - ((a.length.factorial : k)⁻¹ • (a.permutations.map Φ).sum) := fun b hb => by
      rw [potentialValue_of_perm hΦ (List.mem_permutations.mp hb), sub_eq_add_neg]
    rw [List.map_congr_left h1, sum_map_add_const, List.length_permutations, smul_neg,
      ← Nat.cast_smul_eq_nsmul k, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_smul, add_neg_cancel]
  · have h1 : ∀ b ∈ a.permutations, potentialValue k τ b = 0 := fun b hb => by
      have hb' : ¬ ∃ Φ, IsPotential τ b Φ := fun ⟨Φ, hΦ⟩ =>
        h ⟨Φ, hΦ.congr_perm (List.mem_permutations.mp hb)⟩
      rw [potentialValue, dif_neg hb']
    rw [List.map_congr_left h1, List.map_const', List.sum_replicate, smul_zero]

/-- The normalised value depends only on the values of `τ` at the orderings. -/
theorem potentialValue_congr {τ τ' : List α → α → α → List α → M} {a : List α}
    (h : ∀ u x y v, (u ++ x :: y :: v).Perm a → τ u x y v = τ' u x y v) :
    potentialValue k τ a = potentialValue k τ' a := by
  by_cases h1 : ∃ Φ, IsPotential τ a Φ
  · obtain ⟨Φ, hΦ⟩ := h1
    rw [potentialValue_eq hΦ, potentialValue_eq (hΦ.congr h)]
  · have h2 : ¬ ∃ Φ, IsPotential τ' a Φ := fun ⟨Φ, hΦ⟩ =>
      h1 ⟨Φ, hΦ.congr fun u x y v huv => (h u x y v huv).symm⟩
    rw [potentialValue, dif_neg h1, potentialValue, dif_neg h2]

/-- A list without entries has one ordering, and the normalised value there is zero. -/
theorem potentialValue_nil (τ : List α → α → α → List α → M) :
    potentialValue k τ [] = 0 := by
  have h : IsPotential τ [] fun _ => (0 : M) := fun u x y v huv => by
    have := huv.length_eq
    simp at this
  rw [potentialValue_eq h]
  simp

/-- The normalised value of the opposite function is the opposite value. -/
theorem potentialValue_neg {τ τ' : List α → α → α → List α → M} {a : List α}
    (h : ∃ Φ, IsPotential τ a Φ)
    (h' : ∀ u x y v, (u ++ x :: y :: v).Perm a → τ' u x y v = - τ u x y v) :
    potentialValue k τ' a = - potentialValue k τ a := by
  obtain ⟨Φ, hΦ⟩ := h
  have hΦ' : IsPotential τ' a fun b => - Φ b := fun u x y v huv => by
    rw [h' u x y v huv, hΦ u x y v huv]
    dsimp only
    abel
  have hs : (a.permutations.map fun b => - Φ b).sum = - (a.permutations.map Φ).sum := by
    induction a.permutations with
    | nil => simp
    | cons b l ih => simp [ih, add_comm]
  rw [potentialValue_eq hΦ', potentialValue_eq hΦ, hs, smul_neg]
  abel

/-- The normalised value of a sum of two functions with potentials is the sum of the values. -/
theorem potentialValue_add {τ τ₁ τ₂ : List α → α → α → List α → M} {a : List α}
    (h₁ : ∃ Φ, IsPotential τ₁ a Φ) (h₂ : ∃ Φ, IsPotential τ₂ a Φ)
    (h : ∀ u x y v, (u ++ x :: y :: v).Perm a → τ u x y v = τ₁ u x y v + τ₂ u x y v) :
    potentialValue k τ a = potentialValue k τ₁ a + potentialValue k τ₂ a := by
  obtain ⟨Φ₁, hΦ₁⟩ := h₁
  obtain ⟨Φ₂, hΦ₂⟩ := h₂
  have hΦ : IsPotential τ a fun b => Φ₁ b + Φ₂ b := fun u x y v huv => by
    rw [h u x y v huv, hΦ₁ u x y v huv, hΦ₂ u x y v huv]
    dsimp only
    abel
  rw [potentialValue_eq hΦ, potentialValue_eq hΦ₁, potentialValue_eq hΦ₂, List.sum_map_add,
    smul_add]
  abel

/-- The normalised value of a difference of two functions with potentials is the difference of
the values. -/
theorem potentialValue_sub {τ τ₁ τ₂ : List α → α → α → List α → M} {a : List α}
    (h₁ : ∃ Φ, IsPotential τ₁ a Φ) (h₂ : ∃ Φ, IsPotential τ₂ a Φ)
    (h : ∀ u x y v, (u ++ x :: y :: v).Perm a → τ u x y v = τ₁ u x y v - τ₂ u x y v) :
    potentialValue k τ a = potentialValue k τ₁ a - potentialValue k τ₂ a := by
  obtain ⟨Φ₁, hΦ₁⟩ := h₁
  obtain ⟨Φ₂, hΦ₂⟩ := h₂
  have hΦ : IsPotential τ a fun b => Φ₁ b - Φ₂ b := fun u x y v huv => by
    rw [h u x y v huv, hΦ₁ u x y v huv, hΦ₂ u x y v huv]
    dsimp only
    abel
  have hs : (a.permutations.map fun b => Φ₁ b - Φ₂ b).sum =
      (a.permutations.map Φ₁).sum - (a.permutations.map Φ₂).sum := by
    induction a.permutations with
    | nil => simp
    | cons b l ih => simp [ih, sub_add_sub_comm]
  rw [potentialValue_eq hΦ, potentialValue_eq hΦ₁, potentialValue_eq hΦ₂, hs, smul_sub]
  abel

/-- The normalised value is carried along a renaming of the entries. -/
theorem potentialValue_map {τ : List α → α → α → List α → M} {a : List α} (j : α → β)
    {τ' : List β → β → β → List β → M} (h' : ∃ Φ, IsPotential τ' (a.map j) Φ)
    (h : ∀ u x y v, (u ++ x :: y :: v).Perm a →
      τ' (u.map j) (j x) (j y) (v.map j) = τ u x y v) :
    potentialValue k τ' (a.map j) = potentialValue k τ a := by
  obtain ⟨Φ', hΦ'⟩ := h'
  have hΦ : IsPotential τ a fun b => Φ' (b.map j) := fun u x y v huv => by
    have h1 := hΦ' (u.map j) (j x) (j y) (v.map j) (by simpa using huv.map j)
    rw [← h u x y v huv, h1]
    simp
  rw [potentialValue_eq hΦ', potentialValue_eq hΦ, List.length_map, ← List.map_permutations,
    List.map_map]
  rfl

end value

end Jacobi
