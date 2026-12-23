/-
Finitely generated free groups are Hopfian.
-/
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Logic.Equiv.Fintype
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Free groups are residually finite, and Hopfian when finitely generated

A reduced word of length `m` acts on the places `0, …, m`: each generator can be completed to a
permutation so that the letter at the place `j` moves `j + 1` to `j`, hence the word moves `m` to
`0`.

* `FreeGroup.exists_perm_ne_one`: a non-trivial element acts non-trivially on a finite set.
* `FreeGroup.injective_of_surjective_endomorphism`: a surjective endomorphism of a finitely
  generated free group is injective.
-/

namespace FreeGroup

variable {α : Type*}

/-- A non-trivial element of a free group acts non-trivially on some finite set. -/
theorem exists_perm_ne_one {w : FreeGroup α} (hw : w ≠ 1) :
    ∃ (m : ℕ) (p : FreeGroup α →* Equiv.Perm (Fin m)), p w ≠ 1 := by
  classical
  set L := w.toWord with hL
  have hred : IsReduced L := isReduced_toWord
  set m := L.length
  have hm : m ≠ 0 := fun h => hw (toWord_eq_nil_iff.1 (List.length_eq_zero_iff.1 h))
  have hgen : ∀ a : α, ∃ π : Equiv.Perm (Fin (m + 1)), ∀ j : Fin m, (L.get j).1 = a →
      π (if (L.get j).2 then j.succ else j.castSucc) =
        if (L.get j).2 then j.castSucc else j.succ := by
    intro a
    have key : ∀ j k : Fin m, (j : ℕ) + 1 = k → (L.get j).1 = a → (L.get k).1 = a →
        (L.get j).2 = (L.get k).2 := by
      intro j k hjk hj hk
      have h := List.isChain_iff_getElem.1 hred j (by omega)
      simp only [List.get_eq_getElem] at hj hk ⊢
      simp only [hjk] at h
      exact h (hj.trans hk.symm)
    obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
      (fun j : {j : Fin m // (L.get j).1 = a} =>
        if (L.get j.1).2 then j.1.succ else j.1.castSucc)
      (fun j : {j : Fin m // (L.get j).1 = a} =>
        if (L.get j.1).2 then j.1.castSucc else j.1.succ)
      (fun j k h => by
        have h1 := key j.1 k.1
        have h2 := key k.1 j.1
        have := j.2
        have := k.2
        rcases hj : (L.get j.1).2 <;> rcases hk : (L.get k.1).2 <;>
          simp_all [Fin.ext_iff, Subtype.ext_iff])
      (fun j k h => by
        have h1 := key j.1 k.1
        have h2 := key k.1 j.1
        have := j.2
        have := k.2
        rcases hj : (L.get j.1).2 <;> rcases hk : (L.get k.1).2 <;>
          simp_all [Fin.ext_iff, Subtype.ext_iff])
    exact ⟨π, fun j hj => hπ ⟨j, hj⟩⟩
  choose π hπ using hgen
  refine ⟨m + 1, lift π, fun h => ?_⟩
  have hmove : ∀ (k : ℕ) (hk : k ≤ m),
      lift π (mk (L.drop k)) (Fin.last m) = ⟨k, Nat.lt_succ_of_le hk⟩ := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self => simp [m, ← one_eq_mk, Fin.ext_iff]
    | of_succ k hk ih =>
      have hk' : k < L.length := hk
      rw [List.drop_eq_getElem_cons hk', show mk (L[k] :: L.drop (k + 1)) =
        mk [L[k]] * mk (L.drop (k + 1)) from rfl, _root_.map_mul, Equiv.Perm.mul_apply, ih]
      have := hπ (L[k]).1 ⟨k, hk'⟩ rfl
      rcases hl : L[k] with ⟨a, b⟩
      simp [hl] at this
      cases b <;> simp at this ⊢
      · rw [Equiv.symm_apply_eq]
        exact this.symm
      · exact this
  have h0 := hmove 0 (Nat.zero_le _)
  rw [List.drop_zero, hL, mk_toWord, h] at h0
  exact hm (congrArg Fin.val h0)

/-- A free group is residually finite: a surjective endomorphism of a finitely generated one is
injective. -/
theorem injective_of_surjective_endomorphism [Finite α] {f : FreeGroup α →* FreeGroup α}
    (hf : Function.Surjective f) : Function.Injective f := by
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hne
  obtain ⟨m, p, hp⟩ := exists_perm_ne_one hne
  have : Finite (FreeGroup α →* Equiv.Perm (Fin m)) := Finite.of_equiv _ lift
  obtain ⟨q, hq⟩ := (Finite.injective_iff_surjective.1
    fun (q q' : FreeGroup α →* Equiv.Perm (Fin m)) (h : q.comp f = q'.comp f) =>
      (MonoidHom.cancel_right hf).1 h) p
  exact hp (by rw [← hq]; simp [hw])

end FreeGroup
