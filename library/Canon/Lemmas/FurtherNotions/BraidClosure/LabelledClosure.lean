import Mathlib.GroupTheory.FreeGroup.Reduce
import Canon.Braid.LabelledClosure
import Canon.Lemmas.Braid.ClosedBraid.WordMoves

/-!
# Closures with numbered components of conjugate braids

A labelled closure is unique up to isotopy, its components may start anywhere on their cycles, it
depends on the braid of the word and not on the word, and a conjugation moves the slots of the
components by the permutation of the conjugating braid.

* `FurtherNotions.BraidClosure.isotopicB_of_isLabelledClosure`: uniqueness.
* `FurtherNotions.BraidClosure.isLabelledClosure_of_sameCycle`: the slots on a cycle.
* `FurtherNotions.BraidClosure.isLabelledClosure_of_mk_eq`: words of one braid.
* `FurtherNotions.BraidClosure.isotopicB_of_conj`: conjugate braids.
-/

open Braid
open scoped Manifold

namespace FurtherNotions.BraidClosure

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- Two labelled closures of one word and slots are isotopic. -/
theorem isotopicB_of_isLabelledClosure
    {L₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsLabelledClosure w f L) (h₂ : IsLabelledClosure w f L₂) : L.IsotopicB L₂ := by
  obtain ⟨L', hL', hiso⟩ := h
  obtain ⟨L'', hL'', hiso'⟩ := h₂
  have e : L' = L'' := Knot.Link.ext fun c t => (hL'.2 c t).trans (hL''.2 c t).symm
  exact hiso.symm.trans (e ▸ hiso')

/-- A component may start at any slot of its cycle. -/
theorem isLabelledClosure_of_sameCycle {g : Fin m → Fin n} (h : IsLabelledClosure w f L)
    (hg : ∀ c, (strandPerm w).SameCycle (f c) (g c)) : IsLabelledClosure w g L := by
  obtain ⟨L', hL', hiso⟩ := h
  have hg' : ∀ k : Fin n, ∃! c : Fin m, (strandPerm w).SameCycle (g c) k := fun k => by
    obtain ⟨c, hc, hu⟩ := hL'.1 k
    exact ⟨c, (hg c).symm.trans hc, fun d hd => hu d ((hg d).trans hd)⟩
  have hG := ClosedBraid.isClosedBraidFrom_closedBraid w g hg'
  choose j hj using hg
  refine ⟨_, hG, (Knot.Link.isotopic_shift
    (fun c => j c * (2 * Real.pi) / Function.minimalPeriod (strandPerm w) (f c))
    fun c t => ?_).symm.trans hiso⟩
  have hd : (0 : ℝ) < Function.minimalPeriod (strandPerm w) (f c) := by
    exact_mod_cast ClosedBraid.minimalPeriod_pos (strandPerm w) (f c)
  have hper : Function.minimalPeriod (strandPerm w) (g c) =
      Function.minimalPeriod (strandPerm w) (f c) :=
    (ClosedBraid.minimalPeriod_eq_of_sameCycle ⟨j c, hj c⟩).symm
  have harg : (Function.minimalPeriod (strandPerm w) (f c) : ℝ) *
      (t + j c * (2 * Real.pi) / Function.minimalPeriod (strandPerm w) (f c)) =
      Function.minimalPeriod (strandPerm w) (f c) * t + j c * (2 * Real.pi) := by
    field_simp
  rw [hG.2, hL'.2, hper, harg, ClosedBraid.apply_add_int_mul_two_pi (strandPerm w)
    (ClosedBraid.strandPos w) (ClosedBraid.strandPos_add_two_pi w), hj c,
    ClosedBraid.cyl_add_int_mul_two_pi]

/-- Conjugation by one letter moves the slots by its transposition. -/
theorem isLabelledClosure_rotate_iff (x : Fin (n - 1) × Bool) :
    IsLabelledClosure (w ++ [x]) f L ↔
      IsLabelledClosure (x :: w) (fun c => BraidGroup.adjSwap n x.1 (f c)) L := by
  constructor
  · rintro ⟨L', hL', hiso⟩
    obtain ⟨L'', hL'', hiso'⟩ := hL'.exists_isotopic_rotate x w
    exact ⟨L'', hL'', hiso'.trans hiso⟩
  · rintro ⟨L', hL', hiso⟩
    have hf : ∀ k : Fin n, ∃! c : Fin m, (strandPerm (w ++ [x])).SameCycle (f c) k := fun k => by
      have hconj : strandPerm (x :: w) = BraidGroup.adjSwap n x.1 * strandPerm (w ++ [x]) *
          (BraidGroup.adjSwap n x.1)⁻¹ := by
        rw [adjSwap_mul_strandPerm_append_singleton, mul_inv_cancel_right]
      have h0 := hL'.1 (BraidGroup.adjSwap n x.1 k)
      simpa [hconj, Equiv.Perm.sameCycle_conj] using h0
    have hF := ClosedBraid.isClosedBraidFrom_closedBraid (w ++ [x]) f hf
    obtain ⟨L'', hL'', hiso'⟩ := hF.exists_isotopic_rotate x w
    have e : L'' = L' := Knot.Link.ext fun c t => (hL''.2 c t).trans (hL'.2 c t).symm
    exact ⟨_, hF, hiso'.symm.trans (e ▸ hiso)⟩

/-- A link closing `w u` closes `u w`, the slots moved back along the permutation of `u`. -/
theorem isLabelledClosure_append_comm {u : List (Fin (n - 1) × Bool)}
    (h : IsLabelledClosure (w ++ u) f L) :
    IsLabelledClosure (u ++ w) (fun c => (strandPerm u).symm (f c)) L := by
  induction u using List.reverseRecOn generalizing w f with
  | nil => simpa [Equiv.Perm.one_def] using h
  | append_singleton u x ih =>
    rw [← List.append_assoc] at h
    have h' := ih (w := x :: w) ((isLabelledClosure_rotate_iff x).1 h)
    rw [List.append_assoc, List.singleton_append]
    have hperm : (fun c => (strandPerm u).symm (BraidGroup.adjSwap n x.1 (f c))) =
        fun c => (strandPerm (u ++ [x])).symm (f c) := by
      funext c
      rw [strandPerm_append_singleton]
      simp [Equiv.Perm.mul_def, BraidGroup.adjSwap]
    exact hperm ▸ h'

/-- A layered part of the word of a labelled closure may be changed in any place. -/
theorem isLabelledClosure_replace {u x y v : List (Fin (n - 1) × Bool)} {ρ : Fin n → ℤ}
    (hx : StrictLayered x ρ) (hy : StrictLayered y ρ) (hperm : strandPerm x = strandPerm y)
    (h : IsLabelledClosure (u ++ x ++ v) f L) : IsLabelledClosure (u ++ y ++ v) f L := by
  have h₁ := isLabelledClosure_append_comm h
  rw [← List.append_assoc] at h₁
  obtain ⟨L₁, hL₁, i₁⟩ := h₁
  obtain ⟨L₂, hL₂, i₂⟩ := hL₁.exists_isotopic_append hx hy hperm
  have h₂ : IsLabelledClosure (v ++ (u ++ y)) (fun c => (strandPerm v).symm (f c)) L := by
    rw [← List.append_assoc]
    exact ⟨L₂, hL₂, i₂.symm.trans i₁⟩
  have h₃ := isLabelledClosure_append_comm h₂
  refine isLabelledClosure_of_sameCycle h₃ fun c => ⟨1, ?_⟩
  rw [zpow_one, strandPerm_append, Equiv.Perm.mul_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- **A labelled closure depends only on the braid of the word.** -/
theorem isLabelledClosure_of_mk_eq {w w' : List (Fin (n - 1) × Bool)}
    (hw : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w'))
    (h : IsLabelledClosure w f L) : IsLabelledClosure w' f L := by
  set cl : List (Fin (n - 1) × Bool) → Prop := fun v => IsLabelledClosure v f L
  have hrep : ∀ {u x y v : List (Fin (n - 1) × Bool)} {ρ : Fin n → ℤ}, StrictLayered x ρ →
      StrictLayered y ρ → strandPerm x = strandPerm y → cl (u ++ x ++ v) = cl (u ++ y ++ v) :=
    fun hx hy hp => propext
      ⟨isLabelledClosure_replace hx hy hp, isLabelledClosure_replace hy hx hp.symm⟩
  let F : FreeGroup (Fin (n - 1)) → Prop := Quot.lift cl fun a b hab => by
    cases hab with
    | @not u v i b =>
      simpa using hrep (u := u) (v := v) (strictLayered_cancel i b) (strictLayered_nil _)
        (strandPerm_cancel i b)
  let H : Subgroup (FreeGroup (Fin (n - 1))) :=
    { carrier := {x | ∀ a b, F (a * x * b) = F (a * b)}
      one_mem' := fun a b => by rw [mul_one]
      mul_mem' := fun {x y} hx hy a b => by
        rw [← mul_assoc, hy (a * x) b, hx a b]
      inv_mem' := fun {x} hx a b => by
        have := hx (a * x⁻¹) b
        rw [inv_mul_cancel_right] at this
        exact this.symm }
  have hnormal : H.Normal := ⟨fun x hx g a b => by
    have := hx (a * g) (g⁻¹ * b)
    simpa [mul_assoc] using this⟩
  have hmem : ∀ {x y : List (Fin (n - 1) × Bool)} {ρ : Fin n → ℤ}, StrictLayered x ρ →
      StrictLayered y ρ → strandPerm x = strandPerm y →
      FreeGroup.mk x * (FreeGroup.mk y)⁻¹ ∈ H := by
    intro x y ρ hx hy hp a b
    have key : ∀ a c, F (a * FreeGroup.mk x * c) = F (a * FreeGroup.mk y * c) := fun a c => by
      induction a using Quot.inductionOn with
      | _ u =>
        induction c using Quot.inductionOn with
        | _ v => exact hrep hx hy hp
    have := key a ((FreeGroup.mk y)⁻¹ * b)
    rw [mul_assoc a (FreeGroup.mk y), mul_inv_cancel_left, ← mul_assoc, mul_assoc a] at this
    exact this
  have hle : Subgroup.normalClosure (artinRelators n) ≤ H :=
    Subgroup.normalClosure_le_normal <| by
      rintro r (⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩)
      · simpa [FreeGroup.of, FreeGroup.mul_mk] using
          hmem (strictLayered_far hij) (strictLayered_far' hij) (strandPerm_far hij)
      · simpa [FreeGroup.of, FreeGroup.mul_mk] using
          hmem (strictLayered_braid hij) (strictLayered_braid' hij) (strandPerm_braid hij)
  have hker : (FreeGroup.mk w)⁻¹ * FreeGroup.mk w' ∈
      Subgroup.normalClosure (artinRelators n) := by
    rw [← PresentedGroup.mk_eq_one_iff]
    have h' : PresentedGroup.mk (artinRelators n) (FreeGroup.mk w) =
        PresentedGroup.mk (artinRelators n) (FreeGroup.mk w') := hw
    rw [map_mul, map_inv, h', inv_mul_cancel]
  have hk := hle hker (FreeGroup.mk w) 1
  rw [mul_inv_cancel_left, mul_one, mul_one] at hk
  exact (Eq.mp hk.symm h : cl w')

/-- **Closed braids of conjugate braids, component by component.**  If the braid of `w₀` is
`α⁻¹ β α`, a closed braid of `w` with the base slots `f` is isotopic to that of `w₀` with the slots
that the inverse of the permutation of `α` gives. -/
theorem isotopicB_of_conj {w w₀ : List (Fin (n - 1) × Bool)}
    {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraidFrom w f L) {α : BraidGroup n}
    (hconj : BraidGroup.mk n (FreeGroup.mk w₀) =
      α⁻¹ * BraidGroup.mk n (FreeGroup.mk w) * α)
    (h₀ : IsClosedBraidFrom w₀ (fun c => (BraidGroup.toPerm n α)⁻¹ (f c)) L₀) :
    L.IsotopicB L₀ := by
  obtain ⟨x, rfl⟩ := BraidGroup.mk_surjective n α
  set a := x.toWord
  set a' := FreeGroup.invRev a with ha'
  have ha : BraidGroup.mk n (FreeGroup.mk a) = BraidGroup.mk n x := by rw [FreeGroup.mk_toWord]
  have hinv : BraidGroup.mk n (FreeGroup.mk a') = (BraidGroup.mk n x)⁻¹ := by
    rw [ha', ← FreeGroup.inv_mk, map_inv, ha]
  have hword : BraidGroup.mk n (FreeGroup.mk w) =
      BraidGroup.mk n (FreeGroup.mk ((w ++ a) ++ a')) := by
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul, hinv, ha, mul_inv_cancel_right]
  have h₁ := isLabelledClosure_append_comm
    (isLabelledClosure_of_mk_eq hword ⟨L, h, .refl L⟩)
  have hperm : strandPerm a' = BraidGroup.toPerm n (BraidGroup.mk n x) := by
    rw [strandPerm_eq_toPerm_inv, hinv, map_inv, inv_inv]
  have h₂ := isLabelledClosure_of_mk_eq (w' := w₀) (by
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul, hinv, ha, hconj, mul_assoc]) h₁
  rw [hperm] at h₂
  exact isotopicB_of_isLabelledClosure h₂ ⟨L₀, h₀, .refl L₀⟩

end FurtherNotions.BraidClosure
