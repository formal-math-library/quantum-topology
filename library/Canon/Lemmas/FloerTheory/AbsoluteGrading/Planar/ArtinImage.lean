/-
The automorphisms of a free group in the image of Artin's representation.
-/
import Canon.Braid.ArtinRepresentation
import Canon.Lemmas.Braid.ArtinEndomorphism
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.GroupTheory.FreeGroup.HurwitzNormalForm
import Canon.Lemmas.Braid.Pure
import Mathlib.Algebra.Group.Conj

/-!
# The image of Artin's representation

Artin: an endomorphism of a free group that sends each generator to a conjugate of a generator and
fixes the product of the generators is the automorphism of a braid.  The Hurwitz moves that
carry the images of the generators to the generators spell the braid.

## Main results

* `FloerTheory.AbsoluteGrading.exists_artinRepresentation_eq`: Artin's theorem.
* `FloerTheory.AbsoluteGrading.artinRepresentation_prod`: conversely, braids fix the product.
-/

open FreeGroup hiding map_mul map_inv map_one
open Braid

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {n : ℕ}

/-- The value of Artin's representation at a generator. -/
theorem artinRepresentation_σ_apply (i : Fin (n - 1)) (x : FreeGroup (Fin n)) :
    artinRepresentation n (BraidGroup.σ i) x = artinEndomorphism i x := by
  rw [artinRepresentation, BraidGroup.lift_σ]
  rfl

/-- **Artin's theorem.** An endomorphism that sends the generators to conjugates of generators
and fixes their product is the automorphism of a braid. -/
theorem exists_artinRepresentation_eq (f : FreeGroup (Fin n) →* FreeGroup (Fin n))
    (π : Fin n → Fin n) (hconj : ∀ j, IsConj (of (π j)) (f (of j)))
    (hprod : f (List.ofFn fun j => of j).prod = (List.ofFn fun j => of j).prod) :
    ∃ β : BraidGroup n, ∀ x, f x = artinRepresentation n β x := by
  set L := List.ofFn fun j => f (of j) with hL
  have hlen : L.length = n := List.length_ofFn
  have hletter : ∀ c ∈ L, IsConjLetter c := fun c hc => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hc
    obtain ⟨u, hu⟩ := isConj_iff.1 (hconj j)
    exact hu ▸ (isConjLetter_of (π j)).conj u
  have hxs : (List.ofFn fun j : Fin n => (of j : FreeGroup (Fin n))) =
      (List.finRange n).map of := List.ofFn_eq_map
  have hLprod : L.prod = ((List.finRange n).map of).prod := by
    rw [← hxs, ← hprod, map_list_prod, List.map_ofFn]
    rfl
  obtain ⟨Y, -, hreach⟩ := exists_hurwitzReach_of_prod_eq L hletter _ hLprod
  have hY : (Y.flatMap fun y => [y, y⁻¹]) = [] := by
    have := hreach.length_eq
    simp only [List.length_append, List.length_map, List.length_finRange, hlen] at this
    exact List.length_eq_zero_iff.1 (by omega)
  rw [hY, List.append_nil] at hreach
  obtain ⟨w, hw, hrun⟩ := hreach
  have hw' : ∀ a ∈ w, a.1 < n - 1 := fun a ha => by have := hw a ha; omega
  set u : List (Fin (n - 1) × Bool) := w.attach.map fun a => (⟨a.1.1, hw' a.1 a.2⟩, a.1.2)
  have hu : u.map (fun a => (a.1.val, a.2)) = w := by
    simp only [u, List.map_map, Function.comp_def, Prod.mk.eta]
    exact List.attach_map_subtype_val w
  have hid : ∀ x, f (artinRepresentation n (BraidGroup.mk n (FreeGroup.mk u)) x) = x := by
    have hLf : ∀ y, FreeGroup.lift (fun k => L.getD k 1) (FreeGroup.map Fin.val y) = f y :=
      fun y => DFunLike.congr_fun (f := (FreeGroup.lift fun k => L.getD k 1).comp
        (FreeGroup.map Fin.val)) (ext_hom _ _ fun k => by simp [hL, List.getD]) y
    intro x
    refine DFunLike.congr_fun (f := f.comp
      (artinRepresentation n (BraidGroup.mk n (FreeGroup.mk u))).toMonoidHom)
      (g := MonoidHom.id _) (ext_hom _ _ fun k => ?_) x
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.id_apply]
    rw [← hLf, map_val_artinRepresentation artinRepresentation_σ_apply,
      BraidGroup.artinAction_mk_mk, hu, lift_getD_prod_artinLetter w L hw, map.of,
      lift_apply_of, hrun]
    simp [List.getD]
  refine ⟨(BraidGroup.mk n (FreeGroup.mk u))⁻¹, fun x => ?_⟩
  have h := hid ((artinRepresentation n (BraidGroup.mk n (FreeGroup.mk u)))⁻¹ x)
  rwa [MulAut.apply_inv_self, ← map_inv] at h

/-- The automorphism of a braid sends each generator to a conjugate of the generator at its
image under the permutation of the braid. -/
theorem isConj_artinRepresentation_of (β : BraidGroup n) (j : Fin n) :
    IsConj (of (BraidGroup.toPerm n β j)) (artinRepresentation n β (of j)) := by
  obtain ⟨w, rfl⟩ : ∃ w, BraidGroup.mk n w = β := PresentedGroup.mk_surjective _ β
  have hσ : ∀ (i : Fin (n - 1)) (j : Fin n), IsConj (of (BraidGroup.toPerm n (BraidGroup.σ i) j))
      (artinRepresentation n (BraidGroup.σ i) (of j)) := fun i j => by
    have hne : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by simp [Fin.ext_iff]
    rw [artinRepresentation_σ_apply, artinEndomorphism, BraidGroup.toPerm_σ_eq_swap]
    rcases eq_or_ne j ⟨i.val, by omega⟩ with rfl | h₁
    · rw [Equiv.swap_apply_left, artinHom_of_left]
      exact isConj_iff.2 ⟨_, rfl⟩
    rcases eq_or_ne j ⟨i.val + 1, by omega⟩ with rfl | h₂
    · rw [Equiv.swap_apply_right, artinHom_of_right hne]
    · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂, artinHom_of_ne h₁ h₂]
  induction w using FreeGroup.induction_on generalizing j with
  | C1 => simp only [map_one, MulAut.one_apply, Equiv.Perm.one_apply]; exact IsConj.refl _
  | of i => exact hσ i j
  | inv_of i _ =>
    obtain ⟨k, rfl⟩ := (BraidGroup.toPerm n (BraidGroup.σ i)).surjective j
    have h := (artinRepresentation n (BraidGroup.σ i))⁻¹.toMonoidHom.map_isConj (hσ i k)
    simp only [MulEquiv.coe_toMonoidHom, MulAut.inv_apply_self] at h
    rw [map_inv, map_inv, map_inv, Equiv.Perm.inv_def]
    exact (by simpa [BraidGroup.σ] using h.symm)
  | mul v w hv hw =>
    simp only [map_mul, MulAut.mul_apply, Equiv.Perm.mul_apply]
    exact (hv _).trans ((artinRepresentation n (BraidGroup.mk n v)).toMonoidHom.map_isConj (hw j))

/-- The automorphism of a braid fixes the product of the generators. -/
theorem artinRepresentation_prod (β : BraidGroup n) :
    artinRepresentation n β (List.ofFn fun j => of j).prod = (List.ofFn fun j => of j).prod := by
  obtain ⟨z, rfl⟩ : ∃ z, BraidGroup.mk n z = β := PresentedGroup.mk_surjective _ β
  rw [← mk_toWord (x := z)]
  set u := z.toWord
  set L := List.ofFn fun j : Fin n => (of j : FreeGroup (Fin n))
  set w := u.map fun a => (a.1.val, a.2)
  have hlen : L.length = n := List.length_ofFn
  have hw : ∀ a ∈ w, a.1 + 1 < L.length := List.forall_mem_map.2 fun a _ => by
    have := a.1.isLt
    omega
  have hid : ∀ y, FreeGroup.lift (fun k => L.getD k 1) (FreeGroup.map Fin.val y) = y :=
    fun y => DFunLike.congr_fun (f := (FreeGroup.lift fun k => L.getD k 1).comp
      (FreeGroup.map Fin.val)) (g := MonoidHom.id _) (ext_hom _ _ fun k => by
        simp [L, List.getD]) y
  have hval : List.ofFn (fun j => artinRepresentation n (BraidGroup.mk n (FreeGroup.mk u)) (of j)) =
      hurwitzRun w L := by
    refine List.ext_getElem (by rw [length_hurwitzRun, hlen, List.length_ofFn]) fun k hk hk' => ?_
    rw [List.getElem_ofFn, ← hid (artinRepresentation n _ _),
      map_val_artinRepresentation artinRepresentation_σ_apply, BraidGroup.artinAction_mk_mk,
      lift_getD_prod_artinLetter w L hw, map.of, lift_apply_of]
    simp [List.getD, hk']
  rw [map_list_prod, List.map_ofFn]
  exact (congrArg List.prod hval).trans (HurwitzReach.prod_eq ⟨w, hw, rfl⟩)

end FloerTheory.AbsoluteGrading
