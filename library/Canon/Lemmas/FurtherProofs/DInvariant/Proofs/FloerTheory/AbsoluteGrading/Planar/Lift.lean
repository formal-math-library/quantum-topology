import Canon.Lemmas.FloerTheory.AbsoluteGrading.Planar.ArtinImage
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Planar.GeneratorCentraliser
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Planar.SideWords
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Planar elements and their braids

An element of the stabiliser of the surface word that sends each side to a conjugate of a side,
inside the planar surface, acts on the sides by a braid.  A braid whose permutation commutes with
the exchange of the two sides of each circle lifts to such an element, and the elements that fix
the sides are the shears `b i ↦ b i (a i)^(k i)`.

## Main definitions

* `FloerTheory.AbsoluteGrading.planarStabilizer g`: the planar elements.
* `FloerTheory.AbsoluteGrading.planarBraid g`: their braids.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.mem_planarStabilizer_of_forall`: the
  criterion, by Artin's theorem.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_planarBraid_eq`: compatible braids
  lift.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_shear_of_fixes_sides`: the kernel. -/

open FreeGroup hiding map_mul map_inv map_one

open Braid

open FurtherProofs.DInvariant.Surface.Johnson (genA genB wordStabilizer)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

variable {g : ℕ}

/-- Artin's representation is injective. -/
theorem artinRepresentation_eq_iff {n : ℕ} {β β' : BraidGroup n} :
    (∀ y, artinRepresentation n β y = artinRepresentation n β' y) ↔ β = β' :=
  ⟨fun h => artinRepresentation_injective artinRepresentation_σ_apply (MulEquiv.ext h),
    fun h _ => h ▸ rfl⟩

variable (g) in
/-- The elements that act on the sides by braids. -/
def planarStabilizer : Subgroup (wordStabilizer g) where
  carrier := {x | ∃ β, ∀ y, (x : MulAut (FreeGroup (Fin g ⊕ Fin g))) (sideHom g y) =
    sideHom g (artinRepresentation (g * 2) β y)}
  one_mem' := ⟨1, fun y => by simp⟩
  mul_mem' {x x'} := fun ⟨β, h⟩ ⟨β', h'⟩ => ⟨β * β', fun y => by
    rw [Subgroup.coe_mul, MulAut.mul_apply, h', h, map_mul, MulAut.mul_apply]⟩
  inv_mem' {x} := fun ⟨β, h⟩ => ⟨β⁻¹, fun y => by
    rw [Subgroup.coe_inv, map_inv, MulAut.inv_apply, MulEquiv.symm_apply_eq, h,
      MulAut.apply_inv_self]⟩

/-- An element that sends each side to a conjugate of a side by a word in the sides is planar. -/
theorem mem_planarStabilizer_of_forall {x : wordStabilizer g}
    (h : ∀ k, ∃ u k', (x : MulAut (FreeGroup (Fin g ⊕ Fin g))) (sideWord k) =
      sideHom g u * sideWord k' * (sideHom g u)⁻¹) : x ∈ planarStabilizer g := by
  choose u π hu using h
  let f : FreeGroup (Fin (g * 2)) →* FreeGroup (Fin (g * 2)) :=
    FreeGroup.lift fun k => u k * of (π k) * (u k)⁻¹
  have hf : ∀ y, (x : MulAut (FreeGroup (Fin g ⊕ Fin g))) (sideHom g y) = sideHom g (f y) :=
    fun y => DFunLike.congr_fun (f := (x : MulAut (FreeGroup (Fin g ⊕ Fin g))).toMonoidHom.comp
      (sideHom g)) (g := (sideHom g).comp f) (ext_hom _ _ fun k => by simp [f, hu]) y
  obtain ⟨β, hβ⟩ := exists_artinRepresentation_eq f π
    (fun k => isConj_iff.2 ⟨u k, (lift_apply_of ..).symm⟩)
    (sideHom_injective (by rw [← hf, sideHom_prod]; exact x.2))
  exact ⟨β, fun y => by rw [hf, hβ]⟩

variable (g) in
/-- The braid by which a planar element acts on the sides. -/
def planarBraid : planarStabilizer g →* BraidGroup (g * 2) where
  toFun x := x.2.choose
  map_one' := artinRepresentation_eq_iff.1 fun y =>
    sideHom_injective ((1 : planarStabilizer g).2.choose_spec y ▸ by simp)
  map_mul' x x' := artinRepresentation_eq_iff.1 fun y => sideHom_injective <| by
    rw [← (x * x').2.choose_spec, Subgroup.coe_mul, Subgroup.coe_mul, MulAut.mul_apply,
      x'.2.choose_spec, x.2.choose_spec, map_mul, MulAut.mul_apply]

/-- The defining property of the braid. -/
theorem planarBraid_spec (x : planarStabilizer g) (y : FreeGroup (Fin (g * 2))) :
    ((x : wordStabilizer g) : MulAut (FreeGroup (Fin g ⊕ Fin g))) (sideHom g y) =
      sideHom g (artinRepresentation (g * 2) (planarBraid g x) y) :=
  x.2.choose_spec y

variable (g) in
/-- The exchange of the two sides of each circle. -/
def sideFlip : Equiv.Perm (Fin (g * 2)) :=
  finProdFinEquiv.permCongr ((Equiv.refl (Fin g)).prodCongr (Equiv.swap 0 1))

theorem sideFlip_sideA (i : Fin g) : sideFlip g (sideA i) = sideB i := by
  rw [sideFlip, Equiv.permCongr_apply, symm_sideA]
  simp [sideB]

theorem sideFlip_sideB (i : Fin g) : sideFlip g (sideB i) = sideA i := by
  rw [sideFlip, Equiv.permCongr_apply, symm_sideB]
  simp [sideA]

/-- An endomorphism that fixes the sides is a shear. -/
theorem exists_shear_of_fixes_sides (e : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g))
    (h : ∀ k, e (sideWord k) = sideWord k) :
    ∃ k : Fin g → ℤ, ∀ i, e (genA i) = genA i ∧ e (genB i) = genB i * genA i ^ k i := by
  have hA : ∀ i, e (genA i) = genA i := fun i => by simpa using h (sideA i)
  suffices ∀ i, ∃ j : ℤ, e (genB i) = genB i * genA i ^ j by
    choose k hk using this
    exact ⟨k, fun i => ⟨hA i, hk i⟩⟩
  intro i
  have hB := h (sideB i)
  rw [sideWord_sideB, map_mul, map_mul, map_inv, map_inv, hA] at hB
  have hc : Commute ((genB i)⁻¹ * e (genB i)) (genA i)⁻¹ := by
    show _ * _ = _ * _
    calc (genB i)⁻¹ * e (genB i) * (genA i)⁻¹
        = (genB i)⁻¹ * (e (genB i) * (genA i)⁻¹ * (e (genB i))⁻¹) * e (genB i) := by group
      _ = (genA i)⁻¹ * ((genB i)⁻¹ * e (genB i)) := by rw [hB]; group
  obtain ⟨j, hj⟩ := exists_eq_zpow_of_commute_of (Commute.inv_right_iff.1 hc)
  exact ⟨j, by rw [← hj, mul_inv_cancel_left]⟩

/-- An endomorphism that fixes the sides is bijective. -/
theorem bijective_of_fixes_sides (e : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g))
    (h : ∀ k, e (sideWord k) = sideWord k) : Function.Bijective e := by
  obtain ⟨k, hk⟩ := exists_shear_of_fixes_sides e h
  let e' : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g) :=
    FreeGroup.lift (Sum.elim (fun i => genA i) fun i => genB i * genA i ^ (-k i))
  have h₁ : e'.comp e = MonoidHom.id _ := ext_hom _ _ fun a => by
    rcases a with i | i
    · simp [e', (hk i).1]
    · simp [e', (hk i).2, mul_assoc]
  have h₂ : e.comp e' = MonoidHom.id _ := ext_hom _ _ fun a => by
    rcases a with i | i
    · simp [e', (hk i).1]
    · simp [e', (hk i).1, (hk i).2, mul_assoc]
  exact Function.bijective_iff_has_inverse.2
    ⟨e', fun y => DFunLike.congr_fun h₁ y, fun y => DFunLike.congr_fun h₂ y⟩

/-- A braid whose permutation commutes with the exchange of sides extends to an endomorphism of
the group of the surface. -/
theorem exists_lift_endomorphism (β : BraidGroup (g * 2))
    (hβ : Commute (BraidGroup.toPerm _ β) (sideFlip g)) :
    ∃ e : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g),
      ∀ y, e (sideHom g y) = sideHom g (artinRepresentation (g * 2) β y) := by
  choose u hu using fun k => isConj_iff.1 (isConj_artinRepresentation_of β k)
  set π := BraidGroup.toPerm (g * 2) β
  have hflip : ∀ k, π (sideFlip g k) = sideFlip g (π k) := fun k =>
    DFunLike.congr_fun hβ.eq k
  have himg : ∀ i, ∃ A B : FreeGroup (Fin g ⊕ Fin g),
      A = sideHom g (artinRepresentation _ β (of (sideA i))) ∧
        B * A⁻¹ * B⁻¹ = sideHom g (artinRepresentation _ β (of (sideB i))) := by
    intro i
    obtain ⟨j, hj | hj⟩ := exists_eq_sideA_or_sideB (π (sideA i))
    · have hj' : π (sideB i) = sideB j := by
        rw [← sideFlip_sideA, hflip, hj, sideFlip_sideA]
      refine ⟨_, sideHom g (u (sideB i)) * genB j * (sideHom g (u (sideA i)))⁻¹, rfl, ?_⟩
      rw [← hu, ← hu, hj, hj']
      simp only [map_mul, map_inv, sideHom_of, sideWord_sideA, sideWord_sideB]
      group
    · have hj' : π (sideB i) = sideA j := by
        rw [← sideFlip_sideA, hflip, hj, sideFlip_sideB]
      refine ⟨_, sideHom g (u (sideB i)) * (genB j)⁻¹ * (sideHom g (u (sideA i)))⁻¹, rfl, ?_⟩
      rw [← hu, ← hu, hj, hj']
      simp only [map_mul, map_inv, sideHom_of, sideWord_sideA, sideWord_sideB]
      group
  choose A B hA hB using himg
  refine ⟨FreeGroup.lift (Sum.elim A B), fun y => DFunLike.congr_fun
    (f := (FreeGroup.lift (Sum.elim A B)).comp (sideHom g))
    (g := (sideHom g).comp (artinRepresentation (g * 2) β).toMonoidHom)
    (ext_hom _ _ fun k => ?_) y⟩
  obtain ⟨i, rfl | rfl⟩ := exists_eq_sideA_or_sideB k
  · simpa using hA i
  · simpa using hB i

/-- **A compatible braid is the braid of a planar element.** -/
theorem exists_planarBraid_eq (β : BraidGroup (g * 2))
    (hβ : Commute (BraidGroup.toPerm _ β) (sideFlip g)) :
    ∃ x : planarStabilizer g, planarBraid g x = β := by
  obtain ⟨e, he⟩ := exists_lift_endomorphism β hβ
  obtain ⟨e', he'⟩ := exists_lift_endomorphism β⁻¹ (by rw [map_inv]; exact hβ.inv_left)
  have h₁ : ∀ k, e'.comp e (sideWord k) = sideWord k := fun k => by
    rw [← sideHom_of, MonoidHom.comp_apply, he, he', map_inv, MulAut.inv_apply_self]
  have h₂ : ∀ k, e.comp e' (sideWord k) = sideWord k := fun k => by
    rw [← sideHom_of, MonoidHom.comp_apply, he', he, map_inv, MulAut.apply_inv_self]
  have hbij : Function.Bijective e :=
    ⟨Function.Injective.of_comp (f := e') (bijective_of_fixes_sides _ h₁).1,
      Function.Surjective.of_comp (g := e') (bijective_of_fixes_sides _ h₂).2⟩
  have hmem : MulEquiv.ofBijective e hbij ∈ wordStabilizer g := by
    rw [MulAction.mem_stabilizer_iff, MulAut.smul_def, ← sideHom_prod]
    show e (sideHom g _) = _
    rw [he, artinRepresentation_prod]
  exact ⟨⟨⟨_, hmem⟩, β, he⟩, artinRepresentation_eq_iff.1 fun y =>
    sideHom_injective ((planarBraid_spec _ y).symm.trans (he y))⟩

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
