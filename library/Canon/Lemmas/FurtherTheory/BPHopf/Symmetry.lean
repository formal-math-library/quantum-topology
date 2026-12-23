/-
The mirror image of a BP Hopf algebra.
-/
import Canon.Lemmas.CategoryTheory.BPHopf.Universal
import Canon.Lemmas.FurtherTheory.BPHopf.Mirror

/-!
# The mirror image of a BP Hopf algebra

A BP Hopf algebra of `C` is a BP Hopf algebra of `Cᴹᵒᵖ` with the same structure morphisms.  So the
free category has a symmetry that reverses tensor products and keeps compositions, and every
identity of BP Hopf algebras holds with left and right exchanged.

## Main definitions

* `HandleCalculus.BP.mirror H`: the BP Hopf algebra `mop X`.

## Main results

* `CategoryTheory.FreeBPHopfCat.exists_symmetry`: the symmetry of the free category.
-/

universe v u

open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.BP

open BPHopfObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

/-- A copairing is put between two factors alike in `C` and in `Cᴹᵒᵖ`. -/
theorem unmop_insertCopairing (w : 𝟙_ C ⟶ X ⊗ X) :
    (insertCopairing (X := mop X) w.mop).unmop = insertCopairing w := by
  simp [insertCopairing]

/-- The monodromy of a copairing is symmetric. -/
theorem unmop_monodromy [MonObj X] (w : 𝟙_ C ⟶ X ⊗ X) :
    (monodromy (X := mop X) w.mop).unmop = monodromy w := by
  rw [monodromy, unmop_comp, unmop_insertCopairing]
  rfl

variable [BraidedCategory C]

/-- The right side of the last axiom is symmetric. -/
theorem unmop_braidingComposite [MonObj X] (S : X ⟶ X) (w : 𝟙_ C ⟶ X ⊗ X) :
    (braidingComposite (X := mop X) S.mop w.mop).unmop = braidingComposite S w := by
  have h : (braidingComposite (X := mop X) S.mop w.mop).unmop =
      (leftCoaction w ⊗ₘ rightCoaction w) ≫ (α_ (X ⊗ X) X X).inv ≫ (α_ X X X).hom ▷ X ≫
        ((S ⊗ₘ ((monodromy (X := mop X) w.mop).unmop ≫ (β_ X X).inv ≫
          (monodromy (X := mop X) w.mop).unmop)) ⊗ₘ S) ≫
          (α_ X X X).inv ▷ X ≫ (α_ (X ⊗ X) X X).hom ≫ (μ[X] ⊗ₘ μ[X]) := rfl
  rw [h, unmop_monodromy, braidingComposite]
  monoidal

/-- The mirror image of a BP Hopf algebra, with the same structure morphisms. -/
def mirror (H : BPHopfObj X) : BPHopfObj (mop X) :=
  letI := H.hopf
  letI := mopHopfObj X
  let I := (integrals H).mirror
  { antipodeInv := I.antiInv
    antipode_antipodeInv := I.antipode_antiInv
    antipodeInv_antipode := I.antiInv_antipode
    integral := I.lam
    cointegral := I.Lam
    ribbon := H.ribbon.mop
    copairing := H.copairing.mop
    comul_integral := I.comul_lam
    cointegral_mul := I.Lam_mul
    cointegral_integral := I.Lam_lam
    cointegral_antipode := I.Lam_antipode
    antipode_integral := I.antipode_lam
    ribbon_antipode := Quiver.Hom.unmop_inj H.ribbon_antipode
    ribbon_counit := Quiver.Hom.unmop_inj H.ribbon_counit
    ribbon_mul := Quiver.Hom.unmop_inj (mul_ribbon' H)
    copairing_eq := Quiver.Hom.unmop_inj H.copairing_eq
    copairing_comul := Quiver.Hom.unmop_inj (by
      have h := copairing_comul' H
      rw [unmop_comp, unmop_comp, unmop_comp, unmop_insertCopairing]
      change H.copairing ≫ Δ[X] ▷ X = H.copairing ≫ insertCopairing H.copairing ≫ (X ⊗ X) ◁ μ[X]
      rw [← cancel_mono (α_ X X X).hom, Category.assoc, h]
      simp [insertCopairing])
    ribbonInv_comul := Quiver.Hom.unmop_inj (by
      refine H.ribbonInv_comul.trans ?_
      rw [← unmop_monodromy]
      rfl)
    braiding_eq := Quiver.Hom.unmop_inj ((unmop_braidingComposite _ _).trans H.braiding_eq) }

end HandleCalculus.BP

namespace CategoryTheory.FreeBPHopfCat

/-- **The symmetry of the free category.**  A braided monoidal functor from the free category to
its reverse carries the generating BP Hopf algebra to its mirror image: it keeps compositions,
reverses tensor products and fixes the structure morphisms. -/
theorem exists_symmetry :
    ∃ (Φ : FreeBPHopfCat ⥤ FreeBPHopfCatᴹᵒᵖ) (_ : Φ.Braided),
      BPHopfObj.IsMappedTo Φ bpHopfObj (HandleCalculus.BP.mirror bpHopfObj) :=
  exists_isMappedTo _

end CategoryTheory.FreeBPHopfCat
