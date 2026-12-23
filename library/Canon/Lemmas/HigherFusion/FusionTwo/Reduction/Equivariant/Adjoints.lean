/-
Adjoints of equivariant 1-morphisms.
-/
import Canon.CategoryTheory.Bicategory.Linear.PresemisimpleTwoCategory
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Basic
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.MateSquares

/-!
# Adjoints of equivariant 1-morphisms

An adjunction between underlying 1-morphisms of equivariant objects becomes one of equivariant
1-morphisms once the square of the adjoint is the mate, which is invertible because the
1-morphisms into the images are equivalences.

* `HigherFusion.Reduction.MergeData.Equivariant.hasAdjoints`: equivariant 1-morphisms have
  adjoints when the underlying ones do.
* `HigherFusion.Reduction.MergeData.Equivariant.isEquivalence_of_hom`: they are equivalences when
  the underlying ones are.
-/

universe t w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

variable {M : Type u} [Bicategory.{w, v} M]

namespace Pointed

variable {K : Type t} {T : K → M ⥤ᵖ M} {X Y : Pointed T} (l : X ⟶ Y) (r : Y ⟶ X)
  (adj : l.hom ⊣ r.hom)
  (h : ∀ g, Bicategory.mateEquiv adj ((T g).mapAdjunction adj) (l.sq g).inv = (r.sq g).hom)

include h in
/-- The unit is compatible. -/
theorem isCompat_unit : IsCompat (𝟙 X) (l ≫ r) adj.unit := fun g ↦ by
  refine legsComm_congr_right ((mate_eq_iff_legsComm (l.sq g) (r.sq g)).1 (h g))
    ((T g).mapId X.obj).symm ((T g).mapComp l.hom r.hom).symm ?_
  simp

include h in
/-- The counit is compatible. -/
theorem isCompat_counit : IsCompat (r ≫ l) (𝟙 Y) adj.counit := fun g ↦ by
  refine legsComm_congr_right (legsComm_counit_of_mate (h g))
    ((T g).mapComp r.hom l.hom).symm ((T g).mapId Y.obj).symm ?_
  simp

/-- The adjunction of pointed 1-morphisms. -/
def adjunction : l ⊣ r where
  unit := ⟨adj.unit, isCompat_unit l r adj h⟩
  counit := ⟨adj.counit, isCompat_counit l r adj h⟩
  left_triangle := by
    refine Pointed.hom₂_ext (Eq.trans ?_ adj.left_triangle)
    simp only [leftZigzag, bicategoricalComp]
    rfl
  right_triangle := by
    refine Pointed.hom₂_ext (Eq.trans ?_ adj.right_triangle)
    simp only [rightZigzag, bicategoricalComp]
    rfl

end Pointed

namespace MergeData.Equivariant

variable {K : Type} [Mul K] {D : MergeData K M} {a b : D.Equivariant}

/-- Of two adjoint pointed 1-morphisms with mate squares one respects the merging cells exactly
when the other does. -/
theorem mem_iff_of_mate (l : a.toPointed ⟶ b.toPointed) (r : b.toPointed ⟶ a.toPointed)
    (adj : l.hom ⊣ r.hom)
    (h : ∀ g, Bicategory.mateEquiv adj ((D.T g).mapAdjunction adj) (l.sq g).inv =
      (r.sq g).hom) : Mem a b l ↔ Mem b a r := by
  let A := Pointed.adjunction l r adj h
  rw [mem_iff, mem_iff]
  refine forall_congr' fun g ↦ forall_congr' fun g' ↦ forall_congr' fun u ↦
    forall_congr' fun p ↦ ?_
  exact squareComm_iff_of_mate ((D.prodTrans p).mate_naturality A)
    ((Pointed.ptTrans D.T u).mate_naturality A) _ _

/-- An adjunction of the underlying pointed 1-morphisms. -/
def adjunctionMk {f : a ⟶ b} {f' : b ⟶ a} (adj : f.1 ⊣ f'.1) : f ⊣ f' where
  unit := adj.unit
  counit := adj.counit
  left_triangle := by
    refine Eq.trans ?_ adj.left_triangle
    simp only [leftZigzag, bicategoricalComp]
    rfl
  right_triangle := by
    refine Eq.trans ?_ adj.right_triangle
    simp only [rightZigzag, bicategoricalComp]
    rfl

/-- An equivariant 1-morphism has adjoints when the underlying one does. -/
theorem hasAdjoints (f : a ⟶ b) (hf : HasAdjoints f.1.hom) : HasAdjoints f := by
  obtain ⟨⟨r, ⟨adj⟩⟩, l, ⟨adj'⟩⟩ := hf
  have i (g : K) := isIso_mateEquiv adj ((D.T g).mapAdjunction adj) (a.pt_isEquivalence g)
    (b.pt_isEquivalence g) (f.1.sq g).inv
  have j (g : K) := isIso_mateEquiv_symm adj' ((D.T g).mapAdjunction adj') (b.pt_isEquivalence g)
    (a.pt_isEquivalence g) (f.1.sq g).hom
  let R : b.toPointed ⟶ a.toPointed := ⟨r, fun g ↦ @asIso _ _ _ _ _ (i g)⟩
  let L : b.toPointed ⟶ a.toPointed := ⟨l, fun g ↦ (@asIso _ _ _ _ _ (j g)).symm⟩
  have hR (g : K) : Bicategory.mateEquiv adj ((D.T g).mapAdjunction adj) (f.1.sq g).inv =
      (R.sq g).hom :=
    rfl
  have hL (g : K) : Bicategory.mateEquiv adj' ((D.T g).mapAdjunction adj') (L.sq g).inv =
      (f.1.sq g).hom :=
    Equiv.apply_symm_apply _ _
  exact ⟨⟨⟨R, (mem_iff_of_mate f.1 R adj hR).1 f.2⟩,
      ⟨adjunctionMk (Pointed.adjunction f.1 R adj hR)⟩⟩,
    ⟨L, (mem_iff_of_mate L f.1 adj' hL).2 f.2⟩,
      ⟨adjunctionMk (Pointed.adjunction L f.1 adj' hL)⟩⟩

/-- An equivariant 1-morphism is an equivalence when the underlying one is. -/
theorem isEquivalence_of_hom (f : a ⟶ b) (hf : Bicategory.IsEquivalence f.1.hom) :
    Bicategory.IsEquivalence f := by
  obtain ⟨r, ⟨η⟩, ⟨ε⟩⟩ := hf
  let E := Bicategory.Equivalence.mkOfAdjointifyCounit η ε
  let adj : f.1.hom ⊣ r :=
    ⟨E.unit.hom, E.counit.hom, E.left_triangle_hom, E.right_triangle_hom⟩
  have i (g : K) := isIso_mateEquiv adj ((D.T g).mapAdjunction adj) (a.pt_isEquivalence g)
    (b.pt_isEquivalence g) (f.1.sq g).inv
  let R : b.toPointed ⟶ a.toPointed := ⟨r, fun g ↦ @asIso _ _ _ _ _ (i g)⟩
  have hR (g : K) : Bicategory.mateEquiv adj ((D.T g).mapAdjunction adj) (f.1.sq g).inv =
      (R.sq g).hom :=
    rfl
  exact ⟨⟨R, (mem_iff_of_mate f.1 R adj hR).1 f.2⟩,
    ⟨isoMk (Pointed.isoMk E.unit (Pointed.isCompat_unit f.1 R adj hR))⟩,
    ⟨isoMk (Pointed.isoMk E.counit (Pointed.isCompat_counit f.1 R adj hR))⟩⟩

end MergeData.Equivariant

end HigherFusion.Reduction
