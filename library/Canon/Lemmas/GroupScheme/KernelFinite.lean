import Canon.AlgebraicGeometry.Group.Kernel
import Canon.Lemmas.GroupScheme.FppfLift
import Canon.Lemmas.GrpObject.Pullback
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Kernels of homomorphisms of group schemes: structure morphisms

For a homomorphism `f : G ⟶ H` of group schemes over a scheme `S`, the structure morphism of the
kernel `ker f = G ×_H S` is the base change of `f` along the unit section of `H`.  This file
draws the consequences used for isogenies: the kernel is finite over `S` when `f` is a finite
morphism, or an isomorphism, or the unit section of `H`; the kernel of a trivial homomorphism is
finite over `S` exactly when `G` is; and a homomorphism to the trivial group scheme is
surjective on the underlying spaces, and lifts points fppf locally when its source is flat and
locally of finite presentation over `S`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace AlgebraicGeometry.GroupScheme

variable {S : Scheme.{u}} {G H : Grp (Over S)}

/-- The scheme under the kernel of `f : G ⟶ H` is the fibre product of `f` and the unit section
`S ⟶ H`, and its structure morphism to `S` is the second projection. -/
theorem exists_iso_kernel_left (f : G ⟶ H) :
    ∃ e : (Grp.kernel f).X.left ≅ pullback f.hom.hom.left η[H.X].left,
      e.hom ≫ pullback.snd _ _ = (Grp.kernel f).X.hom := by
  obtain ⟨e, -, h2⟩ := Grp.exists_iso_left_pullback_unitHom f
  refine ⟨e, h2.trans ?_⟩
  have hw := Over.w (pullback.snd f (Grp.unitHom H)).hom.hom
  exact (Category.comp_id _).symm.trans hw

/-- The kernel of a homomorphism whose underlying morphism of schemes is finite is finite over
the base. -/
theorem isFinite_kernel_hom_of_isFinite (f : G ⟶ H) (hf : IsFinite f.hom.hom.left) :
    IsFinite (Grp.kernel f).X.hom := by
  obtain ⟨e, he⟩ := exists_iso_kernel_left f
  rw [← he]
  infer_instance

/-- The kernel of an isomorphism of group schemes is finite over the base. -/
theorem isFinite_kernel_hom_of_isIso (f : G ⟶ H) [IsIso f] : IsFinite (Grp.kernel f).X.hom := by
  have h1 : IsIso f.hom.hom := inferInstanceAs (IsIso ((Grp.forget (Over S)).map f))
  have h2 : IsIso f.hom.hom.left := inferInstanceAs (IsIso ((Over.forget S).map f.hom.hom))
  exact isFinite_kernel_hom_of_isFinite f inferInstance

/-- The structure morphism of the kernel of a trivial homomorphism `G ⟶ 1 ⟶ H` is the structure
morphism of `G`, up to an isomorphism of the sources. -/
theorem exists_iso_kernel_trivial (z : G ⟶ Grp.mk (𝟙_ (Over S))) :
    ∃ e : (Grp.kernel (z ≫ Grp.unitHom H)).X.left ≅ G.X.left,
      e.hom ≫ G.X.hom = (Grp.kernel (z ≫ Grp.unitHom H)).X.hom := by
  have h := Grp.isIso_fst_unitHom_of_trivial (H := H) z
  let i : Grp.kernel (z ≫ Grp.unitHom H) ≅ G :=
    @asIso _ _ _ _ (pullback.fst (z ≫ Grp.unitHom H) (Grp.unitHom H)) h
  exact ⟨(Over.forget S).mapIso ((Grp.forget (Over S)).mapIso i), Over.w i.hom.hom.hom⟩

/-- The kernel of a trivial homomorphism `G ⟶ 1 ⟶ H` is finite over the base exactly when `G`
is. -/
theorem isFinite_kernel_hom_trivial_iff (z : G ⟶ Grp.mk (𝟙_ (Over S))) :
    IsFinite (Grp.kernel (z ≫ Grp.unitHom H)).X.hom ↔ IsFinite G.X.hom := by
  obtain ⟨e, he⟩ := exists_iso_kernel_trivial (H := H) z
  rw [← he]
  refine ⟨fun h => ?_, fun h => inferInstance⟩
  have h' : G.X.hom = e.inv ≫ e.hom ≫ G.X.hom := by rw [Iso.inv_hom_id_assoc]
  rw [h']
  infer_instance

/-- The kernel of the unit section `1 ⟶ H` is finite over the base: its structure morphism is an
isomorphism, the unit section being a monomorphism. -/
theorem isFinite_kernel_hom_unitHom (H : Grp (Over S)) :
    IsFinite (Grp.kernel (Grp.unitHom H)).X.hom := by
  obtain ⟨e, he⟩ := exists_iso_kernel_left (Grp.unitHom H)
  rw [← he]
  have h1 : Mono η[H.X].left := inferInstance
  have h2 : IsIso (pullback.snd (Grp.unitHom H).hom.hom.left η[H.X].left) :=
    inferInstanceAs (IsIso (pullback.snd η[H.X].left η[H.X].left))
  infer_instance

/-- The structure morphism of a group scheme is surjective: the unit section is a section of
it. -/
theorem surjective_hom (G : Grp (Over S)) : Surjective G.X.hom := by
  refine ⟨fun s => ⟨η[G.X].left s, ?_⟩⟩
  have h : η[G.X].left ≫ G.X.hom = 𝟙 S := (Over.w η[G.X]).trans rfl
  rw [← Scheme.Hom.comp_apply, h]
  rfl

/-- The morphism of schemes under a homomorphism to the trivial group scheme is the structure
morphism of its source. -/
theorem left_eq_hom_of_trivial (z : G ⟶ Grp.mk (𝟙_ (Over S))) : z.hom.hom.left = G.X.hom :=
  (Category.comp_id _).symm.trans (Over.w z.hom.hom)

/-- A homomorphism to the trivial group scheme is surjective on the underlying spaces. -/
theorem surjective_left_of_trivial (z : G ⟶ Grp.mk (𝟙_ (Over S))) :
    Surjective z.hom.hom.left := by
  rw [left_eq_hom_of_trivial z]
  exact surjective_hom G

/-- A homomorphism to the trivial group scheme, from a group scheme that is flat and locally of
finite presentation over the base, lifts points fppf locally. -/
theorem exists_fppf_lift_of_trivial (z : G ⟶ Grp.mk (𝟙_ (Over S))) (hflat : Flat G.X.hom)
    (hfp : LocallyOfFinitePresentation G.X.hom) (T : Over S) (c : T ⟶ 𝟙_ (Over S)) :
    ∃ (T' : Over S) (g : T' ⟶ T) (b : T' ⟶ G.X),
      Flat g.left ∧ Surjective g.left ∧ LocallyOfFinitePresentation g.left ∧
        g ≫ c = b ≫ z.hom.hom := by
  have h1 : Flat z.hom.hom.left := by rw [left_eq_hom_of_trivial z]; exact hflat
  have h2 : LocallyOfFinitePresentation z.hom.hom.left := by
    rw [left_eq_hom_of_trivial z]; exact hfp
  have h3 := surjective_left_of_trivial z
  exact exists_fppf_lift z.hom.hom T c

end AlgebraicGeometry.GroupScheme
