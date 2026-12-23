/-
The invertible objects of the centres of vector spaces and of the lines of ℤ/3.
-/
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.DeligneProduct.Simples
import Canon.Lemmas.DrinfeldCenter.PointedBoson
import Canon.Lemmas.TensorCat.CenterOfBraided
import Canon.Lemmas.TensorCat.DeligneFunctorVect
import Canon.Lemmas.TensorCat.Picard.CentreAutoequivalence
import Canon.Lemmas.TensorCat.Picard.LinesDoubleBraiding
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.TensorCat.DrinfeldCenter.Embedding
import Canon.TensorCat.InvertibleClasses
import Canon.TensorCat.TC.Vect

/-!
# Invertible objects of two centres

* `FurtherTheory.nonempty_centreVect_units`: over finite-dimensional vector spaces the only
  invertible object of the centre is the unit.
* `FurtherTheory.nonempty_centreLines_units`: for the lines `A = ℤ/3` with a non-degenerate
  braiding the group of invertible objects of the centre is `A × A`, a pair `(a, b)` going to
  `a` braided forwards times `b` braided backwards.
-/

noncomputable section

namespace FurtherTheory

open CategoryTheory MonoidalCategory TensorCat groupCohomology

universe w

/-- The centre of finite-dimensional vector spaces has one class of invertible objects. -/
theorem nonempty_centreVect_units (k : Type w) [Field k] :
    Subsingleton (Skeleton (DrinfeldCenter (FinTensorCat.vect k).carrier))ˣ := by
  suffices h : ∀ u : (Skeleton (Center (FGModuleCat.{w} k)))ˣ,
      (u : Skeleton (Center (FGModuleCat.{w} k))) = 1 from
    (⟨fun z z' => Units.ext ((h z).trans (h z').symm)⟩ :
      Subsingleton (Skeleton (Center (FGModuleCat.{w} k)))ˣ)
  intro u
  let F := Center.ofBraided (FGModuleCat.{w} k)
  have := isEquivalence_ofBraided (unitDetects_fgModuleCat k)
  obtain ⟨Z, hZ⟩ := _root_.Quotient.exists_rep (u : Skeleton (Center (FGModuleCat.{w} k)))
  obtain ⟨W, ⟨e⟩, -⟩ := (isUnit_toSkeleton_iff Z).1 ⟨u, hZ.symm⟩
  obtain ⟨V, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := F) Z
  obtain ⟨U, ⟨j⟩⟩ := Functor.EssSurj.mem_essImage (F := F) W
  have hd := fgModuleCat_finrank_eq_of_iso
    (F.preimageIso ((Functor.Monoidal.μIso F V U).symm ≪≫ (i ⊗ᵢ j) ≪≫ e ≪≫
      Functor.Monoidal.εIso F) : V ⊗ U ≅ 𝟙_ (FGModuleCat.{w} k))
  have hd' : Module.finrank k V * Module.finrank k U = 1 :=
    (Module.finrank_tensorProduct (R := k) (S := k)).symm.trans (hd.trans (Module.finrank_self k))
  have := fgModuleCat_simple_of_finrank_eq_one (Nat.eq_one_of_mul_eq_one_right hd')
  obtain ⟨v⟩ := fgModuleCat_simple_iso V
  rw [← hZ]
  exact _root_.Quotient.sound ⟨i.symm ≪≫ F.mapIso v ≪≫ (Functor.Monoidal.εIso F).symm⟩

open InversionExample

/-- The cocycle of the lines. -/
abbrev linesCocycle : mulCocycles₃ (Multiplicative (ZMod 3)) ℂˣ :=
  mulAbelianCocycles₃.toCocycle cocycle

/-- The classes of the images of the lines under a monoidal functor to the centre. -/
def lineClass (F : VecG ℂ linesCocycle ⥤ DrinfeldCenter (VecG ℂ linesCocycle)) [F.Monoidal] :
    Multiplicative (ZMod 3) →* Skeleton (DrinfeldCenter (VecG ℂ linesCocycle)) where
  toFun g := toSkeleton (F.obj (VecG.single ℂ linesCocycle g))
  map_one' := _root_.Quotient.sound
    ⟨F.mapIso (VecG.nonempty_unit_iso_single (k := ℂ) (ω := linesCocycle)).some.symm ≪≫
      (Functor.Monoidal.εIso F).symm⟩
  map_mul' g h := Eq.trans (_root_.Quotient.sound
    ⟨F.mapIso (VecG.nonempty_single_tensor_single_iso g h).some.symm ≪≫
      (Functor.Monoidal.μIso F _ _).symm⟩) (Skeleton.toSkeleton_tensorObj _ _)

/-- A line braided forwards is no line braided backwards, the unit aside. -/
theorem eq_one_of_ofBraided_iso_ofReverseBraided {g h : Multiplicative (ZMod 3)}
    (e : (DrinfeldCenter.ofBraided (VecG ℂ linesCocycle)).obj (VecG.single ℂ linesCocycle g) ≅
      (DrinfeldCenter.ofReverseBraided (VecG ℂ linesCocycle)).obj
        (VecG.single ℂ linesCocycle h)) : g = 1 ∧ h = 1 := by
  let i := (DrinfeldCenter.forget (VecG ℂ linesCocycle)).mapIso e
  obtain rfl : g = h := VecG.single_iso_iff.1 ⟨(i :)⟩
  refine ⟨?_, ?_⟩ <;>
  refine cocycle_nondegenerate g fun a => ?_ <;>
  · let X := VecG.single ℂ linesCocycle g
    let U := VecG.single ℂ linesCocycle a
    let f : X ⟶ X := i.hom
    have : IsIso f := inferInstanceAs (IsIso i.hom)
    have hc : f ▷ U ≫ (β_ U X).inv = (β_ X U).hom ≫ U ◁ f := e.hom.comm U
    rw [← BraidedCategory.braiding_naturality_left, cancel_epi] at hc
    have hd : (β_ X U).hom ≫ (β_ U X).hom = 𝟙 (X ⊗ U) := by rw [← hc, Iso.inv_hom_id]
    rw [VecG.double_braiding_eq] at hd
    exact Units.ext ((VecG.mono_refl_eq_id_iff _ _).1 hd (PUnit.unit, PUnit.unit))

/-- A pair of lines gives the invertible object of the centre that is the first braided forwards
times the second braided backwards; this is an isomorphism of groups. -/
theorem nonempty_centreLines_units :
    Nonempty (Multiplicative (ZMod 3) × Multiplicative (ZMod 3) ≃*
      (Skeleton (DrinfeldCenter InversionExample.lines.carrier))ˣ) := by
  let D := VecG ℂ linesCocycle
  let _ : IsFusion ℂ D := VecG.isFusion
  let f : Multiplicative (ZMod 3) × Multiplicative (ZMod 3) →* Skeleton (DrinfeldCenter D) :=
    MonoidHom.coprod (lineClass (DrinfeldCenter.ofBraided D))
      (lineClass (DrinfeldCenter.ofReverseBraided D))
  have hinj : Function.Injective f := by
    refine (injective_iff_map_eq_one f).2 fun ⟨g, h⟩ e => ?_
    have e' : lineClass (DrinfeldCenter.ofBraided D) g =
        lineClass (DrinfeldCenter.ofReverseBraided D) h⁻¹ := by
      have e₀ : lineClass (DrinfeldCenter.ofBraided D) g *
          lineClass (DrinfeldCenter.ofReverseBraided D) h = 1 := e
      refine left_inv_eq_right_inv e₀ ?_
      rw [← map_mul, mul_inv_cancel, map_one]
    obtain ⟨i⟩ := _root_.Quotient.exact e'
    obtain ⟨h1, h2⟩ := eq_one_of_ofBraided_iso_ofReverseBraided i
    exact Prod.ext h1 (inv_eq_one.1 h2)
  suffices Nonempty (Multiplicative (ZMod 3) × Multiplicative (ZMod 3) ≃*
      (Skeleton (DrinfeldCenter D))ˣ) from this
  refine ⟨MulEquiv.ofBijective f.toHomUnits
    ⟨fun x y e => hinj (congrArg Units.val e), fun z => ?_⟩⟩
  obtain ⟨Z, hZ⟩ := _root_.Quotient.exists_rep (z : Skeleton (DrinfeldCenter D))
  obtain ⟨Y, e₁, e₂⟩ := (isUnit_toSkeleton_iff Z).1 ⟨z, hZ.symm⟩
  have hFZ : IsFusion ℂ (DrinfeldCenter D) := DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ
  have hs : Simple Z :=
    IsInvertible.simple ℂ ((exists_exactPairing_isIso_iff Z).2 ⟨Y, e₁, e₂⟩)
  have hT := DrinfeldCenter.isDeligneProduct_ofBraided_ofReverseBraided_of_hasTrivialMugerCenter
    (k := ℂ) (VecG.hasTrivialMugerCenter cocycle_nondegenerate : HasTrivialMugerCenter D)
  have := IsLocallyFinite.hasKernels ℂ (DrinfeldCenter D)
  obtain ⟨U, V, i, p, hU, hV, hip⟩ := hT.exists_simple_retract (id_nonzero Z)
  have hS := hT.simple_obj hU hV
  have hi : i ≠ 0 := fun h0 =>
    id_nonzero ((DrinfeldCenter.squareFunctor D).obj (U, V))
      (hip.symm.trans (by rw [h0, Limits.zero_comp]))
  have : IsIso i := isIso_of_hom_simple hi
  obtain ⟨a, ha⟩ := VecG.exists_iso_single_of_simple U
  obtain ⟨b, hb⟩ := VecG.exists_iso_single_of_simple V
  refine ⟨(U.deg a, V.deg b), Units.ext (Eq.trans ?_ hZ)⟩
  change toSkeleton ((DrinfeldCenter.ofBraided D).obj (VecG.single ℂ linesCocycle (U.deg a))) *
    toSkeleton ((DrinfeldCenter.ofReverseBraided D).obj (VecG.single ℂ linesCocycle (V.deg b))) = _
  rw [← Skeleton.toSkeleton_tensorObj]
  exact _root_.Quotient.sound
    ⟨((DrinfeldCenter.ofBraided D).mapIso (asIso (VecG.incl U a)) ⊗ᵢ
        (DrinfeldCenter.ofReverseBraided D).mapIso (asIso (VecG.incl V b))) ≪≫ asIso i⟩

end FurtherTheory

end
