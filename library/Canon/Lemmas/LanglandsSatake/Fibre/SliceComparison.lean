/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjectionHolonomic
import Canon.Lemmas.LanglandsSatake.Fibre.CutEndomorphism
import Canon.Lemmas.LanglandsSatake.Fibre.CutFibre
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyLiftFibre
import Canon.Lemmas.LanglandsSatake.Fibre.SliceImage

/-!
# The cut of a family is the direct image of its fibre

Let `i` be the closed immersion of the zeros of a function `s` and `K` a holonomic module whose
`i^!` is a module in degree one. Nothing of `K` is killed by a power of `s`. If moreover `i` is a
section of a smooth `p` of relative dimension one and `i^! K = θ[-1]`, the cut of `K` is the cut of
`p^* θ`, the direct image of the fibre read by `sliceImage`.

## Main results

* `LanglandsSatake.mono_localisationUnit_of_shriekPullback`
* `LanglandsSatake.nonempty_cutTarget_iso_sliceImage`
-/

universe w w' u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry DerivedGeometry TopologicalSpace
  DerivedCategory ClassicalLanglands ClassicalLanglands.ProperComparison SheafOfModules

noncomputable section

namespace LanglandsSatake

section Kernel

attribute [local instance] sectionsAlgebra stalkFunctionModule

/-- The unit of a functor preserving the monomorphism of its kernel vanishes on the kernel. -/
theorem app_kernel_eq_zero {C : Type*} [Category* C] [HasZeroMorphisms C] {L : C ⥤ C}
    (η : 𝟭 C ⟶ L) (K : C) [HasKernel (η.app K)] [Mono (L.map (kernel.ι (η.app K)))] :
    η.app (kernel (η.app K)) = 0 :=
  (cancel_mono (L.map (kernel.ι (η.app K)))).1
    (((η.naturality (kernel.ι (η.app K))).symm.trans (kernel.condition _)).trans zero_comp.symm)

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

/-- A module with vanishing unit has no localisation. -/
theorem isZero_localisation_of_app_eq_zero (s : Γ(X.left, ⊤))
    (Q : SheafOfModules.{u} (differentialOperatorSheaf X)) (hu : (localisationUnit s).app Q = 0) :
    IsZero ((localisation s).obj Q) := by
  refine (isZero_localisation_obj_iff s).2 fun x m => ?_
  refine exists_pow_smul_eq_zero_of_localisationUnit (K := Q) s (x := x) (m := m) ?_
  change (stalkAb (differentialOperatorSheaf X) x).map ((localisationUnit s).app Q) m = 0
  rw [hu, Functor.map_zero]
  rfl

/-- Germs killed in the localisation are torsion: the kernel of the unit has no localisation. -/
theorem isZero_localisation_kernel (s : Γ(X.left, ⊤))
    (K : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    IsZero ((localisation s).obj (kernel ((localisationUnit s).app K))) :=
  isZero_localisation_of_app_eq_zero s _ (app_kernel_eq_zero (localisationUnit s) K)

end Kernel

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {T₀ T : SmoothVariety k} (i : T₀ ⟶ T)
  [IsClosedImmersion (toSchemeHom i)] (s : Γ(T.obj.left, ⊤))
  (hs : toSchemeHom i ⁻¹ᵁ T.obj.left.basicOpen s = ⊥)
  (hscov : ∀ x : point ⟶ T, pointImage x ∉ T.obj.left.basicOpen s → ∃ x', x' ≫ i = x)

include I hs hscov in
/-- **A module whose fibre is a module in degree one injects into its localisation.** -/
theorem mono_localisationUnit_of_shriekPullback
    {K : SheafOfModules.{u} (differentialOperatorSheaf T.obj)} (hK : IsHolonomicDModule K)
    {N : SheafOfModules.{u} (differentialOperatorSheaf T₀.obj)}
    (e : (shriekPullback i.hom).obj ((singleFunctor _ 0).obj K) ≅
      (singleFunctor _ (1 : ℤ)).obj N) :
    letI := T.property.1
    Mono ((localisationUnit s).app K) := by
  have := T.property.1
  have := T₀.property.1
  have : IsClosedImmersion i.hom.left := ‹IsClosedImmersion (toSchemeHom i)›
  let O := I.operations
  let f := (localisationUnit s).app K
  let Q := kernel f
  have hQ : IsHolonomicDModule Q :=
    isHolonomicDModule_kernel _ hK (isHolonomicDModule_localisation_cutTarget s hK).1
  have hQ₀ : IsZeroOn Q (T.obj.left.basicOpen s) :=
    isZeroOn_basicOpen_of_isZero_localisation s (isZero_localisation_kernel s K)
  -- so its inclusion factors through `i_! i^!`, which is in degree one
  let Q₀ : Hol.{w} T := ⟨_, holonomicComplexes_single _ hQ⟩
  let K₀ : Hol.{w} T := ⟨_, holonomicComplexes_single _ hK⟩
  have hc := isSupportPart_counit O i hs hscov (fun M hM =>
    IsZero.of_full_of_faithful_of_isZero (holonomicComplexes T.obj).ι M
      (isZero_of_shriekPullback_at_points M.property fun x =>
        (holonomicComplexes (point (k := k)).obj).ι.map_isZero
          (X := (O.pull x).obj M) (hM x))) K₀
  let g : Q₀ ⟶ K₀ := ObjectProperty.homMk ((singleFunctor _ 0).map (kernel.ι f))
  have hv := (vanishesOn_single_iff I _ Q₀ hQ.1.1 (Iso.refl _)).2 hQ₀
  let eN : (singleFunctor _ (1 : ℤ)).obj N ≅ ((singleFunctor _ 0).obj N)⟦(-1 : ℤ)⟧ :=
    (((singleFunctors _).shiftIso (-1) 1 0 (by omega)).app N).symm
  obtain ⟨eP⟩ := nonempty_directImage_singleObj_iso i.hom N
  let X : Hol.{w} T := (O.pull i ⋙ O.bang i).obj K₀
  let b : X.obj ≅ ((singleFunctor _ 0).obj ((pushforwardDModule i.hom).obj N))⟦(-1 : ℤ)⟧ :=
    (holonomicComplexes T.obj).ι.mapIso
      ((O.bangIsoPush_of_isClosedImmersion i).some.app ((O.pull i).obj K₀)) ≪≫
      (directImage i.hom).mapIso (e ≪≫ eN) ≪≫
      ((directImage i.hom).commShiftIso (-1 : ℤ)).app _ ≪≫ (shiftFunctor _ (-1 : ℤ)).mapIso eP
  have : (((singleFunctor _ 0).obj ((pushforwardDModule i.hom).obj N))⟦(-1 : ℤ)⟧).IsGE 1 :=
    TStructure.t.isGE_shift _ 0 (-1) 1 (by omega)
  have : X.obj.IsGE 1 := TStructure.t.isGE_of_iso b.symm 1
  have : Q₀.obj.IsLE 0 := inferInstanceAs (((singleFunctor _ 0).obj Q).IsLE 0)
  have hX : ∀ l : Q₀ ⟶ X, l = 0 := fun l =>
    (holonomicComplexes T.obj).hom_ext (TStructure.t.zero l.hom 0 1 (by omega))
  let l : Q₀ ⟶ X := hc.lift hv g
  have hg' : g = 0 :=
    (hc.lift_comp hv g).symm.trans ((congrArg (· ≫ _) (hX l)).trans zero_comp)
  have hι : kernel.ι f = 0 := (singleFunctor _ 0).map_injective
    ((congrArg (fun a => a.hom) hg').trans ((singleFunctor _ 0).map_zero _ _).symm)
  exact Preadditive.mono_of_kernel_zero hι

include I hs hscov in
/-- **The cut of a module is the cut of the inverse image of its fibre.** -/
theorem nonempty_cutTarget_iso_sliceImage (p : T ⟶ T₀) (hip : i ≫ p = 𝟙 T₀)
    [SmoothOfRelativeDimension 1 (toSchemeHom p)]
    [HasExt.{w'} (SheafOfModules.{u} (differentialOperatorSheaf T.obj))]
    {K : SheafOfModules.{u} (differentialOperatorSheaf T.obj)} (hK : IsHolonomicDModule K)
    {θ : SheafOfModules.{u} (differentialOperatorSheaf T₀.obj)} (hθ : IsHolonomicDModule θ)
    (e : (shriekPullback i.hom).obj ((singleFunctor _ 0).obj K) ≅
      (singleFunctor _ (1 : ℤ)).obj θ) :
    letI := T.property.1
    Nonempty ((cutTarget s).obj K ≅ (sliceImage p.hom s).obj θ) := by
  have := T.property.1
  have := T₀.property.1
  have : SmoothOfRelativeDimension 1 p.hom.left :=
    ‹SmoothOfRelativeDimension 1 (toSchemeHom p)›
  have : Smooth p.hom.left := SmoothOfRelativeDimension.smooth 1 _
  have hP : IsHolonomicDModule ((modulePullback p.hom).obj θ) :=
    isHolonomicDModule_transferPullback p.hom hθ
  obtain ⟨e'⟩ := nonempty_holPull_section_iso I i p hip 1 (holonomicComplexes_single _ hθ)
  have := mono_localisationUnit_of_shriekPullback I i s hs hscov hK e
  have := mono_localisationUnit_of_shriekPullback I i s hs hscov hP e'
  obtain ⟨a⟩ := nonempty_cutTarget_iso_pushforward I i s hs hscov hK e
  obtain ⟨b⟩ := nonempty_cutTarget_iso_pushforward I i s hs hscov hP e'
  exact ⟨a ≪≫ b.symm⟩

end LanglandsSatake

end
