/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Exact.SupportedPullback
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyLiftFibre
import Canon.Lemmas.LanglandsSatake.Fibre.SliceComparison
import Canon.Lemmas.LanglandsSatake.Level.Spreading

/-!
# The cut of the lift in a family at the origin

Over parameters of dimension one, where `h = tᴺ` and `f = tᵃ` at the zero of a function `s`, the cut
of `L_S A` at `s` is the direct image of the fibre of the lift to graphs of the direct image of
`A` along the inclusion of the ambients.

## Main results

* `LanglandsSatake.isHolonomicDModule_familyLift`
* `LanglandsSatake.nonempty_cutTarget_familyLift_iso`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison DerivedCategory LanglandsStatement Polynomial

namespace LanglandsSatake

variable {k H R : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) [CommRing R] [Algebra k R] [Algebra.Smooth k R]

attribute [local instance] smooth_graphAmbient_baseOver smooth_latticeAmbient_baseOver
  quasiCompact_graphAmbient_baseOver MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt

/-- Cohomology of sections with supports of the extraordinary inverse image of a direct image of an
inverse image is holonomic: the spaces and maps given as ones over the field. -/
theorem isHolonomicDModule_supportedPush
    [∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T))]
    (P : HolonomicPreservation.{u + 1} k) {Z W W' V : SmoothVariety k}
    {Xz Xw Xw' Xv : Over (Spec (CommRingCat.of k))} [Smooth Xz.hom] [Smooth Xw.hom] [Smooth Xw'.hom]
    [Smooth Xv.hom] [QuasiCompact Xz.hom] (h₁ : Z.obj = Xz) (h₂ : W.obj = Xw) (h₃ : W'.obj = Xw')
    (h₄ : V.obj = Xv) {f : Xz ⟶ Xw} {g : Xw' ⟶ Xw} {r : Xw' ⟶ Xv} (q : Z ⟶ W) (e : W' ⟶ W)
    (p : W' ⟶ V) (eq' : q.hom ≍ f) (ee : e.hom ≍ g) (ep : p.hom ≍ r)
    [IsClosedImmersion (toSchemeHom e)] [Smooth (toSchemeHom p)] (E : Closeds Xz.left)
    {A : SheafOfModules.{u} (differentialOperatorSheaf Xv)} (hA : IsHolonomicDModule A) (n : ℤ) :
    IsHolonomicDModule ((homologyFunctor _ n).obj ((derivedSupportedSections E _).obj
      ((shriekPullback f).obj ((singleFunctor _ 0).obj
        ((pushforwardDModule g).obj ((modulePullback r).obj A)))))) := by
  subst h₁ h₂ h₃ h₄
  cases eq'
  cases ee
  cases ep
  have : Smooth p.hom.left := ‹Smooth (toSchemeHom p)›
  exact (holonomicComplexes_derivedSupportedSections (Z := Z) E ((P.holPull q).obj
    ⟨_, holonomicComplexes_single W.obj (isHolonomicDModule_pushforward e
      (isHolonomicDModule_transferPullback p.hom hA))⟩).property).2 n

/-- The cut of a module is the slice of a module that is its fibre: the spaces and maps given as
ones over the field. -/
theorem nonempty_cutTarget_iso_sliceImage_fibre
    [∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf T))]
    {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {Z Z₀ : SmoothVariety k}
    {Xz Xz₀ : Over (Spec (CommRingCat.of k))} [Smooth Xz.hom] [Smooth Xz₀.hom]
    [QuasiCompact Xz₀.hom]
    [HasExt.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Z.obj))]
    (h₁ : Z.obj = Xz) (h₂ : Z₀.obj = Xz₀) {iz : Xz₀ ⟶ Xz} {r : Xz ⟶ Xz₀} (i : Z₀ ⟶ Z)
    (p : Z ⟶ Z₀) (ei : i.hom ≍ iz) (ep : p.hom ≍ r) [IsClosedImmersion (toSchemeHom i)]
    [SmoothOfRelativeDimension 1 (toSchemeHom p)] (hip : i ≫ p = 𝟙 Z₀) (s : Γ(Xz.left, ⊤))
    (hs : iz.left ⁻¹ᵁ Xz.left.basicOpen s = ⊥)
    (hscov : ∀ (t : Γ(Z.obj.left, ⊤)), t ≍ s → ∀ x : point ⟶ Z,
      pointImage x ∉ Z.obj.left.basicOpen t → ∃ x', x' ≫ i = x)
    {K : SheafOfModules.{u} (differentialOperatorSheaf Xz)} (hK : IsHolonomicDModule K)
    {θ : SheafOfModules.{u} (differentialOperatorSheaf Xz₀)}
    (e : (shriekPullback iz).obj ((singleFunctor _ 0).obj K) ≅ (singleFunctor _ (1 : ℤ)).obj θ) :
    Nonempty ((cutTarget s).obj K ≅ (sliceImage r s).obj θ) := by
  subst h₁ h₂
  cases ei
  cases ep
  have hθ : IsHolonomicDModule θ :=
    ObjectProperty.prop_of_iso IsHolonomicDModule
      ((homologyFunctor _ (1 : ℤ)).mapIso e ≪≫
        (singleFunctorCompHomologyFunctorIso _ (1 : ℤ)).app _)
      (((P.holPull i).obj ⟨_, holonomicComplexes_single _ hK⟩).property.2 1)
  exact nonempty_cutTarget_iso_sliceImage I i s hs (hscov s HEq.rfl) p hip hK hθ e

variable {N a B : ℕ} (h f : R[X]) (hh : h.Monic) (hhN : h.natDegree = N) (hf : f.Monic)
  (hfa : f.natDegree = a) (hB : N + a = B)

/-- The lift in a family of a holonomic module is holonomic. -/
theorem isHolonomicDModule_familyLift (E : Closeds (graphAmbient ρ a B ⨯ baseOver k R).left)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : IsHolonomicDModule A) :
    IsHolonomicDModule ((familyLift ρ h f hh hhN hf hfa hB E).obj A) := by
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  have hP : HolonomicPreservation.{u + 1} k := holonomicPreservation
  let S := parameterVariety k R
  have : Smooth (toSchemeHom (prodVarietyFst (ambientVariety ρ N) S)) :=
    MorphismProperty.of_isPullback (isPullback_prodVariety (ambientVariety ρ N) S).flip S.property.1
  rw [familyLift_obj_eq_homology]
  exact isHolonomicDModule_supportedPush hP (Z := prodVariety (graphVariety ρ a B) S)
    (W := prodVariety (ambientVariety ρ B) S) (W' := prodVariety (ambientVariety ρ N) S)
    (V := ambientVariety ρ N) (Xz := graphAmbient ρ a B ⨯ baseOver k R)
    (Xw := ρ.latticeAmbient B k ⨯ baseOver k R) (Xw' := ρ.latticeAmbient N k ⨯ baseOver k R)
    (Xv := ρ.latticeAmbient N k) rfl rfl rfl rfl
    (ObjectProperty.homMk (familyLattice ρ B f hf hfa)) (familyInclusionMap ρ hf hfa hB h hh hhN)
    (prodVarietyFst (ambientVariety ρ N) S) HEq.rfl HEq.rfl HEq.rfl E hA _

variable (φ : R →ₐ[k] k) (eh : h.map φ.toRingHom = X ^ N) (ef : f.map φ.toRingHom = X ^ a)
  (hd : SmoothOfRelativeDimension 1 (baseOver k R).hom)
  (E : Closeds (graphAmbient ρ a (N + a) ⨯ baseOver k R).left)
  (hE : ∀ x, x ∈ graphLocus ρ a (N + a) ↔ (rationalSlice φ _).left x ∈ E)
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
  (hA : IsHolonomicDModule A)
  (hC : letI : ∀ T : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
      fun _ => HasDerivedCategory.standard _
    ∀ m, m ≠ -(jetsDimension k H (2 * a) : ℤ) → IsZero ((homologyFunctor _ m).obj
      ((derivedSupportedSections E _).obj ((shriekPullback (familyLattice ρ (N + a) f hf hfa)).obj
        ((singleFunctor _ 0).obj ((pushforwardDModule (familyInclusion ρ rfl h f hh hhN hf hfa)).obj
          ((modulePullback (prod.fst : ρ.latticeAmbient N k ⨯ baseOver k R ⟶ _)).obj A)))))))
  (hC₀ : letI : ∀ T : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
      fun _ => HasDerivedCategory.standard _
    ∀ m, m ≠ -(jetsDimension k H (2 * a) : ℤ) → IsZero ((homologyFunctor _ m).obj
      ((derivedSupportedSections (graphLocus ρ a (N + a)) _).obj
        ((shriekPullback (graphLattice ρ a (N + a))).obj ((singleFunctor _ 0).obj
          ((pushforwardDModule (windowLevelHom ρ N a)).obj A))))))
  (s : Γ((graphAmbient ρ a (N + a) ⨯ baseOver k R).left, ⊤))
  (hs : (rationalSlice φ (graphAmbient ρ a (N + a))).left ⁻¹ᵁ
    (graphAmbient ρ a (N + a) ⨯ baseOver k R).left.basicOpen s = ⊥)
  (hscov : ∀ x : point ⟶ prodVariety (graphVariety ρ a (N + a)) (parameterVariety k R),
    pointImage x ∉ (graphAmbient ρ a (N + a) ⨯ baseOver k R).left.basicOpen s →
      ∃ x', x' ≫ (ObjectProperty.homMk (rationalSlice φ (graphAmbient ρ a (N + a))) :
        graphVariety ρ a (N + a) ⟶ prodVariety (graphVariety ρ a (N + a)) (parameterVariety k R)) =
          x)

include eh ef hd hE hA hC hC₀ hs hscov in
/-- **The cut of `L_S A` at the origin** is the direct image of the fibre of the lift to graphs. -/
theorem nonempty_cutTarget_familyLift_iso :
    haveI := smooth_graphAmbient ρ a (N + a)
    Nonempty ((cutTarget s).obj ((familyLift ρ h f hh hhN hf hfa rfl E).obj A) ≅
      (sliceImage (prod.fst : graphAmbient ρ a (N + a) ⨯ baseOver k R ⟶ _) s).obj
        ((graphLift ρ a (N + a)).obj ((pushforwardDModule (windowLevelHom ρ N a)).obj A))) := by
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  obtain ⟨I⟩ := nonempty_holonomicInputs (holonomicPreservation.{u + 1} (k := k))
  obtain ⟨e⟩ := nonempty_shriekPullback_familyLift_iso ρ h f hh hhN hf hfa φ eh ef hd E hE hA hC hC₀
  let S := parameterVariety k R
  let Z := graphVariety ρ a (N + a)
  let i : Z ⟶ prodVariety Z S := ObjectProperty.homMk (rationalSlice φ _)
  have : IsClosedImmersion (toSchemeHom i) := isClosedImmersion_rationalSlice φ _
  have : SmoothOfRelativeDimension 1 (toSchemeHom (prodVarietyFst Z S)) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback
      (isPullback_prodVariety Z S).flip hd
  exact nonempty_cutTarget_iso_sliceImage_fibre I (Z := prodVariety Z S) (Z₀ := Z)
    (Xz := graphAmbient ρ a (N + a) ⨯ baseOver k R) (Xz₀ := graphAmbient ρ a (N + a)) rfl rfl i
    (prodVarietyFst Z S) HEq.rfl HEq.rfl (ObjectProperty.hom_ext _ (prod.lift_fst _ _)) s hs
    (fun t ht => by cases ht; exact hscov)
    (isHolonomicDModule_familyLift ρ h f hh hhN hf hfa rfl E hA) e

end LanglandsSatake

end
