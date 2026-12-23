/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.SatakeWindows
import Canon.Lemmas.LanglandsSatake.Fibre.BottomBijective
import Canon.Lemmas.LanglandsSatake.Fibre.BottomInstance
import Canon.Lemmas.LanglandsSatake.Fibre.ChernCentral

/-!
# A map of the modules at the origin as a map of objects

Let a map `φ₀` from the module of an object on a bottom window to the image by a functor `ψ`,
isomorphic to the identity, of that of a second object, and an isomorphism `v` of the sources be
given.  Endomorphisms of functions act naturally and the lifts of level zero are fully faithful on
the modules of the levels, so from some level on one map of the objects carries the bottom classes
to those related to them by `φ₀` and `v`.

## Main results

* `LanglandsSatake.exists_gradedPre_eq_gradedPost`: endomorphisms of the functions act naturally.
* `LanglandsSatake.exists_hom_of_readings`: the map of the objects.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt smooth_latticeAmbient isProper_latticeAmbient
  smooth_graphAmbient

/-- **Endomorphisms of the functions act naturally on classes**: one of a module isomorphic to
`O` is an endomorphism of the target of the classes. -/
theorem exists_gradedPre_eq_gradedPost {k : Type u} [Field k]
    {Y : Over (Spec (CommRingCat.of k))}
    {Z M : SheafOfModules.{u} (differentialOperatorSheaf Y)} (e : Z ≅ structureModule Y)
    (v : Z ⟶ Z) :
    ∃ η : M ⟶ M, ∀ z : ∀ n, Ext Z M n, gradedPre v z = gradedPost z η := by
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf Y)
  obtain ⟨θ, hθ⟩ := exists_natTrans_app_structureModule (e.inv ≫ v ≫ e.hom)
  have h : θ.app Z ≫ e.hom = e.hom ≫ θ.app (structureModule Y) := (θ.naturality e.hom).symm
  rw [hθ, e.hom_inv_id_assoc, cancel_mono] at h
  refine ⟨θ.app M, fun z => ?_⟩
  have hz := gradedMap_naturality θ z
  rw [gradedMap_id, h] at hz
  exact hz.symm

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X}
  (θ : ∀ b, (supportedModules ρ b).ι ⋙ modulePullback (graphLattice ρ 0 b) ≅
    (supportedModules ρ b).ι ⋙ graphLift ρ 0 b)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))

/-- **The bottom classes follow the map of a member**, at the level it extends from. -/
theorem bottomClasses_map_of_compatibleFrom {A B : ρ.SatakeCategory P} (i : A ⟶ B)
    (f : StableSystem.compatibleFamilies k A.obj B.obj) (hfi : StableSystemCat.germ f = i.hom)
    {b : ℕ} (hf : StableSystem.CompatibleFrom A.obj B.obj b f.1)
    (hA : StableSystem.start A.obj ≤ b) (hB : StableSystem.start B.obj ≤ b)
    (hMA : supportedModules ρ b (StableSystem.obj A.obj b))
    (hMB : supportedModules ρ b (StableSystem.obj B.obj b))
    {Z : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))}
    (κ : Z ⟶ (modulePullback (graphLattice ρ 0 b)).obj (structureModule (ρ.latticeAmbient b k)))
    (x : (ρ.cohomology P γ).obj A) :
    gradedPost (bottomClasses ρ θ κ γ hγ A x) ((graphLift ρ 0 b).map (f.1 b)) =
      bottomClasses ρ θ κ γ hγ B (((ρ.cohomology P γ).map i).hom x) := by
  obtain ⟨x, rfl⟩ := (bijective_cohomologyLevel P ρ γ hγ A hA).2 x
  exact (congrArg (gradedPost · ((graphLift ρ 0 b).map (f.1 b)))
    (bottomClasses_cohomologyLevel ρ θ κ γ hγ A hA hMA x)).trans
      ((windowClasses_map ρ θ κ hMA hMB (f.1 b) x).symm.trans
        ((bottomClasses_cohomologyLevel ρ θ κ γ hγ B hB hMB _).symm.trans
          (congrArg (bottomClasses ρ θ κ γ hγ B)
            (cohomology_map_cohomologyLevel P ρ γ i f hfi hf hA hB x).symm)))

variable {A B : ρ.SatakeCategory P} {b : ℕ}

/-- The reading at one level at which both objects are Satake modules supported in its loops. -/
theorem exists_hom_of_readings_level (hA : StableSystem.start A.obj ≤ b)
    (hB : StableSystem.start B.obj ≤ b)
    (hMA : supportedModules ρ b (StableSystem.obj A.obj b))
    (hMB : supportedModules ρ b (StableSystem.obj B.obj b))
    {Z : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))}
    (κ : Z ⟶ (modulePullback (graphLattice ρ 0 b)).obj (structureModule (ρ.latticeAmbient b k)))
    [IsIso κ]
    (ψ : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b)) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b)))
    [ψ.Additive] [PreservesFiniteLimits ψ] [PreservesFiniteColimits ψ] (ι : ψ ≅ 𝟭 _)
    (φ₀ : windowObj ρ P A 0 b ⟶ ψ.obj (windowObj ρ P B 0 b)) (v : Z ⟶ ψ.obj Z) [IsIso v] :
    ∃ e : A ⟶ B, ∀ (x : (ρ.cohomology P γ).obj A) (y' : ∀ n, Ext Z (windowObj ρ P B 0 b) n),
      gradedPost (bottomClasses ρ θ κ γ hγ A x) φ₀ = gradedPre v (gradedMap ψ y') →
        bottomClasses ρ θ κ γ hγ B (((ρ.cohomology P γ).map e).hom x) = y' := by
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf (graphAmbient ρ 0 b))
  let v₁ : Z ⟶ Z := v ≫ ι.hom.app Z
  obtain ⟨η, hη⟩ := exists_gradedPre_eq_gradedPost (M := windowObj ρ P B 0 b)
    (asIso κ ≪≫ transferPullbackEvalIso (graphLattice ρ 0 b)) (inv v₁)
  obtain ⟨g, hg⟩ := (bijective_graphLift_zero_map ρ b hMA hMB).2
    (φ₀ ≫ ι.hom.app (windowObj ρ P B 0 b) ≫ η)
  obtain ⟨f, hf, hfc⟩ := StableSystemCat.exists_germ_extend (R := k) hA hB g
  refine ⟨ObjectProperty.homMk (StableSystemCat.germ f), fun x y' hy => ?_⟩
  refine (bottomClasses_map_of_compatibleFrom ρ θ γ hγ _ f rfl hfc hA hB hMA hMB κ x).symm.trans ?_
  have h : gradedPost (gradedMap ψ y') (ι.hom.app (windowObj ρ P B 0 b)) =
      gradedPre (ι.hom.app Z) y' := by
    rw [gradedMap_naturality ι.hom y', gradedMap_id]
  rw [hf, show (graphLift ρ 0 b).map g = _ from hg, ← gradedPost_gradedPost, hy,
    gradedPre_gradedPost, ← gradedPost_gradedPost, h, gradedPre_gradedPost, gradedPre_gradedPre, ← hη,
    gradedPre_gradedPre]
  rw [show (v ≫ ι.hom.app Z) ≫ inv v₁ = 𝟙 Z from IsIso.hom_inv_id v₁, gradedPre_id]

variable (A B)

/-- **A map at the origin is one of objects**: from some level on, the bottom classes related by
`φ₀` and `v` are those related by a map of objects. -/
theorem exists_hom_of_readings :
    ∃ n, ∀ b, n ≤ b →
      ∀ {Z : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))}
        (κ : Z ⟶ (modulePullback (graphLattice ρ 0 b)).obj
          (structureModule (ρ.latticeAmbient b k))) [IsIso κ]
        (ψ : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b)) ⥤
          SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b)))
        [ψ.Additive] [PreservesFiniteLimits ψ] [PreservesFiniteColimits ψ] (_ : ψ ≅ 𝟭 _)
        (φ₀ : windowObj ρ P A 0 b ⟶ ψ.obj (windowObj ρ P B 0 b)) (v : Z ⟶ ψ.obj Z) [IsIso v],
      ∃ e : A ⟶ B, ∀ (x : (ρ.cohomology P γ).obj A) (y' : ∀ n, Ext Z (windowObj ρ P B 0 b) n),
        gradedPost (bottomClasses ρ θ κ γ hγ A x) φ₀ = gradedPre v (gradedMap ψ y') →
          bottomClasses ρ θ κ γ hγ B (((ρ.cohomology P γ).map e).hom x) = y' := by
  obtain ⟨a, ha⟩ := A.property
  obtain ⟨c, hc⟩ := B.property
  exact ⟨a + c + StableSystem.start A.obj + StableSystem.start B.obj,
    fun b hb _ κ _ ψ _ _ _ ι φ₀ v _ => exists_hom_of_readings_level ρ θ γ hγ (by omega) (by omega)
      (supportedModules_of_isSatakeModule ρ (ha b (by omega)))
      (supportedModules_of_isSatakeModule ρ (hc b (by omega))) κ ψ ι φ₀ v⟩

end LanglandsSatake

end
