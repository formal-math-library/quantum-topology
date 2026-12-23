import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Pullback.ExtensionFamily
import Canon.Lemmas.DerivedGeometry.Postnikov.LevelHomology

/-!
# The degrees of an extension by a complex without differential

For a complex `H` without differential the split extension `A ⊕ (A ⊗ H_q)[q]` is a retract of
`A ⊕ (A ⊗ H)` and has its homology in degree `q`, and for `q = 0` its `H₀`.

## Main definitions and results

* `LanglandsSpectral.degreeIncl`, `LanglandsSpectral.degreeProj`: the retract.
* `LanglandsSpectral.degreeIncl_natural`: naturality in the map of algebras.
* `LanglandsSpectral.bijective_homologyModuleMap_degreeIncl`,
  `LanglandsSpectral.bijective_homologyZeroMap_degreeIncl`: the homology.
-/

universe u

open CategoryTheory Limits TrivSqZeroExt CommDGAlgCat DerivedGeometry

noncomputable section

namespace LanglandsSpectral

open ComplexTotal (component)

section Retract

variable {k : Type u} [CommRing k] {P Q : CommDGAlgCat.{u} k} (i : P ⟶ Q) (r : Q ⟶ P)

/-- A retract that is everything in a degree has the homology of that degree. -/
theorem bijective_homologyModuleMap_of_retract (n : ℤ)
    (hri : ∀ x, r.hom.toAlgHom (i.hom.toAlgHom x) = x)
    (hir : ∀ x ∈ Q.obj.deg n, i.hom.toAlgHom (r.hom.toAlgHom x) = x) :
    Function.Bijective (homologyModuleMap i n) := by
  refine ⟨Function.LeftInverse.injective (g := homologyModuleMap r n) fun x => ?_, fun y => ?_⟩
  · obtain ⟨z, rfl⟩ := toHomologyModule_surjective n x
    rw [homologyModuleMap_toHomologyModule, homologyModuleMap_toHomologyModule]
    exact congrArg (toHomologyModule P n) (Subtype.ext (hri z.1))
  · obtain ⟨z, rfl⟩ := toHomologyModule_surjective n y
    refine ⟨toHomologyModule P n ⟨r.hom.toAlgHom z.1, map_mem_cycles r z.2⟩, ?_⟩
    rw [homologyModuleMap_toHomologyModule]
    exact congrArg (toHomologyModule Q n) (Subtype.ext (hir z.1 z.2.1))

/-- A retract that is everything in degree zero has the same `H₀`. -/
theorem bijective_homologyZeroMap_of_retract (hri : ∀ x, r.hom.toAlgHom (i.hom.toAlgHom x) = x)
    (hir : ∀ x ∈ Q.obj.deg 0, i.hom.toAlgHom (r.hom.toAlgHom x) = x) :
    Function.Bijective (homologyZeroMap i) :=
  (Function.Bijective.of_comp_iff _ (zeroDegreeClass_bijective (A := P))).1
    ((zeroDegreeClass_bijective (A := Q)).comp
      (bijective_homologyModuleMap_of_retract i r 0 hri hir))

end Retract

variable {k : Type u} [CommRing k] {K : Type u} [CommRing K] [Algebra k K] {A : Type u}
  [CommRing A] [Algebra k A] {φ : K →ₐ[k] A} {H : ChainComplex (ModuleCat.{u} K) ℕ}
  (hH : ∀ i j, H.d i j = 0) (q : ℕ)

include hH in
/-- Extended complexes without differential have none. -/
theorem complexTotal_d_eq_zero (x : ComplexTotal (extendedComplex φ H)) :
    ComplexTotal.d (extendedComplex φ H) x = 0 :=
  ComplexTotal.ext fun n => by
    rw [ComplexTotal.component_d, map_zero]
    show ExtendedModule.mapLinear φ (H.d (n + 1) n).hom _ = 0
    rw [hH]
    exact ExtendedModule.mapLinear_zero φ _

variable (φ) in
/-- The inclusion of a degree, as a linear map. -/
abbrev degreeOf : ExtendedModule φ (H.X q) →ₗ[A] ComplexTotal (extendedComplex φ H) :=
  ComplexTotal.of (C := extendedComplex φ H) q

variable (φ) in
/-- The value in a degree, as a linear map. -/
abbrev degreeComponent : ComplexTotal (extendedComplex φ H) →ₗ[A] ExtendedModule φ (H.X q) :=
  component (C := extendedComplex φ H) q

variable (φ) in
/-- The inclusion of a degree, on elements. -/
def degreeInclAlgHom : TrivSqZeroExt A (ExtendedModule φ (H.X q)) →ₐ[k]
    TrivSqZeroExt A (ComplexTotal (extendedComplex φ H)) :=
  (TrivSqZeroExt.map (degreeOf φ q)).restrictScalars k

variable (φ) in
/-- The projection to a degree, on elements. -/
def degreeProjAlgHom : TrivSqZeroExt A (ComplexTotal (extendedComplex φ H)) →ₐ[k]
    TrivSqZeroExt A (ExtendedModule φ (H.X q)) :=
  (TrivSqZeroExt.map (degreeComponent φ q)).restrictScalars k

/-- The first coefficient of an inclusion. -/
theorem fst_degreeInclAlgHom (x : TrivSqZeroExt A (ExtendedModule φ (H.X q))) :
    (degreeInclAlgHom φ q x).fst = x.fst :=
  fst_map _ x

/-- The second coefficient of an inclusion. -/
theorem snd_degreeInclAlgHom (x : TrivSqZeroExt A (ExtendedModule φ (H.X q))) :
    (degreeInclAlgHom φ q x).snd = ComplexTotal.of q x.snd :=
  snd_map _ x

/-- The first coefficient of a projection. -/
theorem fst_degreeProjAlgHom (x : TrivSqZeroExt A (ComplexTotal (extendedComplex φ H))) :
    (degreeProjAlgHom φ q x).fst = x.fst :=
  fst_map _ x

/-- The second coefficient of a projection. -/
theorem snd_degreeProjAlgHom (x : TrivSqZeroExt A (ComplexTotal (extendedComplex φ H))) :
    (degreeProjAlgHom φ q x).snd = component q x.snd :=
  snd_map _ x

variable (φ) in
/-- The inclusion of a degree. -/
def degreeIncl :
    squareZeroShift k A (ExtendedModule φ (H.X q)) q ⟶ complexExtension k (extendedComplex φ H) :=
  ObjectProperty.homMk
    { toAlgHom := degreeInclAlgHom φ q
      map_mem := fun {_ x} hx => ⟨fun h => (fst_degreeInclAlgHom q x).trans (hx.1 h),
        fun i h => (congrArg (component i) (snd_degreeInclAlgHom q x)).trans (by
          by_cases e : q = i
          · subst e
            exact (ComplexTotal.component_of q _).trans (hx.2 (Ne.symm h))
          · exact ComplexTotal.component_of_ne e _)⟩
      map_d := fun x => by
        show degreeInclAlgHom φ q 0 = inr (ComplexTotal.d _ (degreeInclAlgHom φ q x).snd)
        rw [map_zero, complexTotal_d_eq_zero hH, inr_zero] }

variable (φ) in
/-- The projection to a degree. -/
def degreeProj :
    complexExtension k (extendedComplex φ H) ⟶ squareZeroShift k A (ExtendedModule φ (H.X q)) q :=
  ObjectProperty.homMk
    { toAlgHom := degreeProjAlgHom φ q
      map_mem := fun {_ x} hx => ⟨fun h => (fst_degreeProjAlgHom q x).trans (hx.1 h), fun h =>
        (snd_degreeProjAlgHom q x).trans (hx.2 q fun e => h e.symm)⟩
      map_d := fun _ =>
        (congrArg (degreeProjAlgHom φ q) ((congrArg inr (complexTotal_d_eq_zero hH _)).trans
          (inr_zero A))).trans (map_zero _) }

/-- The projection retracts the inclusion. -/
theorem degreeProj_degreeIncl (x : TrivSqZeroExt A (ExtendedModule φ (H.X q))) :
    degreeProjAlgHom φ q (degreeInclAlgHom φ q x) = x :=
  TrivSqZeroExt.ext ((fst_degreeProjAlgHom q _).trans (fst_degreeInclAlgHom q x))
    ((snd_degreeProjAlgHom q _).trans ((congrArg (component q) (snd_degreeInclAlgHom q x)).trans
      (ComplexTotal.component_of q _)))

/-- In degree `q` the projection is injective. -/
theorem degreeProj_degreeIncl_of_mem (x : TrivSqZeroExt A (ComplexTotal (extendedComplex φ H)))
    (hx : x ∈ complexDeg k (extendedComplex φ H) q) :
    degreeInclAlgHom φ q (degreeProjAlgHom φ q x) = x :=
  TrivSqZeroExt.ext ((fst_degreeInclAlgHom q _).trans (fst_degreeProjAlgHom q x))
    (ComplexTotal.ext fun i => by
      rw [snd_degreeInclAlgHom, snd_degreeProjAlgHom]
      by_cases e : q = i
      · subst e
        exact ComplexTotal.component_of q _
      · exact (ComplexTotal.component_of_ne e _).trans
          (hx.2 i fun h => e (Int.natCast_inj.1 h).symm).symm)

/-- The inclusions are natural in the map of algebras. -/
theorem degreeIncl_natural {B : Type u} [CommRing B] [Algebra k B] {φ' : K →ₐ[k] B}
    (g : A →ₐ[k] B) (h : g.comp φ = φ') :
    shiftNat g (ExtendedModule.map (N := H.X q) g h) (ExtendedModule.map_smul g h) q ≫
        degreeIncl φ' hH q = degreeIncl φ hH q ≫ extendedMap g h H :=
  hom_ext_apply fun (z : TrivSqZeroExt A (ExtendedModule φ (H.X q))) => by
    let f : ∀ n, (extendedComplex φ H).X n →+ (extendedComplex φ' H).X n :=
      fun _ => ExtendedModule.map g h
    let hf : ∀ n t y, f n (t • y) = g t • f n y := fun _ t y => ExtendedModule.map_smul g h t y
    show degreeInclAlgHom φ' q (extensionMap g (ExtendedModule.map g h)
        (ExtendedModule.map_smul g h) z) = complexAlgHom g f hf (degreeInclAlgHom φ q z)
    refine TrivSqZeroExt.ext ?_ ?_
    · exact (fst_degreeInclAlgHom q _).trans ((fst_extensionMap g _ _ z).trans
        ((congrArg g (fst_degreeInclAlgHom q z)).symm.trans (fst_complexAlgHom g f hf _).symm))
    · exact (snd_degreeInclAlgHom q _).trans ((congrArg _ (snd_extensionMap g _ _ z)).trans
        (((congrArg (totalMap f) (snd_degreeInclAlgHom q z)).trans
          (totalMap_of f q z.snd)).symm.trans (snd_complexAlgHom g f hf _).symm))

/-- **The inclusion is bijective on homology in its degree.** -/
theorem bijective_homologyModuleMap_degreeIncl :
    Function.Bijective (homologyModuleMap (degreeIncl φ hH q) q) :=
  bijective_homologyModuleMap_of_retract (degreeIncl φ hH q) (degreeProj φ hH q) q
    (degreeProj_degreeIncl q) (degreeProj_degreeIncl_of_mem q)

/-- **The inclusion of degree zero is bijective on `H₀`.** -/
theorem bijective_homologyZeroMap_degreeIncl :
    Function.Bijective (homologyZeroMap (degreeIncl φ hH 0)) :=
  bijective_homologyZeroMap_of_retract (degreeIncl φ hH 0) (degreeProj φ hH 0)
    (degreeProj_degreeIncl 0) (degreeProj_degreeIncl_of_mem 0)

end LanglandsSpectral

end
