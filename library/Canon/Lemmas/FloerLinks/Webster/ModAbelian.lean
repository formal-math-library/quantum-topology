/-
The abelian category of finite-dimensional graded modules over a block.
-/
import Canon.FoamCategories.Webster.DerivedCategory
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The abelian category of finite-dimensional graded modules over a block

Finite-dimensional graded modules are closed under subobjects, quotients and finite products, so
`Mod C Q D ls ν` is abelian, by the instance of Mathlib. Forgetting the gradings is exact and
reflects isomorphisms, so the quasi-isomorphisms of `C↑` are those of complexes in `Mod`, and
homotopic maps of `C↑` become equal in the derived category, as cylinders stay in `C↑`.

## Main results

* `FloerLinks.Webster.scaledQuasiIso_iff`: quasi-isomorphisms of `C↑` are those in `Mod`.
* `FloerLinks.Webster.Q_map_eq_of_homotopy`: homotopic maps agree in the derived category.
-/

universe u v w

open CategoryTheory Limits

namespace FloerLinks.Webster

section Finite

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A] {σ : Type w} [SetLike σ A]
  [AddSubgroupClass σ A] {𝒜 : ℤ → σ} [GradedRing 𝒜]

open GradedModuleCatB

/-- A linear map of graded modules, over the field. -/
noncomputable def restrictHom {X Y : GradedModuleCatB 𝒜} (f : X ⟶ Y) :
    RestrictScalars k A X →ₗ[k] RestrictScalars k A Y where
  toFun x := (RestrictScalars.addEquiv k A Y).symm (f.1 (RestrictScalars.addEquiv k A X x))
  map_add' x y := by simp
  map_smul' r x := by
    simp [RestrictScalars.smul_def]

/-- Submodules of finite-dimensional modules are finite-dimensional. -/
theorem isFiniteDimensional_of_mono {X Y : GradedModuleCatB 𝒜} (f : X ⟶ Y) [Mono f]
    (hY : isFiniteDimensional k 𝒜 Y) : isFiniteDimensional k 𝒜 X :=
  haveI : Module.Finite k (RestrictScalars k A Y) := hY
  haveI : IsNoetherian k (RestrictScalars k A Y) := by
    let e : Module k Y := Module.compHom Y (algebraMap k A)
    have : Module.Finite k Y := hY
    exact (isNoetherian_of_isNoetherianRing_of_finite k Y :)
  Module.Finite.of_injective (restrictHom f) (by
    intro x y h
    exact injective_of_mono f h)

/-- Quotients of finite-dimensional modules are finite-dimensional. -/
theorem isFiniteDimensional_of_epi {X Y : GradedModuleCatB 𝒜} (f : X ⟶ Y) [Epi f]
    (hX : isFiniteDimensional k 𝒜 X) : isFiniteDimensional k 𝒜 Y :=
  haveI : Module.Finite k (RestrictScalars k A X) := hX
  Module.Finite.of_surjective (restrictHom f) (surjective_of_epi_hom f)

instance : (isFiniteDimensional k 𝒜).IsClosedUnderSubobjects where
  prop_of_mono f _ hY := isFiniteDimensional_of_mono f hY

instance : (isFiniteDimensional k 𝒜).IsClosedUnderQuotients where
  prop_of_epi f _ hX := isFiniteDimensional_of_epi f hX

instance : (isFiniteDimensional k 𝒜).ContainsZero where
  exists_zero := ⟨zeroObj 𝒜,
    isZero_zeroObj, by
      have : Finite (RestrictScalars k A (zeroObj 𝒜)) := (inferInstance : Finite PUnit.{u + 1})
      exact Module.Finite.of_finite⟩

instance : (isFiniteDimensional k 𝒜).IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    let M := p.diag.obj ⟨WalkingPair.left⟩
    let N := p.diag.obj ⟨WalkingPair.right⟩
    have : Module.Finite k (RestrictScalars k A M) := p.prop_diag_obj _
    have : Module.Finite k (RestrictScalars k A N) := p.prop_diag_obj _
    have hfin : isFiniteDimensional k 𝒜 (M.prod N) :=
      Module.Finite.of_surjective
        ({ toFun := fun x => (show M.carrier × N.carrier from (x.1, x.2))
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } :
          RestrictScalars k A M × RestrictScalars k A N →ₗ[k]
            RestrictScalars k A (M.prod N))
        fun x => ⟨x, rfl⟩
    exact (isFiniteDimensional k 𝒜).prop_of_iso
      ((prodBiconeIsBilimit M N).isLimit.conePointUniqueUpToIso
        ((IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).symm p.isLimit)) hfin

instance : (isFiniteDimensional k 𝒜).IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

end Finite

open KLR KLR.CupCap QuantumGroup FoamCat.Webster

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ)
  [Fact (IsParameterPolynomials C Q)] {l : ℕ} (ls : Fin l → I → ℕ) (ν : Multiset I)

/-- Forgetting the gradings is exact. -/
theorem preservesHomology_forget :
    (TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls
      ν).PreservesHomology := by
  refine ((Functor.exact_tfae _).out 1 2).1 fun S hS => ?_
  let P := TensorProductAlgebra.finiteModules (form C D) (symmetrizer C D) Q ls ν
  have hk := fun {X Y : P.FullSubcategory} (f : X ⟶ Y) => P.preservesKernels_ι f
  have hc := fun {X Y : P.FullSubcategory} (f : X ⟶ Y) => P.preservesCokernels_ι f
  have : P.ι.PreservesHomology := ⟨fun {X Y} f => hk f, fun {X Y} f => hc f⟩
  have hι : (S.map P.ι).Exact := hS.map _
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  intro y
  refine ⟨fun hy => ?_, fun ⟨x, hx⟩ => ?_⟩
  · let g := (S.map P.ι).g
    obtain ⟨T, π, _, x, hx⟩ := hι.exact_up_to_refinements (GradedModuleCatB.kernelι g)
      (GradedModuleCatB.kernelι_comp g)
    obtain ⟨t, ht⟩ := GradedModuleCatB.surjective_of_epi_hom π ⟨y, hy⟩
    refine ⟨x.1 t, ?_⟩
    have h : (GradedModuleCatB.kernelι g).1 (π.1 t) = (S.map P.ι).f.1 (x.1 t) :=
      congrArg (fun j : T ⟶ _ => j.1 t) hx
    rw [ht] at h
    exact h.symm
  · subst hx
    exact congrArg (fun j : S.X₁ ⟶ S.X₃ => j.hom.1 x) S.zero

instance : (TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν).Faithful where
  map_injective h := ObjectProperty.hom_ext _ (Subtype.ext (congrArg ModuleCat.Hom.hom h))

/-- A quasi-isomorphism of `C↑` is one of complexes of finite-dimensional graded modules. -/
theorem scaledQuasiIso_iff {K L : Cplx C Q D ls ν} (f : K ⟶ L) :
    scaledQuasiIso C Q D ls ν f ↔ QuasiIso f.hom := by
  have := preservesHomology_forget C Q D ls ν
  exact HomologicalComplex.quasiIso_map_iff_of_preservesHomology f.hom _

/-- A module that is a sum of retracts of two modules vanishes in the degrees where both do. -/
theorem deg_eq_bot_of_total {X Y Z : Mod C Q D ls ν} (a : X ⟶ Y) (a' : Y ⟶ X) (b : X ⟶ Z)
    (b' : Z ⟶ X) (h : a ≫ a' + b ≫ b' = 𝟙 X) {j : ℤ} (hY : Y.obj.deg j = ⊥)
    (hZ : Z.obj.deg j = ⊥) : X.obj.deg j = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => ?_
  have h1 : a.hom.1 x = 0 := by
    have h := a.hom.2 j x hx
    rwa [hY, AddSubgroup.mem_bot] at h
  have h2 : b.hom.1 x = 0 := by
    have h := b.hom.2 j x hx
    rwa [hZ, AddSubgroup.mem_bot] at h
  have h3 : a'.hom.1 (a.hom.1 x) + b'.hom.1 (b.hom.1 x) = x :=
    congrArg (fun f : X ⟶ X => f.hom.1 x) h
  rw [← h3, h1, h2, map_zero, map_zero, add_zero]

/-- The biproduct of two complexes of `C↑` lies in `C↑`. -/
theorem scaledComplexes_biprod (K L : Cplx C Q D ls ν) :
    scaledComplexes C Q D ls ν (K.obj ⊞ L.obj) := by
  obtain ⟨M, N, hK⟩ := K.property
  obtain ⟨M', N', hL⟩ := L.property
  refine ⟨min M M', max N N', fun i j hij => ?_⟩
  refine deg_eq_bot_of_total C Q D ls ν ((biprod.fst : K.obj ⊞ L.obj ⟶ K.obj).f i)
    ((biprod.inl : K.obj ⟶ K.obj ⊞ L.obj).f i) ((biprod.snd : K.obj ⊞ L.obj ⟶ L.obj).f i)
    ((biprod.inr : L.obj ⟶ K.obj ⊞ L.obj).f i) ?_ (hK i j (by omega)) (hL i j (by omega))
  exact HomologicalComplex.congr_hom (biprod.total (X := K.obj) (Y := L.obj)) i

/-- Homotopic maps of `C↑` become equal in the derived category: cylinders stay in `C↑`. -/
theorem Q_map_eq_of_homotopy {K L : Cplx C Q D ls ν} (f g : K ⟶ L)
    (h : Homotopy f.hom g.hom) :
    (scaledQuasiIso C Q D ls ν).Q.map f = (scaledQuasiIso C Q D ls ν).Q.map g := by
  let B : Cplx C Q D ls ν := ⟨K.obj ⊞ K.obj, scaledComplexes_biprod C Q D ls ν K K⟩
  let Y : Cplx C Q D ls ν := ⟨K.obj.cylinder, scaledComplexes_mappingCone C Q D
    (ObjectProperty.homMk (biprod.lift (𝟙 K.obj) (-𝟙 K.obj)) : K ⟶ B)⟩
  let p : Y ⟶ K := ObjectProperty.homMk (HomologicalComplex.cylinder.π K.obj)
  let d : Y ⟶ L := ObjectProperty.homMk (HomologicalComplex.cylinder.desc f.hom g.hom h)
  let a : K ⟶ Y := ObjectProperty.homMk (HomologicalComplex.cylinder.ι₀ K.obj)
  let b : K ⟶ Y := ObjectProperty.homMk (HomologicalComplex.cylinder.ι₁ K.obj)
  have hp : scaledQuasiIso C Q D ls ν p := (scaledQuasiIso_iff C Q D ls ν p).2
    (homotopyEquivalences_le_quasiIso _ _ _ ⟨HomologicalComplex.cylinder.homotopyEquiv K.obj
      (fun j => ⟨j - 1, by simp⟩), rfl⟩)
  have : IsIso ((scaledQuasiIso C Q D ls ν).Q.map p) :=
    Localization.inverts _ (scaledQuasiIso C Q D ls ν) _ hp
  have hab : (scaledQuasiIso C Q D ls ν).Q.map a = (scaledQuasiIso C Q D ls ν).Q.map b := by
    rw [← cancel_mono ((scaledQuasiIso C Q D ls ν).Q.map p), ← Functor.map_comp,
      ← Functor.map_comp]
    exact congrArg _ (ObjectProperty.hom_ext _ (by simp [a, b, p]))
  rw [show f = a ≫ d from ObjectProperty.hom_ext _ (by simp [a, d]),
    show g = b ≫ d from ObjectProperty.hom_ext _ (by simp [b, d]),
    Functor.map_comp, Functor.map_comp, hab]

end FloerLinks.Webster
