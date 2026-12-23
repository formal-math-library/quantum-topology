/-
The cohomology of a projective variety as that of the forms on the levels of a hypercovering.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Agreement
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hodge.Extension
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hodge.Functorial

/-!
# The classes of a projective variety as forms

The cohomology of a projective variety `Z` maps to that of the forms on the levels of a
semi-simplicial smooth projective variety `X` over `Z`.  The map is natural in `X`, and bijective if
`X` is a hypercovering of `Z`.

## Main definitions

* `FurtherNotions.WeightFiltration.formsEquiv X i`: the theorem of de Rham for the levels of `X`.
* `FurtherNotions.WeightFiltration.complexFormsMap X i`: the map on the complexified cohomology of `Z`.

## Main results

* `FurtherNotions.WeightFiltration.formMap_complexFormsMap`: naturality.
* `FurtherNotions.WeightFiltration.complexFormsMap_bijective`
* `FurtherNotions.WeightFiltration.complexFormsMap_mem_vanishing_iff`: the classes of weight at most `k`
  are those that vanish on the first `i - k` levels.
-/

open AlgebraicTopology Module Module.Grassmannian
open scoped TensorProduct

noncomputable section

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}
  {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} {m : ℕ} (X : SmoothTruncation Z m) (i : ℕ)

/-- **The theorem of de Rham for the levels**: the real cohomology of the realisation of `X` is that
of the forms on its levels. -/
def formsEquiv : singularCohomologyB ℝ X.Realisation ℝ i ≃ₗ[ℝ]
    (componentForms.product.levels X).doubleComplex.Cohomology i :=
  LinearEquiv.ofBijective _ (levelCohomology_bijective ℝ X i) ≪≫ₗ
    LinearEquiv.ofBijective _ ((restrictVarietyHom.isQuasiIso_doubleHom X
      isQuasiIso_restrictVarietyHom).map_bijective i) ≪≫ₗ
    (LinearEquiv.ofBijective _ ((integralHom.product.isQuasiIso_doubleHom X
      isQuasiIso_integralHom).map_bijective i)).symm

/-- The integrals of the forms of a class are its values on the smooth chains. -/
theorem integral_formsEquiv (c : singularCohomologyB ℝ X.Realisation ℝ i) :
    (integralHom.product.levels X).doubleHom.map i (formsEquiv X i c) =
      (restrictVarietyHom.levels X).doubleHom.map i (levelCohomology ℝ X i c) :=
  (LinearEquiv.ofBijective _ ((integralHom.product.isQuasiIso_doubleHom X
    isQuasiIso_integralHom).map_bijective i)).apply_symm_apply _

/-- The complexification of the rational cohomology of `Z` in the cohomology of the complex forms on
the levels of `X`. -/
def complexFormsMap : ℂ ⊗[ℚ] singularCohomologyB ℚ Z ℚ i →ₗ[ℂ] (complexForms X).Cohomology i :=
  CochainFunctor.complexClass _ X i ∘ₗ Complexification.map ((formsEquiv X i).toLinearMap ∘ₗ
    singularCohomologyB.map ℝ ℝ i X.realisationMap) ∘ₗ extendClass Z i

variable {X i}

/-- The classes that vanish on the first levels. -/
theorem formsEquiv_mem_vanishing_iff {r : ℕ} (h : r ≤ m)
    {c : singularCohomologyB ℝ X.Realisation ℝ i} :
    formsEquiv X i c ∈ (componentForms.product.levels X).doubleComplex.vanishing i r ↔
      singularCohomologyB.map ℝ ℝ i (firstLevelsHom X h).realisation c = 0 := by
  rw [← (integralHom.product.isQuasiIso_doubleHom X isQuasiIso_integralHom).map_mem_vanishing_iff,
    integral_formsEquiv, (restrictVarietyHom.isQuasiIso_doubleHom X
      isQuasiIso_restrictVarietyHom).map_mem_vanishing_iff,
    levelCohomology_mem_vanishing_iff h]

/-- The map commutes with the conjugations. -/
theorem complexFormsMap_conjTensor (x : ℂ ⊗[ℚ] singularCohomologyB ℚ Z ℚ i) :
    complexFormsMap X i (conjTensor _ x) =
      (formOperators X).conjMap i (complexFormsMap X i x) := by
  refine Eq.trans ?_ (CochainFunctor.conjMap_complexClass (fun _ _ _ => rfl) _).symm
  refine congrArg (CochainFunctor.complexClass _ X i) ?_
  exact (congrArg _ (extendClass_conjTensor x)).trans (Complexification.conj_map _ _).symm

/-- The map to the cohomology of the forms is injective if the pull-back to the realisation is. -/
theorem complexFormsMap_injective
    (h : Function.Injective (singularCohomologyB.map ℝ ℝ i X.realisationMap)) :
    Function.Injective (complexFormsMap X i) := by
  have h' := (formsEquiv X i).injective.comp h
  exact (CochainFunctor.complexClass_bijective i).1.comp
    ((h'.prodMap h').comp (extendClass_injective Z i))

section Naturality

variable {r : ℕ} {h : r ≤ m}

section

variable {V' : Type} [AddCommGroup V'] [Module ℂ V'] {a' b' : ℕ}
  {Z' : Set (Grassmannian ℂ V' a' × Grassmannian ℂ V' b')} {Y : SmoothTruncation Z' r}

/-- The theorem of de Rham for the levels is natural. -/
theorem levelsMap_formsEquiv {g : Z' → Z} (f : TruncationHomOver g h Y X)
    (c : singularCohomologyB ℝ X.Realisation ℝ i) :
    (componentForms.product.levelsMap f).doubleHom.map i (formsEquiv X i c) =
      formsEquiv Y i (singularCohomologyB.map ℝ ℝ i f.realisation c) := by
  refine ((integralHom.product.isQuasiIso_doubleHom Y isQuasiIso_integralHom).map_bijective i).1 ?_
  rw [CochainFunctor.Hom.map_levelsMap, integral_formsEquiv, integral_formsEquiv,
    f.levelCohomology_map ℝ, CochainFunctor.Hom.map_levelsMap]

/-- The classes of the complex forms are natural. -/
theorem TruncationHomOver.formMap_complexFormsMap {g : C(Z', Z)} (f : TruncationHomOver g h Y X)
    (x : ℂ ⊗[ℚ] singularCohomologyB ℚ Z ℚ i) :
    (formMap f).map i (complexFormsMap X i x) =
      complexFormsMap Y i ((singularCohomologyB.map ℚ ℚ i g).baseChange ℂ x) := by
  refine (CochainFunctor.complexClass_map f _).symm.trans
    (congrArg (CochainFunctor.complexClass _ Y i) ?_)
  have h1 c := (levelsMap_formsEquiv f (singularCohomologyB.map ℝ ℝ i X.realisationMap c)).trans
    (congrArg (formsEquiv Y i) (f.map_realisation_map c))
  refine Eq.trans ?_ (congrArg (Complexification.map ((formsEquiv Y i).toLinearMap ∘ₗ
    singularCohomologyB.map ℝ ℝ i Y.realisationMap)) (extendClass_map g x)).symm
  exact Prod.ext (h1 _) (h1 _)

end

variable {Y : SmoothTruncation Z r} (f : TruncationHom h Y X)

/-- The classes of the complex forms are natural in the levels. -/
theorem formMap_complexFormsMap (x : ℂ ⊗[ℚ] singularCohomologyB ℚ Z ℚ i) :
    (formMap f).map i (complexFormsMap X i x) = complexFormsMap Y i x := by
  refine (TruncationHomOver.formMap_complexFormsMap (g := .id Z) f x).trans ?_
  rw [singularCohomologyB.map_id, LinearMap.baseChange_id, LinearMap.id_apply]

include f in
/-- The Hodge filtrations of `H^i(Z)` from two semi-simplicial varieties with a map between them
agree, if their forms give all classes of `Z` and no two the same. -/
theorem comap_hodgeFiltration_eq (hX : Function.Surjective (complexFormsMap X i))
    (hY : Function.Injective (complexFormsMap Y i)) (p : ℤ) :
    ((formOperators X).hodgeFiltration i p).comap (complexFormsMap X i) =
      ((formOperators Y).hodgeFiltration i p).comap (complexFormsMap Y i) := by
  ext x
  rw [Submodule.mem_comap, Submodule.mem_comap, ← formMap_complexFormsMap f]
  refine ⟨HodgeOperators.map_mem_hodgeFiltration (formMap_typeMap f), fun hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := HodgeOperators.exists_mem_hodgeFiltration (formMap_typeMap f) hx
  obtain ⟨y, rfl⟩ := hX y
  rw [formMap_complexFormsMap, formMap_complexFormsMap] at hxy
  rwa [← hY hxy]

end Naturality

variable [FiniteDimensional ℂ V] (hZ : IsZariskiClosedPair Z)

include hZ

/-- The rational cohomology of a projective variety has finite dimension. -/
theorem finiteDimensional_cohomology (i : ℕ) :
    FiniteDimensional ℚ (singularCohomologyB ℚ Z ℚ i) := by
  obtain ⟨N, hN⟩ := hZ.exists_isHomologyFinite
  exact hN.finite_singularCohomologyB_rat i

variable (hX : IsHypercovering X) (hi : i + 1 < m)

include hX hi

/-- The cohomology of `Z` is that of the complex forms on the levels of a hypercovering. -/
theorem complexFormsMap_bijective : Function.Bijective (complexFormsMap X i) := by
  have := finiteDimensional_cohomology hZ i
  have h := (formsEquiv X i).bijective.comp (hX.map_realisationMap_bijective hZ hi)
  exact (CochainFunctor.complexClass_bijective i).comp ((h.prodMap h).comp extendClass_bijective)

/-- The classes of weight at most `k` are those that vanish on the first `i - k` levels. -/
theorem complexFormsMap_mem_vanishing_iff {k : ℕ} (x : ℂ ⊗[ℚ] singularCohomologyB ℚ Z ℚ i) :
    complexFormsMap X i x ∈ (complexForms X).vanishing i (i - k) ↔
      x ∈ (vanishingFiltration Z hZ i k).baseChange ℂ := by
  have h : i - k ≤ m := by omega
  rw [vanishingFiltration_eq_ker hZ hi hX k h, mem_baseChange_ker_iff_extendClass,
    ← (firstLevelsHom X h).map_realisation_map, ← (firstLevelsHom X h).map_realisation_map,
    ← formsEquiv_mem_vanishing_iff h, ← formsEquiv_mem_vanishing_iff h]
  exact CochainFunctor.complexClass_mem_vanishing_iff

end FurtherNotions.WeightFiltration
