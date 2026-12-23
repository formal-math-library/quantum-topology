import Canon.Lemmas.FurtherNotions.DerivedSchemes.ElementsParts
import Canon.Lemmas.FurtherNotions.DerivedSchemes.Hartogs
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Prestacks with two sections that differ in codimension two

Let two points of a functor over all algebras agree over the fractions of a domain but differ over
the domain itself.  Then no affine part of the prestack of the functor contains both.  If they agree
where one of two elements `x` and `y` of the domain is invertible, `x` a prime not dividing `y`,
then the diagonal of the prestack is not affine; and if the domain is local and has no further
points, then any cover by affine opens has two members that do not meet in an affine.

## Main results

* `FurtherNotions.notMem_of_isAffineSubprestack`
* `FurtherNotions.not_hasAffineDiagonal_elementsPrestack`
* `FurtherNotions.exists_not_isAffineSubprestack_inter`
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet InfinityCat

noncomputable section

namespace FurtherNotions

open DerivedGeometry

variable {k : Type u} [CommRing k] {F : CommAlgCat.{u} k ⥤ Type (u + 1)}

/-- The functor with one element over every algebra. -/
abbrev singletonFunctor (k : Type u) [CommRing k] : CommAlgCat.{u} k ⥤ Type (u + 1) :=
  (Functor.const _).obj PUnit

/-- The natural transformation from the functor with one element given by a compatible family. -/
def fromSingleton {j : ∀ R, F.obj R}
    (hj : ∀ ⦃R S : CommAlgCat.{u} k⦄ (f : R ⟶ S), F.map f (j R) = j S) : singletonFunctor k ⟶ F where
  app R := ↾fun _ ↦ j R
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun _ ↦ (hj f).symm

/-- The prestack of the functor with one element is affine. -/
theorem exists_isStronglyInitial_singletonFunctor :
    ∃ o : (elementsPrestack (singletonFunctor k)).points _⦋0⦌, IsStronglyInitial o := by
  obtain ⟨⟨o, ho⟩, h⟩ := isAffineSubprestack_elementsIn (F := singletonFunctor k) (j := fun _ ↦ ⟨⟩)
    fun _ _ _ ↦ rfl
  refine ⟨o, fun n σ hσ ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := h n (Subcomplex.lift σ (range_le_fullSubcomplex _ fun _ ↦ rfl))
    (Subtype.ext hσ)
  exact ⟨τ ≫ Subcomplex.ι _, by rw [reassoc_of% hτ, Subcomplex.lift_ι]⟩

variable {A : Type u} [CommRing A] [IsDomain A] [Algebra k A] {j₀ j₁ : ∀ R, F.obj R}
  (h₀ : ∀ ⦃R S : CommAlgCat.{u} k⦄ (f : R ⟶ S), F.map f (j₀ R) = j₀ S)
  (h₁ : ∀ ⦃R S : CommAlgCat.{u} k⦄ (f : R ⟶ S), F.map f (j₁ R) = j₁ S)
  (hne : j₀ (CommAlgCat.of k A) ≠ j₁ (CommAlgCat.of k A))
include h₀ h₁ hne

/-- **An affine part does not contain two sections that agree only over the fractions.** -/
theorem notMem_of_isAffineSubprestack {P : Set ((elementsPrestack F).points _⦋0⦌)}
    (hP : ∀ {x y}, Edge x y → x ∈ P → y ∈ P) (haff : IsAffineSubprestack P)
    (hK : j₀ (CommAlgCat.of k (FractionRing A)) = j₁ (CommAlgCat.of k (FractionRing A)))
    (h : (classicalPoint (j₀ (CommAlgCat.of k A))).pt ∈ P) :
    (classicalPoint (j₁ (CommAlgCat.of k A))).pt ∉ P := fun h' ↦ by
  obtain ⟨B, a, ha, hB⟩ := exists_corepresents hP haff
  obtain ⟨φ₀, hφ₀, -⟩ := hB _ _ h
  obtain ⟨φ₁, hφ₁, -⟩ := hB _ _ h'
  let ι : CommAlgCat.of k A ⟶ CommAlgCat.of k (FractionRing A) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k A _)
  have e₀ : F.map (φ₀ ≫ ι) a = j₀ _ := by rw [Functor.map_comp_apply, hφ₀, h₀]
  have e₁ : F.map (φ₁ ≫ ι) a = j₀ _ := by rw [Functor.map_comp_apply, hφ₁, h₁, hK]
  have hφ : φ₀ = φ₁ := CommAlgCat.hom_ext (AlgHom.ext fun b ↦
    FaithfulSMul.algebraMap_injective A (FractionRing A)
      (congrArg (fun χ : B ⟶ _ ↦ χ.hom b) ((hB _ _ (e₀ ▸ ha _ _)).unique e₀ e₁)))
  exact hne (hφ₀.symm.trans ((hφ ▸ rfl : F.map φ₀ a = F.map φ₁ a).trans hφ₁))

variable {x y : A} (hx : Prime x) (hxy : ¬ x ∣ y)
  (hX : ∀ (R : CommAlgCat.{u} k) (φ : A →ₐ[k] R), IsUnit (φ x) → j₀ R = j₁ R)
  (hY : ∀ (R : CommAlgCat.{u} k) (φ : A →ₐ[k] R), IsUnit (φ y) → j₀ R = j₁ R)
include hx hxy hX hY

/-- **Two sections that differ exactly in codimension two exclude an affine diagonal.** -/
theorem not_hasAffineDiagonal_elementsPrestack :
    ¬ HasAffineDiagonal (elementsPrestack F).proj := fun h ↦ by
  let P : ∀ R, Set ((singletonFunctor k).obj R) := fun R ↦
    {g | (fromSingleton h₀).app R g = (fromSingleton h₁).app R g}
  have hP : ∀ ⦃R S : CommAlgCat.{u} k⦄ (f : R ⟶ S) (a : (singletonFunctor k).obj R), a ∈ P R →
      (singletonFunctor k).map f a ∈ P S :=
    fun R S f a ha ↦ (h₀ f).symm.trans ((congrArg (F.map f) ha).trans (h₁ f))
  obtain ⟨B, a, ha, hB⟩ := exists_corepresents (elementsIn_of_edge hP)
    (isAffineSubprestack_agreement (fromSingleton h₀) (fromSingleton h₁) h
      exists_isStronglyInitial_singletonFunctor)
  obtain ⟨φ⟩ := nonempty_hom_of_corepresents (F := singletonFunctor k) (j := fun _ ↦ PUnit.unit) hx hxy
    (fun _ _ _ ↦ rfl) (Q := P)
    (fun R b hb ↦ hB R b ((classicalPoint_mem_elementsIn hP b).2 hb)) hX hY
  exact hne ((classicalPoint_mem_elementsIn hP _).1 (ha (CommAlgCat.of k A) (CommAlgCat.ofHom φ)))

/-- **Two sections that differ exactly in codimension two exclude a cover by affine opens with
affine intersections**, over a local domain without further points. -/
theorem exists_not_isAffineSubprestack_inter [IsLocalRing A]
    (hA : ∀ b : F.obj (CommAlgCat.of k A), b = j₀ _ ∨ b = j₁ _) {ι : Type*}
    {P : ι → Set ((elementsPrestack F).points _⦋0⦌)}
    (hP : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) (elementsPrestack F).proj (P i) ∧
      IsAffineSubprestack (P i))
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) (elementsPrestack F).proj x) →
      ∃ i, x ∈ P i) : ∃ i j, ¬ IsAffineSubprestack (P i ∩ P j) := by
  by_contra! hPP
  let R := CommAlgCat.of k A
  have hedge : ∀ i {x y}, Edge x y → x ∈ P i → y ∈ P i := fun i _ _ e ↦ (hP i).1.mem_of_edge e
  -- some open of the cover contains a given section over every algebra over the local ring
  have key : ∀ (j : ∀ R, F.obj R) (_ : ∀ ⦃R S : CommAlgCat.{u} k⦄ (f : R ⟶ S),
      F.map f (j R) = j S), ∃ i, ∀ S : CommAlgCat.{u} k, (R ⟶ S) →
        (classicalPoint (j S)).pt ∈ P i := fun j hj ↦ by
    let κ := CommAlgCat.of k (IsLocalRing.ResidueField A)
    let ρ : R ⟶ κ := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A _)
    obtain ⟨i, hi⟩ := hcov (classicalPoint (j κ)).pt
      ((CommAlgCat.algEquivOfIso (classicalPoint (j κ)).ringIso).toMulEquiv.isField
        (Field.toIsField (IsLocalRing.ResidueField A)))
    obtain ⟨W, hW⟩ := exists_opens_classicalPoint (hP i).1 (j R)
    obtain rfl : W = ⊤ := by
      refine (IsLocalRing.closedPoint_mem_iff W).1 ?_
      rw [← IsLocalRing.comap_closedPoint (IsLocalRing.residue A)]
      exact (hW κ ρ).1 ((hj ρ).symm ▸ hi) ⟨_, rfl⟩
    exact ⟨i, fun S φ ↦ hj φ ▸ (hW S φ).2 fun _ _ ↦ trivial⟩
  obtain ⟨i₀, hi₀⟩ := key j₀ h₀
  obtain ⟨i₁, hi₁⟩ := key j₁ h₁
  have hK : j₀ (CommAlgCat.of k (FractionRing A)) = j₁ (CommAlgCat.of k (FractionRing A)) :=
    hX _ (IsScalarTower.toAlgHom k A _) (IsUnit.mk0 (algebraMap A (FractionRing A) x) fun h ↦
      hx.ne_zero (FaithfulSMul.algebraMap_injective A (FractionRing A)
        (h.trans (map_zero _).symm)))
  have hone := fun i ↦ notMem_of_isAffineSubprestack h₀ h₁ hne (hedge i) (hP i).2 hK
  -- a point over the local ring in the intersection is one of the two sections
  obtain ⟨B, a, ha, hB⟩ := exists_corepresents (Q := P i₀ ∩ P i₁)
    (fun e h ↦ ⟨hedge i₀ e h.1, hedge i₁ e h.2⟩) (hPP i₀ i₁)
  obtain ⟨φ⟩ := nonempty_hom_of_corepresents hx hxy h₀ hB
    (fun S φ hS ↦ ⟨hi₀ S (CommAlgCat.ofHom φ), hX S φ hS ▸ hi₁ S (CommAlgCat.ofHom φ)⟩)
    fun S φ hS ↦ ⟨hi₀ S (CommAlgCat.ofHom φ), hY S φ hS ▸ hi₁ S (CommAlgCat.ofHom φ)⟩
  have h := ha R (CommAlgCat.ofHom φ)
  rcases hA (F.map (CommAlgCat.ofHom φ) a) with h' | h' <;> rw [h'] at h
  · exact hone i₁ h.2 (hi₁ R (𝟙 R))
  · exact hone i₀ (hi₀ R (𝟙 R)) h.1

end FurtherNotions

end
