import Canon.Lemmas.DerivedGeometry.MappingPrestack.Currying
import Canon.Lemmas.InfinityCat.EquivalencePrecomp
import Canon.Lemmas.InfinityCat.LocalityProduct
import Canon.Lemmas.InfinityCat.LocalAlongExistence
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PairsMap
import Canon.Lemmas.InfinityCat.RelativeFibre

/-!
# Restrictions of families of points injective on components

For a left fibration `W` and a diagram `Φ` of the base the maps to `W` over `Φ` are the points of
`W` over the diagram. Restriction along `i` is injective on components when two points that agree
on the smaller diagram up to a path do so on the whole. The property composes, cancels along
restrictions that are weak equivalences, and is invariant under invertible transformations of
diagrams.

## Main definitions and results

* `LanglandsSpectral.InjectiveAlong`: the property.
* `LanglandsSpectral.injectiveAlong_iff_of_commSq`: invariance along equivalent restrictions.
* `LanglandsSpectral.injectiveAlong_iff_of_transformation`: invariance of the diagram.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open InfinityCat HigherCat
open SSet (ι₀ ι₁ leftFibrations)

noncomputable section

namespace LanglandsSpectral

variable {B : SSet.{u}} {W : Over B} {Y Y' Y'' Z Z' : SSet.{u}}

/-- Tensoring a monomorphism on the right keeps it a monomorphism. -/
theorem mono_whiskerRight' {A A' L : SSet.{u}} (i : A' ⟶ A) [Mono i] : Mono (i ▷ L) :=
  (NatTrans.mono_iff_mono_app _).2 fun n => (mono_iff_injective _).2 fun _ _ h =>
    Prod.ext ((mono_iff_injective _).1 (inferInstance : Mono (i.app n)) (congrArg Prod.fst h :))
      (congrArg Prod.snd h :)

/-- Restriction of the points of `W` over `Φ` along `i` is injective on components. -/
def InjectiveAlong (W : Over B) (i : Y' ⟶ Y) (Φ : Y ⟶ B) : Prop :=
  Function.Injective (SSet.mapπ₀ (mapOver.precomp i (rfl : i ≫ Φ = i ≫ Φ) W.hom))

/-- The map on components of a restriction along a composite. -/
theorem mapπ₀_precomp_comp {Φ : Y ⟶ B} {Ψ : Y' ⟶ B} {X : Y'' ⟶ B} (j : Y'' ⟶ Y') (i : Y' ⟶ Y)
    (hi : i ≫ Φ = Ψ) (hj : j ≫ Ψ = X) (h : (j ≫ i) ≫ Φ = X)
    (x : SSet.π₀ (mapOver Φ W.hom)) :
    SSet.mapπ₀ (mapOver.precomp (j ≫ i) h W.hom) x =
      SSet.mapπ₀ (mapOver.precomp j hj W.hom) (SSet.mapπ₀ (mapOver.precomp i hi W.hom) x) := by
  rw [← SSet.mapπ₀_comp_apply, SSet.ArrowRetraction.precomp_comp]

/-- Restrictions injective on components compose. -/
theorem InjectiveAlong.comp {j : Y'' ⟶ Y'} {i : Y' ⟶ Y} {Φ : Y ⟶ B}
    (hi : InjectiveAlong W i Φ) (hj : InjectiveAlong W j (i ≫ Φ)) :
    InjectiveAlong W (j ≫ i) Φ := fun x y h => by
  rw [mapπ₀_precomp_comp j i rfl (Category.assoc _ _ _).symm rfl,
    mapπ₀_precomp_comp j i rfl (Category.assoc _ _ _).symm rfl] at h
  exact hi (hj h)

/-- The first of two restrictions is injective on components when the composite is. -/
theorem InjectiveAlong.of_comp {j : Y'' ⟶ Y'} {i : Y' ⟶ Y} {Φ : Y ⟶ B}
    (h : InjectiveAlong W (j ≫ i) Φ) : InjectiveAlong W i Φ := fun x y e => h (by
  rw [mapπ₀_precomp_comp j i rfl (Category.assoc _ _ _).symm rfl, e,
    mapπ₀_precomp_comp j i rfl (Category.assoc _ _ _).symm rfl])

/-- The second of two restrictions is injective on components when the composite is and the first
is surjective on components. -/
theorem InjectiveAlong.of_comp_surjective {j : Y'' ⟶ Y'} {i : Y' ⟶ Y} {Φ : Y ⟶ B}
    (h : InjectiveAlong W (j ≫ i) Φ)
    (hi : Function.Surjective (SSet.mapπ₀ (mapOver.precomp i (rfl : i ≫ Φ = _) W.hom))) :
    InjectiveAlong W j (i ≫ Φ) := fun x y e => by
  obtain ⟨x, rfl⟩ := hi x
  obtain ⟨y, rfl⟩ := hi y
  refine congrArg _ (h ?_)
  rw [mapπ₀_precomp_comp j i rfl (Category.assoc _ _ _).symm rfl,
    mapπ₀_precomp_comp j i rfl (Category.assoc _ _ _).symm rfl]
  exact e

/-- Restriction along a weak equivalence of spaces of points is injective on components. -/
theorem injectiveAlong_of_isWeakEquivalence {i : Y' ⟶ Y} {Φ : Y ⟶ B}
    (h : HigherCat.IsWeakEquivalence (mapOver.precomp i (rfl : i ≫ Φ = _) W.hom)) :
    InjectiveAlong W i Φ :=
  h.bijective_mapπ₀.1

/-- **Invariance along equivalent restrictions.** -/
theorem injectiveAlong_iff_of_commSq {i : Y' ⟶ Y} {j : Z' ⟶ Z} {g : Z ⟶ Y} {g' : Z' ⟶ Y'}
    (sq : j ≫ g = g' ≫ i) {Φ : Y ⟶ B} {Ψ : Z ⟶ B} (hΨ : g ≫ Φ = Ψ)
    (hg : HigherCat.IsWeakEquivalence (mapOver.precomp g hΨ W.hom))
    (hg' : HigherCat.IsWeakEquivalence (mapOver.precomp g' (rfl : g' ≫ i ≫ Φ = _) W.hom)) :
    InjectiveAlong W i Φ ↔ InjectiveAlong W j Ψ := by
  subst hΨ
  have e : ∀ x, SSet.mapπ₀ (mapOver.precomp j
      (show j ≫ g ≫ Φ = g' ≫ i ≫ Φ by rw [← Category.assoc, sq, Category.assoc]) W.hom)
      (SSet.mapπ₀ (mapOver.precomp g rfl W.hom) x) =
      SSet.mapπ₀ (mapOver.precomp g' rfl W.hom) (SSet.mapπ₀ (mapOver.precomp i rfl W.hom) x) :=
    fun x => by
      rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, SSet.ArrowRetraction.precomp_comp,
        SSet.ArrowRetraction.precomp_comp]
      simp only [sq]
  have hj : InjectiveAlong W j (g ≫ Φ) ↔ Function.Injective (SSet.mapπ₀ (mapOver.precomp j
      (show j ≫ g ≫ Φ = g' ≫ i ≫ Φ by rw [← Category.assoc, sq, Category.assoc]) W.hom)) := by
    have key : ∀ {X : Z' ⟶ B} (h : j ≫ g ≫ Φ = X), InjectiveAlong W j (g ≫ Φ) ↔
        Function.Injective (SSet.mapπ₀ (mapOver.precomp j h W.hom)) := by
      rintro _ rfl
      exact Iff.rfl
    exact key _
  rw [hj]
  refine ⟨fun h x y exy => ?_, fun h x y exy => hg.bijective_mapπ₀.1 (h ?_)⟩
  · obtain ⟨x, rfl⟩ := hg.bijective_mapπ₀.2 x
    obtain ⟨y, rfl⟩ := hg.bijective_mapπ₀.2 y
    rw [e, e] at exy
    exact congrArg _ (h (hg'.bijective_mapπ₀.1 exy))
  · rw [e, e, exy]

/-- **Restriction along a product is a weak equivalence when it is local at each vertex.** -/
theorem isWeakEquivalence_precomp_whiskerRight (hW : leftFibrations W.hom) {A A' L : SSet.{u}}
    (g : A' ⟶ A) [Mono g] (Φ : A ⊗ L ⟶ B) {Ψ : A' ⊗ L ⟶ B} (hg : (g ▷ L) ≫ Φ = Ψ)
    (h : ∀ l : L _⦋0⦌, SSet.IsLocalAlong
      (Over.homMk g rfl : Over.mk (g ≫ lift (𝟙 A) (SSet.const l) ≫ Φ) ⟶
        Over.mk (lift (𝟙 A) (SSet.const l) ≫ Φ)) W) :
    HigherCat.IsWeakEquivalence (mapOver.precomp (g ▷ L) hg W.hom) := by
  subst hg
  have := mono_whiskerRight' (L := L) g
  have := hW.kanComplex_mapOver Φ
  have := hW.kanComplex_mapOver ((g ▷ L) ≫ Φ)
  exact (SSet.isEquivalence_iff_isWeakEquivalence _).1
    ((SSet.isLocalAlong_iff_isEquivalence_precomp _ _).1 (SSet.isLocalAlong_of_restricts hW
      (LeftLocalization.restricts_whiskerRight hW g Φ fun l =>
        (SSet.isLocalAlong_iff_restricts _ hW).1 (h l))))

/-- A restriction between diagrams with matching left anodyne starts, in a product with a fixed
simplicial set, is a weak equivalence. -/
theorem isWeakEquivalence_precomp_whiskerRight_of_vertex (hW : leftFibrations W.hom)
    {A A' L : SSet.{u}} (g : A' ⟶ A) (Φ : A ⊗ L ⟶ B) {Ψ : A' ⊗ L ⟶ B} (hg : (g ▷ L) ≫ Φ = Ψ)
    {v : A _⦋0⦌} {v' : A' _⦋0⦌} (hv : g.app _ v' = v)
    (ha : SSet.leftAnodyne (SSet.const v : (Δ[0] : SSet.{u}) ⟶ A))
    (ha' : SSet.leftAnodyne (SSet.const v' : (Δ[0] : SSet.{u}) ⟶ A')) :
    HigherCat.IsWeakEquivalence (mapOver.precomp (g ▷ L) hg W.hom) := by
  have : Mono (SSet.const v : (Δ[0] : SSet.{u}) ⟶ A) :=
    SSet.stdSimplex.isTerminalObj₀.mono_from _
  have : Mono (SSet.const v' : (Δ[0] : SSet.{u}) ⟶ A') :=
    SSet.stdSimplex.isTerminalObj₀.mono_from _
  have hc : (SSet.const v' : (Δ[0] : SSet.{u}) ⟶ A') ≫ g = SSet.const v := by
    rw [SSet.const_comp, hv]
  have : Mono ((SSet.const v : (Δ[0] : SSet.{u}) ⟶ A) ▷ L) :=
    mono_whiskerRight' _
  have : Mono ((SSet.const v' : (Δ[0] : SSet.{u}) ⟶ A') ▷ L) :=
    mono_whiskerRight' _
  have := hW.kanComplex_mapOver Φ
  have := hW.kanComplex_mapOver Ψ
  have := hW.kanComplex_mapOver (((SSet.const v' : (Δ[0] : SSet.{u}) ⟶ A') ▷ L) ≫ Ψ)
  refine HigherCat.IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_precomp_whiskerRight hW (SSet.const v' : Δ[0] ⟶ A') Ψ rfl fun _ =>
      SSet.isLocalAlong_of_leftAnodyne _ ha' hW) ?_
  rw [SSet.ArrowRetraction.precomp_comp]
  have key : ∀ {c : Δ[0] ⊗ L ⟶ A ⊗ L} {X : Δ[0] ⊗ L ⟶ B} (hX : c ≫ Φ = X),
      c = (SSet.const v ▷ L) → HigherCat.IsWeakEquivalence (mapOver.precomp c hX W.hom) := by
    rintro _ _ hX rfl
    exact isWeakEquivalence_precomp_whiskerRight hW (SSet.const v : Δ[0] ⟶ A) Φ hX fun _ =>
      SSet.isLocalAlong_of_leftAnodyne _ ha hW
  exact key _ (by rw [← comp_whiskerRight, hc])

/-- An invertible transformation stays invertible on a part of its diagram. -/
theorem isInvertibleTransformation_whiskerRight_comp (i : Y' ⟶ Y) {H : Y ⊗ Δ[1] ⟶ B}
    (hH : IsInvertibleTransformation H) : IsInvertibleTransformation ((i ▷ Δ[1]) ≫ H) := fun y => by
  refine InfinityCat.isInvertibleEdge_of_edge_eq ?_ (hH (i.app _ y))
  simp only [SSet.Edge.mk'_edge, ← Category.assoc]
  congr 2
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

/-- **Invariance under invertible transformations of diagrams.** -/
theorem injectiveAlong_iff_of_transformation [SSet.Quasicategory B] (hW : leftFibrations W.hom)
    (i : Y' ⟶ Y) (H : Y ⊗ Δ[1] ⟶ B) (hH : IsInvertibleTransformation H) {Φ₀ Φ₁ : Y ⟶ B}
    (h₀ : ι₀ ≫ H = Φ₀) (h₁ : ι₁ ≫ H = Φ₁) :
    InjectiveAlong W i Φ₀ ↔ InjectiveAlong W i Φ₁ := by
  subst h₀ h₁
  have hH' := isInvertibleTransformation_whiskerRight_comp i hH
  have := hW.kanComplex_mapOver H
  have := hW.kanComplex_mapOver ((i ▷ Δ[1]) ≫ H)
  have := hW.kanComplex_mapOver (ι₀ ≫ H)
  have := hW.kanComplex_mapOver (ι₁ ≫ H)
  have := hW.kanComplex_mapOver (i ≫ ι₀ ≫ H)
  have := hW.kanComplex_mapOver (i ≫ ι₁ ≫ H)
  have := hW.kanComplex_mapOver (ι₀ ≫ (i ▷ Δ[1]) ≫ H)
  have := hW.kanComplex_mapOver (ι₁ ≫ (i ▷ Δ[1]) ≫ H)
  have e₀ : (ι₀ : Y' ⟶ Y' ⊗ Δ[1]) ≫ (i ▷ Δ[1]) = i ≫ ι₀ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have e₁ : (ι₁ : Y' ⟶ Y' ⊗ Δ[1]) ≫ (i ▷ Δ[1]) = i ≫ ι₁ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  refine (injectiveAlong_iff_of_commSq (i := i ▷ Δ[1]) (j := i) (g := ι₀) (g' := ι₀) e₀.symm rfl
      ((SSet.isEquivalence_iff_isWeakEquivalence _).1
        (isEquivalence_precomp_cylinder_zero hW H rfl))
      ((SSet.isEquivalence_iff_isWeakEquivalence _).1
        (isEquivalence_precomp_cylinder_zero hW _ rfl))).symm.trans
    (injectiveAlong_iff_of_commSq (i := i ▷ Δ[1]) (j := i) (g := ι₁) (g' := ι₁) e₁.symm rfl
      ((SSet.isEquivalence_iff_isWeakEquivalence _).1
        (isEquivalence_precomp_cylinder_one hW H hH rfl))
      ((SSet.isEquivalence_iff_isWeakEquivalence _).1
        (isEquivalence_precomp_cylinder_one hW _ hH' rfl)))

end LanglandsSpectral

end
