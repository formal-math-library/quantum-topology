import Canon.InfinityCat.Conservative
import Canon.InfinityCat.StableRelativeTensor
import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowUnique
import Canon.Lemmas.InfinityCat.Proofs.ConservativeGeneration
import Canon.Lemmas.InfinityCat.SegalConservative
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Transformations that are invertible on generators

A set of objects generates a quasicategory under colimits of given shapes if every property that
holds on it and passes to these colimits and along invertible edges holds everywhere.  A
transformation between maps that preserve these colimits is then invertible as soon as it is at
the generators; with two variables it is enough to check the pairs with a generator in the first.
The free objects of a conservative map with universal arrows are generators.

See more: Lurie, *Higher algebra*, Proposition 4.7.3.14.

## Main definitions and results

* `InfinityCat.GeneratesUnderColimits W S`: generation.
* `InfinityCat.generatesUnderColimits_of_universalArrows`: free objects generate.
* `InfinityCat.GeneratesUnderColimits.isInvertibleTransformation`: the criterion.
* `InfinityCat.GeneratesUnderColimits.isInvertibleTransformation_of_each_variable`: with two
  variables.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)
open InfinityCat.MapEdge (component isInvertibleTransformation_iff)

namespace InfinityCat

variable {D Y : SSet.{u}}

/-- The set `S` of objects generates `D` under colimits of the shapes in `W`: every property that
holds on `S` and passes to these colimits and along invertible edges holds everywhere. -/
def GeneratesUnderColimits (W : SSet.{u} → Prop) (S : Set (D _⦋0⦌)) : Prop :=
  ∀ P : D _⦋0⦌ → Prop, (∀ s ∈ S, P s) →
    (∀ (K : SSet.{u}) (h : K ⊗ Δ[1] ⟶ D) (x : D _⦋0⦌), W K → IsColimitCocone h x →
      (∀ k : K _⦋0⦌, P ((ι₀ ≫ h).app _ k)) → P x) →
    (∀ {a b : D _⦋0⦌} (f : Edge a b), IsInvertibleEdge f → P a → P b) → ∀ x, P x

/-- A larger set of objects generates too. -/
theorem GeneratesUnderColimits.mono {W : SSet.{u} → Prop} {S S' : Set (D _⦋0⦌)}
    (h : GeneratesUnderColimits W S) (hS : S ⊆ S') : GeneratesUnderColimits W S' :=
  fun P hP => h P fun s hs => hP s (hS hs)

/-- Enlarging a set of objects up to invertible edges does not matter for generation. -/
theorem GeneratesUnderColimits.of_invertible_edges {W : SSet.{u} → Prop} {S S' : Set (D _⦋0⦌)}
    (h : GeneratesUnderColimits W S)
    (hS : ∀ s ∈ S, ∃ (s' : D _⦋0⦌) (f : Edge s' s), s' ∈ S' ∧ IsInvertibleEdge f) :
    GeneratesUnderColimits W S' := fun P hP hcol hinv => by
  refine h P (fun s hs => ?_) hcol hinv
  obtain ⟨s', f, hs', hf⟩ := hS s hs
  exact hinv f hf (hP s' hs')

/-- **Free objects generate.**  For a conservative map that has a universal arrow at every object
and preserves sequential colimits, the targets of universal arrows generate under pushouts and
sequential colimits, if these exist and the target has sequential colimits. -/
theorem generatesUnderColimits_of_universalArrows {X : SSet.{u}} [Quasicategory D]
    [Quasicategory X] {G : D ⟶ X} (hG : IsConservative G) (F : X _⦋0⦌ → D _⦋0⦌)
    (hF : ∀ x, ∃ e : Edge x (G.app _ (F x)), IsUniversalArrow G e)
    (hD : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) D)
    (hDseq : HasColimitsOfShape natNerve.{u} D) (hXseq : HasColimitsOfShape natNerve.{u} X)
    (hGseq : PreservesColimitsOfShape natNerve.{u} G) :
    GeneratesUnderColimits (fun K => K = (Λ[2, 0] : SSet.{u}) ∨ K = natNerve.{u})
      (Set.range F) := by
  intro P hP hcol hinv
  refine mem_of_isUniversalArrow_of_conservative (P := {d | P d})
    (fun x => ⟨F x, hF x⟩) hD hDseq hXseq hGseq
    (fun f hf => (isInvertibleEdge_iff_isIso_class f).1
      (hG f ((isInvertibleEdge_iff_isIso_class _).2 hf))) ?_
    (fun h x hh hv => hcol _ h x (.inl rfl) hh hv) (fun h x hh hv => hcol _ h x (.inr rfl) hh hv)
    (fun f hf ha => hinv f ((isInvertibleEdge_iff_isIso_class f).2 hf) ha)
  intro x d e he
  obtain ⟨e₀, he₀⟩ := hF x
  obtain ⟨g, hg⟩ := he₀.exists_isInvertibleEdge he
  exact hinv g hg (hP _ ⟨x, rfl⟩)

/-- Invertibility of the component of a transformation passes along invertible edges. -/
theorem isInvertibleEdge_component_of_edge [Quasicategory Y] (h : D ⊗ Δ[1] ⟶ Y) {a b : D _⦋0⦌}
    (f : Edge a b) (hf : IsInvertibleEdge f) (ha : IsInvertibleEdge (component h rfl rfl a)) :
    IsInvertibleEdge (component h rfl rfl b) := by
  rw [isInvertibleEdge_iff_isIso_class] at ha ⊢
  have h₀ := (isInvertibleEdge_iff_isIso_class _).1 (hf.map (ι₀ ≫ h))
  have h₁ := (isInvertibleEdge_iff_isIso_class _).1 (hf.map (ι₁ ≫ h))
  exact IsIso.of_isIso_fac_left (homMk_component_square h rfl rfl f).symm

/-- **Invertibility on generators.**  A transformation between maps that preserve the colimits
under which `S` generates is invertible if it is at the objects of `S`. -/
theorem GeneratesUnderColimits.isInvertibleTransformation [Quasicategory D] [Quasicategory Y]
    {W : SSet.{u} → Prop} {S : Set (D _⦋0⦌)} (hS : GeneratesUnderColimits W S)
    (h : D ⊗ Δ[1] ⟶ Y) (h₀ : ∀ K, W K → PreservesColimitsOfShape K (ι₀ ≫ h))
    (h₁ : ∀ K, W K → PreservesColimitsOfShape K (ι₁ ≫ h))
    (hs : ∀ s ∈ S, IsInvertibleEdge (component h rfl rfl s)) :
    IsInvertibleTransformation h := by
  refine (isInvertibleTransformation_iff h rfl rfl).2 fun x =>
    (isInvertibleEdge_iff_isIso_class _).1 ?_
  refine hS (fun d => IsInvertibleEdge (component h rfl rfl d)) hs ?_
    (fun f hf ha => isInvertibleEdge_component_of_edge h f hf ha) x
  intro K c y hK hc hk
  refine isInvertibleEdge_of_edge_eq ?_ (IsColimitCocone.isInvertibleEdge_component h hc.1
    (h₀ K hK c y hc) (h₁ K hK c y hc) fun k =>
      isInvertibleEdge_of_edge_eq (f := component h rfl rfl ((ι₀ ≫ c).app _ k)) rfl (hk k))
  rfl

/-- **Invertibility on generators of the first variable.**  A transformation between maps of two
variables that preserve colimits in each is invertible if it is at the pairs whose first entry
lies in `S`. -/
theorem GeneratesUnderColimits.isInvertibleTransformation_of_each_variable {B : SSet.{u}}
    [Quasicategory D] [Quasicategory B] [Quasicategory Y] {W : SSet.{u} → Prop}
    (hW : ∀ K, W K → ∀ n, Small.{w} (K.obj n)) {S : Set (D _⦋0⦌)}
    (hS : GeneratesUnderColimits W S) (h : (D ⊗ B) ⊗ Δ[1] ⟶ Y)
    (h₀ : PreservesColimitsInEachVariable.{w} (ι₀ ≫ h))
    (h₁ : PreservesColimitsInEachVariable.{w} (ι₁ ≫ h))
    (hs : ∀ s ∈ S, ∀ b : B _⦋0⦌, IsInvertibleEdge (component h rfl rfl (s, b))) :
    IsInvertibleTransformation h := by
  refine (isInvertibleTransformation_iff h rfl rfl).2 fun x =>
    (isInvertibleEdge_iff_isIso_class _).1 ?_
  obtain ⟨d, b⟩ := x
  let g : D ⊗ Δ[1] ⟶ Y := (lift (𝟙 D) (SSet.const b) ▷ Δ[1]) ≫ h
  have hg₀ : ι₀ ≫ g = lift (𝟙 D) (SSet.const b) ≫ ι₀ ≫ h := ι₀_comp_assoc _ _
  have hg₁ : ι₁ ≫ g = lift (𝟙 D) (SSet.const b) ≫ ι₁ ≫ h := ι₁_comp_assoc _ _
  have hpt : ∀ a : D _⦋0⦌, (lift (𝟙 D) (SSet.const b)).app _ a = (a, b) := fun a =>
    Prod.ext rfl (SSet.const_app_vertex b a)
  have he : ∀ a : D _⦋0⦌,
      (component g rfl rfl a).edge = (component h rfl rfl (a, b)).edge := fun a => by
    refine (congrArg SSet.yonedaEquiv ?_).trans rfl
    rw [← Category.assoc, lift_whiskerRight, const_comp, hpt]
  have hgi : IsInvertibleTransformation g := by
    refine hS.isInvertibleTransformation g (fun K hK => ?_) (fun K hK => ?_) fun s hs' =>
      isInvertibleEdge_of_edge_eq (he s).symm (hs s hs' b)
    · rw [hg₀]
      exact (preservesSmallColimits_iff _).1 (h₀.1 b) K (hW K hK)
    · rw [hg₁]
      exact (preservesSmallColimits_iff _).1 (h₁.1 b) K (hW K hK)
  exact isInvertibleEdge_of_edge_eq (he d)
    ((isInvertibleEdge_iff_isIso_class _).2 ((isInvertibleTransformation_iff g rfl rfl).1 hgi d))

/-- A transformation is invertible if it is after restriction along a map that is surjective on
objects up to invertible edges. -/
theorem isInvertibleTransformation_of_essSurj {B : SSet.{u}} [Quasicategory Y] (G : B ⟶ D)
    (hG : ∀ d : D _⦋0⦌, ∃ (b : B _⦋0⦌) (f : Edge (G.app _ b) d), IsInvertibleEdge f)
    (h : D ⊗ Δ[1] ⟶ Y) (hh : IsInvertibleTransformation ((G ▷ Δ[1]) ≫ h)) :
    IsInvertibleTransformation h := by
  refine (isInvertibleTransformation_iff h rfl rfl).2 fun d =>
    (isInvertibleEdge_iff_isIso_class _).1 ?_
  obtain ⟨b, f, hf⟩ := hG d
  refine isInvertibleEdge_component_of_edge h f hf (isInvertibleEdge_of_edge_eq ?_
    ((isInvertibleEdge_iff_isIso_class (component _ rfl rfl b)).2
      ((isInvertibleTransformation_iff _ rfl rfl).1 hh b)))
  refine (congrArg SSet.yonedaEquiv ?_).trans rfl
  rw [← Category.assoc, lift_whiskerRight, const_comp]

end InfinityCat
