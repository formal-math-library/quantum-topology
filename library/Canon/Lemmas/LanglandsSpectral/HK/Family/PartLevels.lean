import Canon.Lemmas.LanglandsSpectral.HK.Family.LevelParts
import Canon.Lemmas.LanglandsSpectral.HK.Family.OuterHornLevels
import Canon.Lemmas.LanglandsSpectral.HK.Family.PartPointsFaces

/-!
# The points over the parts of a chain, by levels

The points over the parts of a chain with levels in a given set form simplicial subsets that are
compatible with intersections.  The points over the parts of the chain restricted along an
injective map of levels are those with levels in its image, so extensions of marked sections over
a restricted chain give extensions over the chain.

## Main definitions and results

* `LanglandsSpectral.partLevels ω σ`: the points with levels in a set.
* `LanglandsSpectral.image_partPoints_restrict`: the image of a restriction.
* `LanglandsSpectral.ExtendsFixing.of_restrict`: the transport along a restriction.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat

namespace LanglandsSpectral

/-- The pairs are carried forward along injective maps. -/
theorem ExtendsFixing.image_of_injective {X S C C' : SSet.{w}} {p : X ⟶ S} {v : C ⟶ S}
    {v' : C' ⟶ S} {M : Set (C _⦋1⦌)} {M' : Set (C' _⦋1⦌)} {P₀ : C.Subcomplex}
    {P' Q' : C'.Subcomplex} {d : (P₀ : SSet.{w}) ⟶ X} (φ : C' ⟶ C) (hv : φ ≫ v = v')
    (hφ : ∀ Δ, Function.Injective (φ.app Δ)) (hM : ∀ e, e ∈ M' ↔ φ.app _ e ∈ M)
    (h₀ : P₀ ≤ P'.image φ) {P₀' : C'.Subcomplex} {d' : (P₀' : SSet.{w}) ⟶ X}
    (hd : ∀ (Δ : SimplexCategoryᵒᵖ) (x : C'.obj Δ) (hx : x ∈ P₀'.obj Δ),
      ∃ hx' : φ.app Δ x ∈ P₀.obj Δ, d'.app Δ ⟨x, hx⟩ = d.app Δ ⟨φ.app Δ x, hx'⟩)
    (h : ExtendsFixing p v' M' d' P' Q') :
    ExtendsFixing p v M d (P'.image φ) (Q'.image φ) := by
  subst hv
  refine ExtendsFixing.image φ ?_ ?_ ?_ (fun Δ x y _ _ hxy _ => hφ Δ hxy) h₀ hd hM h
  · exact (sup_eq_right.2 fun Δ => Set.image_mono (h.le Δ)).symm
  · rintro Δ x ⟨-, y, hy, hyx⟩
    exact hφ Δ hyx ▸ hy
  · exact fun Δ x hx => ⟨x, hx, rfl⟩

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) {n m : ℕ} (σ : ComposableArrows O n)

/-- The points over the parts of a chain with all levels in a given set. -/
noncomputable def partLevels : LevelParts (partPoints ω σ) n where
  part A := (levelsIn σ (LowerSet.Iic A)).preimage (pullback.fst _ ω)
  part_inter _ _ := Subfunctor.ext (funext fun _ => Set.ext fun _ => Finset.subset_inter_iff)
  part_empty := Subfunctor.ext (funext fun _ => Set.eq_empty_of_forall_notMem fun _ hx =>
    Finset.notMem_empty _ (hx (mem_levels.2 ⟨0, Or.inl rfl⟩)))

variable {σ} in
/-- A point is in the part of a set if the levels of its parts lie in it. -/
theorem mem_partLevels {A : Finset (Fin (n + 1))} {Δ : SimplexCategoryᵒᵖ}
    {x : (partPoints ω σ).obj Δ} :
    x ∈ ((partLevels ω σ).part A).obj Δ ↔ levelsOf ω σ x ⊆ A :=
  Iff.rfl

/-- All points have levels among all levels. -/
theorem partLevels_univ : (partLevels ω σ).part Finset.univ = ⊤ :=
  Subfunctor.ext (funext fun _ => Set.eq_univ_of_forall fun _ => Finset.subset_univ _)

/-- The levels of a restricted point are the images of its levels. -/
theorem levelsOf_restrict (θ : Fin (m + 1) →o Fin (n + 1)) {Δ : SimplexCategoryᵒᵖ}
    (x : (partPoints ω (σ.whiskerLeft θ.monotone.functor)).obj Δ) :
    levelsOf ω σ ((partPoints.restrict ω σ θ).app Δ x) =
      (levelsOf ω (σ.whiskerLeft θ.monotone.functor) x).image θ := by
  simp only [levelsOf, levels, Finset.biUnion_image, Finset.image_insert, Finset.image_singleton,
    partAt_restrict]
  rfl

variable {θ : Fin (m + 1) →o Fin (n + 1)}

/-- The image of the points with levels in a set under restriction along an injective map. -/
theorem image_partPoints_restrict (hθ : Function.Injective θ) (A : Finset (Fin (m + 1))) :
    ((partLevels ω (σ.whiskerLeft θ.monotone.functor)).part A).image
        (partPoints.restrict ω σ θ) = (partLevels ω σ).part (A.image θ) := by
  refine Subfunctor.ext (funext fun Δ => Set.ext fun x => ⟨?_, fun hx => ?_⟩)
  · rintro ⟨y, hy, rfl⟩
    rw [mem_partLevels, levelsOf_restrict]
    exact Finset.image_subset_image hy
  · rw [mem_partLevels] at hx
    obtain ⟨y, rfl⟩ := exists_restrict_eq ω σ hθ fun l hl => by
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 (hx hl)
      exact ⟨c, rfl⟩
    rw [levelsOf_restrict, Finset.image_subset_image_iff hθ] at hx
    exact ⟨y, hx, rfl⟩

/-- Marked extensions over a chain restricted along an injective map of levels give marked
extensions over the chain. -/
theorem ExtendsFixing.of_restrict {p : E ⟶ MonoidalCategoryStruct.tensorObj B NFin.{w}}
    (hθ : Function.Injective θ) {P₀ : (partPoints ω σ).Subcomplex}
    {P₀' P' Q' : (partPoints ω (σ.whiskerLeft θ.monotone.functor)).Subcomplex}
    {d : (P₀ : SSet.{w}) ⟶ E} {d' : (P₀' : SSet.{w}) ⟶ E}
    (h₀ : P₀ ≤ P'.image (partPoints.restrict ω σ θ))
    (hd : ∀ (Δ : SimplexCategoryᵒᵖ) (x : _) (hx : x ∈ P₀'.obj Δ),
      ∃ hx' : (partPoints.restrict ω σ θ).app Δ x ∈ P₀.obj Δ,
        d'.app Δ ⟨x, hx⟩ = d.app Δ ⟨(partPoints.restrict ω σ θ).app Δ x, hx'⟩)
    (h : ExtendsFixing p (partPoints.base ω β (σ.whiskerLeft θ.monotone.functor))
      (levelEdges ω _) d' P' Q') :
    ExtendsFixing p (partPoints.base ω β σ) (levelEdges ω σ) d
      (P'.image (partPoints.restrict ω σ θ)) (Q'.image (partPoints.restrict ω σ θ)) :=
  ExtendsFixing.image_of_injective _ (partPoints.restrict_base ω β σ θ)
    (restrict_app_injective ω σ hθ)
    (fun e => by
      change SubOperation.IsLevelEdge _ ↔ SubOperation.IsLevelEdge _
      unfold SubOperation.IsLevelEdge
      exact (hθ.eq_iff.symm.trans (Eq.congr
        (congrArg SubOperation.level (partAt_restrict ω σ θ e 0)).symm
        (congrArg SubOperation.level (partAt_restrict ω σ θ e 1)).symm)))
    h₀ hd h

end LanglandsSpectral
