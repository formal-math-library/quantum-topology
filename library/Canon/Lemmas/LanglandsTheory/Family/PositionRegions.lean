import Canon.Lemmas.LanglandsTheory.Family.SummandEquivalence
import Canon.Lemmas.LanglandsTheory.Sections.Fibres.Positions

/-!
# The points over a tuple at some of its positions

The points over a tuple at a family of distinct positions are the coproduct of those at each.
Points over the parts of a tuple lie over the pointed set with one point.

See more: Lurie, *Higher algebra*, 2.1.1.

## Main definitions and results

* `LanglandsTheory.positionRegion`: the points at some positions, with `toRegion_bijective` and
  `sumElim_bijective_region`.
* `LanglandsTheory.vertexBase_eq`: the map to the base.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat
open LanglandsSpectral (constantChain vertexBase)
open LanglandsTheory.Sections (positionPart positionPoints toParts toParts_bijective
  const_positionPart_toOperation)

noncomputable section

namespace LanglandsTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B W : SSet.{w}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (σ₀ : ComposableArrows O 0) {J J₁ J₂ : Type}
  (e : J → Fin (π.obj (σ₀.obj 0)).card)

/-- The points over a tuple lie over the base and the pointed set with one point. -/
theorem vertexBase_eq :
    vertexBase ω β σ₀ = (pullback.snd _ ω ≫ β) ≫ lift (𝟙 B) (SSet.const (NFin.pt 1)) := by
  refine CartesianMonoidalCategory.hom_ext _ _
    (by rw [Category.assoc, lift_fst, Category.comp_id]; exact lift_fst _ _) ?_
  rw [Category.assoc, lift_snd]
  refine (lift_snd _ _).trans ?_
  refine hom_ext_of_summands (fun r : ULift.{w} (Fin (π.obj (σ₀.obj 0)).card) =>
    toParts ω σ₀ r.down) (fun d => toParts_bijective ω σ₀ d) fun r => ?_
  rw [SSet.comp_const, SSet.comp_const]
  refine (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
  have hleaves : (positionPart σ₀ r.down).leaves.card = 1 :=
    Finset.card_eq_one.2 ⟨r.down, Finset.ext fun q => SubOperation.mem_leaves.trans ?_⟩
  · refine (pullback.fst _ _ ≫= (SSet.const_comp _ _).trans (congrArg SSet.const ?_)).trans
      (SSet.comp_const _ _)
    exact ComposableArrows.ext₀ (congrArg FinPtd.of hleaves)
  exact (Eq.congr_left
    ((congrArg (fun g => positionMap π g q) ((constantChain σ₀ 0).map_id 0)).trans
    (congrFun (positionMap_id π _) q))).trans (Option.some_inj.trans Finset.mem_singleton.symm)

/-- The points over a tuple at the positions of a family. -/
def positionRegion : (partPoints ω (constantChain σ₀ 0)).Subcomplex :=
  ⨆ j, Subcomplex.range (toParts ω σ₀ (e j))

/-- The points at one of the positions among them. -/
def toRegion (j : J) : positionPoints ω σ₀ (e j) ⟶ (positionRegion ω σ₀ e : SSet.{w}) :=
  Subcomplex.lift (toParts ω σ₀ (e j)) (le_iSup (fun j => Subcomplex.range (toParts ω σ₀ (e j))) j)

/-- They are the points at that position. -/
@[reassoc (attr := simp)]
theorem toRegion_ι (j : J) :
    toRegion ω σ₀ e j ≫ (positionRegion ω σ₀ e).ι = toParts ω σ₀ (e j) :=
  Subcomplex.lift_ι _ _

variable {ω σ₀ e}

/-- A point at some of the positions is at one of them. -/
theorem exists_toRegion_eq {d : SimplexCategoryᵒᵖ} (z : (positionRegion ω σ₀ e : SSet.{w}).obj d) :
    ∃ (j : J) (x : (positionPoints ω σ₀ (e j)).obj d), (toRegion ω σ₀ e j).app d x = z := by
  obtain ⟨z, hz⟩ := z
  rw [positionRegion, Subfunctor.iSup_obj, Set.mem_iUnion] at hz
  obtain ⟨j, x, hx⟩ := hz
  exact ⟨j, x, Subtype.ext hx⟩

/-- Points at two positions agree only if the positions do. -/
theorem eq_of_toRegion_eq {d : SimplexCategoryᵒᵖ} {j j' : J}
    {x : (positionPoints ω σ₀ (e j)).obj d} {x' : (positionPoints ω σ₀ (e j')).obj d}
    (h : (toParts ω σ₀ (e j)).app d x = (toParts ω σ₀ (e j')).app d x') : e j = e j' :=
  congrArg (fun p : Σ r : ULift.{w} (Fin (π.obj (σ₀.obj 0)).card),
    (positionPoints ω σ₀ r.down).obj d => p.1.down)
      ((toParts_bijective ω σ₀ d).1 (a₁ := ⟨⟨e j⟩, x⟩) (a₂ := ⟨⟨e j'⟩, x'⟩) h)

variable (ω σ₀) in
/-- **The points at distinct positions are the coproduct of those at each.** -/
theorem toRegion_bijective (he : Function.Injective e) (d : SimplexCategoryᵒᵖ) :
    Function.Bijective fun x : Σ j : ULift.{w} J, (positionPoints ω σ₀ (e j.down)).obj d =>
      (toRegion ω σ₀ e x.1.down).app d x.2 := by
  refine ⟨fun ⟨⟨j⟩, x⟩ ⟨⟨j'⟩, x'⟩ h => ?_, fun z => ?_⟩
  · replace h : (toParts ω σ₀ (e j)).app d x = (toParts ω σ₀ (e j')).app d x' :=
      congrArg Subtype.val h
    obtain rfl := he (eq_of_toRegion_eq h)
    obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1
      ((toParts_bijective ω σ₀ d).1 (a₁ := ⟨⟨e j⟩, x⟩) (a₂ := ⟨⟨e j⟩, x'⟩) h)).2
    rfl
  · obtain ⟨j, x, rfl⟩ := exists_toRegion_eq z
    exact ⟨⟨⟨j⟩, x⟩, rfl⟩

variable (ω σ₀) in
/-- All positions give all points. -/
theorem positionRegion_eq_top (he : Function.Surjective e) : positionRegion ω σ₀ e = ⊤ := by
  refine Subfunctor.ext (funext fun d => Set.eq_univ_of_forall fun z => ?_)
  obtain ⟨⟨⟨r⟩, x⟩, rfl⟩ := (toParts_bijective ω σ₀ d).2 z
  obtain ⟨j, rfl⟩ := he r
  exact ((toRegion ω σ₀ e j).app d x).2

variable {e₁ : J₁ → Fin (π.obj (σ₀.obj 0)).card} {e₂ : J₂ → Fin (π.obj (σ₀.obj 0)).card}

/-- Positions in the first family are among those of both. -/
theorem positionRegion_le_inl :
    positionRegion ω σ₀ e₁ ≤ positionRegion ω σ₀ (Sum.elim e₁ e₂) :=
  iSup_le fun j => le_iSup (fun j => Subcomplex.range (toParts ω σ₀ (Sum.elim e₁ e₂ j))) (Sum.inl j)

/-- Positions in the second family are among those of both. -/
theorem positionRegion_le_inr :
    positionRegion ω σ₀ e₂ ≤ positionRegion ω σ₀ (Sum.elim e₁ e₂) :=
  iSup_le fun j => le_iSup (fun j => Subcomplex.range (toParts ω σ₀ (Sum.elim e₁ e₂ j))) (Sum.inr j)

/-- **The points at two families of positions with none in common are a disjoint union.** -/
theorem sumElim_bijective_region (h : ∀ i j, e₁ i ≠ e₂ j) (d : SimplexCategoryᵒᵖ) :
    Function.Bijective (Sum.elim
      (fun x => (Subcomplex.homOfLE (positionRegion_le_inl (ω := ω) (e₁ := e₁) (e₂ := e₂))).app d x)
      fun x => (Subcomplex.homOfLE (positionRegion_le_inr (ω := ω) (e₁ := e₁) (e₂ := e₂))).app d
        x) := by
  refine ⟨?_, fun z => ?_⟩
  · rintro (x | x) (y | y) hxy
    · exact congrArg Sum.inl (Subtype.ext (congrArg Subtype.val hxy :))
    · obtain ⟨i, x', rfl⟩ := exists_toRegion_eq x
      obtain ⟨j, y', rfl⟩ := exists_toRegion_eq y
      exact absurd (eq_of_toRegion_eq (e := Sum.elim e₁ e₂) (j := .inl i) (j' := .inr j)
        (congrArg Subtype.val hxy :)) (h i j)
    · obtain ⟨i, x', rfl⟩ := exists_toRegion_eq x
      obtain ⟨j, y', rfl⟩ := exists_toRegion_eq y
      exact absurd (eq_of_toRegion_eq (e := Sum.elim e₁ e₂) (j := .inl j) (j' := .inr i)
        (congrArg Subtype.val hxy.symm :)) (h j i)
    · exact congrArg Sum.inr (Subtype.ext (congrArg Subtype.val hxy :))
  · obtain ⟨j | j, x, rfl⟩ := exists_toRegion_eq z
    · exact ⟨.inl ((toRegion ω σ₀ e₁ j).app d x), rfl⟩
    · exact ⟨.inr ((toRegion ω σ₀ e₂ j).app d x), rfl⟩

end LanglandsTheory

end
