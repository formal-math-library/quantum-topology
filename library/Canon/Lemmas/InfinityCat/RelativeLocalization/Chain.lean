import Canon.Lemmas.InfinityCat.RelativeLocalization.LastStep

/-!
# Localization of relative nerves over a chain

A natural transformation whose components are monomorphisms, surjective on vertices, with the
lifting property of localizations at a stable family of classes gives, over every chain
`b : Δ[n] ⟶ N(I)`, a map of pullbacks of relative nerves with the lifting property at the
vertical edges.  The proof is by induction on `n` (Hinich, *Dwyer–Kan localization revisited*,
2.1).

## Main results

* `InfinityCat.RelativeLocalization.surjective_totalMap_app`,
  `InfinityCat.RelativeLocalization.liftsInverting_totalMap_stdSimplex`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace InfinityCat.RelativeLocalization

open Monadicity LocalizationExistence
open Export (relativeNerve)

variable {I : Type u} [SmallCategory I] {F G : I ⥤ SSet.{u}}


/-- Over a point every simplex ends at the last vertex. -/
theorem surjective_totalMap_point (α : F ⟶ G)
    (hα : ∀ i, Function.Surjective ((α.app i).app (op ⦋0⦌)))
    (b : SSet.stdSimplex.obj ⦋0⦌ ⟶ nerve I) :
    Function.Surjective ((totalMap α b).app (op ⦋0⦌)) := by
  intro y
  obtain ⟨x, hx⟩ := hα (lastObj b (topSimplex ⦋0⦌)) ((totalPush b G).app _ y)
  let f : SSet.stdSimplex.obj ⦋0⦌ ⟶ F.obj (lastObj b (topSimplex ⦋0⦌)) :=
    SSet.yonedaEquiv.symm x
  let B : (SSet.stdSimplex.{u}.obj ⦋0⦌).Subcomplex := ⊥
  have hlast : ∀ (k : SimplexCategory) (a : (SSet.stdSimplex.{u}.obj ⦋0⦌).obj (op k)),
      a ∉ B.obj (op k) →
        (SSet.stdSimplex.objEquiv a).toOrderHom (Fin.last k.len) = Fin.last (⦋0⦌ : SimplexCategory).len :=
    fun k a _ => Subsingleton.elim (α := Fin 1) _ _
  let σ : (B : SSet.{u}) ⟶ relativeNerve F :=
    { app := fun m => ↾fun z => z.2.elim
      naturality := fun m m' θ => ConcreteCategory.hom_ext _ _ fun z => z.2.elim }
  obtain ⟨Λ, hΛ, -, hΛl⟩ := exists_extension_over_last b (𝟙 _) hlast σ
    (by ext m z; exact z.2.elim) f (by ext m z; exact z.2.elim)
  let s : SSet.stdSimplex.obj ⦋0⦌ ⟶ (total b F : SSet.{u}) := totalLift (𝟙 _) Λ hΛ
  refine ⟨SSet.yonedaEquiv s, ?_⟩
  have h : s ≫ totalMap α b = SSet.yonedaEquiv.symm y := by
    refine total_hom_ext_over_last b (hom_ext_vertices fun _ => Subsingleton.elim (α := Fin 1) _ _)
      (B := B) (fun k a _ => Subsingleton.elim (α := Fin 1) _ _) (by ext m z; exact z.2.elim) ?_
    have hsσ : (s ≫ totalValue b F) ≫ Export.relativeNerve.proj F =
        (s ≫ totalBase b F) ≫ b :=
      (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) (totalValue_proj b F)).trans
        (Category.assoc _ _ _).symm)
    have hs : s ≫ totalPush b F = f :=
      (comp_pushLast b s _ _ (totalValue_proj b F) hsσ).symm.trans
        ((pushLast_congr b rfl rfl hsσ hΛ).trans hΛl)
    rw [Category.assoc, totalMap_totalPush, ← Category.assoc, hs, ← SSet.yonedaEquiv.injective.eq_iff,
      SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, hx]
  rw [← SSet.yonedaEquiv_comp, h, Equiv.apply_symm_apply]

/-- The map of pullbacks is surjective on vertices. -/
theorem surjective_totalMap_app {K : SSet.{u}} (α : F ⟶ G)
    (hα : ∀ i, Function.Surjective ((α.app i).app (op ⦋0⦌))) (b : K ⟶ nerve I) :
    Function.Surjective ((totalMap α b).app (op ⦋0⦌)) := by
  intro y
  let c : SSet.stdSimplex.obj ⦋0⦌ ⟶ K := SSet.yonedaEquiv.symm y.1.1
  have hc : c.app (op ⦋0⦌) (topSimplex ⦋0⦌) = y.1.1 :=
    Equiv.apply_symm_apply SSet.yonedaEquiv y.1.1
  let y₀ : (total (c ≫ b) G : SSet.{u}) _⦋0⦌ :=
    ⟨(topSimplex ⦋0⦌, y.1.2), (congrArg (b.app (op ⦋0⦌)) hc).trans y.2⟩
  obtain ⟨x, hx⟩ := surjective_totalMap_point α hα (c ≫ b) y₀
  refine ⟨(totalPullback c b F).app _ x, ?_⟩
  have e := ConcreteCategory.congr_hom
    (NatTrans.congr_app (totalPullback_totalMap c b α) (op ⦋0⦌)) x
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.comp_app,
    ConcreteCategory.comp_apply, hx] at e
  exact e.trans (Subtype.ext (Prod.ext hc rfl))

/-- The restricted map is surjective on vertices. -/
theorem surjective_lowMap_app {n : SimplexCategory} (b : SSet.stdSimplex.obj n ⟶ nerve I)
    (α : F ⟶ G) (hα : ∀ i, Function.Surjective ((α.app i).app (op ⦋0⦌))) :
    Function.Surjective ((lowMap b α).app (op ⦋0⦌)) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := surjective_totalMap_app α hα b y
  exact ⟨⟨x, hy⟩, rfl⟩

/-- The part of `Δ[n + 1]` away from the last vertex, as the face opposite to it. -/
noncomputable def lowFace (n : ℕ) :
    (low ⦋n + 1⦌ : SSet.{u}) ⟶ SSet.stdSimplex.obj ⦋n⦌ where
  app _ := ↾fun d => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => ((SSet.stdSimplex.objEquiv d.1).toOrderHom i).castPred (d.2 i),
      fun _ _ h => Fin.le_def.2 (Fin.le_def.1
        ((SSet.stdSimplex.objEquiv d.1).toOrderHom.monotone h))⟩)
  naturality _ _ _ := rfl

theorem lowFace_δ (n : ℕ) :
    lowFace n ≫ SSet.stdSimplex.map (SimplexCategory.δ (Fin.last (n + 1))) =
      (low ⦋n + 1⦌).ι := by
  ext m d
  refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun i => ?_)))
  change (Fin.last (n + 1)).succAbove _ = _
  rw [Fin.succAbove_last]
  exact Fin.ext rfl

theorem δ_mem_low (n : ℕ) {m : SimplexCategoryᵒᵖ} (d : (SSet.stdSimplex.{u}.obj ⦋n⦌).obj m) :
    (SSet.stdSimplex.map (SimplexCategory.δ (Fin.last (n + 1)))).app m d ∈
      (low ⦋n + 1⦌).obj m := by
  intro i h
  change (Fin.last (n + 1)).succAbove _ = _ at h
  exact Fin.succAbove_ne _ _ h

/-- The pullback over the face opposite to the last vertex, inside the part away from it. -/
noncomputable def faceToLow (n : ℕ) (b : SSet.stdSimplex.obj ⦋n + 1⦌ ⟶ nerve I)
    (F : I ⥤ SSet.{u}) :
    (total (SSet.stdSimplex.map (SimplexCategory.δ (Fin.last (n + 1))) ≫ b) F : SSet.{u}) ⟶
      (lowTotal b F : SSet.{u}) :=
  Subcomplex.lift (totalPullback _ b F) (by rintro m _ ⟨x, rfl⟩; exact δ_mem_low n x.1.1)

instance isIso_faceToLow (n : ℕ) (b : SSet.stdSimplex.obj ⦋n + 1⦌ ⟶ nerve I)
    (F : I ⥤ SSet.{u}) : IsIso (faceToLow n b F) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro m
  rw [isIso_iff_bijective]
  refine ⟨fun x y h => ?_, fun z => ?_⟩
  · have h' := congrArg (fun z : (lowTotal b F : SSet.{u}).obj m => z.1.1) h
    refine Subtype.ext (Prod.ext ?_ (congrArg Prod.snd h' :))
    refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i => Fin.succAbove_right_injective (p := Fin.last (n + 1)) ?_)))
    exact congrArg (fun d => (SSet.stdSimplex.objEquiv d).toOrderHom i) (congrArg Prod.fst h' :)
  · have e := ConcreteCategory.congr_hom (NatTrans.congr_app (lowFace_δ n) m) ⟨z.1.1.1, z.2⟩
    exact ⟨⟨((lowFace n).app m ⟨z.1.1.1, z.2⟩, z.1.1.2),
      (congrArg (b.app m) e).trans z.1.2⟩, Subtype.ext (Subtype.ext (Prod.ext e rfl))⟩

/-- **Localization of relative nerves over a chain.** -/
theorem liftsInverting_totalMap_stdSimplex (L : F ⟶ G) [∀ i, Mono (L.app i)]
    {W : ∀ i, (F.obj i) _⦋1⦌ → Prop}
    (hW : ∀ ⦃i j : I⦄ (f : i ⟶ j) (e), W i e → W j ((F.map f).app _ e))
    (hL : ∀ i, LiftsInverting (W i) (L.app i))
    (hLv : ∀ i, Function.Surjective ((L.app i).app (op ⦋0⦌))) (n : ℕ)
    (b : SSet.stdSimplex.obj ⦋n⦌ ⟶ nerve I) :
    LiftsInverting (vertical W b) (totalMap L b) := by
  induction n with
  | zero =>
    refine liftsInverting_totalMap_of_low b L hW hL hLv (surjective_lowMap_app b L hLv) ?_
    have hempty : ∀ (H : I ⥤ SSet.{u}) (m : SimplexCategoryᵒᵖ),
        IsEmpty ((lowTotal b H : SSet.{u}).obj m) := fun H m =>
      ⟨fun x => x.2 0 (Subsingleton.elim (α := Fin 1) _ _)⟩
    have : IsIso (lowMap b L) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro m
      rw [isIso_iff_bijective]
      exact ⟨fun x => (hempty F m).elim x, fun y => (hempty G m).elim y⟩
    exact liftsInverting_of_innerAnodyne _ _
      (MorphismProperty.of_isIso innerAnodyneExtensions.{u} (lowMap b L))
  | succ n ih =>
    refine liftsInverting_totalMap_of_low b L hW hL hLv (surjective_lowMap_app b L hLv) ?_
    intro E _ k u v huv hv
    refine (ih _).of_isIso (faceToLow n b F) (faceToLow n b G) ?_ E k u v huv fun l e he => ?_
    · rfl
    · obtain ⟨c, hc, rfl⟩ := he
      exact hv l _ (vertical_totalPullback W _ b hc)

end InfinityCat.RelativeLocalization
