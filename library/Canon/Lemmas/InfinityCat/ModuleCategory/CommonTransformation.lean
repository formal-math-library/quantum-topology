import Canon.Lemmas.InfinityCat.ModuleCategory.CommonStart
import Canon.Lemmas.InfinityCat.ModuleCategory.EndsRetraction
import Canon.Lemmas.InfinityCat.ModuleCategory.MapOfEndsUnique
import Canon.Lemmas.InfinityCat.ModuleCategory.PrescribedEnds

/-!
# Transformations to a common constant diagram

Let two diagrams of infinity-categories on `K × Δ¹` have the same start, and let the same map lead
between the ends of the fibrations that they classify.  Then both have a transformation to one
diagram that is constant along `Δ¹`; the transformations agree at the start and are invertible at
the end.

## Main results

* `InfinityCat.exists_gluedDiagram`, `InfinityCat.exists_gluedMap`: diagrams with the same start,
  and maps from what they classify, glue.
* `InfinityCat.ConnectsMaps.isInvertibleEdge`: where a transformation is invertible.
* `InfinityCat.exists_commonTransformation`: the two transformations.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open FurtherTheory InfinityCat.Straightening

noncomputable section

namespace InfinityCat

/-- The part over a simplicial subset is a simplicial subset. -/
theorem mono_partOf {K K' : SSet.{u}} {χ : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}
    {ψ : SSet.uliftFunctor.{u + 1, u}.obj K' ⟶ CatInfty.{u}} {r : K' ⟶ K} [Mono r]
    (h : ψ = SSet.uliftFunctor.{u + 1, u}.map r ≫ χ) : Mono (partOf h) :=
  ⟨fun x y e => (isPullback_partOf h).hom_ext e ((cancel_mono r).1 (by
    rw [Category.assoc, Category.assoc, ← (isPullback_partOf h).w, reassoc_of% e]))⟩

section Glue

variable {K W C : SSet.{u}} {l₁ l₂ : K ⊗ Δ[1] ⟶ W} [Mono l₁] [Mono l₂]
  (hl₀ : ι₀ ≫ l₁ = ι₀ ≫ l₂)
  (hl : ∀ d x, x ∈ Set.range (l₁.app d) ∨ x ∈ Set.range (l₂.app d))
  (hll : ∀ d x y, l₁.app d x = l₂.app d y → ∃ k, x = ι₀.app d k ∧ y = ι₀.app d k)
  {χ₁ χ₂ : SSet.uliftFunctor.{u + 1, u}.obj (K ⊗ Δ[1]) ⟶ CatInfty.{u}}
  {p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}
  (h₁ : p = SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ χ₁)
  (h₂ : p = SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ χ₂)

include hl hll h₁ h₂ in
/-- Two diagrams with the same start glue. -/
theorem exists_gluedDiagram : ∃ D : SSet.uliftFunctor.{u + 1, u}.obj W ⟶ CatInfty.{u},
    χ₁ = SSet.uliftFunctor.{u + 1, u}.map l₁ ≫ D ∧
      χ₂ = SSet.uliftFunctor.{u + 1, u}.map l₂ ≫ D := by
  have := SystemTransports.mono_uliftFunctor_map l₁
  have := SystemTransports.mono_uliftFunctor_map l₂
  obtain ⟨D, hD₁, hD₂⟩ := exists_desc_of_cover (k₁ := SSet.uliftFunctor.{u + 1, u}.map l₁)
    (k₂ := SSet.uliftFunctor.{u + 1, u}.map l₂) (f₁ := χ₁) (f₂ := χ₂) (fun d ⟨x⟩ => by
      rcases hl d x with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · exact Or.inl ⟨⟨y⟩, rfl⟩
      · exact Or.inr ⟨⟨y⟩, rfl⟩) (by
      rintro d ⟨x⟩ ⟨y⟩ hxy
      obtain ⟨k, rfl, rfl⟩ := hll d x y (congrArg ULift.down hxy)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (h₁.symm.trans h₂) d) ⟨k⟩)
  exact ⟨D, hD₁.symm, hD₂.symm⟩

variable {D : SSet.uliftFunctor.{u + 1, u}.obj W ⟶ CatInfty.{u}}
  (d₁ : χ₁ = SSet.uliftFunctor.{u + 1, u}.map l₁ ≫ D)
  (d₂ : χ₂ = SSet.uliftFunctor.{u + 1, u}.map l₂ ≫ D)

omit [Mono l₁] [Mono l₂] in
include hl in
/-- The elements of a glued diagram are those of its parts. -/
theorem exists_partOf_eq {d} (x : (catElements D).obj d) :
    x ∈ Set.range ((partOf d₁).app d) ∨ x ∈ Set.range ((partOf d₂).app d) := by
  rcases hl d ((catElements.proj D).app d x) with ⟨y, hy⟩ | ⟨y, hy⟩
  · obtain ⟨a, ha, -⟩ := exists_app_of_isPullback (isPullback_partOf d₁) x y hy.symm
    exact Or.inl ⟨a, ha⟩
  · obtain ⟨a, ha, -⟩ := exists_app_of_isPullback (isPullback_partOf d₂) x y hy.symm
    exact Or.inr ⟨a, ha⟩

include hl hll hl₀ in
/-- Maps from the elements of two diagrams that agree at the common start glue. -/
theorem exists_gluedMap {ρ₁ : catElements χ₁ ⟶ C} {ρ₂ : catElements χ₂ ⟶ C}
    (hρ : firstPart h₁ ≫ ρ₁ = firstPart h₂ ≫ ρ₂) :
    ∃ R : catElements D ⟶ C, partOf d₁ ≫ R = ρ₁ ∧ partOf d₂ ≫ R = ρ₂ := by
  have := mono_partOf d₁
  have := mono_partOf d₂
  refine exists_desc_of_cover (fun d x => exists_partOf_eq hl d₁ d₂ x) fun d x₁ x₂ hx => ?_
  have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (isPullback_partOf d₁).w d) x₁
  have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (isPullback_partOf d₂).w d) x₂
  obtain ⟨k, hk₁, hk₂⟩ := hll d ((catElements.proj χ₁).app d x₁) ((catElements.proj χ₂).app d x₂)
    (e₁.symm.trans ((congrArg ((catElements.proj D).app d) hx).trans e₂))
  obtain ⟨a₁, rfl, -⟩ := exists_app_of_isPullback (isPullback_partOf h₁) x₁ k hk₁
  obtain ⟨a₂, rfl, -⟩ := exists_app_of_isPullback (isPullback_partOf h₂) x₂ k hk₂
  have e : partOf h₁ ≫ partOf d₁ = partOf h₂ ≫ partOf d₂ :=
    (partOf_comp d₁ h₁).trans ((partOf_congr hl₀ _ _).trans (partOf_comp d₂ h₂).symm)
  have : Mono (ι₀ : K ⟶ K ⊗ Δ[1]) := mono_of_mono_fac (ι₀_fst K)
  have := mono_partOf h₂
  have hm : Function.Injective ((partOf h₂ ≫ partOf d₂).app d) :=
    (mono_iff_injective _).1 inferInstance
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, e] at hx
  obtain rfl := hm hx
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app hρ d) a₁
  rwa [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h

end Glue

/-- A transformation of diagrams is invertible where the map that it connects is an equivalence. -/
theorem ConnectsMaps.isInvertibleEdge {K W C Y : SSet.{u}} [Quasicategory K] [Quasicategory W]
    {q : C ⟶ K} (hq : IsCoCartesianFibration q) {r : W ⟶ K} {y : Y ⟶ C} {q' : Y ⟶ W}
    (sq : IsPullback y q' q r)
    {D : SSet.uliftFunctor.{u + 1, u}.obj W ⟶ CatInfty.{u}}
    {p₁ : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}
    {T : SSet.uliftFunctor.{u + 1, u}.obj (W ⊗ Δ[1]) ⟶ CatInfty.{u}}
    {t₀ : D = SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ T}
    {t₁ : SSet.uliftFunctor.{u + 1, u}.map r ≫ p₁ = SSet.uliftFunctor.{u + 1, u}.map ι₁ ≫ T}
    {g : catElements D ⟶ Y} {c' : catElements (SSet.uliftFunctor.{u + 1, u}.map r ≫ p₁) ⟶ Y}
    (hT : ConnectsMaps t₀ t₁ q' g c') {c : catElements p₁ ⟶ C}
    (hc : IsClassifyingEquivalence p₁ q c) (hc' : c' ≫ y = elementsPull CatObj.forget r p₁ ≫ c)
    {φ : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}} {j : K ⟶ W} (hj : j ≫ r = 𝟙 K)
    (h : φ = SSet.uliftFunctor.{u + 1, u}.map j ≫ D)
    (hg : IsEquivalenceOver (catElements.proj φ) q (partOf h ≫ g ≫ y)) (k : K _⦋0⦌) :
    IsInvertibleEdge (Edge.mk'
      (T.app _ ⟨SSet.yonedaEquiv (lift (SSet.const (j.app _ k)) (𝟙 Δ[1]))⟩)) := by
  have := hq.1
  have := (isCoCartesianFibration_catElementsProj φ).1
  subst h
  have hk : r.app _ (j.app _ k) = k := ConcreteCategory.congr_hom (NatTrans.congr_app hj _) k
  let s := T.app _ ⟨SSet.yonedaEquiv (lift (SSet.const (j.app _ k)) (𝟙 Δ[1]))⟩
  have key (k' : K _⦋0⦌) (hk' : r.app _ (j.app _ k) = k')
      (e : Edge (D.app _ ⟨j.app _ k⟩) (p₁.app _ ⟨k'⟩)) (he : e.edge = s) :
      AreNaturallyEquivalentOver q
        (catElements.inclusion (SSet.uliftFunctor.{u + 1, u}.map j ≫ D) k ≫
          partOf (r := j) rfl ≫ g ≫ y)
        ((CatInfty.functor e).hom ≫ catElements.inclusion p₁ k' ≫ c) := by
    subst hk'
    have h := (hT.areNaturallyEquivalentOver (hq.of_isPullback sq) (j.app _ k) e he).comp_of_comm
      (q := q) y r sq.w
    have hi : catElements.inclusion (SSet.uliftFunctor.{u + 1, u}.map j ≫ D) k ≫
        partOf (r := j) (χ := D) rfl = catElements.inclusion D (j.app _ k) :=
      (congrArg (_ ≫ ·) (Category.id_comp _)).trans (inclusion_comp_elementsPull D j k)
    simp only [Category.assoc] at h
    rw [hc'] at h
    refine (congrArg₂ (AreNaturallyEquivalentOver q) ?_ ?_).mpr h
    · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g ≫ y) hi)
    · exact congrArg ((CatInfty.functor e).hom ≫ ·) ((congrArg (· ≫ c)
        (inclusion_comp_elementsPull p₁ r (j.app _ k)).symm).trans (Category.assoc _ _ _))
  let w := j.app _ k
  let α : Edge ((ι₀ : W ⟶ W ⊗ Δ[1]).app _ w) ((ι₁ : W ⟶ W ⊗ Δ[1]).app _ w) :=
    Edge.mk (SSet.yonedaEquiv (lift (SSet.const w) (𝟙 Δ[1])))
      ((congrArg _ (congrArg SSet.yonedaEquiv (Category.comp_id _)).symm).trans
        ((δ_one_component (𝟙 _) w).trans rfl))
      ((congrArg _ (congrArg SSet.yonedaEquiv (Category.comp_id _)).symm).trans
        ((δ_zero_component (𝟙 _) w).trans rfl))
  let β := (Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj (W ⊗ Δ[1])) (ULift.up α.edge)
    (congrArg ULift.up α.src_eq) (congrArg ULift.up α.tgt_eq)).map T
  let e : Edge (D.app _ ⟨w⟩) (p₁.app _ ⟨k⟩) := Edge.mk s
    (β.src_eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app t₀ _) ⟨w⟩).symm)
    (β.tgt_eq.trans ((ConcreteCategory.congr_hom (NatTrans.congr_app t₁ _) ⟨w⟩).symm.trans
      (congrArg (fun k => p₁.app _ ⟨k⟩) hk)))
  refine isInvertibleEdge_of_edge_eq (f := e) rfl ?_
  exact isInvertibleEdge_of_areNaturallyEquivalentOver
    (p := SSet.uliftFunctor.{u + 1, u}.map j ≫ D) (f := 𝟙 _)
    ⟨isCoCartesianFibration_catElementsProj _, CatTransfer.isEquivalenceOver_refl _⟩ hc hg k e
    (by rw [Category.id_comp]; exact key k hk e rfl)

/-- A map that is an equivalence on the last end is one on every fibration equal to it. -/
theorem isEquivalenceOver_of_lastPart {K E F C : SSet.{u}} [Quasicategory K] {P : E ⟶ K ⊗ Δ[1]}
    (hP : IsCoCartesianFibration P) {q : C ⟶ K} {g : E ⟶ C}
    (h : IsEquivalenceOver (lastPart.proj P) q ((lastPart P).ι ≫ g)) {b : F ⟶ E} {r : F ⟶ K}
    (sq : IsPullback b r P ι₁) : IsEquivalenceOver r q (b ≫ g) := by
  have hl := isCoCartesianFibration_lastPart hP
  have hr := hP.of_isPullback sq
  have := hl.1
  have := hr.1
  have := quasicategory_of_innerFibration r
  let e := sq.isoIsPullback _ _ (FurtherNotions.AssociatedMap.isPullback_lastPart P)
  have he : IsEquivalenceOver r (lastPart.proj P) e.hom :=
    (isEquivalence_of_isIso e.hom).isEquivalenceOver hr hl
      (IsPullback.isoIsPullback_hom_snd _ _ _ _)
  have h := he.comp h hr
  rwa [← Category.assoc, IsPullback.isoIsPullback_hom_fst] at h

/-- Diagrams with the same start and the same map between their ends have transformations to one
constant diagram, which agree at the start and are invertible at the end. -/
theorem exists_commonTransformation {K C : SSet.{u}} [Quasicategory K] {q : C ⟶ K}
    (hq : IsCoCartesianFibration q)
    {χ₁ χ₂ : SSet.uliftFunctor.{u + 1, u}.obj (K ⊗ Δ[1]) ⟶ CatInfty.{u}}
    {p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}
    (h₁ : p = SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ χ₁)
    (h₂ : p = SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ χ₂)
    {f : catElements p ⟶ C} (hf₁ : IsMapOfEnds (catElements.proj χ₁) (firstPart h₁) q f)
    (hf₂ : IsMapOfEnds (catElements.proj χ₂) (firstPart h₂) q f) :
    ∃ (p₁ : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u})
      (T₁ T₂ : SSet.uliftFunctor.{u + 1, u}.obj ((K ⊗ Δ[1]) ⊗ Δ[1]) ⟶ CatInfty.{u}),
      SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ T₁ = χ₁ ∧
      SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ T₂ = χ₂ ∧
      SSet.uliftFunctor.{u + 1, u}.map ι₁ ≫ T₁ = SSet.uliftFunctor.{u + 1, u}.map (fst _ _) ≫ p₁ ∧
      SSet.uliftFunctor.{u + 1, u}.map ι₁ ≫ T₂ = SSet.uliftFunctor.{u + 1, u}.map (fst _ _) ≫ p₁ ∧
      SSet.uliftFunctor.{u + 1, u}.map (ι₀ ▷ Δ[1]) ≫ T₁ =
        SSet.uliftFunctor.{u + 1, u}.map (ι₀ ▷ Δ[1]) ≫ T₂ ∧
      (∀ k : K _⦋0⦌, IsInvertibleEdge (Edge.mk'
        (T₁.app _ ⟨SSet.yonedaEquiv (lift (SSet.const (ι₁.app _ k)) (𝟙 Δ[1]))⟩))) ∧
      ∀ k : K _⦋0⦌, IsInvertibleEdge (Edge.mk'
        (T₂.app _ ⟨SSet.yonedaEquiv (lift (SSet.const (ι₁.app _ k)) (𝟙 Δ[1]))⟩)) := by
  obtain ⟨W, l₁, l₂, r, hW, hl₁, hl₂, hr₁, hr₂, hl₀, hl, hll⟩ := exists_commonStart K
  have hχ₁ := isCoCartesianFibration_catElementsProj χ₁
  have hχ₂ := isCoCartesianFibration_catElementsProj χ₂
  obtain ⟨ρ₁, hρ₁, hρc₁, hρe₁, hρf₁⟩ := hf₁.exists_retraction hχ₁ (isPullback_firstPart h₁)
  obtain ⟨ρ₂, hρ₂, hρc₂, hρe₂, hρf₂⟩ := hf₂.exists_retraction hχ₂ (isPullback_firstPart h₂)
  obtain ⟨D, d₁, d₂⟩ := exists_gluedDiagram hl hll h₁ h₂
  have hD := isCoCartesianFibration_catElementsProj D
  obtain ⟨R, hR₁, hR₂⟩ := exists_gluedMap hl₀ hl hll h₁ h₂ d₁ d₂ (hρf₁.trans hρf₂.symm)
  have hR : R ≫ q = catElements.proj D ≫ r := by
    have e₁ : partOf d₁ ≫ R ≫ q = partOf d₁ ≫ catElements.proj D ≫ r := by
      rw [reassoc_of% hR₁, hρ₁, ← hr₁, ← Category.assoc (partOf d₁), (isPullback_partOf d₁).w,
        Category.assoc]
    have e₂ : partOf d₂ ≫ R ≫ q = partOf d₂ ≫ catElements.proj D ≫ r := by
      rw [reassoc_of% hR₂, hρ₂, ← hr₂, ← Category.assoc (partOf d₂), (isPullback_partOf d₂).w,
        Category.assoc]
    ext d x
    rcases exists_partOf_eq hl d₁ d₂ x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app e₁ d) y
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app e₂ d) y
  have hRc : ∀ e, IsCoCartesianEdge (catElements.proj D) e → IsCoCartesianEdge q (R.app _ e) := by
    intro e he
    rcases exists_partOf_eq hl d₁ d₂ e with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [← NatTrans.comp_app_apply, hR₁]
      exact hρc₁ y (IsCoCartesianEdge.of_isPullback (isPullback_partOf d₁) he)
    · rw [← NatTrans.comp_app_apply, hR₂]
      exact hρc₂ y (IsCoCartesianEdge.of_isPullback (isPullback_partOf d₂) he)
  obtain ⟨p₁, c, hc⟩ := exists_isClassifyingEquivalence hq
  have sq := IsPullback.of_hasPullback q r
  have hq' := hq.of_isPullback sq
  obtain ⟨c', hc', hc'e⟩ := hc.2.exists_baseChange (isCoCartesianFibration_catElementsProj p₁) hq
    (isPullback_elementsPull CatObj.forget r p₁) sq
  let g := sq.lift R (catElements.proj D) hR
  obtain ⟨T, t₀, t₁, hT⟩ := exists_connectsMaps (p := D) ⟨hq', hc'e⟩ (g := g) (sq.lift_snd _ _ _)
    fun e he => (isCoCartesianEdge_app_iff_of_isPullback hq sq _).1 (by
      rw [← NatTrans.comp_app_apply, sq.lift_fst]
      exact hRc e he)
  have key {l : K ⊗ Δ[1] ⟶ W} {χ : SSet.uliftFunctor.{u + 1, u}.obj (K ⊗ Δ[1]) ⟶ CatInfty.{u}}
      (d : χ = SSet.uliftFunctor.{u + 1, u}.map l ≫ D) (hr : l ≫ r = fst _ _)
      {ρ : catElements χ ⟶ C} (hR : partOf d ≫ R = ρ)
      (hρ : IsEquivalenceOver (lastPart.proj (catElements.proj χ)) q
        ((lastPart (catElements.proj χ)).ι ≫ ρ)) (k : K _⦋0⦌) : IsInvertibleEdge (Edge.mk'
        ((SSet.uliftFunctor.{u + 1, u}.map (l ▷ Δ[1]) ≫ T).app _
          ⟨SSet.yonedaEquiv (lift (SSet.const (ι₁.app _ k)) (𝟙 Δ[1]))⟩)) := by
    have h := hT.isInvertibleEdge hq sq hc hc' (j := ι₁ ≫ l) (by rw [Category.assoc, hr, ι₁_fst])
      (φ := SSet.uliftFunctor.{u + 1, u}.map ι₁ ≫ χ) (congrArg (_ ≫ ·) d) (by
        rw [sq.lift_fst, ← partOf_comp d rfl, Category.assoc, hR]
        exact isEquivalenceOver_of_lastPart (isCoCartesianFibration_catElementsProj χ) hρ
          (isPullback_partOf rfl)) k
    have e : SSet.yonedaEquiv (lift (SSet.const ((ι₁ ≫ l).app _ k)) (𝟙 Δ[1])) = (l ▷ Δ[1]).app _
        (SSet.yonedaEquiv (lift (SSet.const ((ι₁ : K ⟶ K ⊗ Δ[1]).app _ k)) (𝟙 Δ[1]))) := by
      rw [← SSet.yonedaEquiv_comp, lift_whiskerRight, SSet.const_comp]
      rfl
    refine isInvertibleEdge_of_edge_eq ?_ h
    exact congrArg (fun z => T.app (op ⦋1⦌) ⟨z⟩) e
  refine ⟨p₁, SSet.uliftFunctor.{u + 1, u}.map (l₁ ▷ Δ[1]) ≫ T,
    SSet.uliftFunctor.{u + 1, u}.map (l₂ ▷ Δ[1]) ≫ T, ?_, ?_, ?_, ?_, ?_, key d₁ hr₁ hR₁ hρe₁,
    key d₂ hr₂ hR₂ hρe₂⟩
  · rw [← Functor.map_comp_assoc, ι₀_comp, Functor.map_comp_assoc, ← t₀, ← d₁]
  · rw [← Functor.map_comp_assoc, ι₀_comp, Functor.map_comp_assoc, ← t₀, ← d₂]
  · rw [← Functor.map_comp_assoc, ι₁_comp, Functor.map_comp_assoc, ← t₁]
    exact congrArg (fun m => SSet.uliftFunctor.{u + 1, u}.map m ≫ p₁) hr₁
  · rw [← Functor.map_comp_assoc, ι₁_comp, Functor.map_comp_assoc, ← t₁]
    exact congrArg (fun m => SSet.uliftFunctor.{u + 1, u}.map m ≫ p₁) hr₂
  · rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← comp_whiskerRight,
      ← comp_whiskerRight, hl₀]

end InfinityCat
