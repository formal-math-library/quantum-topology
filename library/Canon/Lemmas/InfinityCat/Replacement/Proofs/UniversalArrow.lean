import Canon.InfinityCat.PresentableTensor.Proofs.UniversalArrow
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.Replacement.BaseSections
import Canon.Lemmas.InfinityCat.SectionsUniversalArrow.RelativeNerve
import Canon.Lemmas.InfinityCat.UniversalArrowFullyFaithful

/-!
# Universal arrows of sections from those of the values of a replacement

Let diagrams `P₀ ⟶ P` lie over `r₀ : K₀ ⟶ K`, with coCartesian sections descending to `K₀` and
`K` along the replacements.  If the restrictions of a section over `K₀` to the values of `P₀`
have universal arrows to restriction along `P₀ j ⟶ P j`, stable along the arrows of the index
category, it has a universal arrow to restriction along `r₀`: partial left adjoints to restriction
glue along a cover when they commute with base change.

## Main results

* `InfinityCat.replacement.exists_isUniversalArrow_restriction`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.MarkedPair (sectionsOver restriction familyOver Descends)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat.replacement

open Export (RelativeNerveSimplex relativeNerve)

variable {J : Type u} [SmallCategory J] {P P₀ : Jᵒᵖ ⥤ SSet.{u}} {K K₀ X S : SSet.{u}}
  {q : X ⟶ S} {v : K ⟶ S} {v₀ : K₀ ⟶ S} {ε : P ⟶ (Functor.const Jᵒᵖ).obj K}
  {ε₀ : P₀ ⟶ (Functor.const Jᵒᵖ).obj K₀} [Quasicategory S]

variable (ε v) in
/-- Sections over the base, as sections of the relative nerve. -/
abbrev baseSectionsMap (hq : IsCoCartesianFibration q) : sectionsOver q v ⟶
    (sectionsOver (Export.relativeNerve.proj (sectionsDiagram q v ε)) (𝟙 (nerve J)) : SSet.{u}) :=
  restriction q (desc ε) (rfl : desc ε ≫ v = desc ε ≫ v) ≫ (sectionsIso v ε hq).hom

/-- Under descent, sections over the base are sections of the relative nerve. -/
theorem isEquivalence_baseSectionsMap (hq : IsCoCartesianFibration q)
    (hd : Descends q v (desc ε)) : IsEquivalence (baseSectionsMap v ε hq) :=
  have := MarkedPair.quasicategory_sectionsOver hq.1 (desc ε ≫ v)
  IsEquivalence.comp hd (isEquivalence_of_isIso (sectionsIso v ε hq).hom)

/-- The map of sections of the relative nerves is restriction on the bases. -/
theorem baseSectionsMap_sectionsMap (hq : IsCoCartesianFibration q) (α : P₀ ⟶ P) (r₀ : K₀ ⟶ K)
    (h : r₀ ≫ v = v₀) (hαε : ∀ i, α.app i ≫ ε.app i = ε₀.app i ≫ r₀)
    (hα : ∀ j, α.app (op j) ≫ levelBase ε v j = levelBase ε₀ v₀ j)
    (hU : ∀ e, IsCoCartesianEdge (Export.relativeNerve.proj (sectionsDiagram q v ε)) e →
      IsCoCartesianEdge (Export.relativeNerve.proj (sectionsDiagram q v₀ ε₀))
        ((Monadicity.nerveMapNat (sectionsDiagramMap α hα)).app _ e)) :
    baseSectionsMap v ε hq ≫ fibreMap (sectionsMap (g := fst (nerve J) (Δ[0] : SSet.{u}) ≫ 𝟙 _)
        (Monadicity.nerveMapNat_proj (sectionsDiagramMap (q := q) α hα)) hU)
        (sectionsMap_base _ _) (stdSimplex.obj₀Equiv.symm 0) =
      restriction q r₀ h ≫ baseSectionsMap v₀ ε₀ hq := by
  have hr : map (Q := P) (𝟭 J) α ≫ desc ε = desc ε₀ ≫ r₀ := by
    ext n s
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hαε _) n) _
  have hr' : map (Q := P) (𝟭 J) α ≫ desc ε ≫ v = desc ε₀ ≫ v₀ := by
    rw [← Category.assoc, hr, Category.assoc, h]
  have hR : restriction q r₀ h ≫ restriction q (desc ε₀) (rfl : desc ε₀ ≫ v₀ = desc ε₀ ≫ v₀) =
      restriction q (desc ε) (rfl : desc ε ≫ v = desc ε ≫ v) ≫ restriction q _ hr' := by
    rw [MarkedPair.restriction_comp, MarkedPair.restriction_comp]
    simp only [hr]
  have key : ∀ {F : J ⥤ SSet.{u}} {T : SSet.{u}}
      (φ : T ⟶ (sectionsOver (Export.relativeNerve.proj F) (𝟙 (nerve J)) : SSet.{u})),
      fibreSections.family φ = nerve J ◁ φ ≫ familyOver _ (𝟙 (nerve J)) := fun φ => by
    rw [fibreSections.family, Category.assoc, MonoidalClosed.uncurry_natural_left]
  refine fibreSections.hom_ext ?_
  rw [fibreSections.family_sectionsMap, key, key, baseSectionsMap, baseSectionsMap,
    ← Category.assoc (restriction q r₀ h), hR, Category.assoc,
    MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc, ← sectionsIso_hom_natural hq α hα _ rfl hr']
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- **Universal arrows to restriction from those on the values of replacements.** -/
theorem exists_isUniversalArrow_restriction (hq : IsCoCartesianFibration q) (α : P₀ ⟶ P)
    (r₀ : K₀ ⟶ K) (h : r₀ ≫ v = v₀) (hαε : ∀ i, α.app i ≫ ε.app i = ε₀.app i ≫ r₀)
    (hα : ∀ j, α.app (op j) ≫ levelBase ε v j = levelBase ε₀ v₀ j)
    (hd : Descends q v (desc ε)) (hd₀ : Descends q v₀ (desc ε₀))
    (M : (sectionsOver q v₀ : SSet.{u}) _⦋0⦌)
    (hfree : ∀ j, ∃ (x : (sectionsOver q (levelBase ε v j) : SSet.{u}) _⦋0⦌)
      (a : Edge ((restriction q (ε₀.app (op j)) (rfl : _ ≫ v₀ = levelBase ε₀ v₀ j)).app _ M)
        ((restriction q (α.app (op j)) (hα j)).app _ x)),
      IsUniversalArrow (restriction q (α.app (op j)) (hα j)) a)
    (hstable : ∀ {i j : J} (e : i ⟶ j) (x : (sectionsOver q (levelBase ε v i) : SSet.{u}) _⦋0⦌)
      (a : Edge ((restriction q (ε₀.app (op i)) (rfl : _ ≫ v₀ = levelBase ε₀ v₀ i)).app _ M)
        ((restriction q (α.app (op i)) (hα i)).app _ x))
      (a' : Edge ((restriction q (ε₀.app (op j)) (rfl : _ ≫ v₀ = levelBase ε₀ v₀ j)).app _ M)
        ((restriction q (α.app (op j)) (hα j)).app _
          ((restriction q (P.map e.op) (map_op_levelBase e)).app _ x))),
      a'.edge = (restriction q (P₀.map e.op) (map_op_levelBase e)).app _ a.edge →
        IsUniversalArrow (restriction q (α.app (op i)) (hα i)) a →
          IsUniversalArrow (restriction q (α.app (op j)) (hα j)) a') :
    ∃ (B : (sectionsOver q v : SSet.{u}) _⦋0⦌) (a : Edge M ((restriction q r₀ h).app _ B)),
      IsUniversalArrow (restriction q r₀ h) a := by
  have hF : ∀ j, Quasicategory ((sectionsDiagram q v ε).obj j) := fun j =>
    MarkedPair.quasicategory_sectionsOver hq.1 _
  have hG : ∀ j, Quasicategory ((sectionsDiagram q v₀ ε₀).obj j) := fun j =>
    MarkedPair.quasicategory_sectionsOver hq.1 _
  let μ := sectionsDiagramMap (q := q) α hα
  let σ := nerve J ◁ baseSectionsMap v₀ ε₀ hq ≫ familyOver _ (𝟙 (nerve J))
  let m : ∀ j, (sectionsOver q (levelBase ε₀ v₀ j) : SSet.{u}) _⦋0⦌ := fun j =>
    (restriction q (ε₀.app (op j)) (rfl : _ ≫ v₀ = levelBase ε₀ v₀ j)).app _ M
  let y : nerve J ⟶ relativeNerve (sectionsDiagram q v₀ ε₀) := lift (𝟙 _) (SSet.const M) ≫ σ
  have hm : ∀ {i j : J} (f : i ⟶ j), ((sectionsDiagram q v₀ ε₀).map f).app _ (m i) = m j := by
    intro i j f
    refine ConcreteCategory.congr_hom (NatTrans.congr_app (?_ :
      restriction q (ε₀.app (op i)) (rfl : _ ≫ v₀ = levelBase ε₀ v₀ i) ≫
          restriction q (P₀.map f.op) (map_op_levelBase f) =
        restriction q (ε₀.app (op j)) (rfl : _ ≫ v₀ = levelBase ε₀ v₀ j)) _) M
    rw [MarkedPair.restriction_comp]
    congr 1
    exact (ε₀.naturality f.op).trans (Category.comp_id _)
  have hyp : y ≫ Export.relativeNerve.proj _ = 𝟙 _ := by
    rw [Category.assoc, restriction_sectionsIso_proj, lift_fst]
  have hys : ∀ (k : SimplexCategory) (c : (nerve J).obj (op k)), y.app (op k) c =
      σ.app (op k) (c, (SSet.const M : nerve J ⟶ _).app (op k) c) := fun _ _ => rfl
  have hσ : σ ≫ Export.relativeNerve.proj (sectionsDiagram q v₀ ε₀) = fst _ _ :=
    restriction_sectionsIso_proj hq
  have hy₀ : ∀ j, y.app _ (Monadicity.objVertex j) =
      (Monadicity.valueIncl (sectionsDiagram q v₀ ε₀) j).app _ (m j) := by
    intro j
    let w := (SSet.const M : nerve J ⟶ _).app (op ⦋0⦌) (Monadicity.objVertex j)
    have hc : (Monadicity.simplexAt σ (k := ⦋0⦌) (Monadicity.objVertex j, w)).chain.obj
        (Fin.last 0) = j :=
      congrArg (fun c : ComposableArrows J 0 => c.obj (Fin.last 0))
        (Monadicity.simplexAt_chain σ hσ (k := ⦋0⦌) (Monadicity.objVertex j, w))
    refine (hys _ _).trans ((Monadicity.eq_valueIncl hc).trans
      (congrArg ((Monadicity.valueIncl (sectionsDiagram q v₀ ε₀) j).app _) ?_))
    refine (lastValue_restriction hq (k := ⦋0⦌) (Monadicity.objVertex j) w hc).trans ?_
    exact congrArg _ (MapSpace.const_app_vertex M _)
  have hy₁ : ∀ {i j : J} (f : i ⟶ j) (hc : (show RelativeNerveSimplex _ ⦋1⦌ from
      y.app _ (Monadicity.homEdge f)).chain.obj (Fin.last 1) = j),
      Monadicity.lastValue (show RelativeNerveSimplex _ ⦋1⦌ from
        y.app _ (Monadicity.homEdge f)) hc =
          ((sectionsDiagram q v₀ ε₀).obj j).σ 0 (m j) := by
    intro i j f hc
    let w := (SSet.const M : nerve J ⟶ _).app (op ⦋1⦌) (Monadicity.homEdge f)
    have hc' : (Monadicity.simplexAt σ (k := ⦋1⦌) (Monadicity.homEdge f, w)).chain.obj
        (Fin.last 1) = j :=
      congrArg (fun c : ComposableArrows J 1 => c.obj (Fin.last 1))
        (Monadicity.simplexAt_chain σ hσ (k := ⦋1⦌) (Monadicity.homEdge f, w))
    refine (Monadicity.lastValue_congr (hys ⦋1⦌ (Monadicity.homEdge f)) hc hc').trans ?_
    refine (lastValue_restriction hq (k := ⦋1⦌) (Monadicity.homEdge f) w hc').trans ?_
    refine (congrArg _ (const_app_one M (Monadicity.homEdge f))).trans ?_
    exact σ_naturality_apply _ 0 M
  have hY : fibreSections.family (SSet.const ((baseSectionsMap v₀ ε₀ hq).app _ M) : Δ[0] ⟶ _) =
      fst (nerve J) Δ[0] ≫ y := by
    rw [fibreSections.family, Category.assoc, MonoidalClosed.uncurry_natural_left,
      ← const_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← Category.assoc (fst (nerve J) Δ[0]),
      show fst (nerve J) (Δ[0] : SSet.{u}) ≫ lift (𝟙 _) (SSet.const M) = nerve J ◁ SSet.const M from
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [comp_const])]
  obtain ⟨A, e, he⟩ := RelativeNerve.exists_isUniversalArrow_nerveMapNat hF hG μ m hm hyp hy₀ hy₁
    ((baseSectionsMap v₀ ε₀ hq).app _ M) hY hfree (fun f z a a' h₁ h₂ => hstable f z a a' h₁ h₂)
  let Φ := baseSectionsMap v ε hq
  let Φ₀ := baseSectionsMap v₀ ε₀ hq
  let R := restriction q r₀ h
  have hΦ : IsEquivalence Φ := isEquivalence_baseSectionsMap hq hd
  have hΦ₀ : IsEquivalence Φ₀ := isEquivalence_baseSectionsMap hq hd₀
  have := MarkedPair.quasicategory_sectionsOver hq.1 v
  have := MarkedPair.quasicategory_sectionsOver hq.1 v₀
  have hp : ∀ (H : J ⥤ SSet.{u}), (∀ j, Quasicategory (H.obj j)) →
      Quasicategory (sectionsOver (Export.relativeNerve.proj H) (𝟙 (nerve J)) : SSet.{u}) :=
    fun H hH => MarkedPair.quasicategory_sectionsOver (Monadicity.innerFibration_proj H hH) _
  have := hp _ hF
  have := hp _ hG
  -- replace the source by the image of a section over the base
  obtain ⟨-, -, Ψ, -, η, η₀, η₁, hη⟩ := id hΦ
  let B := Ψ.app _ A
  let γ : Edge (Φ.app _ B) A := MapEdge.component η η₀ η₁ A
  have hγ : IsInvertibleEdge γ := isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hη A)
  obtain ⟨I⟩ := hγ.nonempty_invStruct
  have : IsIso (HomotopyCategory.homMk I.inv.toTruncated) :=
    (SSet.isInvertibleEdge_iff_isIso_homMk I.inv).1
      (SSet.JoyalHorn.nonempty_invStruct_of_edge_eq (e := I.inv) rfl
        ⟨⟨γ, I.invHomId, I.homInvId⟩⟩)
  let U := fibreMap (sectionsMap (g := fst (nerve J) (Δ[0] : SSet.{u}) ≫ 𝟙 _)
    (Monadicity.nerveMapNat_proj μ) (Monadicity.mapsCoCartesianEdges_nerveMapNat hF hG μ))
    (sectionsMap_base _ _) (stdSimplex.obj₀Equiv.symm 0)
  obtain ⟨e₁, he₁⟩ := TwoCells.exists_homMk_eq
    (E := (sectionsOver (Export.relativeNerve.proj (sectionsDiagram q v₀ ε₀)) (𝟙 (nerve J)) :
      SSet.{u}))
    (HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk (I.inv.map U).toTruncated)
  have hu₁ : IsUniversalArrow U e₁ := he.of_homMk_eq I.inv he₁.symm
  have hu₂ : IsUniversalArrow (Φ ≫ U) (d := B) e₁ := hu₁.comp_of_compStruct
    (isUniversalArrow_id_of_isHomotopyEquivalence Φ fun w =>
      isFullyFaithful_iff.1 hΦ.isFullyFaithful_mapSpace B w)
    ((Edge.map_id (Φ.app _ B) U).symm ▸ Edge.CompStruct.compId e₁)
  obtain ⟨e₂, hu₃⟩ : ∃ e₂ : Edge (Φ₀.app _ M) ((R ≫ Φ₀).app _ B),
      IsUniversalArrow (R ≫ Φ₀) e₂ := by
    have key : ∀ {G : _ ⟶ (sectionsOver
        (Export.relativeNerve.proj (sectionsDiagram q v₀ ε₀)) (𝟙 (nerve J)) : SSet.{u})},
        Φ ≫ U = G → ∃ e₂ : Edge (Φ₀.app _ M) (G.app _ B), IsUniversalArrow G e₂ := by
      rintro _ rfl
      exact ⟨e₁, hu₂⟩
    exact key (baseSectionsMap_sectionsMap hq α r₀ h hαε hα
      (Monadicity.mapsCoCartesianEdges_nerveMapNat hF hG μ))
  -- lift the arrow along the equivalence on the bases
  obtain ⟨a, ⟨s⟩⟩ := (isUniversalArrow_id_of_isHomotopyEquivalence Φ₀
    fun w => isFullyFaithful_iff.1 hΦ₀.isFullyFaithful_mapSpace M w).exists_compStruct
        (y := R.app _ B) e₂
  refine ⟨B, a, IsUniversalArrow.of_map_fullyFaithful hΦ₀.isFullyFaithful_mapSpace
    (hu₃.congr_homMk ?_)⟩
  refine ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s⟩).symm.trans ?_
  exact (congrArg (· ≫ _) (HomotopyCategory.homMk_id _)).trans (Category.id_comp _)

end InfinityCat.replacement
