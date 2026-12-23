import Canon.Lemmas.InfinityCat.Replacement.Proofs.UniversalArrow
import Canon.Lemmas.InfinityCat.SectionsUniversalArrow.Given

/-!
# Arrows of sections that are universal on all values of a replacement

Let diagrams `P₀ ⟶ P` lie over `r₀ : K₀ ⟶ K`, with coCartesian sections descending to `K₀` and
`K` along the replacements.  An arrow from a section over `K₀` to the restriction of one over `K`
is universal as soon as its restrictions to all values of the diagrams are: universality can be
tested on a cover, without any base change.

## Main results

* `InfinityCat.replacement.isUniversalArrow_restriction`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.MarkedPair (sectionsOver restriction familyOver Descends)

noncomputable section

namespace InfinityCat.replacement

variable {J : Type u} [SmallCategory J] {P P₀ : Jᵒᵖ ⥤ SSet.{u}} {K K₀ X S : SSet.{u}}
  {q : X ⟶ S} {v : K ⟶ S} {v₀ : K₀ ⟶ S} {ε : P ⟶ (Functor.const Jᵒᵖ).obj K}
  {ε₀ : P₀ ⟶ (Functor.const Jᵒᵖ).obj K₀} [Quasicategory S]

/-- The value at an index of a section over the base is its restriction there. -/
theorem lift_baseSectionsMap (hq : IsCoCartesianFibration q) (j : J) :
    lift (SSet.const (Monadicity.objVertex j)) (𝟙 _) ≫
        nerve J ◁ baseSectionsMap v ε hq ≫ familyOver _ (𝟙 (nerve J)) =
      restriction q (ε.app (op j)) (rfl : ε.app (op j) ≫ v = levelBase ε v j) ≫
        Monadicity.valueIncl (sectionsDiagram q v ε) j := by
  have hp := restriction_sectionsIso_proj (ε := ε) (v := v) hq
  refine Monadicity.hom_ext (b := SSet.const (Monadicity.objVertex j))
    (by rw [Category.assoc, hp, lift_fst])
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Monadicity.valueIncl_proj j)).trans
      (comp_const _ _))) fun k a => ?_
  refine (lastValue_restriction hq (k := k) ((SSet.const (Monadicity.objVertex j) :
    (sectionsOver q v : SSet.{u}) ⟶ _).app (op k) a) a _).trans ?_
  exact congrArg (fun φ : Monadicity.Family _ _ => φ.val k ((restriction q (ε.app (op j))
    (rfl : ε.app (op j) ≫ v = levelBase ε v j)).app (op k) a))
      (Monadicity.constFamily (sectionsDiagram q v ε) j).ofHom_toHom.symm

/-- The value at an index of a family of sections over the base. -/
theorem lift_family_baseSectionsMap (hq : IsCoCartesianFibration q) (j : J) {L : SSet.{u}}
    (f : L ⟶ sectionsOver q v) :
    lift (SSet.const (Monadicity.objVertex j)) (𝟙 L) ≫
        fibreSections.family (f ≫ baseSectionsMap v ε hq) =
      f ≫ restriction q (ε.app (op j)) (rfl : ε.app (op j) ≫ v = levelBase ε v j) ≫
        Monadicity.valueIncl (sectionsDiagram q v ε) j := by
  have h : lift (SSet.const (Monadicity.objVertex j)) (𝟙 L) ≫ nerve J ◁ f =
      f ≫ lift (SSet.const (Monadicity.objVertex j)) (𝟙 _) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const]) (by simp)
  rw [← lift_baseSectionsMap hq j, ← reassoc_of% h, fibreSections.family_comp,
    fibreSections.family, Category.assoc, MonoidalClosed.uncurry_natural_left]

/-- The value at an index of a simplex of sections over the base. -/
theorem yonedaEquiv_baseSectionsMap (hq : IsCoCartesianFibration q) (j : J) {n : ℕ}
    (w : (sectionsOver q v : SSet.{u}) _⦋n⦌) :
    SSet.yonedaEquiv (lift (SSet.const (Monadicity.objVertex j)) (𝟙 _) ≫
        fibreSections.family (SSet.yonedaEquiv.symm ((baseSectionsMap v ε hq).app _ w))) =
      (Monadicity.valueIncl (sectionsDiagram q v ε) j).app _
        ((restriction q (ε.app (op j)) (rfl : _ ≫ v = levelBase ε v j)).app _ w) := by
  rw [← SSet.yonedaEquiv_symm_comp, lift_family_baseSectionsMap, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply]
  rfl

/-- The value at an index of a section over the base, as a vertex. -/
theorem family_const_baseSectionsMap (hq : IsCoCartesianFibration q) (j : J)
    (w : (sectionsOver q v : SSet.{u}) _⦋0⦌) :
    (fibreSections.family (SSet.const ((baseSectionsMap v ε hq).app _ w) : Δ[0] ⟶ _)).app _
        (Monadicity.objVertex j, stdSimplex.obj₀Equiv.symm 0) =
      (Monadicity.valueIncl (sectionsDiagram q v ε) j).app _
        ((restriction q (ε.app (op j)) (rfl : _ ≫ v = levelBase ε v j)).app _ w) := by
  refine Eq.trans ?_ (yonedaEquiv_baseSectionsMap hq j w)
  rw [yonedaEquiv_symm_zero, SSet.yonedaEquiv_comp]
  refine congrArg ((fibreSections.family _).app _) (Prod.ext ?_ ?_)
  · exact (SSet.yonedaEquiv_const _).symm
  · exact SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _

/-- **An arrow of sections is universal to restriction as soon as its restrictions to all values
are.** -/
theorem isUniversalArrow_restriction (hq : IsCoCartesianFibration q) (α : P₀ ⟶ P)
    (r₀ : K₀ ⟶ K) (h : r₀ ≫ v = v₀) (hαε : ∀ i, α.app i ≫ ε.app i = ε₀.app i ≫ r₀)
    (hα : ∀ j, α.app (op j) ≫ levelBase ε v j = levelBase ε₀ v₀ j)
    (hd : Descends q v (desc ε)) (hd₀ : Descends q v₀ (desc ε₀))
    {M : (sectionsOver q v₀ : SSet.{u}) _⦋0⦌} {B : (sectionsOver q v : SSet.{u}) _⦋0⦌}
    (a : Edge M ((restriction q r₀ h).app _ B))
    (ha : ∀ j, ∃ a' : Edge ((restriction q (ε₀.app (op j))
          (rfl : _ ≫ v₀ = levelBase ε₀ v₀ j)).app _ M)
        ((restriction q (α.app (op j)) (hα j)).app _
          ((restriction q (ε.app (op j)) (rfl : _ ≫ v = levelBase ε v j)).app _ B)),
      a'.edge = (restriction q (ε₀.app (op j)) (rfl : _ ≫ v₀ = levelBase ε₀ v₀ j)).app _ a.edge ∧
        IsUniversalArrow (restriction q (α.app (op j)) (hα j)) a') :
    IsUniversalArrow (restriction q r₀ h) a := by
  have hF : ∀ j, Quasicategory ((sectionsDiagram q v ε).obj j) := fun j =>
    MarkedPair.quasicategory_sectionsOver hq.1 _
  have hG : ∀ j, Quasicategory ((sectionsDiagram q v₀ ε₀).obj j) := fun j =>
    MarkedPair.quasicategory_sectionsOver hq.1 _
  let μ := sectionsDiagramMap (q := q) α hα
  have hU := Monadicity.mapsCoCartesianEdges_nerveMapNat hF hG μ
  let Φ := baseSectionsMap v ε hq
  let Φ₀ := baseSectionsMap v₀ ε₀ hq
  let R := restriction q r₀ h
  let U := fibreMap (sectionsMap (g := fst (nerve J) (Δ[0] : SSet.{u}) ≫ 𝟙 _)
    (Monadicity.nerveMapNat_proj μ) hU) (sectionsMap_base _ _) (stdSimplex.obj₀Equiv.symm 0)
  have hsq : Φ ≫ U = R ≫ Φ₀ := baseSectionsMap_sectionsMap hq α r₀ h hαε hα hU
  have hΦ : IsEquivalence Φ := isEquivalence_baseSectionsMap hq hd
  have hΦ₀ : IsEquivalence Φ₀ := isEquivalence_baseSectionsMap hq hd₀
  have := MarkedPair.quasicategory_sectionsOver hq.1 v
  have := MarkedPair.quasicategory_sectionsOver hq.1 v₀
  have hp : ∀ (H : J ⥤ SSet.{u}), (∀ j, Quasicategory (H.obj j)) →
      Quasicategory (sectionsOver (Export.relativeNerve.proj H) (𝟙 (nerve J)) : SSet.{u}) :=
    fun H hH => MarkedPair.quasicategory_sectionsOver (Monadicity.innerFibration_proj H hH) _
  have := hp _ hF
  have := hp _ hG
  let e : Edge (Φ₀.app _ M) (U.app _ (Φ.app _ B)) := (a.map Φ₀).ofEq rfl
    (ConcreteCategory.congr_hom (NatTrans.congr_app hsq.symm (op ⦋0⦌)) B :)
  have he : IsUniversalArrow U e := by
    have hco : ∀ H : J ⥤ SSet.{u}, (∀ j, Quasicategory (H.obj j)) →
        IsCoCartesianFibration (Export.relativeNerve.proj H) := fun H hH => by
      simpa only [Category.comp_id] using
        Monadicity.isCoCartesianFibration_proj_comp hH (𝟙 (nerve J))
    let ι : nerve J ⟶ nerve J ⊗ Δ[0] := lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
    have hι : fst (nerve J) (Δ[0] : SSet.{u}) ≫ ι = 𝟙 _ := CartesianMonoidalCategory.hom_ext _ _
      (by simp [ι]) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    refine isUniversalArrow_sections (y := ι ≫ fibreSections.family (SSet.const (Φ₀.app _ M)))
      (Monadicity.nerveMapNat_proj μ) (hco _ hG) (hco _ hF) hU
      (by rw [Category.assoc, fibreSections.family_over, lift_fst_assoc, Category.id_comp])
      (by rw [← Category.assoc, hι, Category.id_comp]) e fun k => ?_
    obtain ⟨j, rfl⟩ : ∃ j, k = Monadicity.objVertex j :=
      ⟨(show ComposableArrows J 0 from k).obj 0, ComposableArrows.ext₀ rfl⟩
    obtain ⟨a', ha', hu⟩ := ha j
    obtain ⟨A, hA⟩ := RelativeNerve.exists_fibreIso (sectionsDiagram q v ε) j
    obtain ⟨A₀, hA₀⟩ := RelativeNerve.exists_fibreIso (sectionsDiagram q v₀ ε₀) j
    let x := (restriction q (ε.app (op j)) (rfl : _ ≫ v = levelBase ε v j)).app _ B
    have hx : (A.hom.app _ x).1 = (Monadicity.valueIncl _ j).app _ x :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hA (op ⦋0⦌)) x :)
    have hx₀ : ∀ {n : ℕ} (w : ((sectionsDiagram q v₀ ε₀).obj j) _⦋n⦌),
        (A₀.hom.app _ w).1 = (Monadicity.valueIncl _ j).app _ w := fun {n} w =>
      (ConcreteCategory.congr_hom (NatTrans.congr_app hA₀ (op ⦋n⦌)) w :)
    have hy : (ι ≫ fibreSections.family (SSet.const (Φ₀.app _ M))).app _ (Monadicity.objVertex j) =
        (Monadicity.valueIncl _ j).app _ _ := family_const_baseSectionsMap hq j M
    refine ⟨A.hom.app _ x, (a'.map A₀.hom).ofEq (Subtype.ext ((hx₀ _).trans hy.symm))
      (Subtype.ext ?_), hx.trans (family_const_baseSectionsMap hq j B).symm, ?_, ?_⟩
    · refine (hx₀ _).trans ?_
      refine (ConcreteCategory.congr_hom
        (NatTrans.congr_app (Monadicity.valueIncl_nerveMapNat μ j).symm _) x).trans ?_
      exact congrArg ((Monadicity.nerveMapNat μ).app _) hx.symm
    · refine (hx₀ _).trans (Eq.trans ?_ (yonedaEquiv_baseSectionsMap hq j a.edge).symm)
      exact congrArg _ ha'
    · exact RelativeNerve.isUniversalArrow_fibreMap hF hG μ hu hy hx _ (hx₀ _)
  have hu : IsUniversalArrow (Φ ≫ U) (d := B) e := he.comp_of_compStruct
    (isUniversalArrow_id_of_isHomotopyEquivalence Φ fun w =>
      isFullyFaithful_iff.1 hΦ.isFullyFaithful_mapSpace B w)
    ((Edge.map_id (Φ.app _ B) U).symm ▸ Edge.CompStruct.compId e)
  have key : ∀ {G : _ ⟶ (sectionsOver
      (Export.relativeNerve.proj (sectionsDiagram q v₀ ε₀)) (𝟙 (nerve J)) : SSet.{u})}
      (_ : Φ ≫ U = G) (e' : Edge (Φ₀.app _ M) (G.app _ B)), e'.edge = e.edge →
        IsUniversalArrow G e' := by
    rintro _ rfl e' h'
    exact hu.of_endpoints_eq rfl rfl e' h'
  exact IsUniversalArrow.of_map_fullyFaithful hΦ₀.isFullyFaithful_mapSpace
    (key hsq (a.map Φ₀) rfl)

end InfinityCat.replacement
