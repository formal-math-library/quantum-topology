import Canon.Lemmas.InfinityCat.CommutativeModuleReading.Fold
import Canon.Lemmas.InfinityCat.CommutativeModuleReading.Forget
import Canon.Lemmas.InfinityCat.CommutativeModuleReading.Strict
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.ModuleUnit.MarkedMaps

/-!
# The functor of pairs exists

Let `X` be a pair of modules among presentable infinity-categories and `Y` a module, over the same
algebra `B`, both read as infinity-categories over marked sets.  An edge from `X` to `Y` over the
active map `⟨2⟩ ⟶ ⟨1⟩` is a functor from the pairs of objects to `Y`.  It keeps coCartesian edges
and the objects of the algebra, so it is linear over `B`.

## Main results

* `InfinityCat.PrLTensor.exists_isFoldFunctor`: the functor of pairs of an edge.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open FurtherTheory SatakeTheory

namespace InfinityCat

namespace SemiInertFrom

/-- Over the active map `⟨2⟩ ⟶ ⟨1⟩` the null maps do not move their targets. -/
def nullStep : nullMap.{u} 2 ⋙ inclStart (f := FinPtd.fold 2) ⟶ nullMap 1 ⋙ inclEnd where
  app T := ObjectProperty.homMk
    { left := homOfLE (Fin.zero_le (1 : Fin 2))
      right := 𝟙 T
      w := rfl }
  naturality _ _ f := ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _)
    ((Category.comp_id f).trans (Category.id_comp f).symm))

/-- To forget the point that is made of two is to forget both. -/
theorem nerveHomotopy_forgetMarks : nerveHomotopy (Functor.whiskerRight (forgetMarks.{u} id)
      inclStart ≫ Functor.whiskerLeft MarkedFin.collapse nullStep) =
    nerveHomotopy (mergeMarks ≫ Functor.whiskerLeft (MarkedFin.relabel NMarked.keepBoth)
      (Functor.whiskerRight (forgetMarks fun _ => 0) inclEnd)) := by
  refine nerveHomotopy_congr rfl
    (congrArg (· ⋙ nullMap 1 ⋙ inclEnd) (MarkedFin.relabel_collapse NMarked.keepBoth)).symm
    fun x => heq_of_eq (ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _)
      (funext fun i => ?_)))
  change (MarkedPos.fstPart x.card 2 i).bind some =
    (merge x.card i).bind (MarkedPos.fstPart x.card 1)
  induction i using Fin.addCases <;> simp [merge, MarkedPos.fstPart]

end SemiInertFrom

/-- Let `t` be a functor of families over marked sets that keeps coCartesian edges.  If its part in
the algebra is naturally equivalent to `r`, then a functor to the module that is naturally
equivalent to `t` has this part strictly. -/
theorem IsCommutativeModule.exists_functor_of_family {V T W K E E' : SSet.{u}} [Quasicategory K]
    {q : V ⟶ NFin.{u}} {s' : T ⟶ NMarked.{u} Unit} {r' : T ⟶ V} (h : IsCommutativeModule q s' r')
    (hq : IsCoCartesianFibration q) {p : E ⟶ K} (hp : IsCoCartesianFibration p)
    {p' : E' ⟶ NMarked.{u} Unit} (hp' : IsCoCartesianFibration p') {s : W ⟶ K}
    (hs : IsCoCartesianFibration s) {m : E ⟶ W} (hm : IsEquivalenceOver p s m) {m' : E' ⟶ T}
    (hm' : IsEquivalenceOver p' s' m') {ρ : K ⟶ NMarked.{u} Unit} {κ : K ⟶ NFin.{u}} {t : E ⟶ E'}
    (ht : t ≫ p' = p ≫ ρ) (htc : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge p' (t.app _ e))
    {r : W ⟶ V} (w : r ≫ q = s ≫ κ)
    (hr : AreNaturallyEquivalentOver q (m ≫ r) (t ≫ m' ≫ r')) :
    ∃ P : W ⟶ T, P ≫ r' = r ∧ P ≫ s' = s ≫ ρ ∧
      (∀ e, IsCoCartesianEdge s e → IsCoCartesianEdge s' (P.app _ e)) ∧
        AreNaturallyEquivalentOver s' (m ≫ P) (t ≫ m') := by
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have hs' := h.isCoCartesianFibration
  have := hq.1
  have := hs'.1
  obtain ⟨-, -, n, hn, hnc, hmn, hnm⟩ := CatTransfer.exists_inverse_preserving hp hs hm
  obtain ⟨hm'p, hm'c, -⟩ := CatTransfer.exists_inverse_preserving hp' hs' hm'
  have hts : (t ≫ m') ≫ s' = p ≫ ρ := by rw [Category.assoc, hm'p, ht]
  have h₁ : AreNaturallyEquivalentOver q ((n ≫ t ≫ m') ≫ r') r := by
    have a := CatTransfer.areNaturallyEquivalentOver_comp_left n hr
    have b := hnm.comp_of_comm r κ w
    simp only [Category.assoc, Category.id_comp] at a b ⊢
    exact CatTransfer.areNaturallyEquivalentOver_trans hq
      (CatTransfer.areNaturallyEquivalentOver_symm hq a) b
  obtain ⟨P, hPr, hPs, hP⟩ := h.exists_comp_eq h₁
  refine ⟨P, hPr, ?_, fun e he => ?_, ?_⟩
  · rw [hPs, Category.assoc, hts, ← Category.assoc, hn]
  · refine (CatTransfer.isCoCartesianEdge_app_iff hs' hP e).1 ?_
    exact hm'c _ (htc _ (hnc _ he))
  · have a := CatTransfer.areNaturallyEquivalentOver_comp_left m hP
    have b := hmn.comp_of_comm (t ≫ m') ρ hts
    simp only [Category.assoc, Category.id_comp] at a b
    exact CatTransfer.areNaturallyEquivalentOver_trans hs'
      (CatTransfer.areNaturallyEquivalentOver_symm hs' a)
      (CatTransfer.areNaturallyEquivalentOver_symm hs' b)

namespace PrLTensor

/-- A diagram that is constant along a transformation does not move along it. -/
theorem isTransportOf_of_constant {D O : Type u} [Category.{0} D] [Category.{0} O] {F G : D ⥤ O}
    {ν : F ⟶ G} {φ : SSet.uliftFunctor.{u + 1, u}.obj (nerve D) ⟶ CatInfty.{u}}
    {χ : SSet.uliftFunctor.{u + 1, u}.obj (nerve O) ⟶ CatInfty.{u}}
    (h : SSet.uliftFunctor.{u + 1, u}.map (fst (nerve D) Δ[1]) ≫ φ =
      SSet.uliftFunctor.{u + 1, u}.map (nerveHomotopy ν) ≫ χ)
    (h₀ : φ = SSet.uliftFunctor.{u + 1, u}.map (nerveMap F) ≫ χ)
    (h₁ : φ = SSet.uliftFunctor.{u + 1, u}.map (nerveMap G) ≫ χ) :
    IsTransportOf (catElements.proj χ) ν (catElements.proj φ) (partOf h₀) (partOf h₁) := by
  refine ⟨constantFamily _ ≫ partOf h, ?_, ?_, ?_, isCoCartesianEdge_constantFamily h⟩
  · rw [Category.assoc, (isPullback_partOf _).w, ← Category.assoc, constantFamily_proj]
  · have e : ι₀ ≫ nerveHomotopy ν = nerveMap F := ι₀_nerveHomotopy ν
    rw [comp_constantFamily h (ι₀_fst _) (ι₀_fst _) (SSet.ι₀_comp _) (by rw [e]; exact h₀)]
    exact partOf_congr e _ _
  · have e : ι₁ ≫ nerveHomotopy ν = nerveMap G := ι₁_nerveHomotopy ν
    rw [comp_constantFamily h (ι₁_fst _) (ι₁_fst _) (SSet.ι₁_comp _) (by rw [e]; exact h₁)]
    exact partOf_congr e _ _

variable {B : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌}
  {X Y : (commutativeModulesOver proj.{w, u} B : SSet.{u + 1}) _⦋0⦌}
  {hX : (commutativeModulesOver.proj proj.{w, u} B).app _ X = NFin.pt 2}
  {hY : (commutativeModulesOver.proj proj.{w, u} B).app _ Y = NFin.pt 1} {f : Edge X Y}
  (hf : (commutativeModulesOver.proj proj.{w, u} B).app _ f.edge = (NFin.fold 2).edge)

/-- On the null maps the infinity-categories of the edge are those of the algebra. -/
theorem algebraDiagram_fold : SSet.uliftFunctor.{u + 1, u}.map (fst NFin.{u} Δ[1]) ≫
    algebraDiagram B = SSet.uliftFunctor.{u + 1, u}.map (nerveHomotopy SemiInertFrom.nullStep) ≫
      foldDiagram f hf := by
  have ht : nerveHomotopy SemiInertFrom.nullStep ≫ SemiInertOver.target _ = fst NFin.{u} Δ[1] :=
    (nerveHomotopy_whiskerRight _ _).trans ((nerveHomotopy_id (𝟭 _)).trans (Category.comp_id _))
  have hn : ∀ a : Fin 2 × FinPtd.{u},
      FinPtd.IsNull ((transformationFunctor SemiInertFrom.nullStep).obj a).obj.hom := by
    rintro ⟨b, T⟩ i
    fin_cases b <;> rfl
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine congrArg ((inclusion.{w, u} ≫ CatInftyTimes.product).app d) (Eq.trans ?_
    (commutativeModulesOver.valuesOver_of_isNull f.edge (hf.trans (NFin.fold_edge_eq 2))
      ((liftedNerveMap (SemiInertOver.changeUniverse _)).app d ((SSet.uliftFunctor.{u + 1, u}.map
        (nerveHomotopy SemiInertFrom.nullStep)).app d x)) fun _ => hn _).symm)
  exact congrArg ((algebraSection proj.{w, u} B).app d) (congrArg
    (fun g => (SSet.uliftFunctor.{u + 1, u}.map g ≫ NFin.ofULift).app d x) ht).symm

variable {V W T : SSet.{u}} {q : V ⟶ NFin.{u}} {c : catElements (algebraDiagram B) ⟶ V}
  {s : W ⟶ NMarked.{u} (Fin 2)} {r : W ⟶ V}
  {mX : catElements (markedDiagram X hX (id : Fin 2 → Fin 2)) ⟶ W}
  {sT : T ⟶ NMarked.{u} Unit} {rT : T ⟶ V}
  {mY : catElements (markedDiagram Y hY fun _ : Unit => 0) ⟶ T}

/-- **The functor of pairs of an edge.**  Let the pair of modules `X` be read as `(s, r)` and the
module `Y` as `(sT, rT)`.  An edge `f` from `X` to `Y` over the active map `⟨2⟩ ⟶ ⟨1⟩` is a functor
`P` of pairs that keeps coCartesian edges and, strictly, the objects of the algebra. -/
theorem exists_isFoldFunctor (hc : IsClassifyingEquivalence (algebraDiagram B) q c)
    (h : IsReading X hX id q c s r mX) (h' : IsReading Y hY (fun _ => 0) q c sT rT mY)
    (w : r ≫ q = s ≫ NMarked.collapse) (hT : IsCommutativeModule q sT rT) :
    ∃ P : W ⟶ T, P ≫ rT = r ∧ P ≫ sT = s ≫ NMarked.relabel NMarked.keepBoth ∧
      (∀ e, IsCoCartesianEdge s e → IsCoCartesianEdge sT (P.app _ e)) ∧
        IsFoldFunctor hX hY f hf sT mX mY P := by
  have : Quasicategory (NMarked.{u} (Fin 2)) := inferInstanceAs (Quasicategory (nerve _))
  have hr := isCoCartesianFibration_catElementsProj (foldDiagram f hf)
  have sX : IsPullback _ _ _ (nerveMap (SemiInertFrom.marked (id : Fin 2 → Fin 2) ⋙
    SemiInertFrom.inclStart)) := isPullback_partOf (markedDiagram_source hX f hf)
  have sY : IsPullback _ _ _ (nerveMap (SemiInertFrom.marked (fun _ : Unit => 0) ⋙
    SemiInertFrom.inclEnd)) := isPullback_partOf (markedDiagram_target hY f hf)
  have e₀ : algebraDiagram B = SSet.uliftFunctor.{u + 1, u}.map (nerveMap
      (SemiInertFrom.nullMap 2 ⋙ SemiInertFrom.inclStart)) ≫ foldDiagram f hf :=
    (algebraDiagram_eq X hX).trans (congrArg (_ ≫ ·) (valuesDiagram_source hX f hf))
  have e₁ : algebraDiagram B = SSet.uliftFunctor.{u + 1, u}.map (nerveMap
      (SemiInertFrom.nullMap 1 ⋙ SemiInertFrom.inclEnd)) ≫ foldDiagram f hf :=
    (algebraDiagram_eq Y hY).trans (congrArg (_ ≫ ·) (valuesDiagram_target hY f hf))
  obtain ⟨g, hg, hα, hge⟩ := h.exists_forgetMarks Function.injective_id
    (valuesDiagram_source hX f hf) (markedDiagram_source hX f hf) e₀
  obtain ⟨g', hg', hα', hge'⟩ := h'.exists_forgetMarks (Function.injective_of_subsingleton _)
    (valuesDiagram_target hY f hf) (markedDiagram_target hY f hf) e₁
  obtain ⟨t, ht, htc, htt⟩ := exists_transport_of_parts hr sX sY SemiInertFrom.mergeMarks
  have key := areNaturallyEquivalentOver_of_transports (K := MarkedFin.collapse)
    (K' := MarkedFin.collapse) (S₀ := SemiInertFrom.nullMap 2 ⋙ SemiInertFrom.inclStart)
    (S₁ := SemiInertFrom.nullMap 1 ⋙ SemiInertFrom.inclEnd)
    (α := Functor.whiskerRight (SemiInertFrom.forgetMarks id) SemiInertFrom.inclStart)
    (α' := Functor.whiskerRight (SemiInertFrom.forgetMarks fun _ => 0) SemiInertFrom.inclEnd)
    hr (isPullback_partOf e₁) (MarkedFin.relabel_collapse NMarked.keepBoth)
    SemiInertFrom.nerveHomotopy_forgetMarks
    (isTransportOf_of_constant (algebraDiagram_fold hf) e₀ e₁) hg hα hg' hα' ht htt
  have hq := hc.1
  have hT' := hT.isCoCartesianFibration
  have := hq.1
  have := hT'.1
  have hrT : AreNaturallyEquivalentOver q (mX ≫ r) (t ≫ mY ≫ rT) :=
    CatTransfer.areNaturallyEquivalentOver_trans hq hge
      (CatTransfer.areNaturallyEquivalentOver_symm hq
        (CatTransfer.areNaturallyEquivalentOver_trans hq
          (CatTransfer.areNaturallyEquivalentOver_comp_left t hge')
          (Category.assoc t g' c ▸ CatTransfer.areNaturallyEquivalentOver_comp_right c hc.2.1 key)))
  obtain ⟨P, hPr, hPs, hPc, hP⟩ := hT.exists_functor_of_family hq
    (isCoCartesianFibration_catElementsProj _) (isCoCartesianFibration_catElementsProj _) h.1.1
    h.1.2 h'.1.2 ht htc w hrT
  obtain ⟨a, b, ha, hb, hab⟩ := coCartesianArrowsOver.exists_ends_of_parts hr sX sY
    (MonoidalClosed.uncurry_curry _) ht htt
  refine ⟨P, hPr, hPs, hPc, a, b, ha, hb, CatTransfer.areNaturallyEquivalentOver_trans hT'
    (CatTransfer.areNaturallyEquivalentOver_comp_left a hP) ?_⟩
  exact Category.assoc a t mY ▸
    CatTransfer.areNaturallyEquivalentOver_comp_right mY h'.1.2.1 hab

end PrLTensor

end InfinityCat
