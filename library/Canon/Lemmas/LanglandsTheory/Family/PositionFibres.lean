import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Fibre
import Canon.Lemmas.LanglandsTheory.Family.KeptPositions
import Canon.Lemmas.LanglandsTheory.Family.KeptSections
import Canon.Lemmas.LanglandsTheory.Family.RestrictionPieces
import Canon.Lemmas.LanglandsTheory.Family.RetractionTransport
import Canon.Lemmas.LanglandsTheory.LevelFibre.Equivalence

/-!
# The fibre over a tuple as the product over its positions

Let every position of the start of an operator be kept by one of two families of colours or be
the position to which the operator retracts its end.  If sections descend at each of the three,
the fibre over the start is, by transport and restriction to the two families of colours, the
product of the three fibres.

See more: Lurie, *Higher algebra*, 2.1.1.

## Main results

* `LanglandsTheory.isEquivalence_lift_sectionsAtPositions`: the statement for sections.
* `LanglandsTheory.isEquivalence_lift_transport_keep`: the statement for fibres.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.MarkedPair
open LanglandsSpectral (constantChain operationPoints vertexBase vertexSections vertexFamily
  tupleFibre toFamily toFibre)

noncomputable section

namespace LanglandsTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}

section Pieces

variable {σ₀ : ComposableArrows O 0} {J J₁ J₂ : Type}
  {e : J → Fin (π.obj (σ₀.obj 0)).card} {e₁ : J₁ → Fin (π.obj (σ₀.obj 0)).card}
  {e₂ : J₂ → Fin (π.obj (σ₀.obj 0)).card} {C C₁ C₂ : SSet.{w}}

/-- **Sections over a tuple are triples of sections at three complementary families of
positions.** -/
theorem isEquivalence_lift_sectionsAtPositions (hp : InnerFibration p)
    (he : Function.Bijective (Sum.elim e (Sum.elim e₁ e₂)))
    {g : C ⟶ (positionRegion ω σ₀ e : SSet.{w})} {g₁ : C₁ ⟶ (positionRegion ω σ₀ e₁ : SSet.{w})}
    {g₂ : C₂ ⟶ (positionRegion ω σ₀ e₂ : SSet.{w})}
    (h : Descends p ((positionRegion ω σ₀ e).ι ≫ vertexBase ω β σ₀) g)
    (h₁ : Descends p ((positionRegion ω σ₀ e₁).ι ≫ vertexBase ω β σ₀) g₁)
    (h₂ : Descends p ((positionRegion ω σ₀ e₂).ι ≫ vertexBase ω β σ₀) g₂)
    {k : C ⟶ partPoints ω (constantChain σ₀ 0)} (hk : g ≫ (positionRegion ω σ₀ e).ι = k)
    {k₁ : C₁ ⟶ partPoints ω (constantChain σ₀ 0)} (hk₁ : g₁ ≫ (positionRegion ω σ₀ e₁).ι = k₁)
    {k₂ : C₂ ⟶ partPoints ω (constantChain σ₀ 0)} (hk₂ : g₂ ≫ (positionRegion ω σ₀ e₂).ι = k₂)
    {u : C ⟶ B ⊗ NFin.{w}} (hu : k ≫ vertexBase ω β σ₀ = u)
    {u₁ : C₁ ⟶ B ⊗ NFin.{w}} (hu₁ : k₁ ≫ vertexBase ω β σ₀ = u₁)
    {u₂ : C₂ ⟶ B ⊗ NFin.{w}} (hu₂ : k₂ ≫ vertexBase ω β σ₀ = u₂) :
    IsEquivalence (lift (restriction p k hu)
      (lift (restriction p k₁ hu₁) (restriction p k₂ hu₂))) := by
  let v := vertexBase ω β σ₀
  let R := positionRegion ω σ₀ (Sum.elim e (Sum.elim e₁ e₂))
  let R' := positionRegion ω σ₀ (Sum.elim e₁ e₂)
  subst hk hk₁ hk₂ hu hu₁ hu₂
  have hR : R = ⊤ := positionRegion_eq_top ω σ₀ he.2
  have hdisj : ∀ i j, e i ≠ Sum.elim e₁ e₂ j := fun i j h =>
    Sum.inl_ne_inr (he.1 (a₁ := .inl i) (a₂ := .inr j) h)
  have hdisj' : ∀ i j, e₁ i ≠ e₂ j := fun i j h =>
    Sum.inl_ne_inr (Sum.inr_injective (he.1 (a₁ := .inr (.inl i)) (a₂ := .inr (.inr j)) h))
  have hbij : ∀ d, Function.Bijective (Sum.elim
      (fun x => (positionRegion ω σ₀ e).ι.app d x) fun x => R'.ι.app d x) := fun d => by
    have hι : Function.Bijective fun x => R.ι.app d x :=
      ⟨fun _ _ h => Subtype.ext h, fun z => ⟨⟨z, hR ▸ Set.mem_univ _⟩, rfl⟩⟩
    have := hι.comp (sumElim_bijective_region (ω := ω) hdisj d)
    rwa [Sum.comp_elim] at this
  have h₁₂ : IsEquivalence (lift
      (restriction p (g₁ ≫ Subcomplex.homOfLE positionRegion_le_inl)
        (u := (g₁ ≫ (positionRegion ω σ₀ e₁).ι) ≫ v) (v := R'.ι ≫ v) (by simp [R']))
      (restriction p (g₂ ≫ Subcomplex.homOfLE positionRegion_le_inr)
        (u := (g₂ ≫ (positionRegion ω σ₀ e₂).ι) ≫ v) (v := R'.ι ≫ v) (by simp [R']))) :=
    isEquivalence_lift_restriction hp (sumElim_bijective_region hdisj') (by simpa [R'] using h₁)
      (by simpa [R'] using h₂) _ _
  have := quasicategory_sectionsOver hp (R'.ι ≫ v)
  have hid : Descends p (R'.ι ≫ v) (𝟙 _) := by
    rw [descends_iff_isEquivalence (Category.id_comp _), restriction_id]
    exact isEquivalence_of_isIso _
  have hE := isEquivalence_lift_restriction hp hbij h hid
    (u₁ := R'.ι ≫ v) rfl (by rw [Category.id_comp])
  obtain ⟨_, _, -⟩ := id ((descends_iff_isEquivalence (Category.assoc g _ v).symm).1 h)
  have hq : IsEquivalence (𝟙 (sectionsOver p ((g ≫ (positionRegion ω σ₀ e).ι) ≫ v))) :=
    isEquivalence_of_isIso _
  have hc := hE.comp (isEquivalence_tensorHom hq h₁₂)
  rw [lift_map, Category.comp_id, comp_lift, restriction_comp, restriction_comp] at hc
  simpa [R'] using hc

end Pieces

section Fibre

variable {O₁ O₂ : Type w} [Category.{0} O₁] [Category.{0} O₂] {π₁ : O₁ ⥤ FinPtd.{w}}
  {π₂ : O₂ ⥤ FinPtd.{w}} {Φ₁ : O ⥤ O₁} {Φ₂ : O ⥤ O₂} {ι₁ : PositionEmbedding Φ₁ π π₁}
  {ι₂ : PositionEmbedding Φ₂ π π₂} {W₁ W₂ : SSet.{w}}
  {ω₁ : W₁ ⟶ nerve (Operation π₁)} {β₁ : W₁ ⟶ B} {ω₂ : W₂ ⟶ nerve (Operation π₂)} {β₂ : W₂ ⟶ B}
  {α₁ : pullback (nerveMap (KeptOperation.toKept ι₁)) ω₁ ⟶ W}
  {hω₁ : α₁ ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι₁)}
  {hβ₁ : α₁ ≫ β = pullback.snd _ _ ≫ β₁}
  {α₂ : pullback (nerveMap (KeptOperation.toKept ι₂)) ω₂ ⟶ W}
  {hω₂ : α₂ ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι₂)}
  {hβ₂ : α₂ ≫ β = pullback.snd _ _ ≫ β₂}

/-- **The fibre over a tuple is, by transport and restriction to kept colours, the product over
its positions.** -/
theorem isEquivalence_lift_transport_keep {σ : ComposableArrows O 1}
    (hp : IsCoCartesianFibration p)
    (hq : IsCoCartesianFibration (correspondenceFamily.proj ω β p))
    [Quasicategory (tupleFibre ω β p (levelTuple σ 0))]
    [Quasicategory (tupleFibre ω β p (levelTuple σ 1))]
    [Quasicategory (tupleFibre ω₁ β₁ p (levelTuple σ 0 ⋙ Φ₁))]
    [Quasicategory (tupleFibre ω₂ β₂ p (levelTuple σ 0 ⋙ Φ₂))]
    {ret : partPoints ω σ ⟶ partPoints ω (constantChain (levelTuple σ 0) 0)}
    (hret : ret ≫ vertexBase ω β (levelTuple σ 0) = partPoints.base ω β σ)
    (hsect : levelPoints ω σ 0 ≫ ret = 𝟙 _)
    (hcc : ∀ e : (correspondenceFamily ω β p) _⦋1⦌, e.1 = σ →
      (∀ x, IsCoCartesianEdge p (e.2.1.app (op ⦋1⦌) x)) →
        IsCoCartesianEdge (correspondenceFamily.proj ω β p) e)
    {r₀ : Fin (π.obj ((levelTuple σ 0).obj 0)).card}
    (he : Function.Bijective (Sum.elim (fun _ : PUnit.{1} => r₀)
      (Sum.elim (keptPosition ι₁ (levelTuple σ 0)) (keptPosition ι₂ (levelTuple σ 0)))))
    (h₀ : ∃ g : partPoints ω (constantChain (levelTuple σ 1) 0) ⟶
        (positionRegion ω (levelTuple σ 0) (fun _ : PUnit.{1} => r₀) : SSet.{w}),
      g ≫ (positionRegion ω (levelTuple σ 0) (fun _ : PUnit.{1} => r₀)).ι =
          levelPoints ω σ 1 ≫ ret ∧
        MarkedPair.Descends p ((positionRegion ω (levelTuple σ 0) (fun _ : PUnit.{1} => r₀)).ι ≫
          vertexBase ω β (levelTuple σ 0)) g)
    (hκ₁ : ∀ a, IsEquivalenceOver (operationPoints.base ω₁ β₁ _) (operationPoints.base ω β _)
      (keptPointsAt ι₁ α₁ hω₁ (keptOperationAt ι₁ (levelTuple σ 0) a)))
    (hκ₂ : ∀ a, IsEquivalenceOver (operationPoints.base ω₂ β₂ _) (operationPoints.base ω β _)
      (keptPointsAt ι₂ α₂ hω₂ (keptOperationAt ι₂ (levelTuple σ 0) a)))
    [Quasicategory (B ⊗ NFin.{w})]
    {f : Edge (X := nerve O) (levelTuple σ 0) (levelTuple σ 1)} (hf : f.edge = σ)
    {T : tupleFibre ω β p (levelTuple σ 0) ⟶ tupleFibre ω β p (levelTuple σ 1)}
    (hT : IsAssociatedFunctor (correspondenceFamily.proj ω β p) f T)
    {a₁ : tupleFibre ω β p (levelTuple σ 0) ⟶ tupleFibre ω₁ β₁ p (levelTuple σ 0 ⋙ Φ₁)}
    (ha₁ : a₁ ≫ (fibre (correspondenceFamily.proj ω₁ β₁ p) _).ι =
      (fibre (correspondenceFamily.proj ω β p) _).ι ≫ correspondenceFamily.keep ι₁ p α₁ hω₁ hβ₁)
    {a₂ : tupleFibre ω β p (levelTuple σ 0) ⟶ tupleFibre ω₂ β₂ p (levelTuple σ 0 ⋙ Φ₂)}
    (ha₂ : a₂ ≫ (fibre (correspondenceFamily.proj ω₂ β₂ p) _).ι =
      (fibre (correspondenceFamily.proj ω β p) _).ι ≫ correspondenceFamily.keep ι₂ p α₂ hω₂ hβ₂) :
    IsEquivalence (lift T (lift a₁ a₂)) := by
  obtain ⟨g₀, hg₀, hd₀⟩ := h₀
  obtain ⟨g₁, hg₁, hd₁⟩ := descends_keep ι₁ α₁ hω₁ hβ₁ p (levelTuple σ 0) hp.1 hκ₁
  obtain ⟨g₂, hg₂, hd₂⟩ := descends_keep ι₂ α₂ hω₂ hβ₂ p (levelTuple σ 0) hp.1 hκ₂
  have hu₀ : (levelPoints ω σ 1 ≫ ret) ≫ vertexBase ω β (levelTuple σ 0) =
      vertexBase ω β (levelTuple σ 1) := by
    rw [Category.assoc, hret]
    exact partPoints.restrict_base ω β σ _
  have hu₁ : partPoints.keep ι₁ α₁ hω₁ (constantChain (levelTuple σ 0) 0) ≫
      vertexBase ω β (levelTuple σ 0) = vertexBase ω₁ β₁ (levelTuple σ 0 ⋙ Φ₁) :=
    partPoints.keep_base ι₁ α₁ hω₁ hβ₁ _
  have hu₂ : partPoints.keep ι₂ α₂ hω₂ (constantChain (levelTuple σ 0) 0) ≫
      vertexBase ω β (levelTuple σ 0) = vertexBase ω₂ β₂ (levelTuple σ 0 ⋙ Φ₂) :=
    partPoints.keep_base ι₂ α₂ hω₂ hβ₂ _
  have hG := isEquivalence_lift_sectionsAtPositions hp.1 he hd₀ hd₁ hd₂
    hg₀ hg₁ hg₂ hu₀ hu₁ hu₂
  have hnat := areNaturallyEquivalent_toFibre_transport ω β p ret hret hq hsect hcc
    (restriction_family (q := p) (levelPoints ω σ 1 ≫ ret) hu₀) hf hT
  have hk₁ : toFibre ω β p (levelTuple σ 0) ≫ a₁ =
      restriction p _ hu₁ ≫ toFibre ω₁ β₁ p (levelTuple σ 0 ⋙ Φ₁) := by
    refine (cancel_mono (fibre (correspondenceFamily.proj ω₁ β₁ p) _).ι).1 ?_
    refine ((Category.assoc _ _ _).trans (_ ≫= ha₁)).trans (Eq.trans ?_
      ((Category.assoc _ _ _).trans (_ ≫= Subcomplex.lift_ι _ _)).symm)
    exact (Subcomplex.lift_ι_assoc _ _ _).trans
      (toFamily_keep ι₁ p α₁ hω₁ hβ₁ _ (restriction_family _ hu₁))
  have hk₂ : toFibre ω β p (levelTuple σ 0) ≫ a₂ =
      restriction p _ hu₂ ≫ toFibre ω₂ β₂ p (levelTuple σ 0 ⋙ Φ₂) := by
    refine (cancel_mono (fibre (correspondenceFamily.proj ω₂ β₂ p) _).ι).1 ?_
    refine ((Category.assoc _ _ _).trans (_ ≫= ha₂)).trans (Eq.trans ?_
      ((Category.assoc _ _ _).trans (_ ≫= Subcomplex.lift_ι _ _)).symm)
    exact (Subcomplex.lift_ι_assoc _ _ _).trans
      (toFamily_keep ι₂ p α₂ hω₂ hβ₂ _ (restriction_family _ hu₂))
  have hcomp := hG.comp (isEquivalence_tensorHom
    (LevelFibre.isEquivalence_toFibre ω β p (levelTuple σ 1) hp)
    (isEquivalence_tensorHom (LevelFibre.isEquivalence_toFibre ω₁ β₁ p (levelTuple σ 0 ⋙ Φ₁) hp)
      (LevelFibre.isEquivalence_toFibre ω₂ β₂ p (levelTuple σ 0 ⋙ Φ₂) hp)))
  rw [lift_map, lift_map] at hcomp
  replace hcomp : IsEquivalence
      (lift (restriction p (levelPoints ω σ 1 ≫ ret) hu₀ ≫ toFibre ω β p (levelTuple σ 1))
        (lift (toFibre ω β p (levelTuple σ 0) ≫ a₁) (toFibre ω β p (levelTuple σ 0) ≫ a₂))) :=
    (congrArg IsEquivalence (congrArg (lift _) (congrArg₂ lift hk₁ hk₂))).mpr hcomp
  obtain ⟨_, _, -⟩ := id hcomp
  refine IsEquivalence.of_comp_left
    (LevelFibre.isEquivalence_toFibre ω β p (levelTuple σ 0) hp)
    (hcomp.of_areNaturallyEquivalent ?_)
  rw [comp_lift, comp_lift]
  exact (hnat.lift_left _).symm

end Fibre

end LanglandsTheory

end
