import Canon.Lemmas.LanglandsTheory.Family.FullPositionFibres

/-!
# The fibre of a full subfamily over a tuple as the product over three kinds of positions

In a full subfamily that is a coCartesian fibration let an operator retract onto its start, and let
every position of the start be kept by one of two families of colours or be the one to which the
end retracts.  If membership over the start is membership at the first colours and at the end, the
fibre over the start is, by restriction to the two families of colours and transport, the product
of the three fibres.

See more: Lurie, *Higher algebra*, 2.1.1.

## Main results

* `LanglandsTheory.isEquivalence_lift_keep_keep_transport`
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.MarkedPair
open LanglandsSpectral (constantChain operationPoints vertexBase vertexSections vertexFamily
  tupleFibre toFamily toFibre)

noncomputable section

namespace LanglandsTheory

/-- Triples of sections restrict to those whose first and last members lie in sets of objects. -/
theorem isEquivalence_lift_fullMap₃ {V V₁ V₂ V₃ : SSet.{w}} {K : V ⟶ V₁} {L : V ⟶ V₂} {G : V ⟶ V₃}
    (h : IsEquivalence (lift K (lift L G))) {Q : Set (V _⦋0⦌)} {Q₁ : Set (V₁ _⦋0⦌)}
    {Q₃ : Set (V₃ _⦋0⦌)}
    (h₁ : ∀ a b (g : Edge a b), InfinityCat.IsInvertibleEdge g → b ∈ Q₁ → a ∈ Q₁)
    (h₃ : ∀ a b (g : Edge a b), InfinityCat.IsInvertibleEdge g → b ∈ Q₃ → a ∈ Q₃)
    (hQ : ∀ v, v ∈ Q ↔ K.app _ v ∈ Q₁ ∧ G.app _ v ∈ Q₃) :
    IsEquivalence (lift (InfinityCat.fullMap K fun v hv => ((hQ v).1 hv).1)
      (lift ((InfinityCat.fullSubcomplex V Q).ι ≫ L)
        (InfinityCat.fullMap G fun v hv => ((hQ v).1 hv).2))) := by
  let i₁ := (InfinityCat.fullSubcomplex V₁ Q₁).ι
  let i₃ := (InfinityCat.fullSubcomplex V₃ Q₃).ι
  have : Mono (i₁ ⊗ₘ (𝟙 V₂ ⊗ₘ i₃)) := ⟨fun b c e => CartesianMonoidalCategory.hom_ext _ _
    ((cancel_mono i₁).1 (by simpa using e =≫ fst _ _))
    (CartesianMonoidalCategory.hom_ext _ _ (by simpa using e =≫ (snd _ _ ≫ fst _ _))
      ((cancel_mono i₃).1 (by simpa using e =≫ (snd _ _ ≫ snd _ _))))⟩
  refine isEquivalence_of_range_eq_fullSubcomplex h (Q := {y | y.1 ∈ Q₁ ∧ y.2.2 ∈ Q₃})
    (fun a b g hg hb => ⟨h₁ _ _ _ (hg.map (fst _ _)) hb.1,
      h₃ _ _ _ (hg.map (snd _ _ ≫ snd _ _)) hb.2⟩)
    (i₁ ⊗ₘ (𝟙 V₂ ⊗ₘ i₃)) ?_ (Set.ext hQ) ?_
  · refine le_antisymm (range_le_fullSubcomplex _ fun y =>
      ⟨(vertex_mem_fullSubcomplex_iff _).1 y.1.2, (vertex_mem_fullSubcomplex_iff _).1 y.2.2.2⟩) ?_
    rintro d ⟨x, y, z⟩ hxy
    exact ⟨(⟨x, fun v => (hxy v).1⟩, y, ⟨z, fun v => (hxy v).2⟩), rfl⟩
  · rw [lift_map, lift_map, comp_lift, comp_lift, Category.comp_id]
    rfl

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {O₁ O₂ : Type w} [Category.{0} O₁] [Category.{0} O₂] {π₁ : O₁ ⥤ FinPtd.{w}}
  {π₂ : O₂ ⥤ FinPtd.{w}} {Φ₁ : O ⥤ O₁} {Φ₂ : O ⥤ O₂} {ι₁ : PositionEmbedding Φ₁ π π₁}
  {ι₂ : PositionEmbedding Φ₂ π π₂} {W₁ W₂ : SSet.{w}}
  {ω₁ : W₁ ⟶ nerve (Operation π₁)} {β₁ : W₁ ⟶ B} {ω₂ : W₂ ⟶ nerve (Operation π₂)} {β₂ : W₂ ⟶ B}
  {α₁ : pullback (nerveMap (KeptOperation.toKept ι₁)) ω₁ ⟶ W}
  {hω₁ : α₁ ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι₁)}
  {hβ₁ : α₁ ≫ β = pullback.snd _ _ ≫ β₁}
  {α₂ : pullback (nerveMap (KeptOperation.toKept ι₂)) ω₂ ⟶ W}
  {hω₂ : α₂ ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι₂)}
  {hβ₂ : α₂ ≫ β = pullback.snd _ _ ≫ β₂}
  {P : Set ((correspondenceFamily ω β p) _⦋0⦌)} {P₁ : Set ((correspondenceFamily ω₁ β₁ p) _⦋0⦌)}

/-- **The fibre of a full subfamily over the start of an operator is, by two families of kept
colours and transport, the product of these colours and the end.** -/
theorem isEquivalence_lift_keep_keep_transport {σ : ComposableArrows O 1}
    (hp : IsCoCartesianFibration p) [Quasicategory (B ⊗ NFin.{w})]
    (hq : IsCoCartesianFibration
      ((InfinityCat.fullSubcomplex _ P).ι ≫ correspondenceFamily.proj ω β p))
    [InnerFibration (correspondenceFamily.proj ω β p)]
    [InnerFibration (correspondenceFamily.proj ω₁ β₁ p)]
    [InnerFibration (correspondenceFamily.proj ω₂ β₂ p)]
    (hrep : IsClosedUnderEquivalences P) (hrep₁ : IsClosedUnderEquivalences P₁)
    {ret : partPoints ω σ ⟶ partPoints ω (constantChain (levelTuple σ 0) 0)}
    (hret : ret ≫ vertexBase ω β (levelTuple σ 0) = partPoints.base ω β σ)
    (hsect : levelPoints ω σ 0 ≫ ret = 𝟙 _)
    (hfill : ∀ e : (correspondenceFamily ω β p) _⦋1⦌, e.1 = σ →
      (∀ x, IsCoCartesianEdge p (e.2.1.app (op ⦋1⦌) x)) →
        FillsHornsOverEdge (correspondenceFamily.proj ω β p) e)
    {r₀ : Fin (π.obj ((levelTuple σ 0).obj 0)).card}
    (he : Function.Bijective (Sum.elim (keptPosition ι₁ (levelTuple σ 0))
      (Sum.elim (keptPosition ι₂ (levelTuple σ 0)) fun _ : PUnit.{1} => r₀)))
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
    (hu₀ : (levelPoints ω σ 1 ≫ ret) ≫ vertexBase ω β (levelTuple σ 0) =
      vertexBase ω β (levelTuple σ 1))
    (hmem : ∀ v, (toFamily ω β p (levelTuple σ 0)).app _ v ∈ P ↔
      (correspondenceFamily.keep ι₁ p α₁ hω₁ hβ₁).app _
          ((toFamily ω β p (levelTuple σ 0)).app _ v) ∈ P₁ ∧
        (toFamily ω β p (levelTuple σ 1)).app _
          ((restriction p (levelPoints ω σ 1 ≫ ret) hu₀).app _ v) ∈ P)
    {f : Edge (X := nerve O) (levelTuple σ 0) (levelTuple σ 1)} (hf : f.edge = σ)
    {T : (fibre ((InfinityCat.fullSubcomplex _ P).ι ≫ correspondenceFamily.proj ω β p)
        (levelTuple σ 0) : SSet.{w}) ⟶
      fibre ((InfinityCat.fullSubcomplex _ P).ι ≫ correspondenceFamily.proj ω β p) (levelTuple σ 1)}
    (hT : IsAssociatedFunctor
      ((InfinityCat.fullSubcomplex _ P).ι ≫ correspondenceFamily.proj ω β p) f T)
    {a₁ : (fibre ((InfinityCat.fullSubcomplex _ P).ι ≫ correspondenceFamily.proj ω β p)
        (levelTuple σ 0) : SSet.{w}) ⟶
      fibre ((InfinityCat.fullSubcomplex _ P₁).ι ≫ correspondenceFamily.proj ω₁ β₁ p)
        (levelTuple σ 0 ⋙ Φ₁)}
    (ha₁ : a₁ ≫ (fibre _ _).ι ≫ (InfinityCat.fullSubcomplex _ P₁).ι =
      (fibre _ _).ι ≫ (InfinityCat.fullSubcomplex _ P).ι ≫
        correspondenceFamily.keep ι₁ p α₁ hω₁ hβ₁)
    {a₂ : (fibre ((InfinityCat.fullSubcomplex _ P).ι ≫ correspondenceFamily.proj ω β p)
        (levelTuple σ 0) : SSet.{w}) ⟶ tupleFibre ω₂ β₂ p (levelTuple σ 0 ⋙ Φ₂)}
    (ha₂ : a₂ ≫ (fibre (correspondenceFamily.proj ω₂ β₂ p) _).ι =
      (fibre _ _).ι ≫ (InfinityCat.fullSubcomplex _ P).ι ≫
        correspondenceFamily.keep ι₂ p α₂ hω₂ hβ₂) :
    IsEquivalence (lift a₁ (lift a₂ T)) := by
  obtain ⟨g₀, hg₀, hd₀⟩ := h₀
  obtain ⟨g₁, hg₁, hd₁⟩ := descends_keep ι₁ α₁ hω₁ hβ₁ p (levelTuple σ 0) hp.1 hκ₁
  obtain ⟨g₂, hg₂, hd₂⟩ := descends_keep ι₂ α₂ hω₂ hβ₂ p (levelTuple σ 0) hp.1 hκ₂
  have hu₁ : partPoints.keep ι₁ α₁ hω₁ (constantChain (levelTuple σ 0) 0) ≫
      vertexBase ω β (levelTuple σ 0) = vertexBase ω₁ β₁ (levelTuple σ 0 ⋙ Φ₁) :=
    partPoints.keep_base ι₁ α₁ hω₁ hβ₁ _
  have hu₂ : partPoints.keep ι₂ α₂ hω₂ (constantChain (levelTuple σ 0) 0) ≫
      vertexBase ω β (levelTuple σ 0) = vertexBase ω₂ β₂ (levelTuple σ 0 ⋙ Φ₂) :=
    partPoints.keep_base ι₂ α₂ hω₂ hβ₂ _
  have := hp.1
  have : Quasicategory (tupleFibre ω₂ β₂ p (levelTuple σ 0 ⋙ Φ₂)) :=
    InfinityCat.quasicategory_fibre (correspondenceFamily.proj ω₂ β₂ p) _
  let G := restriction p (levelPoints ω σ 1 ≫ ret) hu₀
  let K₁ := restriction p (partPoints.keep ι₁ α₁ hω₁ (constantChain (levelTuple σ 0) 0)) hu₁
  let K₂ := restriction p (partPoints.keep ι₂ α₂ hω₂ (constantChain (levelTuple σ 0) 0)) hu₂
  have hkeep := toFamily_keep ι₁ p α₁ hω₁ hβ₁ (levelTuple σ 0) (restriction_family (q := p) _ hu₁)
  have hQ : ∀ v, v ∈ {v | (toFamily ω β p (levelTuple σ 0)).app _ v ∈ P} ↔
      K₁.app _ v ∈ {v | (toFamily ω₁ β₁ p (levelTuple σ 0 ⋙ Φ₁)).app _ v ∈ P₁} ∧
        G.app _ v ∈ {v | (toFamily ω β p (levelTuple σ 1)).app _ v ∈ P} := fun v =>
    (hmem v).trans (and_congr_left' (iff_of_eq (congrArg (· ∈ P₁) (vertex_eq_of_comp_eq hkeep v))))
  have hKG : IsEquivalence (lift K₁ (lift K₂ G)) :=
    isEquivalence_lift_sectionsAtPositions hp.1 he hd₁ hd₂ hd₀ hg₁ hg₂ hg₀ hu₁ hu₂ hu₀
  have hfull := isEquivalence_lift_fullMap₃ hKG
    (hrep₁.mem_of_sectionEdge hp.1 (levelTuple σ 0 ⋙ Φ₁))
    (hrep.mem_of_sectionEdge hp.1 (levelTuple σ 1)) hQ
  have hcomp := hfull.comp (isEquivalence_tensorHom
    (isEquivalence_toFullFibre hrep₁ (levelTuple σ 0 ⋙ Φ₁) hp)
    (isEquivalence_tensorHom
      (LevelFibre.isEquivalence_toFibre ω₂ β₂ p (levelTuple σ 0 ⋙ Φ₂) hp)
      (isEquivalence_toFullFibre hrep (levelTuple σ 1) hp)))
  have hnat := areNaturallyEquivalent_toFullFibre_transport hret hsect hu₀ hq hfill
    (fun v hv => ((hQ v).1 hv).2) hf hT
  have hk₂ : toFullFibre P (levelTuple σ 0) ≫ a₂ =
      ((sectionsInto P (levelTuple σ 0)).ι ≫ K₂) ≫ toFibre ω₂ β₂ p (levelTuple σ 0 ⋙ Φ₂) := by
    refine (cancel_mono (fibre (correspondenceFamily.proj ω₂ β₂ p) _).ι).1 ?_
    simp only [Category.assoc, ha₂, toFullFibre, Subcomplex.lift_ι_assoc, toFibre]
    exact congrArg ((sectionsInto P (levelTuple σ 0)).ι ≫ ·)
      (toFamily_keep ι₂ p α₂ hω₂ hβ₂ (levelTuple σ 0) (restriction_family (q := p) _ hu₂))
  have hcomp' : IsEquivalence (lift (toFullFibre P (levelTuple σ 0) ≫ a₁)
      (lift (toFullFibre P (levelTuple σ 0) ≫ a₂)
        (InfinityCat.fullMap G (fun v hv => ((hQ v).1 hv).2) ≫
          toFullFibre P (levelTuple σ 1)))) := by
    refine (congrArg IsEquivalence ?_).mp hcomp
    exact (lift_map _ _ _ _).trans (congrArg₂ lift
      (toFullFibre_comp_keep hu₁ ha₁ fun v hv => ((hQ v).1 hv).1).symm
      ((lift_map _ _ _ _).trans (congrArg (lift · _) hk₂.symm)))
  refine IsEquivalence.of_comp_left (isEquivalence_toFullFibre hrep (levelTuple σ 0) hp) ?_
  obtain ⟨_, _, -⟩ := id hcomp'
  rw [comp_lift, comp_lift]
  exact hcomp'.of_areNaturallyEquivalent
    ((hnat.lift (toFullFibre P (levelTuple σ 0) ≫ a₂)).lift
      (toFullFibre P (levelTuple σ 0) ≫ a₁)).symm

end LanglandsTheory

end
