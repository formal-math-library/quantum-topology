import Canon.Lemmas.LanglandsTheory.SegalLocal.LabelDiscs

/-!
# Gluing charts inside a piece of the disc

The disc around all labels punctured at some labels `J` contains the disc around labels `Q` none
of which is near `J`.  With the disc punctured also at `Q` it has gluing charts there, and the two
meet in the punctured disc around `Q`.

## Main results

* `LanglandsTheory.hasGlueCharts_labelsPiece`, `LanglandsTheory.isPullback_labelsPiece`
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement
open BeilinsonDrinfeldGrassmannian (HasGlueCharts isPullback_of_preimage)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k}
  {x : FactorisationOperation.Label ρ → (testScheme R ⟶ X)}
  {J Q : Set (FactorisationOperation.Label ρ)}

/-- The squares of the piece over those of the disc around all labels. -/
theorem isPullback_labelsPiece_whole
    (c₀ : (⟨R, ChainNode.pointsAt x Set.univ, ∅, Finset.empty_subset _⟩ : PuncturedDiscData X) ⟶
      labelsDisc x J) (hc₀ : c₀.map = 𝟙 R)
    (fU : (⟨R, ChainNode.pointsAt x Set.univ, ∅, Finset.empty_subset _⟩ : PuncturedDiscData X) ⟶
      labelsDisc x Q) (hfU : fU.map = 𝟙 R) :
    IsPullback (functionsTestHom X (labelsHom x (Set.subset_union_right : Q ⊆ J ∪ Q)))
      (functionsTestHom X (labelsHom x (Set.subset_union_left : J ⊆ J ∪ Q)))
      (functionsTestHom X fU) (functionsTestHom X c₀) := by
  have := isOpenImmersion_labelsHom (x := x) (Set.subset_union_right : Q ⊆ J ∪ Q)
  have := isOpenImmersion_functionsTestHom (q := ChainNode.pointsAt x J) c₀ hc₀
  refine isPullback_of_preimage ?_ fun z y hzy => ?_
  · rw [ChainPoint.functionsTestHom_comp fU _ (fU ≫ labelsHom x Set.subset_union_right) rfl,
      ChainPoint.functionsTestHom_comp c₀ _ (c₀ ≫ labelsHom x Set.subset_union_left) rfl]
    exact ChainPoint.functionsTestHom_congr
      ((congrArg (· ≫ 𝟙 R) hfU).trans (congrArg (· ≫ 𝟙 R) hc₀).symm)
  obtain ⟨i, hi⟩ := exists_isDiscInclusion_of_curve
    (labelsDisc x (∅ : Set (FactorisationOperation.Label ρ))).tuple
  let p : _ ⟶ discTupleOver i := PuncturedDiscData.toDisc (D := labelsDisc x Q) hi
  have eU := left_apply_of_comp_eq (functionsTestHom_samePoints (X := X) fU hfU hi) z
  have eV := left_apply_of_comp_eq (functionsTestHom_samePoints (X := X) c₀ hc₀ hi) y
  have hz := (mem_range_toDisc_labels hi Q (p.left z)).1 ⟨z, rfl⟩
  have hy := (mem_range_toDisc_labels hi J _).1 ⟨y, rfl⟩
  have e : p.left z =
      (PuncturedDiscData.toDisc (D := labelsDisc x J) hi).left y :=
    eU.symm.trans ((congrArg (fun q => (PuncturedDiscData.toDisc (D := (⟨R,
      ChainNode.pointsAt x Set.univ, ∅, Finset.empty_subset _⟩ : PuncturedDiscData X)) hi).left q)
      hzy.symm).trans eV)
  obtain ⟨z', hz'⟩ := (mem_range_toDisc_labels hi (J ∪ Q) (p.left z)).2 fun l hl =>
    hl.elim (fun hl => e ▸ hy l hl) (hz l)
  exact ⟨z', p.left.isOpenEmbedding.injective
    ((left_apply_of_comp_eq (functionsTestHom_samePoints (X := X)
      (labelsHom x (Set.subset_union_right : Q ⊆ J ∪ Q)) rfl hi) z').trans hz')⟩

variable {e : Finset (testScheme R ⟶ X)} {he : e ⊆ ChainNode.pointsAt x Q}
  (fD : labelsDisc x J ⟶ ⟨R, ChainNode.pointsAt x Q, e, he⟩)

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
variable (x) in
/-- The disc around all labels maps to the disc punctured at some. -/
theorem exists_fromWhole (S : Set (FactorisationOperation.Label ρ)) :
    ∃ f : (⟨R, ChainNode.pointsAt x Set.univ, ∅, Finset.empty_subset _⟩ : PuncturedDiscData X) ⟶
      labelsDisc x S, f.map = 𝟙 R :=
  ⟨⟨𝟙 R, fun q hq => ⟨q, hq, by simp [testHom]⟩, fun q hq => absurd hq (Finset.notMem_empty q)⟩,
    rfl⟩

include fD in
/-- **The piece and the disc around the labels have gluing charts.** -/
theorem hasGlueCharts_labelsPiece (hfD : fD.map = 𝟙 R) (hemp : e = ∅) :
    HasGlueCharts (functionsTestHom X (labelsHom x (Set.subset_union_left : J ⊆ J ∪ Q)))
      (functionsTestHom X fD) := by
  subst hemp
  obtain ⟨c₀, hc₀⟩ := exists_fromWhole x J
  obtain ⟨fU, hfU⟩ := exists_fromWhole x Q
  have := isOpenImmersion_functionsTestHom (q := ChainNode.pointsAt x J) c₀ hc₀
  have h := hasGlueCharts_discRestrict fU (c₀ ≫ fD) hfU
    ((congrArg₂ (· ≫ ·) hc₀ hfD).trans (Category.id_comp _))
  have hU := isPullback_labelsPiece_whole c₀ hc₀ fU hfU
  have w : functionsTestHom X fD ≫ functionsTestHom X c₀ = functionsTestHom X (c₀ ≫ fD) :=
    ChainPoint.functionsTestHom_comp c₀ fD (c₀ ≫ fD) rfl
  let D := testScheme (PuncturedDiscData.functionsFunctor.obj
    (⟨R, ChainNode.pointsAt x Q, ∅, Finset.empty_subset _⟩ : PuncturedDiscData X))
  have : IsOpenImmersion (𝟙 D : D ⟶ D).left := by
    rw [Over.id_left]
    infer_instance
  have hD : IsPullback (𝟙 D) (functionsTestHom X fD) (functionsTestHom X (c₀ ≫ fD))
      (functionsTestHom X c₀) :=
    isPullback_of_preimage ((Category.id_comp _).trans w.symm) fun z _ _ => ⟨z, rfl⟩
  exact HasGlueCharts.of_isPullback h hU hD

include fD in
/-- **They meet in the punctured disc around the labels.** -/
theorem isPullback_labelsPiece (hfD : fD.map = 𝟙 R) (hemp : e = ∅)
    (a : labelsDisc x (J ∪ Q) ⟶
      ⟨R, ChainNode.pointsAt x Q, ChainNode.pointsAt x Q, subset_rfl⟩)
    (b : (⟨R, ChainNode.pointsAt x Q, e, he⟩ : PuncturedDiscData X) ⟶
      ⟨R, ChainNode.pointsAt x Q, ChainNode.pointsAt x Q, subset_rfl⟩)
    (ha : a.map = 𝟙 R) (hb : b.map = 𝟙 R) :
    IsPullback (functionsTestHom X a) (functionsTestHom X b)
      (functionsTestHom X (labelsHom x (Set.subset_union_left : J ⊆ J ∪ Q)))
      (functionsTestHom X fD) := by
  subst hemp
  obtain ⟨c₀, hc₀⟩ := exists_fromWhole x J
  obtain ⟨fU, hfU⟩ := exists_fromWhole x Q
  have hU := isPullback_labelsPiece_whole c₀ hc₀ fU hfU
  let r : labelsDisc x Q ⟶ labelsDisc x (J ∪ Q) := labelsHom x Set.subset_union_right
  have hq := isPullback_discRestrict fU (c₀ ≫ fD) (r ≫ a) b hfU
    ((congrArg₂ (· ≫ ·) hc₀ hfD).trans (Category.id_comp _))
    ((congrArg (𝟙 R ≫ ·) ha).trans (Category.id_comp _)) hb
  have e₁ : functionsTestHom X (r ≫ a) = functionsTestHom X a ≫ functionsTestHom X r :=
    (ChainPoint.functionsTestHom_comp r a (r ≫ a) rfl).symm
  have e₂ : functionsTestHom X (c₀ ≫ fD) = functionsTestHom X fD ≫ functionsTestHom X c₀ :=
    (ChainPoint.functionsTestHom_comp c₀ fD (c₀ ≫ fD) rfl).symm
  rw [e₁, e₂] at hq
  have w : functionsTestHom X a ≫
        functionsTestHom X (labelsHom x (Set.subset_union_left : J ⊆ J ∪ Q)) =
      functionsTestHom X b ≫ functionsTestHom X fD := by
    rw [ChainPoint.functionsTestHom_comp _ a (labelsHom x Set.subset_union_left ≫ a) rfl,
      ChainPoint.functionsTestHom_comp fD b (fD ≫ b) rfl]
    exact ChainPoint.functionsTestHom_congr
      ((congrArg (𝟙 R ≫ ·) ha).trans (congrArg₂ (· ≫ ·) hfD hb).symm)
  exact IsPullback.of_right hq w hU

end LanglandsTheory

end
