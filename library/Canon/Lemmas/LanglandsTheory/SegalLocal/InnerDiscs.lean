import Canon.Lemmas.LanglandsTheory.SegalLocal.LabelDiscs

/-!
# The disc around some labels inside the disc around all

Let `J` be labels among labels `Q`.  In the disc around all labels punctured at `J` the disc
punctured at all of `Q` and the disc around `Q` punctured at `J` have gluing charts, and they meet
in the punctured disc around `Q`.

## Main definitions

* `LanglandsTheory.innerDisc`, `LanglandsTheory.innerHom`, `LanglandsTheory.innerPunct`

## Main results

* `LanglandsTheory.hasGlueCharts_inner`, `LanglandsTheory.isPullback_inner`
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement
open BeilinsonDrinfeldGrassmannian (HasGlueCharts isPullback_of_preimage)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k}
  (x : FactorisationOperation.Label ρ → (testScheme R ⟶ X))
  {J J' J'' Q : Set (FactorisationOperation.Label ρ)}

/-- A set of labels is among itself. -/
theorem labels_subset_refl {ρ : FactorisationOperation.{w}}
    (Q : Set (FactorisationOperation.Label ρ)) : Q ⊆ Q :=
  subset_rfl

/-- The points of fewer labels are among those of more. -/
theorem pointsAt_subset (h : J ⊆ J') : ChainNode.pointsAt x J ⊆ ChainNode.pointsAt x J' :=
  fun q hq => by
    obtain ⟨i, hi, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact (ChainNode.mem_pointsAt _).2 ⟨i, h hi, rfl⟩

/-- The disc around some labels punctured at some of them. -/
@[reducible] def innerDisc (h : J ⊆ Q) : PuncturedDiscData X :=
  ⟨R, ChainNode.pointsAt x Q, ChainNode.pointsAt x J, pointsAt_subset x h⟩

/-- That disc inside the disc around all labels. -/
abbrev innerHom (h : J ⊆ Q) : labelsDisc x J ⟶ innerDisc x h where
  map := 𝟙 R
  exists_eq q hq := ⟨q, pointsAt_subset x (Set.subset_univ Q) hq, by simp [testHom]⟩
  mem_punctured q hq := Or.inl (by simpa [testHom] using hq)

/-- Puncturing at more of the labels. -/
abbrev innerPunct (hJ : J ⊆ J') (h₀ : J ⊆ Q) (h : J' ⊆ Q) :
    innerDisc x h₀ ⟶ innerDisc x h where
  map := 𝟙 R
  exists_eq q hq := ⟨q, hq, by simp [testHom]⟩
  mem_punctured q hq := Or.inl (by simpa [testHom] using pointsAt_subset x hJ hq)

variable {x}

section Proper

variable [IsProper X.hom]

/-- The inner discs and the discs around all labels commute with puncturing. -/
theorem innerHom_comp (hJ : J ⊆ J') (h₀ : J ⊆ Q) (h : J' ⊆ Q) :
    functionsTestHom X (innerPunct x hJ h₀ h) ≫ functionsTestHom X (innerHom x h₀) =
      functionsTestHom X (innerHom x h) ≫ functionsTestHom X (labelsHom x hJ) :=
  (ChainPoint.functionsTestHom_comp _ _ (innerHom x h₀ ≫ innerPunct x hJ h₀ h) rfl).trans
    (ChainPoint.functionsTestHom_comp _ _ _ rfl).symm

end Proper

/-- Equal composites take a point to one place. -/
theorem apply_of_comp_eq {A B B' C : Scheme.{u}} {f : A ⟶ B} {g : B ⟶ C} {f' : A ⟶ B'}
    {g' : B' ⟶ C} (e : f ≫ g = f' ≫ g') (z : A) : g (f z) = g' (f' z) := by
  rw [← Scheme.Hom.comp_apply, e, Scheme.Hom.comp_apply]

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] (h : J ⊆ Q)
  (c₀ : (⟨R, ChainNode.pointsAt x Set.univ, ∅, Finset.empty_subset _⟩ : PuncturedDiscData X) ⟶
    labelsDisc x J) (hc₀ : c₀.map = 𝟙 R)

include hc₀ in
/-- Puncturing at `Q` inside the disc punctured at `J`. -/
theorem isPullback_whole_outer
    (fU : (⟨R, ChainNode.pointsAt x Set.univ, ∅, Finset.empty_subset _⟩ : PuncturedDiscData X) ⟶
      labelsDisc x Q) (hfU : fU.map = 𝟙 R) :
    IsPullback (𝟙 _) (functionsTestHom X (labelsHom x h)) (functionsTestHom X fU)
      (functionsTestHom X c₀) := by
  have := isOpenImmersion_functionsTestHom (q := ChainNode.pointsAt x J) c₀ hc₀
  have := isOpenImmersion_labelsHom (x := x) h
  have e : functionsTestHom X (labelsHom x h) ≫ functionsTestHom X c₀ = functionsTestHom X fU :=
    ChainPoint.functionsTestHom_comp _ _ _
      ((congrArg (· ≫ 𝟙 R) hc₀).trans ((Category.id_comp _).trans hfU.symm))
  exact isPullback_of_preimage ((Category.id_comp _).trans e.symm) fun z _ _ => ⟨z, rfl⟩

include hc₀ in
/-- The inner disc punctured at `J` inside the disc punctured at `J`. -/
theorem isPullback_whole_inner
    (fq : (⟨R, ChainNode.pointsAt x Set.univ, ∅, Finset.empty_subset _⟩ : PuncturedDiscData X) ⟶
      ⟨R, ChainNode.pointsAt x Q, ∅, Finset.empty_subset _⟩) (hfq : fq.map = 𝟙 R)
    (b : (⟨R, ChainNode.pointsAt x Q, ∅, Finset.empty_subset _⟩ : PuncturedDiscData X) ⟶
      innerDisc x h) (hb : b.map = 𝟙 R) :
    IsPullback (functionsTestHom X b) (functionsTestHom X (innerHom x h))
      (functionsTestHom X fq) (functionsTestHom X c₀) := by
  have := isOpenImmersion_functionsTestHom (q := ChainNode.pointsAt x J) c₀ hc₀
  have := isOpenImmersion_functionsTestHom (q := ChainNode.pointsAt x J) b hb
  obtain ⟨i, hi, hi'⟩ := exists_discInclusions fq hfq
  let m := Spec.map (PuncturedDiscData.isSubtuple fq).discMap
  refine isPullback_of_preimage ?_ fun z y hzy => ?_
  · rw [ChainPoint.functionsTestHom_comp fq b (fq ≫ b) rfl,
      ChainPoint.functionsTestHom_comp c₀ (innerHom x h) (c₀ ≫ innerHom x h) rfl]
    exact ChainPoint.functionsTestHom_congr
      ((congrArg₂ (· ≫ ·) hfq hb).trans (congrArg (· ≫ 𝟙 R) hc₀).symm)
  let pW := PuncturedDiscData.toDisc (D := (⟨R, ChainNode.pointsAt x Set.univ, ∅,
    Finset.empty_subset _⟩ : PuncturedDiscData X)) hi
  let pJ := PuncturedDiscData.toDisc (D := labelsDisc x J) hi
  let pq := PuncturedDiscData.toDisc (D := (⟨R, ChainNode.pointsAt x Q, ∅,
    Finset.empty_subset _⟩ : PuncturedDiscData X)) hi'
  let pb := PuncturedDiscData.toDisc (D := innerDisc x h) hi'
  have hy : pW.left ((functionsTestHom X c₀).left y) = pJ.left y :=
    left_apply_of_comp_eq (functionsTestHom_samePoints (X := X) c₀ hc₀ hi) y
  have hz : pW.left ((functionsTestHom X fq).left z) = m (pq.left z) :=
    apply_of_comp_eq (functionsTestHom_nested fq hi hi') z
  have hm : pJ.left y = m (pq.left z) :=
    hy.symm.trans ((congrArg (fun t => pW.left t) hzy).trans hz)
  have hrange : pq.left z ∈ Set.range pb.left := by
    change pq.left z ∈ (PuncturedDiscData.toDisc (D := innerDisc x h) hi').left.opensRange
    rw [opensRange_toDisc_punctured (s := ChainNode.pointsAt x Q) (q := ChainNode.pointsAt x J)
      (pointsAt_subset x h) hi']
    have hy' : pJ.left y ∈ (PuncturedDiscData.toDisc (D := labelsDisc x J) hi).left.opensRange :=
      ⟨y, rfl⟩
    rw [opensRange_toDisc_punctured (s := ChainNode.pointsAt x Set.univ)
      (q := ChainNode.pointsAt x J) (pointsAt_subset x (Set.subset_univ J)) hi] at hy'
    change i (m (pq.left z)) ∈ graphsComplementOpens
      (⟨R, ChainNode.pointsAt x J, ∅, Finset.empty_subset _⟩ : PuncturedDiscData X).tuple
    exact hm ▸ hy'
  obtain ⟨z', hz'⟩ := hrange
  exact ⟨z', pq.left.isOpenEmbedding.injective
    ((left_apply_of_comp_eq (functionsTestHom_samePoints (X := X) b hb hi') z').trans hz')⟩

omit c₀

/-- **The disc punctured at `Q` and the inner disc have gluing charts.** -/
theorem hasGlueCharts_inner :
    HasGlueCharts (functionsTestHom X (labelsHom x h)) (functionsTestHom X (innerHom x h)) := by
  let fU : (⟨R, ChainNode.pointsAt x Set.univ, ∅, Finset.empty_subset _⟩ : PuncturedDiscData X) ⟶
      labelsDisc x Q :=
    ⟨𝟙 R, fun q hq => ⟨q, hq, by simp [testHom]⟩, fun q hq => absurd hq (Finset.notMem_empty q)⟩
  let c₀ : (⟨R, ChainNode.pointsAt x Set.univ, ∅, Finset.empty_subset _⟩ : PuncturedDiscData X) ⟶
      labelsDisc x J :=
    ⟨𝟙 R, fun q hq => ⟨q, hq, by simp [testHom]⟩, fun q hq => absurd hq (Finset.notMem_empty q)⟩
  let fq : (⟨R, ChainNode.pointsAt x Set.univ, ∅, Finset.empty_subset _⟩ : PuncturedDiscData X) ⟶
      ⟨R, ChainNode.pointsAt x Q, ∅, Finset.empty_subset _⟩ :=
    ⟨𝟙 R, fun q hq => ⟨q, pointsAt_subset x (Set.subset_univ Q) hq, by simp [testHom]⟩,
      fun q hq => absurd hq (Finset.notMem_empty q)⟩
  let b : (⟨R, ChainNode.pointsAt x Q, ∅, Finset.empty_subset _⟩ : PuncturedDiscData X) ⟶
      innerDisc x h :=
    ⟨𝟙 R, fun q hq => ⟨q, hq, by simp [testHom]⟩, fun q hq => absurd hq (Finset.notMem_empty q)⟩
  have := isOpenImmersion_functionsTestHom (q := ChainNode.pointsAt x J) c₀ rfl
  exact (hasGlueCharts_discRestrict fU fq rfl rfl).of_isPullback
    (isPullback_whole_outer h c₀ rfl fU rfl) (isPullback_whole_inner h c₀ rfl fq rfl b rfl)

/-- **They meet in the punctured disc around `Q`.** -/
theorem isPullback_inner :
    IsPullback (functionsTestHom X (innerHom x (labels_subset_refl Q)))
      (functionsTestHom X (innerPunct x h h (labels_subset_refl Q)))
      (functionsTestHom X (labelsHom x h)) (functionsTestHom X (innerHom x h)) := by
  let fU : (⟨R, ChainNode.pointsAt x Set.univ, ∅, Finset.empty_subset _⟩ : PuncturedDiscData X) ⟶
      labelsDisc x Q :=
    ⟨𝟙 R, fun q hq => ⟨q, hq, by simp [testHom]⟩, fun q hq => absurd hq (Finset.notMem_empty q)⟩
  let c₀ : (⟨R, ChainNode.pointsAt x Set.univ, ∅, Finset.empty_subset _⟩ : PuncturedDiscData X) ⟶
      labelsDisc x J :=
    ⟨𝟙 R, fun q hq => ⟨q, hq, by simp [testHom]⟩, fun q hq => absurd hq (Finset.notMem_empty q)⟩
  let fq : (⟨R, ChainNode.pointsAt x Set.univ, ∅, Finset.empty_subset _⟩ : PuncturedDiscData X) ⟶
      ⟨R, ChainNode.pointsAt x Q, ∅, Finset.empty_subset _⟩ :=
    ⟨𝟙 R, fun q hq => ⟨q, pointsAt_subset x (Set.subset_univ Q) hq, by simp [testHom]⟩,
      fun q hq => absurd hq (Finset.notMem_empty q)⟩
  let b : (⟨R, ChainNode.pointsAt x Q, ∅, Finset.empty_subset _⟩ : PuncturedDiscData X) ⟶
      innerDisc x h :=
    ⟨𝟙 R, fun q hq => ⟨q, hq, by simp [testHom]⟩, fun q hq => absurd hq (Finset.notMem_empty q)⟩
  have hq := isPullback_discRestrict fU fq (innerHom x (labels_subset_refl Q))
    (b ≫ innerPunct x h h (labels_subset_refl Q)) rfl rfl rfl (Category.id_comp _)
  rw [← ChainPoint.functionsTestHom_comp b (innerPunct x h h (labels_subset_refl Q))
    (b ≫ innerPunct x h h (labels_subset_refl Q)) rfl] at hq
  have hB := isPullback_whole_inner h c₀ rfl fq rfl b rfl
  have w : functionsTestHom X (innerHom x (labels_subset_refl Q)) ≫
      functionsTestHom X (labelsHom x h) =
        functionsTestHom X (innerPunct x h h (labels_subset_refl Q)) ≫ functionsTestHom X (innerHom x h) :=
    (innerHom_comp h h (labels_subset_refl Q)).symm
  have hU : functionsTestHom X (labelsHom x h) ≫ functionsTestHom X c₀ = functionsTestHom X fU :=
    ChainPoint.functionsTestHom_comp _ _ _ (Category.id_comp _)
  rw [← hU] at hq
  exact (IsPullback.of_right hq.flip w.symm hB).flip

end LanglandsTheory

end
