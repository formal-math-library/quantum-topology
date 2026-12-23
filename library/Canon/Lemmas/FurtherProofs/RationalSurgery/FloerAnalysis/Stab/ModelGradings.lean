/-
The gradings of a diagram and of its model.
-/
import Canon.Lemmas.FloerAnalysis.Stab.ModelClasses
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Stab.ModelIndex

/-!
# The gradings of the model

Classes of a diagram and of its model correspond through their domains: the domain of the model
is the old one on the old piece and the value of the old one at the point of the connected sum on
the torus.  Corresponding classes have equal indices and equal multiplicities, and adding a
constant `n` to a domain adds `2 n k` to the index, so it changes neither `μ - 2 Σ n_w` nor
`n_z - n_w`.  Hence the degree differences and the levels correspond.

## Main results

* `FloerAnalysis.Stab.hasDegreeDifference_modelGenerator_iff`: the degrees.
* `FloerAnalysis.Stab.isLevel_modelGenerator_iff`: the levels.
-/

open Set HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = Metric.ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}

/-- Two functions on the model that correspond to a function and to a translate of it differ by
the constant off the circles. -/
theorem eqOn_model_of_translate {f : D.Surface → ℤ} {g g' : ModelSurface c → ℤ} {n : ℤ}
    (hold : ∀ p ∈ (oldMap c).source,
      p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) → g (oldMap c p) = f p)
    (hnew : ∀ t ∈ (newMap c).source, t ∉ range torusLower ∪ range torusUpper →
      g (newMap c t) = f (c.point 0))
    (hold' : ∀ p ∈ (oldMap c).source,
      p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) → g' (oldMap c p) = f p + n)
    (hnew' : ∀ t ∈ (newMap c).source, t ∉ range torusLower ∪ range torusUpper →
      g' (newMap c t) = f (c.point 0) + n) :
    EqOn g' (fun q => g q + n) (offCurves (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper)) := by
  intro q hq
  change q ∈ modelOff D c at hq
  by_cases h : q ∈ (oldPiece c).target
  · obtain ⟨p, hps, rfl⟩ : ∃ p ∈ (oldPiece c).source, oldPiece c p = q :=
      ⟨_, (oldPiece c).map_target h, (oldPiece c).right_inv h⟩
    have hp := (oldPiece_mem_offCurves_iff (hc := hc) (hdis := hdis) hps).1 hq
    have hps' := oldPiece_source_subset c hps
    simp only [coe_oldPiece, hold p hps' hp, hold' p hps' hp]
  · obtain ⟨t, ⟨hts, ht⟩, rfl⟩ := mem_neckSet_of_notMem (hc := hc) hq h
    simp only [hnew t hts ht, hnew' t hts ht]

/-- A point off the coordinate disc is in the old piece, and its image is off the circles of the
model when it is off those of the diagram. -/
theorem oldMap_mem_offCurves_model {p : D.Surface} (hp : p ∉ (c.coord 0).source)
    (hpc : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) :
    p ∈ (oldMap c).source ∧ oldMap c p ∈ offCurves (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) := by
  have hps := mem_oldPiece_source c hc hp
  exact ⟨oldPiece_source_subset c hps,
    (oldPiece_mem_offCurves_iff (hc := hc) (hdis := hdis) hps).2 hpc⟩

/-- **Degrees**: two generators differ in degree by `m` on the model exactly when they do on the
diagram. -/
theorem hasDegreeDifference_modelGenerator_iff (x y : D.Generator) (m : ℤ) :
    (modelDiagram D c hc hdis).HasDegreeDifference (modelGenerator hc hdis x)
        (modelGenerator hc hdis y) m ↔
      D.HasDegreeDifference x y m := by
  obtain ⟨-, -, hw⟩ := notMem_coord_source D c hdis
  have hwc : ∀ i, D.w i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := D.w_notMem
  have hwo := fun i => oldMap_mem_offCurves_model (hc := hc) (hdis := hdis) (hw i) (hwc i)
  constructor
  · rintro ⟨ψ, ν, nw, hν, hnw, rfl⟩
    obtain ⟨g, hg⟩ := exists_isDomain ψ
    obtain ⟨φ, f, n, hf, hold, hnew⟩ := exists_class_of_model (x := x) (y := y) hg
    obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses φ
    obtain ⟨ψ', g', hg', hold', hnew'⟩ := exists_class_model (hc := hc) (hdis := hdis) hf
    obtain ⟨ν', hν', -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
      (modelDiagram D c hc hdis).isCurveFamily_lower (modelDiagram D c hc hdis).isCurveFamily_upper
      (modelDiagram D c hc hdis).crosses ψ'
    have h₁ : ν' = μ := maslovIndex_model_eq x y φ ψ' f g' μ ν' hold' hnew' hf hg' hμ hν'
    have h₂ : ν = ν' + 2 * n * D.k :=
      (modelDiagram D c hc hdis).isMaslovIndex_eq_add (μ := ν') (μ' := ν) hν' hν hg' hg
        (eqOn_model_of_translate hold' hnew' hold hnew)
    refine ⟨φ, μ, fun i => f (D.w i), hμ, fun i => (hf _ (hwc i) _).2 rfl, ?_⟩
    have h₃ : ∀ i, nw i = f (D.w i) + n := fun i =>
      ((hg _ (hwo i).2 _).1 (hnw i)).trans (hold _ (hwo i).1 (hwc i))
    simp only [maslovDifference, h₂, h₁]
    rw [Finset.sum_congr rfl fun i _ => h₃ i, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change μ + 2 * n * D.k - 2 * ((∑ i : Fin D.k, f (D.w i)) + (D.k : ℤ) * n) =
      μ - 2 * ∑ i : Fin D.k, f (D.w i)
    ring
  · rintro ⟨φ, μ, nw, hμ, hnw, rfl⟩
    obtain ⟨f, hf⟩ := exists_isDomain φ
    obtain ⟨ψ, g, hg, hold, hnew⟩ := exists_class_model (hc := hc) (hdis := hdis) hf
    obtain ⟨ν, hν, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
      (modelDiagram D c hc hdis).isCurveFamily_lower (modelDiagram D c hc hdis).isCurveFamily_upper
      (modelDiagram D c hc hdis).crosses ψ
    refine ⟨ψ, ν, nw, hν, fun i => (hg _ (hwo i).2 _).2 ?_, ?_⟩
    · rw [(hf _ (hwc i) _).1 (hnw i)]
      exact (hold _ (hwo i).1 (hwc i)).symm
    · rw [maslovIndex_model_eq x y φ ψ f g μ ν hold hnew hf hg hμ hν]
      rfl

/-- **Levels**: a function on the generators is a level on the diagram exactly when it is one on
the model, for the images of the points. -/
theorem isLevel_modelGenerator_iff {Γ : Type*} [AddCommGroupWithOne Γ] (z : Finset D.Surface)
    (z₂ : Finset (ModelSurface c)) (hz₂ : (z₂ : Set (ModelSurface c)) = oldMap c '' z)
    (hzd : Disjoint (c.coord 0).source (z : Set D.Surface))
    (hzoff : ∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i)) (A : D.Generator → Γ) :
    (modelDiagram D c hc hdis).IsLevel z₂ (A ∘ (modelGenerator hc hdis).symm) ↔
      D.IsLevel z A := by
  classical
  obtain ⟨-, -, hw⟩ := notMem_coord_source D c hdis
  have hwc : ∀ i, D.w i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := D.w_notMem
  have hwo := fun i => oldMap_mem_offCurves_model (hc := hc) (hdis := hdis) (hw i) (hwc i)
  have hzc : ∀ p ∈ z, p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := by
    intro p hp
    rintro (h | h) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exacts [hzoff p hp i (Or.inl hi), hzoff p hp i (Or.inr hi)]
  have hzo := fun p hp => oldMap_mem_offCurves_model (hc := hc) (hdis := hdis)
    (fun h => Set.disjoint_left.1 hzd h (Finset.mem_coe.2 hp)) (hzc p hp)
  have hz : z₂ = z.image (oldMap c) := Finset.coe_injective (by rw [Finset.coe_image, hz₂])
  have hinj : Set.InjOn (oldMap c) z := (oldMap c).injOn.mono fun p hp => (hzo p hp).1
  constructor
  · intro h x y φ e n he hn
    obtain ⟨f, hf⟩ := exists_isDomain φ
    obtain ⟨ψ, g, hg, hold, -⟩ := exists_class_model (hc := hc) (hdis := hdis) hf
    have hlev := h _ _ ψ e g (fun i => (hg _ (hwo i).2 _).2
        (((hf _ (hwc i) _).1 (he i)).trans (hold _ (hwo i).1 (hwc i)).symm))
      fun q hq => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (hz ▸ hq)
        exact (hg _ (hzo p hp).2 _).2 rfl
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at hlev
    rw [hlev, hz]
    refine congrArg _ ((Finset.sum_image hinj).trans (Finset.sum_congr rfl fun p hp => ?_))
    rw [hold _ (hzo p hp).1 (hzc p hp), (hf _ (hzc p hp) _).1 (hn p hp)]
  · intro h x' y' ψ e n he hn
    obtain ⟨x, rfl⟩ := (modelGenerator hc hdis).surjective x'
    obtain ⟨y, rfl⟩ := (modelGenerator hc hdis).surjective y'
    obtain ⟨g, hg⟩ := exists_isDomain ψ
    obtain ⟨φ, f, t, hf, hold, -⟩ := exists_class_of_model (x := x) (y := y) hg
    have hlev := h x y φ (e - t) f (fun i => (hf _ (hwc i) _).2
        (by rw [((hg _ (hwo i).2 _).1 (he i)).trans (hold _ (hwo i).1 (hwc i))]; ring))
      fun p hp => (hf _ (hzc p hp) _).2 rfl
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [hlev, hz]
    refine congrArg _ (((Finset.sum_image hinj).trans
      (Finset.sum_congr rfl fun p hp => ?_)).symm)
    rw [(hg _ (hzo p hp).2 _).1 (hn _ (hz ▸ Finset.mem_image_of_mem _ hp)),
      hold _ (hzo p hp).1 (hzc p hp)]
    ring

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab
