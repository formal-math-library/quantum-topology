/-
Fields of linear maps between bundles act on sections of class `L²_2`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Jets
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.JetMap

/-!
# Fields of linear maps on sections of class `L²_2`

Let `Y` be a field of linear maps between the fibres of two metric bundles over one manifold, for
two Riemannian metrics.  The covariant derivative of `Y u` is the image of that of `u` under a field
`Y'`, up to a term of order zero.  If `Y`, `Y'` and this term act on sections of class `L²_1`, then
`Y` acts on sections of class `L²_2`.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.IsSecondJetField F F' Y C`: such fields, with the
  bound `C`.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsSecondJetField.exists_secondJetMap`: the map of the
  spaces.
* `FurtherProofs.InstantonKnot.MetricBundle.IsSecondJetField.norm_gradient_gradient_le`: second
  derivatives.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T T' T'' : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {F : MetricBundle T V} {F' : MetricBundle T' W} {F'' : MetricBundle T'' X} {Y : M → V →L[ℝ] W}
  {C : ℝ≥0}

theorem IsJetField.neg [FiniteDimensional ℝ W] (hY : IsJetField F F' Y C) :
    IsJetField F F' (fun x => -Y x) C where
  volume_le := hY.volume_le
  one_le := hY.one_le
  isSmooth hu := (hY.isSmooth hu).neg
  norm_le x := (norm_neg (Y x)).trans_le (hY.norm_le x)
  norm_gradient_le {u} x hu := by
    have h := gradient_const_smul ((hY.isSmooth hu).isDiffAt x) (-1)
    simp only [neg_smul, one_smul] at h
    exact ((congrArg norm h).trans (norm_neg _)).trans_le (hY.norm_gradient_le x hu)

/-- The composition of two fields of linear maps. -/
theorem IsJetField.comp {C' : ℝ≥0} {Z : M → W →L[ℝ] X} (hZ : IsJetField F' F'' Z C')
    (hY : IsJetField F F' Y C) : IsJetField F F'' (fun x => Z x ∘L Y x) (2 * (C' * C)) where
  volume_le := by
    refine hZ.volume_le.trans (Measure.le_iff'.2 fun s => ?_)
    have h1 := mul_le_mul_right (Measure.le_iff'.1 hY.volume_le s) (C' : ℝ≥0∞)
    simp only [Measure.smul_apply, smul_eq_mul] at h1 ⊢
    refine h1.trans ?_
    rw [← mul_assoc, ← ENNReal.coe_mul]
    exact mul_le_mul_left (ENNReal.coe_le_coe.2 (le_mul_of_one_le_left zero_le one_le_two)) _
  one_le := (one_le_mul hZ.one_le hY.one_le).trans (le_mul_of_one_le_left zero_le one_le_two)
  isSmooth hu := hZ.isSmooth (hY.isSmooth hu)
  norm_le x := by
    refine ((Z x).opNorm_comp_le (Y x)).trans ((mul_le_mul (hZ.norm_le x) (hY.norm_le x)
      (norm_nonneg _) C'.coe_nonneg).trans ?_)
    push_cast
    linarith [mul_nonneg C'.coe_nonneg C.coe_nonneg]
  norm_gradient_le {u} x hu := by
    refine (hZ.norm_gradient_le x (hY.isSmooth hu)).trans ((mul_le_mul_of_nonneg_left (add_le_add
      (hY.norm_gradient_le x hu) ((Y x).le_of_opNorm_le (hY.norm_le x) (u x))) C'.coe_nonneg).trans
        ?_)
    push_cast
    linarith [mul_nonneg (mul_nonneg C'.coe_nonneg C.coe_nonneg) (norm_nonneg (F.gradient u x))]

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- The field `Y` of linear maps acts on sections of class `L²_1`, and so do the two parts of the
covariant derivative of its values, a field of linear maps on one-forms and a term of order zero,
with the constant `C`. -/
structure IsSecondJetField (F : MetricBundle T V) (F' : MetricBundle T' W) (Y : M → V →L[ℝ] W)
    (C : ℝ≥0) : Prop extends IsJetField F F' Y C where
  exists_gradient_eq : ∃ Y' R, IsJetField F.forms F'.forms Y' C ∧ IsJetField F F'.forms R C ∧
    ∀ u, F.IsSmooth u → ∀ x,
      F'.gradient (fun y => Y y (u y)) x = Y' x (F.gradient u x) + R x (u x)

/-- The pair of the image of a section of class `L²_2` and of its covariant derivative. -/
private def secondMap (Φ₀ : F.jets →L[ℝ] F'.jets) (Φ₁ : F.forms.jets →L[ℝ] F'.forms.jets)
    (Φ₂ : F.jets →L[ℝ] F'.forms.jets) : F.secondJets →L[ℝ] SecondJetSpace T' W :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (JetSpace T' W)
    (JetSpace T' (PiLp 2 fun _ : Fin n => W))).symm.toContinuousLinearMap ∘L
      (F'.jets.subtypeL ∘L Φ₀ ∘L F.toJet).prod
        (F'.forms.jets.subtypeL ∘L (Φ₁ ∘L F.gradientJet + Φ₂ ∘L F.toJet))

private theorem exists_of_maps
    {Y' : M → (PiLp 2 fun _ : Fin n => V) →L[ℝ] PiLp 2 fun _ : Fin n => W}
    {R : M → V →L[ℝ] PiLp 2 fun _ : Fin n => W} {Φ₀ : F.jets →L[ℝ] F'.jets}
    {Φ₁ : F.forms.jets →L[ℝ] F'.forms.jets} {Φ₂ : F.jets →L[ℝ] F'.forms.jets}
    (h₀ : ∀ J, ‖Φ₀ J‖ ≤ 4 * C ^ 2 * ‖J‖ ∧ ∀ w, F.IsJet J.1 w → F'.IsJet (Φ₀ J).1 fun x => Y x (w x))
    (h₁ : ∀ J, ‖Φ₁ J‖ ≤ 4 * C ^ 2 * ‖J‖ ∧
      ∀ w, F.forms.IsJet J.1 w → F'.forms.IsJet (Φ₁ J).1 fun x => Y' x (w x))
    (h₂ : ∀ J, ‖Φ₂ J‖ ≤ 4 * C ^ 2 * ‖J‖ ∧
      ∀ w, F.IsJet J.1 w → F'.forms.IsJet (Φ₂ J).1 fun x => R x (w x))
    (h : ∀ u, F.IsSmooth u → ∀ x,
      F'.gradient (fun y => Y y (u y)) x = Y' x (F.gradient u x) + R x (u x)) :
    ∃ Φ : F.secondJets →L[ℝ] F'.secondJets, (∀ J, ‖Φ J‖ ≤ 12 * C ^ 2 * ‖J‖) ∧
      ∀ (J : F.secondJets) w, F.IsSecondJet J.1 w →
        F'.IsSecondJet (Φ J).1 fun x => Y x (w x) := by
  have hΨ (J : F.secondJets) (w) (hJ : F.IsSecondJet J.1 w) :
      F'.IsSecondJet (secondMap Φ₀ Φ₁ Φ₂ J) fun x => Y x (w x) := by
    refine ⟨(h₀ (F.toJet J)).2 w hJ.fst, ?_⟩
    rw [funext (h w hJ.fst.isSmooth)]
    exact ((h₁ (F.gradientJet J)).2 _ hJ.snd).add ((h₂ (F.toJet J)).2 w hJ.fst)
  have hmem (J : F.secondJets) : secondMap Φ₀ Φ₁ Φ₂ J ∈ F'.secondJets := secondJets_induction
    (P := fun J => secondMap Φ₀ Φ₁ Φ₂ J ∈ F'.secondJets)
    (F'.compactSecondJets.isClosed_topologicalClosure.preimage (secondMap Φ₀ Φ₁ Φ₂).continuous)
    (fun J w hw hJ => mem_secondJets (hw.mono fun x hx h0 => hx (by rw [h0, map_zero])) (hΨ J w hJ))
    J
  refine ⟨(secondMap Φ₀ Φ₁ Φ₂).codRestrict F'.secondJets hmem, fun J => ?_, hΨ⟩
  have e1 : ‖F.toJet J‖ ≤ ‖J‖ := WithLp.norm_fst_le _ J.1
  have e2 : ‖F.gradientJet J‖ ≤ ‖J‖ := WithLp.norm_snd_le _ J.1
  refine (norm_le_norm_fst_add_norm_snd (secondMap Φ₀ Φ₁ Φ₂ J)).trans ((add_le_add
    (h₀ (F.toJet J)).1 ((norm_add_le _ _).trans (add_le_add (h₁ (F.gradientJet J)).1
      (h₂ (F.toJet J)).1))).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left e1 (sq_nonneg (C : ℝ)),
    mul_le_mul_of_nonneg_left e2 (sq_nonneg (C : ℝ))]

namespace IsSecondJetField

variable (hY : IsSecondJetField F F' Y C)
include hY

/-- **Second derivatives** of the image of a section. -/
theorem norm_gradient_gradient_le {u : M → V} (hu : F.IsSmooth u) (x : M) :
    ‖F'.forms.gradient (F'.gradient fun y => Y y (u y)) x‖ ≤
      2 * C * (‖F.forms.gradient (F.gradient u) x‖ + ‖F.gradient u x‖ + ‖u x‖) := by
  obtain ⟨Y', R, h1, h2, h⟩ := hY.exists_gradient_eq
  have h3 := isSmooth_gradient hu
  rw [funext (h u hu), gradient_add ((h1.isSmooth h3).isDiffAt x) ((h2.isSmooth hu).isDiffAt x)]
  refine (norm_add_le _ _).trans ((add_le_add (h1.norm_gradient_le x h3)
    (h2.norm_gradient_le x hu)).trans ?_)
  nlinarith [mul_nonneg C.coe_nonneg (norm_nonneg (F.forms.gradient (F.gradient u) x)),
    mul_nonneg C.coe_nonneg (norm_nonneg (u x))]

/-- **The map of the spaces of sections of class `L²_2`** of a field of linear maps. -/
theorem exists_secondJetMap [BoundarylessManifold I M] [T2Space M] :
    ∃ Φ : F.secondJets →L[ℝ] F'.secondJets, (∀ J, ‖Φ J‖ ≤ 12 * C ^ 2 * ‖J‖) ∧
      ∀ (J : F.secondJets) w, F.IsSecondJet J.1 w →
        F'.IsSecondJet (Φ J).1 fun x => Y x (w x) := by
  obtain ⟨Y', R, hY', hR, h⟩ := hY.exists_gradient_eq
  exact hY.exists_jetMap.elim fun _ h₀ => hY'.exists_jetMap.elim fun _ h₁ =>
    hR.exists_jetMap.elim fun _ h₂ => exists_of_maps (fun J => ⟨h₀.1 J, h₀.2.1 J⟩)
      (fun J => ⟨h₁.1 J, h₁.2.1 J⟩) (fun J => ⟨h₂.1 J, h₂.2.1 J⟩) h

end IsSecondJetField

end FurtherProofs.InstantonKnot.MetricBundle
