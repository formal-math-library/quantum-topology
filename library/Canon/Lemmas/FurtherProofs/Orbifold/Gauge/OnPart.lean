/-
Bundles over open parts of orbifolds.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Pull
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Identification
import Canon.Lemmas.FurtherProofs.Orbifold.Open

/-!
# Bundles over open parts of orbifolds

Metrics and bundles with connections over an orbifold are restricted to open parts.  The inclusion
of the part identifies the restricted bundle with the given one.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.onPart`, `FurtherProofs.Orbifold.MetricBundle.onPart`,
  `FurtherProofs.Orbifold.QuaternionBundle.onPart`: the restrictions.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.isIdentification_onPart`.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set TopologicalSpace

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {O : Opens X}

private theorem isMatched_val {m : Move I X} {y : coverOver I O}
    (h : IsMatched (I := I) (X := O) m y) : IsMatched m y.1 :=
  ⟨h.1, h.2.imp id fun h' => ⟨congrArg Subtype.val h'.1, by
    have h1 : base (moveOver O m y).1 = m := h'.2
    rwa [coe_moveOver h.1] at h1⟩⟩

private theorem mfderiv_val_gauge (k : T.cover.Index) (i : Fin n) (y : coverOver I O) :
    mfderiv I I (Subtype.val : coverOver I O → Cover I X) y ((T.cover.pull
      (Manifold.isLocalDiffeomorph_subtype_val (coverOver I O))).gauge k i y) =
      T.cover.gauge k i y.1 :=
  (map_sum _ _ _).trans (Finset.sum_congr rfl fun a _ => (map_smul _ _ _).trans
    (congrArg (fun v : TangentSpace I y.1 => T.cover.turn k y.1 i a • v)
      (T.cover.mfderiv_frame_pull _ a y)))

private theorem mfderiv_moveOver {m : Move I X} {y : coverOver I O} (hy : y.1 ∈ (move m).source)
    (v : TangentSpace I y) :
    (mfderiv I I (Subtype.val : coverOver I O → Cover I X) (moveOver O m y)
      (mfderiv I I (moveOver O m) y v) : E) =
      mfderiv I I (move m) y.1 (mfderiv I I (Subtype.val : coverOver I O → Cover I X) y v) := by
  have hv := Manifold.isLocalDiffeomorph_subtype_val (I := I) (n := ∞) (coverOver I O)
  have h1 : (Subtype.val : coverOver I O → Cover I X) ∘ moveOver O m =ᶠ[𝓝 y]
      move m ∘ Subtype.val := by
    filter_upwards [(moveOver O m).open_source.mem_nhds hy] with z hz using coe_moveOver hz
  have h2 := mfderiv_comp y (hv.mdifferentiable (by simp) (moveOver O m y))
    (((contMDiffOn_move (I := I) (X := O) m).contMDiffAt
      ((moveOver O m).open_source.mem_nhds hy)).mdifferentiableAt (by simp))
  have h3 := mfderiv_comp y (((contMDiffOn_move m).contMDiffAt
    ((move m).open_source.mem_nhds hy)).mdifferentiableAt (by simp))
    (hv.mdifferentiable (by simp) y)
  have h4 : (_ : E →L[ℝ] E) = _ := h2.symm.trans (h1.mfderiv_eq.trans h3)
  exact congrArg (fun L : E →L[ℝ] E => L v) h4

/-- The metric on an open part. -/
def MetricFrame.onPart (T : MetricFrame I X n) (O : Opens X) : MetricFrame I O n where
  cover := T.cover.pull (Manifold.isLocalDiffeomorph_subtype_val (coverOver I O))
  carry := T.carry
  mem_source_carry {m k y} hy hk := by
    show (moveOver O m y).1 ∈ T.cover.source (T.carry m k)
    rw [coe_moveOver hy]
    exact T.mem_source_carry hy hk
  mfderiv_gauge {m k y} i hy hk := by
    refine ((Manifold.isLocalDiffeomorph_subtype_val (coverOver I O)).mfderivToContinuousLinearEquiv
      (n := ∞) (by simp) (moveOver O m y)).injective ((mfderiv_moveOver hy _).trans ?_)
    refine (congrArg (mfderiv I I (move _) y.1) (mfderiv_val_gauge k i y)).trans
      ((T.mfderiv_gauge i hy hk).trans (Eq.trans ?_
        (mfderiv_val_gauge (T.carry m k) i (moveOver O m y)).symm))
    exact congrArg (fun z => (T.cover.gauge (T.carry m k) i z : E)) (coe_moveOver hy).symm
  turn_carry {m k y} h hk := by
    show T.cover.turn (T.carry m k) (moveOver O m y).1 = T.cover.turn k y.1
    rw [coe_moveOver h.1]
    exact T.turn_carry (isMatched_val h) hk

/-- The bundle on an open part. -/
def MetricBundle.onPart (F : MetricBundle T V) (O : Opens X) : MetricBundle (T.onPart O) V where
  cover := F.cover.pull (Manifold.isLocalDiffeomorph_subtype_val (coverOver I O))
  turn_carry {m k y} h hk := by
    show F.cover.turn (T.carry m k) (moveOver O m y).1 = F.cover.turn k y.1
    rw [coe_moveOver h.1]
    exact F.turn_carry (isMatched_val h) hk
  form_carry {m k y} i h hk := by
    show F.cover.form (T.carry m k) i (moveOver O m y).1 = F.cover.form k i y.1
    rw [coe_moveOver h.1]
    exact F.form_carry i (isMatched_val h) hk

/-- The bundle of quaternion algebras on an open part. -/
def QuaternionBundle.onPart (F : QuaternionBundle T) (O : Opens X) :
    QuaternionBundle (T.onPart O) where
  toMetricBundle := F.toMetricBundle.onPart O
  turn_mul k y := F.turn_mul k y.1
  form_mul k i y := F.form_mul k i y.1

/-- **The inclusion of an open part identifies the bundles.** -/
theorem MetricBundle.isIdentification_onPart [FiniteDimensional ℝ V] (F : MetricBundle T V)
    {j : OpenPartialHomeomorph O X} (hj : ∀ x ∈ j.source, j x = x.1) :
    (F.onPart O).IsIdentification F j := fun x hx => by
  let e := ((coverOver I O).openPartialHomeomorphSubtypeCoe ⟨lift (I := I) x⟩).restrOpen
    (proj ⁻¹' j.source : Set (Cover I O)) (j.open_source.preimage continuous_proj)
  have he : (F.onPart O).cover.IsIdentification F.cover e :=
    F.cover.isIdentification_pull _ fun _ _ => rfl
  have h1 : proj (I := I) (lift x) ∈ j.source := by rwa [proj_lift]
  exact ⟨e, .of_cover ⟨he.contMDiffOn, he.contMDiffOn_symm, ⟨trivial, h1⟩,
    congrArg lift (hj x hx).symm, fun hy => hy.2, fun hy => (hj _ hy.2).symm, fun _ => Iff.rfl⟩ he⟩

end FurtherProofs.Orbifold
