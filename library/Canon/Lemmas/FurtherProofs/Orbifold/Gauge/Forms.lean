/-
One-forms with values in a bundle over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Basic

/-!
# One-forms over orbifolds

The moves of an orbifold are isometries, so they preserve the Levi-Civita connection.  So one-forms
with values in a bundle are the sections of a bundle.

## Main definition

* `FurtherProofs.Orbifold.MetricBundle.forms`: the bundle of one-forms.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ}

namespace OrbifoldSpace

variable {m : Move I X} {y : Cover I X}

theorem contMDiffAt_move (h : y ∈ (move m).source) : ContMDiffAt I I ∞ (move m) y :=
  (contMDiffOn_move m).contMDiffAt ((move m).open_source.mem_nhds h)

theorem isInvertible_mfderiv_move (h : y ∈ (move m).source) :
    (mfderiv I I (move m) y).IsInvertible :=
  have hd : (move m).MDifferentiable I I :=
    ⟨(contMDiffOn_move m).mdifferentiableOn (by simp),
      (contMDiffOn_move_symm m).mdifferentiableOn (by simp)⟩
  ⟨hd.mfderiv h, rfl⟩

end OrbifoldSpace

namespace MetricFrame

variable (T : MetricFrame I X n) {m : Move I X} {k : T.cover.Index} {y : Cover I X}

/-- Gauges which correspond have the same structure functions. -/
theorem bracket_carry (h : y ∈ (move m).source) (hk : y ∈ T.cover.source k) (a b c : Fin n) :
    T.cover.bracket (T.carry m k) a b c (move m y) = T.cover.bracket k a b c y := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hk' := T.mem_source_carry h hk
  have hpull (a) : VectorField.mpullback I I (move m) (T.cover.gauge (T.carry m k) a) =ᶠ[𝓝 y]
      T.cover.gauge k a := by
    filter_upwards [((move m).open_source.inter (T.cover.isOpen_source k)).mem_nhds ⟨h, hk⟩]
      with z hz
    rw [VectorField.mpullback_apply, ← T.mfderiv_gauge a hz.1 hz.2,
      (isInvertible_mfderiv_move hz.1).inverse_apply_self]
  have hd (a) := ((T.cover.isLocalFrameOn_gauge (T.carry m k)).contMDiffAt
    (T.cover.isOpen_source _) hk' a).mdifferentiableAt (by simp)
  have h2 : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out
  have : IsManifold I (minSmoothness ℝ 2) (Cover I X) := IsManifold.of_le h2
  have h1 := VectorField.mpullback_mlieBracket (hd a) (hd b) (contMDiffAt_move h) h2
  rw [(hpull a).mlieBracket_vectorField_eq (hpull b), VectorField.mpullback_apply] at h1
  have h3 := congrArg (mfderiv I I (move m) y) h1
  rw [(isInvertible_mfderiv_move h).self_apply_inverse] at h3
  rw [InstantonKnot.MetricFrame.bracket, InstantonKnot.MetricFrame.bracket, h3]
  conv_lhs => rw [(T.cover.isLocalFrameOn_gauge k).coeff_sum_eq
    (VectorField.mlieBracket I (T.cover.gauge k a) (T.cover.gauge k b)) hk, map_sum]
  simp only [map_smul, T.mfderiv_gauge _ h hk, map_sum,
    (T.cover.isLocalFrameOn_gauge (T.carry m k)).coeff_self hk']
  simp

/-- At matched points gauges which correspond have the same Levi-Civita connection. -/
theorem connection_carry (h : IsMatched m y) (hk : y ∈ T.cover.source k) (i : Fin n) :
    T.cover.connection (T.carry m k) i (move m y) = T.cover.connection k i y := by
  ext a b
  simp only [InstantonKnot.MetricFrame.connection, InstantonKnot.MetricFrame.leviCivita,
    T.bracket_carry h.1 hk, T.turn_carry h hk]

end MetricFrame

namespace MetricBundle

variable {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- **The bundle of one-forms** with values in a bundle, with the Levi-Civita connection. -/
def forms (F : MetricBundle T V) : MetricBundle T (PiLp 2 fun _ : Fin n => V) where
  cover := F.cover.forms
  turn_carry h hk := by
    ext a i
    rw [F.cover.forms_turn_apply, F.cover.forms_turn_apply, T.turn_carry h hk, F.turn_carry h hk]
  form_carry i h hk := by
    ext a j
    rw [F.cover.forms_form_apply, F.cover.forms_form_apply, F.form_carry i h hk,
      T.connection_carry h hk]

end MetricBundle

end FurtherProofs.Orbifold
