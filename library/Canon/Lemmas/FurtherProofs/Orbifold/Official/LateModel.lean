/-
Models of bifolds with cylindrical ends, begun later.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LateEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsSolutions

/-!
# Later ends of models

A bifold of dimension four with cylindrical ends is an orbifold with cylindrical ends.  The ends of
the orbifold may begin later.

## Main definition

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.late`

## Main result

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.IsTermOf.late`: terms which begin late.
-/

open scoped Manifold Quaternion
open InstantonWeb

noncomputable section

namespace FurtherProofs.Orbifold.Official.BifoldEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [LindelofSpace W] [T2Space W] {R : Set W} {A : BifoldAtlas 4 I W R} {κ : Type}
  {g : BifoldMetric A} {P : BifoldBundle A} {N : κ → BifoldSlice} {ε ρ : κ → ℝ}
  {D : BifoldEnds g P N ε ρ} {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
  {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ}

omit [LindelofSpace W] [T2Space W] in
private theorem time_add (D : BifoldEnds g P N ε ρ) (δ r : ℝ) (e : κ) (t : ℝ) :
    D.time (δ + r) e t = D.time δ e (t + ε e * r) := by
  rw [time, time]
  ring

omit [LindelofSpace W] [T2Space W] in
private theorem mul_add_pos (D : BifoldEnds g P N ε ρ) {r : ℝ} (hr : 0 ≤ r) {e : κ} {t : ℝ}
    (ht : 0 < ε e * t) : 0 < ε e * (t + ε e * r) := by
  rw [mul_add, ← mul_assoc, D.sign_mul_self, one_mul]
  positivity

/-- The same model with ends which begin later. -/
def Model.late (m : D.Model ho hA S δ) {r : ℝ} (hr : 0 ≤ r) : D.Model ho hA S (δ + r) where
  form := m.form
  isConnection := m.isConnection
  isConstantAfter e t ht := m.isConstantAfter e t (by linarith)
  frame := m.frame
  bundle := m.bundle
  isIsometry := m.isIsometry
  turn := m.turn
  matrix := m.matrix
  isBundleMap := m.isBundleMap
  ends := m.ends.late hr
  map_eq e p hp := by
    rw [time_add]
    exact m.map_eq e (p.1 + ε e * r, p.2) (D.mul_add_pos hr hp)
  turn_toSection e p γ hγ hp := by
    rw [time_add]
    exact m.turn_toSection e (p.1 + ε e * r, p.2) hγ (D.mul_add_pos hr hp)
  formMap_toForm e p b hb hp := by
    rw [time_add]
    exact m.formMap_toForm e (p.1 + ε e * r, p.2) hb (D.mul_add_pos hr hp)
  formMap_toValue e p v h₁ h₂ hv hp := by
    rw [time_add]
    exact m.formMap_toValue e (p.1 + ε e * r, p.2) h₁ h₂ hv (D.mul_add_pos hr hp)

/-- Terms which vanish at the first times of the ends are those over the same model with later
ends. -/
theorem Model.IsTermOf.late {m : D.Model ho hA S δ}
    {Q : (Bifold A → PropertyP.FormSpace) → Bifold A → PropertyP.FormSpace}
    {V : ∀ e, ℝ → FrameOneForm (N e).atlas → FrameOneForm (N e).atlas} (hQ : m.IsTermOf Q V)
    {r : ℝ} (hr : 0 ≤ r) (hV : ∀ e t, ε e * t ≤ ρ e + (δ + r) → ∀ B, V e t B = 0) :
    (m.late hr).IsTermOf Q V := by
  refine fun B hB => ⟨fun x hx => ?_, fun e p hp => ?_⟩
  · by_cases hx' : m.ends.time x ≤ 0
    · exact (hQ B hB).1 x hx'
    obtain ⟨e, p, hp, rfl⟩ := m.ends.isEndSystem.exists_map_eq (not_le.1 hx')
    have hp' := ((m.ends.endAt e).mem_source_map p).1 hp
    have h1 : ε e * p.1 - r ≤ 0 := (congrArg (· - r) (m.ends.time_map e hp')).symm.trans_le hx
    refine ((hQ B hB).2 e p hp').trans ?_
    rw [hV e _ (by rw [D.sign_mul_time]; linarith), toForm_zero]
    exact PiLp.ext (Fin.cases rfl fun _ => rfl)
  · refine ((hQ B hB).2 e (p.1 + ε e * r, p.2) (D.mul_add_pos hr hp)).trans ?_
    rw [time_add]

end FurtherProofs.Orbifold.Official.BifoldEnds
