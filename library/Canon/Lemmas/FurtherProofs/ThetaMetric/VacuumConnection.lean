/-
The connection form of a vacuum along families of unitary representations.
-/
import Canon.Lemmas.FurtherProofs.LaszloSection.FrameForm
import Canon.Lemmas.FurtherProofs.ThetaMetric.FamilyVelocity
import Canon.Lemmas.FurtherProofs.ThetaMetric.ResiduePairing

/-!
# The connection form of a vacuum along families

The form of a vacuum at the velocities of a smooth family of unitary representations is a smooth
one-form on the parameters.  It is complex linear, and its differential is the pairing of the
velocities times the level.

## Main results

* `ThetaMetric.exists_connectionForm`: the one-form.
* `ThetaMetric.vacuumForm_eq_of_isRotation`: it is complex linear.
-/

open FlatConnection LaszloLoops LaszloRoute QuantumRep.SUn FurtherProofs.LaszloSection
open Filter Topology
open scoped ContDiff MatrixGroups Real

noncomputable section

namespace ThetaMetric

variable {g N k : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hN : 2 ≤ N}
  {φ : Module.Dual ℂ (vacuumModule hN k)} {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {ρ : T → Rep g N} {t : T}

variable [FiniteDimensional ℝ T]

/-- **The connection form of a vacuum** along a smooth family. -/
theorem exists_connectionForm (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hφ : φ ∈ vacuaFibre hN k (mirrorMarking h)) (hρ : IsSmoothFamilyAt ρ t)
    (h0 : ∀ w, Glues h (ρ t) w → φ (loopOrbitVector hN k w) ≠ 0) (n : ℕ) :
    ∃ β : T → T →L[ℝ] ℂ, ContDiffAt ℝ n β t ∧
      (∀ᶠ s in 𝓝 t, ∀ v, β s v = vacuumForm hN h φ (ρ s).value fun x => velocity ρ s v (.of x)) ∧
      (n ≠ 0 → ∀ u v, fderiv ℝ β t u v - fderiv ℝ β t v u =
        4 * π * Complex.I * k * relatorPairing (velocity ρ t u) (velocity ρ t v)) := by
  have hρt := hρ.self_of_nhds
  obtain ⟨J, L, P, hJ, hP, hPc⟩ := exists_isFrameSeries hg hN (h := fun _ => h)
    (.of_forall fun _ => hh) (fun _ _ _ => contDiffAt_const) hρt n
  have h1 : φ (loopOrbitVector hN k (wordAt L t)) ≠ 0 := by
    obtain ⟨r, A, B, hr, hAB, -⟩ := hP.isFrameExpansion _ hJ
    exact h0 _ (hAB.isGluingOf hr)
  have hΨ : ∀ v, ContDiffOn ℝ (n + 1) (fun _ : T => φ v) J := fun v => contDiffOn_const
  refine ⟨frameForm hN (fun _ => φ) L P, hP.contDiffAt_frameForm hΨ hJ h1, ?_, fun hn u v => ?_⟩
  · filter_upwards [hρ, hP.isOpen.mem_nhds hJ,
      (hP.contDiffAt_apply hΨ hJ).continuousAt.eventually_ne h1] with s hs hsJ hs0 v
    exact hP.frameForm_apply hΨ hsJ hs0 hg (.of_forall fun _ => hh) (fun _ _ _ => contDiffAt_const)
      hs (.of_forall fun _ => ⟨rfl, rfl⟩) (hasLineDerivAt_value hs v) hφ
  · obtain ⟨Pu, hPu⟩ := hP.isMatrixFamily.exists_hasMatrixDerivAt hP.isOpen (by simp) hJ u
    obtain ⟨Pv, hPv⟩ := hP.isMatrixFamily.exists_hasMatrixDerivAt hP.isOpen (by simp) hJ v
    rw [hP.fderiv_frameForm_sub hΨ hJ h1 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn) hPu hPv,
      residueForm_eq_relatorPairing hg hh (velocity_apply_mul hρt u) (velocity_apply_mul hρt v)
        (star_velocity hρt u) (star_velocity hρt v) (velocity_surfaceWord hρt u)
        (velocity_surfaceWord hρt v)
        (hPc u Pu hPu (.of_forall fun _ => rfl) _ (hasLineDerivAt_value hρt u))
        (hPc v Pv hPv (.of_forall fun _ => rfl) _ (hasLineDerivAt_value hρt v))]
    ring

/-- **The form of a vacuum is complex linear** on velocities. -/
theorem vacuumForm_eq_of_isRotation (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hφ : φ ∈ vacuaFibre hN k (mirrorMarking h))
    (hρ : ∀ x i j, ContDiffAt ℝ ∞ (fun s => (ρ s).value x i j) t)
    (h0 : ∀ w, Glues h (ρ t) w → φ (loopOrbitVector hN k w) ≠ 0) {u v : T}
    (huv : IsRotation h (ρ t) (velocity ρ t u) (velocity ρ t v)) :
    vacuumForm hN h φ (ρ t).value (fun x => velocity ρ t v (.of x)) =
      Complex.I * vacuumForm hN h φ (ρ t).value fun x => velocity ρ t u (.of x) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨H, hH, hHc⟩ := huv
  obtain ⟨J, L, P, hJ, hP, hPc⟩ := exists_isFrameSeries hg hN (h := fun _ => h)
    (.of_forall fun _ => hh) (fun _ _ _ => contDiffAt_const) hρ 0
  have h1 : φ (loopOrbitVector hN k (wordAt L t)) ≠ 0 := by
    obtain ⟨r, A, B, hr, hAB, -⟩ := hP.isFrameExpansion _ hJ
    exact h0 _ (hAB.isGluingOf hr)
  have hX (e : T) : ∃ X, IsPeriodExpansion h (ρ t).value (fun x => velocity ρ t e (.of x)) X := by
    obtain ⟨P', hP'⟩ := hP.isMatrixFamily.exists_hasMatrixDerivAt hP.isOpen (by simp) hJ e
    exact ⟨_, hPc e P' hP' (.of_forall fun _ => rfl) _ (hasLineDerivAt_value hρ e)⟩
  obtain ⟨X, hX'⟩ := hX u
  obtain ⟨Y, hY⟩ := hX v
  have hu := Rep.value_mul_star (ρ t)
  have hPt := hP.isFrameExpansion t hJ
  have h2 := gluingForm_eq_mul_of_holomorphic hg hN hh hu hφ hPt hX' hY hH hHc
  rw [gluingForm_eq_vacuumForm_mul hg hN hh hu hφ hPt hY h1,
    gluingForm_eq_vacuumForm_mul hg hN hh hu hφ hPt hX' h1, ← mul_assoc] at h2
  exact mul_right_cancel₀ h1 h2

end ThetaMetric
