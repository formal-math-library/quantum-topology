/-
Terms over bifolds with ends on bundles which are the same on the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RelativeModel

/-!
# Terms on bundles which are the same on the ends

On a bundle over a bifold with cylindrical ends let the equation of anti-self-duality have terms on
the ends, which at each time only depend on the connection on the slice.  Then on a bundle which is
the same on the ends it has the same terms.

## Main result

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.IsTermOf.carryFamily`
-/

open scoped Manifold
open InstantonWeb
open GaugeAnalysis (isOneForm_sub)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Official.BifoldEnds.Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [LindelofSpace W] [T2Space W] [MeasurableSpace W] [BorelSpace W] {R : Set W}
  {A : BifoldAtlas 4 I W R} {κ : Type} {g : BifoldMetric A} {P P' : BifoldBundle A}
  {N : κ → BifoldSlice} {ε ρ : κ → ℝ} {D : BifoldEnds g P N ε ρ}
  {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
  {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ} {m : D.Model ho hA S δ}
  {hP : ∀ e, IsPullBack P' (N e).bundle {t | ρ e < ε e * t} (D.index e)}
  {m' : (D.withBundle hP).Model ho hA S δ} {Q : Family m.bundle Unit}
  {V : ∀ e, ℝ → FrameOneForm (N e).atlas → FrameOneForm (N e).atlas} {C : Set (Bifold A)}

/-- **The terms on a bundle which is the same on the ends** are the same. -/
theorem IsTermOf.carryFamily (hδ : 0 ≤ δ) (hQ : m.IsTermOf (Q.term ()) V) (hC : IsClosed C)
    (hQC : Q.IsWithin C) (hCm : ∀ x, 0 < m.ends.time x → x ∈ C)
    (h : m'.bundle.IsRelative m.bundle C) (he : m'.ends = h.ends m.ends hCm) :
    m'.IsTermOf ((h.carryFamily hC hQC).term ()) V := by
  intro B hB
  have h1 := m'.isConnection_read (isOneForm_sub hB m'.isConnection)
  obtain ⟨a, ha, haB⟩ := h.exists_eqOn hC h1
  obtain ⟨B₁, hB₁, rfl⟩ := m.exists_read_sub_eq ha
  rw [h.term_carryFamily hC hQC ha h1 haB]
  refine ⟨fun x hx => (hQ B₁ hB₁).1 x ?_, fun e p hp => ?_⟩
  · rwa [he] at hx
  have h2 (q : ℝ × (N e).Slice) : (m'.ends.endAt e).map q = (m.ends.endAt e).map q := by
    rw [he]
    rfl
  have ht : ρ e < ε e * D.time δ e p.1 := by
    rw [D.sign_mul_time]
    linarith
  have h3 (y : (N e).Slice) : m.read (B₁ - m.form) ((m.ends.endAt e).map (p.1, y)) =
      m'.read (B - m'.form) ((m'.ends.endAt e).map (p.1, y)) := by
    refine (haB (hCm _ ?_)).trans (congrArg _ (h2 (p.1, y)).symm)
    exact hp.trans_eq (m.ends.isEndSystem.apply_map e (p.1, y)
      (((m.ends.endAt e).mem_source_map _).2 hp)).symm
  have h4 : (m.ends.toEnd e).slice (m.read (B₁ - m.form)) p.1 =
      (m'.ends.toEnd e).slice (m'.read (B - m'.form)) p.1 :=
    funext fun y => PiLp.ext fun i => congrArg (fun v : FormSpace => v i.succ) (h3 y)
  have h5 : toForm (N e).metric (N e).convex_domain
      (slicePart (D.index e) B₁ (D.time δ e p.1) - (N e).form) = toForm (N e).metric
        (N e).convex_domain (slicePart (D.index e) B (D.time δ e p.1) - (N e).form) :=
    (m.slice_read_sub hB₁ e hp).symm.trans (h4.trans (m'.slice_read_sub hB e hp))
  rw [toForm_sub, toForm_sub, sub_left_inj] at h5
  have hC₁ := ((D.isPiece e).isConnection_slicePart (D.isPullBack e) ht hB₁).2
  have hC₂ := ((D.isPiece e).isConnection_slicePart (hP e) ht hB).2
  have h6 := eq_zero_of_toForm (N e).metric (N e).convex_domain (isOneForm_sub hC₁ hC₂)
    fun y _ => by
      rw [toForm_sub, h5, sub_self]
      rfl
  refine (congrArg (Q.term () _) (h2 p)).trans (((hQ B₁ hB₁).2 e p hp).trans ?_)
  rw [sub_eq_zero.1 h6]
  rfl

end FurtherProofs.Orbifold.Official.BifoldEnds.Model
