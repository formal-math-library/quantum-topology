/-
Paths of connections and forms read in a frame of the lift.
-/
import Canon.Lemmas.GaugeAnalysis.WebEvalSmooth
import Canon.Lemmas.InstantonFloer.Closed.HolonomyJets
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.GradientPath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.ReadBounds

/-!
# Paths in a frame of the lift

Paths of connections and forms that are exponentially small on the compact sets of the charts are so
uniformly in a frame of the lift, velocities are read as one-forms, and cylinder functions are
differentiated along paths of lines.

## Main results

* `FurtherProofs.InstantonKnot.exists_norm_read_exp_le`: exponential decay.
* `FurtherProofs.InstantonKnot.tendstoUniformly_form`: uniform limits.
* `FurtherProofs.InstantonKnot.formVelocity_form`: the velocity.
* `FurtherProofs.InstantonKnot.continuous_deriv_eval`: the derivative of a cylinder function along
  a path of lines is continuous.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter TopologicalSpace InstantonWeb GaugeAnalysis
open InstantonFloer.Closed (OrientedFrame Form)
open FarTopology.Excision.ParallelFrame
open FarTopology.InstantonClosed (formVelocity)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Read

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)}
  {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) {P : BifoldBundle A} {U : Opens M}
  {L : SpinLift P U} (σ : LiftFrame L)

/-- **Exponential decay** of forms read in a frame of the lift. -/
theorem exists_norm_read_exp_le {T : Set ℝ} {v : ℝ → FrameOneForm A} (hv : ∀ t, P.IsOneForm (v t))
    (h : IsExpSmall T fun t => ((0 : FrameZeroForm A), v t)) : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
      ∀ t ∈ T, ∀ a u, ‖σ.read e (v t) a u‖ ≤ C * Real.exp (-δ * |t|) := by
  obtain ⟨S, K, hS, hSc, hK0, hK⟩ := exists_norm_read_le e σ
  obtain ⟨δ, hδ, h⟩ := h
  have hc : ∀ q ∈ S, ∃ c : ℝ, ∀ t ∈ T, ∀ x ∈ q.2, ∀ μ, ‖v t q.1 x μ‖ ≤ c * Real.exp (-δ * |t|) :=
    fun q hq => by
      obtain ⟨c, hc⟩ := h q.1 q.2 (hSc q hq).1 (hSc q hq).2 0
      exact ⟨c, fun t ht x hx μ => by simpa using (hc t ht x hx).2 μ⟩
  choose! c hc using hc
  obtain ⟨C, hC⟩ := (hS.image c).bddAbove
  refine ⟨K * max C 0, δ, mul_nonneg hK0 (le_max_right _ _), hδ, fun t ht a u => ?_⟩
  rw [mul_assoc]
  exact hK _ (hv t) _ (fun q hq x hx μ => (hc q hq t ht x hx μ).trans (mul_le_mul_of_nonneg_right
    ((hC ⟨q, hq, rfl⟩).trans (le_max_left _ _)) (Real.exp_pos _).le)) a u

omit [CompactSpace M] in
/-- The difference of two connections is read as a one-form. -/
theorem form_sub_form (B B' : FrameOneForm A) :
    σ.form e B - σ.form e B' = σ.read e (B - B') := by
  funext a u
  have h : ∀ x y : End3, spinValue (x - y) = spinValue x - spinValue y := map_sub spinCLM
  simp only [Pi.sub_apply, LiftFrame.form, LiftFrame.read, add_sub_add_right_eq_sub, h, smul_sub,
    Finset.sum_sub_distrib, mul_sub, sub_mul]

/-- **Uniform limits** in a frame of the lift. -/
theorem tendstoUniformly_form {T : Set ℝ} {B : ℝ → FrameOneForm A} {α : FrameOneForm A}
    (hB : ∀ t, P.IsConnection (B t)) (hα : P.IsConnection α)
    (h : IsExpSmall T fun t => ((0 : FrameZeroForm A), B t - α)) {l : Filter ℝ} (hT : T ∈ l)
    (hl : Tendsto (fun t : ℝ => |t|) l atTop) (a : Fin 3) :
    TendstoUniformly (fun t => σ.form e (B t) a) (σ.form e α a) l := by
  obtain ⟨C, δ, hC, hδ, hCδ⟩ := exists_norm_read_exp_le e σ (fun t => isOneForm_sub (hB t) hα) h
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  have h1 : Tendsto (fun t : ℝ => C * Real.exp (-δ * |t|)) l (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (hl.const_mul_atTop_of_neg (neg_neg_iff_pos.2 hδ))).const_mul C
  filter_upwards [hT, h1.eventually (gt_mem_nhds hε)] with t ht hlt u
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt ?_ hlt
  have h2 := hCδ t ht a u
  rwa [← form_sub_form] at h2

omit [CompactSpace M] in
/-- **The velocity** of a path of connections is read as a one-form. -/
theorem formVelocity_form {B : ℝ → FrameOneForm A}
    (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => B p.1 i p.2 μ) (univ ×ˢ A.domain i))
    (t : ℝ) : formVelocity (fun t => σ.form e (B t)) t = σ.read e (velocity B t).2 := by
  funext a u
  obtain ⟨hp, hx, -⟩ := LiftFrame.piece_mem L u
  have hd : ∀ μ, HasDerivAt
      (fun s => spinValue (B s (LiftFrame.piece L u).1 (LiftFrame.point L u) μ))
      (spinValue ((velocity B t).2 (LiftFrame.piece L u).1 (LiftFrame.point L u) μ)) t :=
      fun μ => by
    have h1 := hasDerivAt_path (hs (LiftFrame.piece L u).1 μ) (t := t)
      ((L.isOpen_piece _ hp).2 _ hx).1.1
    have h2 := spinCLM.hasFDerivAt.comp_hasDerivAt t h1
    rw [← h1.deriv] at h2
    exact h2
  exact (((HasDerivAt.fun_sum fun μ _ => (hd μ).fun_const_smul _).const_mul _).mul_const _
    |>.add_const _).deriv

end Read

section Eval

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {S U w : Set M} {A : BifoldAtlas n I M S}
  {P : BifoldBundle A}

/-- The derivative of a cylinder function along a path of lines of connections is continuous. -/
theorem continuous_deriv_eval (D : CylinderDatum A U w) (L : SpinLift P (U \ (S ∪ w)))
    {B v : ℝ → FrameOneForm A} (hB : ∀ t, P.IsConnection (B t)) (hv : ∀ t, P.IsOneForm (v t))
    (hBs : ∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord n => B p.1 i p.2 μ) (univ ×ˢ A.domain i))
    (hvs : ∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord n => v p.1 i p.2 μ) (univ ×ˢ A.domain i)) :
    Continuous fun t => deriv (fun s : ℝ => D.eval L (B t + s • v t)) 0 := by
  have hs : IsSmoothFormFamily fun z : ℝ × ℝ => B z.2 + z.1 • v z.2 := fun i μ => by
    have h1 : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × Coord n => (p.1.2, p.2) :=
      contDiff_fst.snd.prodMk contDiff_snd
    have h2 : MapsTo (fun p : (ℝ × ℝ) × Coord n => (p.1.2, p.2)) (univ ×ˢ A.domain i)
      (univ ×ˢ A.domain i) := fun r hr => ⟨mem_univ _, hr.2⟩
    exact ((hBs i μ).comp h1.contDiffOn h2).add
      (contDiff_fst.fst.contDiffOn.smul ((hvs i μ).comp h1.contDiffOn h2))
  have h := contDiff_eval D L (fun z : ℝ × ℝ => isConnection_line (hB z.2) (hv z.2) z.1) hs
  have h3 : Continuous fun p : ℝ × ℝ => deriv (fun s : ℝ => D.eval L (B p.2 + s • v p.2)) p.1 :=
    (LineJets.contDiff_deriv_slice h).continuous
  exact h3.comp (f := fun t : ℝ => ((0 : ℝ), t)) (Continuous.prodMk_right 0)

end Eval

end FurtherProofs.InstantonKnot

end
