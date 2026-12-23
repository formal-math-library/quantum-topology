/-
Sequences of flow lines of monopoles of one dimension have broken limits.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.FlowBetween
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.Main
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.Moves
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldDistance
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Morse
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Near
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.FlowLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Flow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.FunctionalLimit

/-!
# Broken flow lines

Flow lines between two classes of monopoles on a slice, along which the spectral flow has one value,
have bounded energy.  So a subsequence tends to a broken flow line, whose pieces are flow lines that
move.  The flow between the ends of the limit has the same value.

## Main results

* `FurtherProofs.MonopoleKnot.IsFlowLine.gaugeField`: gauge transforms of flow lines.
* `FurtherProofs.MonopoleKnot.IsMorse.exists_gaugeField_eq_of_tendsto`: limits of zeros of the
  gradient.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.exists_tendsToBroken`: broken limits.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
include hu hu0 hq

omit [ConnectedSpace Y] in
/-- Gauge transforms of flow lines are flow lines. -/
theorem IsFlowLine.gaugeField {x y : MonopoleFloer.Field Y} {z : ℝ → MonopoleFloer.Field Y}
    (hz : IsFlowLine he u q x y z) (hx : IsSmoothField x) (hy : IsSmoothField y) {g : Y → ℂ}
    (hg : g ∈ gaugeGroup Y) : IsFlowLine he u q (MonopoleFloer.gaugeField he u g x)
      (MonopoleFloer.gaugeField he u g y) fun t => MonopoleFloer.gaugeField he u g (z t) := by
  have hn := SeibergWitten.contMDiff_direction he u hu hu0
  have h1 : IsFlowOn he u (fun _ => q) univ z := ⟨hz.smooth, fun t _ => hz.flow t⟩
  have h2 := h1.gaugeField hu hu0 hg fun t _ x hx => apply_gaugeField_of_isTame hq hu0 hn hg hx
  have hs := isSmoothField_slice hz.smooth
  exact ⟨h2.1, fun t => h2.2 t (mem_univ t), hz.tendsto_atBot.gaugeField hn hg hs hx,
    hz.tendsto_atTop.gaugeField hn hg hs hy⟩

/-- **Limits of zeros of the gradient** are zeros, and in the end the zeros are gauge equivalent. -/
theorem IsMorse.exists_gaugeField_eq_of_tendsto {Ω : Set (MonopoleFloer.Field Y)}
    (hM : IsMorse he u q Ω) {x : ℕ → MonopoleFloer.Field Y} {x₀ : MonopoleFloer.Field Y}
    (hx : ∀ n, IsStationary he u q (x n)) (hxΩ : ∀ n, x n ∈ Ω) (hx₀ : IsSmoothField x₀)
    (h : ∀ k, Tendsto (fun n => fieldNorm e k (x n - x₀)) atTop (𝓝 0)) :
    IsStationary he u q x₀ ∧ ∀ᶠ n in atTop, ∃ g ∈ gaugeGroup Y,
      MonopoleFloer.gaugeField he u g (x n) = x₀ := by
  have hn := SeibergWitten.contMDiff_direction he u hu hu0
  have hg {y : MonopoleFloer.Field Y} (hy : IsSmoothField y) : IsSmoothField (gradient he u q y) :=
    isSmoothField_apply (isSmoothMap_gradient hn hq.smooth) hy
  have h0 : gradient he u q x₀ = 0 := by
    obtain ⟨ε, hε, C, -, h1⟩ := exists_fieldNorm_gradient_near hu hu0 hq le_rfl hx₀
    have h3 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
    refine (eq_of_fieldNorm_sub_le_zero he h3 (hg hx₀) (k := 2) ?_).symm
    refine le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa using (h 3).const_mul C) ?_
    filter_upwards [(h 2).eventually_le_const hε] with n hn
    rw [← (hx n).gradient_eq_zero]
    exact h1 _ (hx n).smooth hn
  have hΩ : x₀ ∈ Ω := hM.mem_of_near _ hx₀ fun k ε hε =>
    let ⟨n, hn⟩ := ((h k).eventually_le_const hε).exists
    ⟨x n, hxΩ n, (hx n).smooth, hn⟩
  obtain ⟨ε, hε, C, h1⟩ :=
    (hM.isMorseAt x₀ hΩ ⟨hx₀, h0⟩).exists_gaugeField_sub_le hu hu0 hq le_rfl
  refine ⟨⟨hx₀, h0⟩, ((h 2).eventually_le_const hε).mono fun n hnε => ?_⟩
  obtain ⟨g, hg, h2⟩ := h1 _ (hx n).smooth hnε
  refine ⟨g, hg, eq_of_fieldNorm_sub_le_zero he (isSmoothField_gaugeField hn hg (hx n).smooth) hx₀
    (h2.trans_eq ?_)⟩
  rw [((hx n).gaugeField hq hu0 hn hg).gradient_eq_zero, fieldNorm_zero_right, mul_zero]

end

/-- **The flow is gauge invariant.** -/
theorem SliceDatum.flow_gaugeField_gaugeField {D : SliceDatum} {x y : MonopoleFloer.Field D.Slice}
    {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) (hx : IsSmoothField x) (hy : IsSmoothField y) :
    D.flow (gaugeField D.isLocalFrameOn D.field g x) (gaugeField D.isLocalFrameOn D.field g y) =
      D.flow x y := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero
  have h1 {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) :=
    (flow_gaugeField hg hx).trans (congrArg (· - D.functional x) (congrArg₂ (· + ·)
      (chernSimonsDirac_gaugeField D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero hg hx)
        (D.isTame.exists_gradient.choose_spec.1 g hg x hx)))
  have h2 : D.flow x (gaugeField D.isLocalFrameOn D.field g x) =
      D.flow y (gaugeField D.isLocalFrameOn D.field g y) := by
    have h2 : (2 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
    refine Int.cast_injective (α := ℝ) (mul_left_cancel₀ h2 ((h1 hx).trans (Eq.trans ?_
      (h1 hy).symm)))
    simp only [functional]
    ring
  have hx' := isSmoothField_gaugeField hn hg hx
  have hy' := isSmoothField_gaugeField hn hg hy
  have h3 := flow_add hx hx' hy'
  have h4 := flow_add hx hy hy'
  omega

namespace SliceDatum.IsRegular

variable {D : SliceDatum} (hD : D.IsRegular) {a b : D.CriticalClass}
include hD

/-- **Broken limits of flow lines.**  Flow lines between two classes along which the flow has one
value have a subsequence which tends to a broken flow line. -/
theorem exists_tendsToBroken {d : ℤ} {x y : ℕ → MonopoleFloer.Field D.Slice}
    {z : ℕ → ℝ → MonopoleFloer.Field D.Slice}
    (hx : ∀ n, a.IsRepresentedBy (x n)) (hy : ∀ n, b.IsRepresentedBy (y n))
    (hz : ∀ n, IsFlowLine D.isLocalFrameOn D.field D.perturbation (x n) (y n) (z n))
    (hd : ∀ n, D.flow (x n) (y n) = d) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → D.Slice → ℂ, (∀ n, g n ∈ gaugeGroup D.Slice) ∧
      ∃ (N : ℕ) (τ : Fin N → ℕ → ℝ) (w : Fin N → ℝ → MonopoleFloer.Field D.Slice)
        (p : Fin (N + 1) → MonopoleFloer.Field D.Slice),
        (∀ i, D.IsGenerator (p i)) ∧ a.IsRepresentedBy (p 0) ∧ b.IsRepresentedBy (p (Fin.last N)) ∧
        D.flow (p 0) (p (Fin.last N)) = d ∧
        (∀ i, IsFlowLine D.isLocalFrameOn D.field D.perturbation (p i.castSucc) (p i.succ) (w i) ∧
          ∃ s, w i s ≠ w i 0) ∧
        TendsToBroken D.frame (fun _ => univ) τ
          (fun n t => gaugeField D.isLocalFrameOn D.field (g n) (z (φ n) t)) w p := by
  have hM := hD.isMorse
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero
  have hxm (n : ℕ) := (hx n).isMonopole
  have hym (n : ℕ) := (hy n).isMonopole
  -- the energy
  have hE (n : ℕ) (s t : ℝ) (hst : s ≤ t) :
      ∫ r in s..t, fieldNorm D.frame 0 (timeDeriv 1 (z n) r) ^ 2 ≤
        4 * (D.functional (x 0) - D.functional (y 0)) := by
    have hf : IsFlowOn D.isLocalFrameOn D.field (fun _ => D.perturbation) univ (z n) :=
      ⟨(hz n).smooth, fun r _ => (hz n).flow r⟩
    have hs := isSmoothField_slice (hz n).smooth
    have h1 {l : Filter ℝ} {p : MonopoleFloer.Field D.Slice} (hp : IsSmoothField p)
        (h : TendsToField D.frame l (z n) p) :
        Tendsto (fun t => D.functional (z n t)) l (𝓝 (D.functional p)) :=
      D.tendsto_functional hs hp ((tendsToField_iff D.isLocalFrameOn hs hp).1 h)
    have h2 : D.functional (z n s) ≤ D.functional (x n) :=
      ge_of_tendsto (h1 (hxm n).smooth (hz n).tendsto_atBot) ((eventually_le_atBot s).mono
        fun r hr => functional_le_of_isFlowOn hr (hf.mono (subset_univ _)))
    have h3 : D.functional (y n) ≤ D.functional (z n t) :=
      le_of_tendsto (h1 (hym n).smooth (hz n).tendsto_atTop) ((eventually_ge_atTop t).mono
        fun r hr => functional_le_of_isFlowOn hr (hf.mono (subset_univ _)))
    have h4 : D.functional (x n) - D.functional (x 0) =
        D.functional (y n) - D.functional (y 0) := by
      obtain ⟨g, hg, hgx⟩ := (hx 0).iff.1 (hx n)
      obtain ⟨h, hh, hhy⟩ := (hy 0).iff.1 (hy n)
      rw [hgx, hhy, ← flow_gaugeField hg (hxm 0).smooth, ← flow_gaugeField hh (hym 0).smooth, ← hgx,
        ← hhy]
      have h5 := flow_add (hxm 0).smooth (hxm n).smooth (hym n).smooth
      have h6 := flow_add (hxm 0).smooth (hym 0).smooth (hym n).smooth
      rw [hd] at h5 h6
      rw [show D.flow (x 0) (x n) = D.flow (y 0) (y n) by omega]
    have h5 := integral_fieldNorm_sq_le hst (hf.mono (subset_univ _))
    linarith
  obtain ⟨φ, hφ, g, hg, N, τ, w, p, hw, hp, -, hlim⟩ := hM.exists_tendsToBroken D.contMDiff_field
    D.field_ne_zero D.isTame (I := fun _ => univ) (fun _ => ordConnected_univ)
    (fun _ => isClosed_univ) (fun _ => univ_nonempty) (z := z)
    (fun n s _ t _ hst => ⟨IsFlowOn.isFlowIn ⟨(hz n).smooth, fun r _ => (hz n).flow r⟩,
      hE n _ _ (by linarith)⟩)
    (M := 0) (σ := Fin.elim0) (fun i => i.elim0) fun i => i.elim0
  have hzg (n : ℕ) := (hz (φ n)).gaugeField D.contMDiff_field D.field_ne_zero D.isTame
    (hxm _).smooth (hym _).smooth (hg n)
  obtain ⟨m, ι, r, -, hr, hlim, hmove, -⟩ := hlim.exists_moves D.isLocalFrameOn
    (fun n => (hzg n).smooth) hw hp
  -- the ends
  have hclose {l : Filter ℝ} [l.NeBot] {c : D.CriticalClass} {q : ℕ → MonopoleFloer.Field D.Slice}
      {r₀ : MonopoleFloer.Field D.Slice} (hr₀ : IsSmoothField r₀)
      (hq : ∀ n, c.IsRepresentedBy (q n))
      (h : ∀ n, TendsToField D.frame l (fun t => gaugeField D.isLocalFrameOn D.field (g n)
        (z (φ n) t)) (gaugeField D.isLocalFrameOn D.field (g n) (q (φ n))))
      (h' : ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ᶠ s in l, fieldNorm D.frame k
        (gaugeField D.isLocalFrameOn D.field (g n) (z (φ n) s) - r₀) ≤ ε) :
      c.IsRepresentedBy r₀ ∧ ∀ᶠ n in atTop,
        D.flow (gaugeField D.isLocalFrameOn D.field (g n) (q (φ n))) r₀ = 0 := by
    have hqg (n : ℕ) : c.IsRepresentedBy (gaugeField D.isLocalFrameOn D.field (g n) (q (φ n))) :=
      (hq _).gaugeField (hg n)
    have hqs (n : ℕ) := (hqg n).isMonopole
    have h1 (k : ℕ) : Tendsto (fun n => fieldNorm D.frame k
        (gaugeField D.isLocalFrameOn D.field (g n) (q (φ n)) - r₀)) atTop (𝓝 0) :=
      tendsto_fieldNorm_zero fun ε hε => by
        filter_upwards [h' k (ε / 2) (half_pos hε)] with n hn
        have hs := isSmoothField_slice (hzg n).smooth
        have h2 := ((tendsToField_iff D.isLocalFrameOn hs (hqs n).smooth).1 (h n)
          k).eventually_le_const (half_pos hε)
        obtain ⟨s, h3, h4⟩ := (hn.and h2).exists
        have h5 := fieldNorm_sub_le D.isLocalFrameOn (hqs n).smooth (hs s) hr₀ k
        rw [fieldNorm_sub_comm D.isLocalFrameOn (hqs n).smooth (hs s)] at h5
        linarith
    obtain ⟨hm, h2⟩ := hM.exists_gaugeField_eq_of_tendsto D.contMDiff_field D.field_ne_zero D.isTame
      (fun n => (hqs n).toIsStationary) (fun _ => mem_univ _) hr₀ h1
    refine ⟨?_, ?_⟩
    · obtain ⟨n, k, hk, h3⟩ := h2.exists
      exact h3 ▸ (hqg n).gaugeField hk
    · have h3 := D.tendsto_functional (fun n => (hqs n).smooth) hr₀ h1
      filter_upwards [h2, h3.eventually (Metric.ball_mem_nhds _ (ε := 2 * Real.pi ^ 2)
        (by positivity))] with n ⟨k, hk, h4⟩ h5
      have h6 := flow_gaugeField hk (hqs n).smooth
      rw [h4] at h6
      have h7 : (0 : ℝ) < 2 * Real.pi ^ 2 := by positivity
      rw [dist_comm, Real.dist_eq, ← h6, abs_mul, abs_of_pos h7, mul_lt_iff_lt_one_right h7] at h5
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h5)
  have h1 := hclose (hr 0) hx (fun n => (hzg n).tendsto_atBot) fun k ε hε => by
    obtain ⟨R, hR⟩ := hlim.tendsto_between k ε hε
    filter_upwards [hR] with n hn
    filter_upwards [eventually_all.2 fun j => eventually_le_atBot (τ (ι j) n - R)] with s hs
    exact hn 0 s (mem_univ s) (fun j hj => absurd hj (Fin.not_lt_zero _)) fun j _ => hs j
  have h2 := hclose (hr (Fin.last m)) hy (fun n => (hzg n).tendsto_atTop) fun k ε hε => by
    obtain ⟨R, hR⟩ := hlim.tendsto_between k ε hε
    filter_upwards [hR] with n hn
    filter_upwards [eventually_all.2 fun j => eventually_ge_atTop (τ (ι j) n + R)] with s hs
    exact hn (Fin.last m) s (mem_univ s) (fun j _ => hs j) fun j hj =>
      absurd hj (Fin.castSucc_lt_last j).not_ge
  -- the pieces
  have hflow (i : Fin m) (s t : ℝ) (hst : s ≤ t) := by
    have h3 := hlim.tendsToPath i
    rw [show {s | ∀ᶠ n in atTop, τ (ι i) n + s ∈ (univ : Set ℝ)} = univ by simp] at h3
    have hf (n : ℕ) (s s' : ℝ) (hs : s ≤ s') :=
      have h5 : IsFlowBetween D.isLocalFrameOn D.field D.perturbation _ _ s s' _ :=
        ⟨IsFlowOn.isFlowIn ⟨(hz (φ n)).smooth, fun r _ => (hz (φ n)).flow r⟩, hE (φ n) s s' hs⟩
      h5.gaugeField D.contMDiff_field D.field_ne_zero D.isTame isRegion_univ (hg n)
    exact isFlowBetween_of_tendsToPath D.contMDiff_field D.field_ne_zero D.isTame isRegion_univ
      ordConnected_univ (mem_univ 0) (mem_univ 1) (by norm_num)
        (fun n => isSmoothFamily_comp (hzg n).smooth (contDiff_const.add contDiff_id)) (hw _) h3
          (fun s _ s' _ hs => .of_forall fun n => (hf n _ _ (by linarith)).shift) (mem_univ s)
            (mem_univ t) hst
  have hw' (i : Fin m) : IsFlowLine D.isLocalFrameOn D.field D.perturbation (r i.castSucc)
      (r i.succ) (w (ι i)) := by
    have h4 := hlim.tendsToField D.isLocalFrameOn (fun n => (hzg n).smooth) (fun i => hw _) hr i
    exact ⟨hw _, fun t => (hflow i t t le_rfl).1.1.2 t ⟨le_rfl, le_rfl⟩,
      h4.2 fun s _ => .of_forall fun n => mem_univ _,
      h4.1 fun s _ => .of_forall fun n => mem_univ _⟩
  have hrs (i : Fin (m + 1)) :
      IsStationary D.isLocalFrameOn D.field D.perturbation (r i) := by
    refine Fin.cases h1.1.isMonopole.toIsStationary (fun i => ?_) i
    obtain ⟨_, _, h3⟩ := hM.exists_tendsToField_atTop D.contMDiff_field D.field_ne_zero D.isTame
    obtain ⟨q, hq, h4, -⟩ := h3 (w (ι i)) 0 _ fun s hs => hflow i 0 s hs
    rw [show r i.succ = q from Prod.ext
      (funext fun y => tendsto_nhds_unique (tendsto_of_tendsSmoothly (hw' i).tendsto_atTop.1 y)
        (tendsto_of_tendsSmoothly h4.1 y))
      (funext fun y => tendsto_nhds_unique (tendsto_of_tendsSmoothly (hw' i).tendsto_atTop.2 y)
        (tendsto_of_tendsSmoothly h4.2 y))]
    exact hq
  have hrm := hD.isGenerator_of_isFlowLine hrs (fun i => ⟨_, hw' i⟩) h1.1.isGenerator.mem_allowed
  refine ⟨φ, hφ, g, hg, m, fun i => τ (ι i), fun i => w (ι i), r, hrm, h1.1, h2.1, ?_,
    fun i => ⟨hw' i, hmove i fun s => .of_forall fun n => mem_univ _⟩, hlim⟩
  obtain ⟨n, h3, h4⟩ := (h1.2.and h2.2).exists
  have h5 := flow_gaugeField_gaugeField (hg n) (hxm (φ n)).smooth (hym (φ n)).smooth
  have hgx := isSmoothField_gaugeField hn (hg n) (hxm (φ n)).smooth
  have hgy := isSmoothField_gaugeField hn (hg n) (hym (φ n)).smooth
  have h6 := flow_add hgx (hr 0) (hr (Fin.last m))
  have h7 := flow_add hgx hgy (hr (Fin.last m))
  rw [hd] at h5
  omega

end SliceDatum.IsRegular

end FurtherProofs.MonopoleKnot
