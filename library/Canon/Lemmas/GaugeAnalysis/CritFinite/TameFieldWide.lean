/-
Holonomy families over any given interval of times.
-/
import Canon.Lemmas.GaugeAnalysis.WebValueFamily

/-!
# Families of transports over a given interval

The transports of a holonomy family can be had over any interval of times that contains a period:
transport from its left end, normalised to the base frame at time zero.

## Main results

* `GaugeAnalysis.exists_holonomyFamily_Icc`: such a family exists.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb InstantonWeb.FlatModel

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {S U w : Set M} {A : BifoldAtlas n I M S}
  {P : BifoldBundle A} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {D : CylinderDatum A U w} {L : SpinLift P (U \ (S ∪ w))} {Bf : Z → FrameOneForm A}

/-- **A holonomy family over a given interval of times** that contains a period. -/
theorem exists_holonomyFamily_Icc (hBc : ∀ z, P.IsConnection (Bf z))
    (hBs : IsSmoothFormFamily Bf) (z₀ : Z) {y₀ : EuclideanSpace ℝ (Fin 2)} (hy₀ : ‖y₀‖ < 1)
    (hl : 0 < D.l) {a₁ b₁ : ℝ} (ha₁ : a₁ < 0) (hb₁ : 2 * Real.pi < b₁) :
    ∃ h : HolonomyFamily D L Bf z₀ y₀, h.a = a₁ ∧ h.b = b₁ := by
  classical
  have h2π := Real.two_pi_pos
  obtain ⟨h⟩ := exists_holonomyFamily (D := D) (L := L) hBc hBs z₀ hy₀ hl
  set X := Z × EuclideanSpace ℝ (Fin 2)
  have hq : ∀ k, ContMDiff 𝓘(ℝ, ℝ × X) I ∞ fun r : ℝ × X => D.q k r.1 r.2.2 := fun k =>
    (D.contMDiff_q k).comp (contDiff_fst.prodMk contDiff_snd.snd).contMDiff
  have hrotα : ∀ i, ContDiffOn ℝ ∞ (fun r : X × Coord n => formPotential (Bf r.1.1) i r.2)
      (univ ×ˢ (rotationFrames P).dom i) := fun i =>
    contDiffOn_formPotential (Z := X × Coord n) (B := fun r => Bf r.1.1) (f := Prod.snd) fun μ =>
      (hBs i μ).comp (contDiff_fst.fst.prodMk contDiff_snd).contDiffOn
        fun r hr => ⟨trivial, hr.2.1⟩
  have key : ∀ k, ∃ (W : Set X) (u : X → ℝ → A.Index → Coord n → End3), IsOpen W ∧
      (z₀, y₀) ∈ W ∧ W ⊆ h.dom ∧
      (rotationFrames P).IsTransportFamily (fun x : X => formPotential (Bf x.1))
        (fun r : ℝ × X => D.q k r.1 r.2.2) a₁ b₁ W u ∧
      ∀ x ∈ W, u x 0 h.piece.1 (h.base x.2) = 1 := by
    intro k
    obtain ⟨i, x, hx, hix⟩ := exists_isRegularPoint A (D.regular_q k a₁ y₀ hy₀.le)
    obtain ⟨V, τ, hVo, hxV, hVreg, himo, hτ, hτs⟩ := exists_chartInverse A hx
    set c : X → M := fun r => D.q k a₁ r.2
    have hc : ContMDiff 𝓘(ℝ, X) I ∞ c :=
      (D.contMDiff_q k).comp (contDiff_const.prodMk contDiff_snd).contMDiff
    set W₀ : Set X := h.dom ∩ c ⁻¹' (A.chart i '' V)
    have hW₀ : IsOpen W₀ := h.isOpen_dom.inter (himo.preimage hc.continuous)
    have hW₀d : ∀ r ∈ W₀, A.IsRegularPoint i (τ (c r)) ∧ A.chart i (τ (c r)) = c r := by
      rintro r ⟨-, z, hz, hzr⟩
      rw [← hzr, hτ z hz]
      exact ⟨hVreg hz, rfl⟩
    have hy : ContDiffOn ℝ ∞ (fun r => τ (c r)) W₀ := fun r hr =>
      (contMDiffAt_iff_contDiffAt.1
        ((hτs.contMDiffAt (himo.mem_nhds hr.2)).comp r (hc r))).contDiffWithinAt
    obtain ⟨a, ha, b, hb, W, u, hW, hxW, hWW, hu, hu1⟩ :=
      FrameSystem.exists_transportFamily (F := rotationFrames P)
        (α := fun x : X => formPotential (Bf x.1))
        (q := fun r : ℝ × X => D.q k r.1 r.2.2) (fun x => isPotential_formPotential (hBc x.1))
        hrotα (hq k) (a := a₁) (b := b₁) (by linarith) (x₀ := (z₀, y₀))
        (fun t _ => exists_isRegularPoint A (D.regular_q k t y₀ hy₀.le)) (i₀ := i) hW₀
        ⟨h.mem_dom, x, hxV, hix⟩ hy hW₀d
    set v : X → End3 := fun r => star (u r 0 h.piece.1 (h.base r.2)) with hv
    have hvs : ∀ r ∈ W, ContDiffAt ℝ ∞ v r := fun r hr => by
      have hrd := (hWW hr).1
      obtain ⟨V', τ', hV'o, hrV, hV'reg, himo', hτ', hτ's⟩ :=
        exists_chartInverse A (h.regular_base r hrd)
      have hqr : D.q k 0 r.2 ∈ A.chart h.piece.1 '' V' := ⟨_, hrV, h.chart_base r hrd k⟩
      have hd := hu.2 h.piece.1 (fun p => τ' (D.q k p.1 p.2.2)) 0 r
        ⟨by linarith, by linarith⟩ hr
        (contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (f := fun p : ℝ × X => D.q k p.1 p.2.2)
          (0, r) (hτ's.contMDiffAt (himo'.mem_nhds hqr)) (hq k _)))
        (by
          filter_upwards [(himo'.preimage (hq k).continuous).mem_nhds hqr] with p ⟨z, hz, hzp⟩
          simp only [← hzp, hτ' z hz]
          exact ⟨hV'reg hz, rfl⟩)
      have he : (fun r' : X => u r' 0 h.piece.1 (h.base r'.2)) =ᶠ[𝓝 r]
          fun r' => u r' 0 h.piece.1 (τ' (D.q k 0 r'.2)) := by
        filter_upwards [h.isOpen_dom.mem_nhds hrd, ((h.contDiffAt_base r hrd).continuousAt.comp
          continuousAt_snd).preimage_mem_nhds (hV'o.mem_nhds hrV)] with r' hr' hV'
        rw [← h.chart_base r' hr' k, hτ' (h.base r'.2) hV']
      exact (starL' ℝ : End3 ≃L[ℝ] End3).contDiff.contDiffAt.comp r
        ((hd.comp r (f := fun r' : X => ((0 : ℝ), r'))
          (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq he)
    refine ⟨W, fun r t j z => u r t j z * v r, hW, hxW, hWW.trans inter_subset_left,
      ⟨fun r hr => ⟨((hu.1 r hr).1.mono ha.le hb.le).mul_const (v r),
        fun t ht => (hu.1 r hr).2 t ⟨ha.le.trans ht.1, ht.2.trans hb.le⟩⟩,
        fun j γ t r ht hr hγ hev => (hu.2 j γ t r ⟨ha.trans ht.1, ht.2.trans hb⟩ hr hγ hev).mul
          (ContDiffAt.comp (g := v) (f := Prod.snd) (t, r) (hvs r hr) contDiffAt_snd)⟩, fun r hr
            => ?_⟩
    have hrd := (hWW hr).1
    have hT := (hu.1 r hr).1.mono ha.le hb.le
    have hs := hT.star_mul_eq hT (isPotential_formPotential (hBc r.1))
      (contMDiff_loop D k r.2)
      (fun t ht => exists_isRegularPoint A (D.regular_q k t r.2 (h.norm_lt r hrd).le))
      (t₁ := 0) (t₂ := a₁) ⟨ha₁.le, by linarith⟩ ⟨le_rfl, by linarith⟩
      (h.regular_base r hrd) (hW₀d r (hWW hr)).1 (h.chart_base r hrd k) (hW₀d r (hWW hr)).2
    rw [hu1 r hr, star_one, one_mul] at hs
    have : IsArtinianRing End3 := IsArtinianRing.of_finite ℝ End3
    exact mul_eq_one_comm.1 hs
  choose W u hW hxW hWd hu hu1 using key
  exact ⟨{ h with
    a := a₁
    b := b₁
    a_neg := ha₁
    lt_b := hb₁
    dom := h.dom ∩ ⋂ k, W k
    isOpen_dom := h.isOpen_dom.inter (isOpen_iInter_of_finite hW)
    mem_dom := ⟨h.mem_dom, mem_iInter.2 hxW⟩
    norm_lt := fun x hx => h.norm_lt x hx.1
    contDiffAt_base := fun x hx => h.contDiffAt_base x hx.1
    regular_base := fun x hx => h.regular_base x hx.1
    piece_mem := fun x hx => h.piece_mem x hx.1
    chart_base := fun x hx => h.chart_base x hx.1
    transport := u
    isFamily := fun k => ⟨fun x hx => (hu k).1 x (mem_iInter.1 hx.2 k),
      fun i γ t x ht hx => (hu k).2 i γ t x ht (mem_iInter.1 hx.2 k)⟩
    transport_base := fun k x hx => hu1 k x (mem_iInter.1 hx.2 k)
    isSpin := fun k x hx => h.isSpin k x hx.1
    contDiffOn_spin := fun k => (h.contDiffOn_spin k).mono inter_subset_left }, rfl, rfl⟩

end GaugeAnalysis

end
