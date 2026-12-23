/-
Compactness of spaces of monopole trajectories on closed intervals.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.Concentration
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Classes
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.GaugeLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.TameFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Temporal
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Trajectories

/-!
# Compactness of monopole trajectories

A sequence of trajectories of tame perturbations, whose energy over each compact part of a closed
interval is bounded, has a subsequence which converges over the interval with all derivatives,
after gauge transformations that do not depend on the time.

## Main results

* `FurtherProofs.MonopoleKnot.IsTameFamily.exists_tendsToPath`: the compactness theorem.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Manifold MeasureTheory Module Filter MonopoleFloer SeibergWitten
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- A closed interval of the line is exhausted by compact ones. -/
theorem exists_Icc_exhaustion {J : Set ℝ} (hJ : IsClosed J) {c : ℝ} (hc : c ∈ J) :
    ∃ a b : ℕ → ℝ, (∀ m, a m ∈ J) ∧ (∀ m, b m ∈ J) ∧ (∀ m, c ∈ Icc (a m) (b m)) ∧ Antitone a ∧
      Monotone b ∧ ∀ t ∈ J, ∃ m, t ∈ Icc (a m) (b m) := by
  have hcm (m : ℕ) : c ∈ J ∩ Icc (c - m) (c + m) := ⟨hc, by simp, by simp⟩
  have hK (m : ℕ) : IsCompact (J ∩ Icc (c - m) (c + m)) := isCompact_Icc.inter_left hJ
  have hmono {m m' : ℕ} (h : m ≤ m') : J ∩ Icc (c - m) (c + m) ⊆ J ∩ Icc (c - m') (c + m') := by
    have : (m : ℝ) ≤ m' := mod_cast h
    gcongr
  choose a ha using fun m ↦ (hK m).exists_isLeast ⟨c, hcm m⟩
  choose b hb using fun m ↦ (hK m).exists_isGreatest ⟨c, hcm m⟩
  refine ⟨a, b, fun m ↦ (ha m).1.1, fun m ↦ (hb m).1.1, fun m ↦ ⟨(ha m).2 (hcm m),
    (hb m).2 (hcm m)⟩, fun m m' h ↦ (ha m').2 (hmono h (ha m).1), fun m m' h ↦
      (hb m').2 (hmono h (hb m).1), fun t ht ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_ge |t - c|
  have h1 : t ∈ J ∩ Icc (c - m) (c + m) := ⟨ht, by
    constructor <;> linarith [abs_le.1 hm]⟩
  exact ⟨m, (ha m).2 h1, (hb m).2 h1⟩

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hp : IsTameFamily he u ⊤ p)
include hu hu0

include hp

/-- **Trajectories over one interval** converge near it after gauge transformations and a choice of
a subsequence. -/
theorem IsTameFamily.exists_subseq_tendsToPath {a b E : ℝ} (hab : a ≤ b)
    {z : ℕ → ℝ → MonopoleFloer.Field Y} (hz : ∀ n, IsSmoothFamily (z n))
    (hE : ∀ᶠ n in atTop, IsFlowOn he u (p n) (Icc (a - 1) (b + 1)) (z n) ∧
      ∫ t in (a - 1)..(b + 1), fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2 ≤ E)
    {χ : ℕ → ℕ} (hχ : StrictMono χ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ g : ℕ → Y → ℂ, (∀ n, g n ∈ gaugeGroup Y) ∧
      ∃ w, IsSmoothFamily w ∧ TendsToPath e (Icc (a - 1 / 2) (b + 1 / 2))
        (fun n t ↦ gaugeField he u (g n) (z (χ (ψ n)) t)) w := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hχ.tendsto_atTop.eventually hE)
  have hl : StrictMono fun n ↦ χ (n + N) := fun m n h ↦ hχ (by lia)
  have hN' (n : ℕ) := hN (n + N) (Nat.le_add_left N n)
  obtain ⟨φ, hφ, g, θ, hg, hθ, h⟩ := (hp.comp hl.tendsto_atTop).exists_subseq_coulomb he hu hu0 E
    (a' := a - 3 / 4) (b' := b + 3 / 4) (by linarith) (by linarith) (by linarith)
    (fun n ↦ (hN' n).1) fun n ↦ (hN' n).2
  obtain ⟨w, hw, hlim⟩ := exists_tendsToPath he hu hu0 (fun n ↦ hz (χ (φ n + N))) hg hθ
    (fun k ↦ h k (by simp)) (a' := a - 1 / 2) (b' := b + 1 / 2) (by linarith) (by linarith)
      (by linarith)
  exact ⟨fun n ↦ φ n + N, fun m n h ↦ Nat.add_lt_add_right (hφ h) N, _, fun n ↦
    phaseTurn_mem_gaugeGroup (hθ n) (hg n) _, w, hw, hlim⟩

/-- **Compactness of monopole trajectories.** -/
theorem IsTameFamily.exists_tendsToPath {J : Set ℝ} (hJ : IsClosed J) (hJ' : J.OrdConnected)
    (hne : J.Nonempty) {E : ℝ → ℝ → ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y}
    (hz : ∀ n, IsSmoothFamily (z n)) (hE : ∀ a ∈ J, ∀ b ∈ J, a ≤ b → ∀ᶠ n in atTop,
      IsFlowOn he u (p n) (Icc (a - 1) (b + 1)) (z n) ∧
        ∫ t in (a - 1)..(b + 1), fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2 ≤ E a b) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → Y → ℂ, (∀ n, g n ∈ gaugeGroup Y) ∧
      ∃ w, IsSmoothFamily w ∧
        TendsToPath e J (fun n t => gaugeField he u (g n) (z (φ n) t)) w := by
  obtain ⟨c, hc⟩ := hne
  obtain ⟨a, b, haJ, hbJ, hcm, ha, hb, hJm⟩ := exists_Icc_exhaustion hJ hc
  obtain ⟨φ₀, hφ₀, g₀, hg₀, w₀, hw₀, hlim₀⟩ :=
    hp.exists_subseq_tendsToPath he hu hu0 le_rfl hz (hE c hc c hc le_rfl) strictMono_id
  have hz' (n : ℕ) : IsSmoothFamily fun t ↦ gaugeField he u (g₀ n) (z (φ₀ n) t) :=
    isSmoothFamily_gaugeField he hu hu0 (hz _) ((hg₀ n).1.comp contMDiff_snd) fun _ ↦ (hg₀ n).2
  -- the diagonal subsequence
  obtain ⟨φ, hφ, h⟩ := FloerAnalysis.exists_subseq_forall (Q := fun m χ ↦
      ∃ w, IsSmoothFamily w ∧ TendsToPath e (Icc (a m - 1 / 2) (b m + 1 / 2))
        (fun n t ↦ gaugeField he u (g₀ (χ n)) (z (φ₀ (χ n)) t)) w)
    (fun m χ hχ ↦ by
      obtain ⟨ψ, hψ, g, hg, w, hw, hlim⟩ := hp.exists_subseq_tendsToPath he hu hu0
        ((hcm m).1.trans (hcm m).2) hz (hE _ (haJ m) _ (hbJ m) ((hcm m).1.trans (hcm m).2))
        (hφ₀.comp hχ)
      have hx (n : ℕ) : IsSmoothFamily fun t ↦ gaugeField he u (g n) (z (φ₀ (χ (ψ n))) t) :=
        isSmoothFamily_gaugeField he hu hu0 (hz _) ((hg n).1.comp contMDiff_snd) fun _ ↦ (hg n).2
      have hh (n : ℕ) : (fun y ↦ (g n y)⁻¹ * g₀ (χ (ψ n)) y) ∈ gaugeGroup Y :=
        mul_mem_gaugeGroup (inv_mem_gaugeGroup (hg n)) (hg₀ _)
      have hgh (n : ℕ) (t : ℝ) : gaugeField he u (fun y ↦ (g n y)⁻¹ * g₀ (χ (ψ n)) y)
          (gaugeField he u (g n) (z (φ₀ (χ (ψ n))) t)) =
            gaugeField he u (g₀ (χ (ψ n))) (z (φ₀ (χ (ψ n))) t) := by
        rw [gaugeField_gaugeField hu0 (hh n) (hg n)]
        refine congrArg (gaugeField he u · _) (funext fun y ↦ mul_inv_cancel_left₀ ?_ _)
        exact norm_ne_zero_iff.1 (by simp [(hg n).2 y])
      obtain ⟨τ, hτ, k, hk, -, hlimk⟩ := exists_subseq_gaugeGroup he hu hu0 (a := c - 1 / 2)
        (b := c + 1 / 2) (by linarith) hx hw hw₀ hh
        (hlim.mono (Icc_subset_Icc (by linarith [(hcm m).1]) (by linarith [(hcm m).2]))) (by
            simp only [hgh]
            exact hlim₀.comp (hχ.comp hψ).tendsto_atTop)
      have h1 := hlimk _ _ _ (fun n ↦ hx (τ n)) hw (hlim.comp hτ.tendsto_atTop)
      simp only [hgh] at h1
      exact ⟨ψ ∘ τ, hψ.comp hτ, _, isSmoothFamily_gaugeField he hu hu0 hw
        (G := fun _ ↦ k) (hk.1.comp contMDiff_snd) fun _ ↦ hk.2, h1⟩)
    fun m χ χ' τ hQ hτ hev ↦ by
      obtain ⟨w, hw, hlim⟩ := hQ
      refine ⟨w, hw, fun s hs r hr k ↦ ((hlim.comp hτ) s hs r hr k).congr' ?_⟩
      filter_upwards [hev] with n hn
      rw [hn]
  choose w hw hlim using h
  have hr (n : ℕ) := hz' (φ n)
  -- the limits over the larger and larger intervals fit together
  have hU (m : ℕ) : IsOpen (Ioo (a m - 1 / 2) (b m + 1 / 2) ×ˢ (univ : Set Y)) :=
    isOpen_Ioo.prod isOpen_univ
  obtain ⟨G, hG, hlimG⟩ := exists_limit_of_isSupCauchy (isLocalFrameOn_cylinderFrame he)
    (fun n ↦ contMDiff_cylinderField (hr n)) (isOpen_iUnion hU) (hJ.prod (isClosed_univ (X := Y)))
    (fun q hq ↦ by
      obtain ⟨m, hm⟩ := hJm q.1 hq.1
      exact mem_iUnion.2 ⟨m, ⟨by linarith [hm.1], by linarith [hm.2]⟩, trivial⟩) fun k K hKU hK ↦ by
    obtain ⟨m, hm⟩ := hK.elim_directed_cover _ hU hKU (directed_of_isDirected_le fun m m' h ↦
      prod_mono_left (Ioo_subset_Ioo (by linarith [ha h]) (by linarith [hb h])))
    have h1 : a m - 1 / 2 ≤ b m + 1 / 2 := by linarith [(hcm m).1, (hcm m).2]
    exact ((hlim m).isSupClose he hr (hw m) (left_mem_Icc.2 h1) (right_mem_Icc.2 h1) hK hm
      k).isSupCauchy (isLocalFrameOn_cylinderFrame he) (fun n ↦ contMDiff_cylinderField (hr n))
        (contMDiff_cylinderField (hw m))
  have hG' : IsSmoothFamily fun t ↦ ((fun y ↦ (G (t, y)).1, fun y ↦ (G (t, y)).2) :
      MonopoleFloer.Field Y) :=
    ⟨(ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℍ[ℝ]).contMDiff.comp hG,
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℍ[ℝ]).contMDiff.comp hG⟩
  exact ⟨φ₀ ∘ φ, hφ₀.comp hφ, fun n ↦ g₀ (φ n), fun n ↦ hg₀ _, _, hG',
    tendsToPath_of_isSupClose he hr hG' fun s hs t ht k ↦ hlimG k _
      (prod_mono_left (hJ'.out hs ht)) (isCompact_Icc.prod isCompact_univ)⟩

end FurtherProofs.MonopoleKnot
