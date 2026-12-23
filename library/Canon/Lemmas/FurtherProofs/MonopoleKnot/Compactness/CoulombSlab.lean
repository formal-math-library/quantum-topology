/-
Trajectories in Coulomb gauge subconverge on slabs.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.TemporalGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Trajectories

/-!
# Limits in a given Coulomb gauge

A solution of the flow equation for a connection with a time component is the transform of a
trajectory, so its energy does not concentrate.  In Coulomb gauge it solves an elliptic system with
a quadratic term.  So sequences of solutions of bounded energy which are bounded in `L²_1` have
convergent subsequences.

## Main result

* `FurtherProofs.MonopoleKnot.IsTameFamily.exists_subseq_slabField`
-/

open scoped Manifold ContDiff NNReal Topology
open Set Manifold MeasureTheory Filter MonopoleFloer
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {m : ℕ∞} {p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hp : IsTameFamily he u m p)
include hu hu0 hp

/-- **Trajectories in Coulomb gauge subconverge**, with one derivative more than the perturbations
are tame. -/
theorem IsTameFamily.exists_subseq_slabField {E : ℝ} {C : ℝ≥0} {a a' b' b : ℝ} (ha : a < a')
    (hb : b' < b) {c : ℕ → ℝ → Y → ℝ} {w : ℕ → ℝ → MonopoleFloer.Field Y}
    (hc : ∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c n p.1 p.2)
    (hw : ∀ n, IsSmoothFamily (w n))
    (hdiv : ∀ n x, x.1 ∈ Icc a b → slabDivergence he (c n) (w n) x = 0)
    (hflow : ∀ n, ∀ t ∈ Icc a b, gaugeVelocity he u (c n) (w n) t = -gradient he u (p n t) (w n t))
    (hE : ∀ n, ∫ t in a..b, fieldNorm e 0 (gradient he u (p n t) (w n t)) ^ 2 ≤ E)
    (hC : ∀ n, sobolevSize (cylinderFrame e) (Icc a b ×ˢ univ) 1 (slabField (c n) (w n)) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, k ≤ m + 1 → Tendsto (fun i : ℕ × ℕ =>
      sobolevSize (cylinderFrame e) (Icc a' b' ×ˢ univ) k
        (slabField (c (φ i.1)) (w (φ i.1)) - slabField (c (φ i.2)) (w (φ i.2)))) atTop (𝓝 0) := by
  obtain ⟨a₁, ha1, h⟩ := exists_between ha
  obtain ⟨a₂, ha2, ha3⟩ := exists_between h
  obtain ⟨b₂, hb3, h⟩ := exists_between hb
  obtain ⟨b₁, hb2, hb1⟩ := exists_between h
  have hce := isLocalFrameOn_cylinderFrame he
  have hcpt (s t : ℝ) : IsCompact (Icc s t ×ˢ (univ : Set Y)) := isCompact_Icc.prod isCompact_univ
  have hint (s t : ℝ) : interior (Icc s t ×ˢ (univ : Set Y)) = Ioo s t ×ˢ univ := by
    rw [interior_prod_eq, interior_Icc, interior_univ]
  obtain ⟨D, hD⟩ := hp.exists_sobolevSize_le he hu hu0 hc hw hC (hcpt a₁ b₁)
    (prod_mono (Icc_subset_Ioo ha1 hb1) le_rfl)
  obtain ⟨φ₁, hφ₁, h1⟩ := exists_subseq_sobolevSize hce (hcpt a₂ b₂) (hcpt a b)
    ((prod_mono (Icc_subset_Ioo (ha1.trans ha2) (hb2.trans hb1)) le_rfl).trans (hint a b).ge)
    (fun n => contMDiff_slabField (hc n) (hw n)) hC
  obtain ⟨φ₂, hφ₂, h2⟩ := exists_subseq_sobolevSize hce (hcpt a₂ b₂) (hcpt a₁ b₁)
    ((prod_mono (Icc_subset_Ioo ha2 hb2) le_rfl).trans (hint a₁ b₁).ge)
    (fun n => contMDiff_slabField contMDiff_const (hp.smooth (φ₁ n) _ (hw _))) fun n => hD _
  have hI : Icc a₂ b₂ ⊆ Icc a b := Icc_subset_Icc (by linarith) (by linarith)
  have hmap : Tendsto (Prod.map φ₂ φ₂) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact hφ₂.tendsto_atTop.prodMap hφ₂.tendsto_atTop
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, fun k hk => ?_⟩
  have h3 (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) : gaugeVelocity he u (c n) (w n) t +
      gradient he u (fun _ => 0) (w n t) = -p n t (w n t) := by
    rw [hflow n t ht, gradient_eq_add he u (p n t), neg_add_rev]
    exact neg_add_cancel_right _ _
  have h4 (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo a₂ b₂) (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ n,
      ∫ t in (t₀ - δ)..(t₀ + δ), (sliceEnergy he u (w n t) +
        fieldNorm e 0 (gaugeVelocity he u (c n) (w n) t) ^ 2) ≤ ε := by
    obtain ⟨δ, hδ, h⟩ := hp.exists_integral_le he hu hu0 E (ha1.trans ha2) (hb2.trans hb1) hε
    refine ⟨δ, hδ, fun n => ?_⟩
    obtain ⟨θ, z, hθ, hz, hθc, hzw⟩ := exists_isFlowOn_of_gaugeVelocity he hu hu0
      (hp.apply_gaugeField n) (hc n) (hw n) (hflow n)
    have hg : (1 : Y → ℂ) ∈ gaugeGroup Y := ⟨contMDiff_const, fun _ => norm_one⟩
    have h6 (t : ℝ) : fieldNorm e 0 (gaugeVelocity he u (c n) (w n) t) =
        fieldNorm e 0 (timeDeriv 1 z t) := by
      rw [← hθc, ← hzw, gaugeVelocity_turnPath he hu0 hθ hg hz.1,
        fieldNorm_zero_turnField hu0 (phaseTurn_mem_gaugeGroup hθ hg t)]
    have h7 (t : ℝ) : sliceEnergy he u (w n t) = sliceEnergy he u (z t) := by
      rw [← hzw, sliceEnergy_turnPath he hu hu0 hθ hg hz.1]
    simp only [h6, h7]
    refine h n z hz (Eq.trans_le (intervalIntegral.integral_congr fun t ht => ?_) (hE n)) t₀
      (Ioo_subset_Icc_self ht₀)
    rw [uIcc_of_le (by linarith [ht₀.1, ht₀.2])] at ht
    simp only [← h6, hflow n t ht]
    simp [fieldNorm, derivNormSq]
  have h5 := h1.comp hmap
  exact hp.tendsto_sobolevSize_slabField he hu hu0 (hφ₁.comp hφ₂).tendsto_atTop
    (c := fun n => c (φ₁ (φ₂ n))) (w := fun n => w (φ₁ (φ₂ n))) (fun n => hc _) (fun n => hw _)
    (fun n x hx => hdiv _ x (hI hx)) (fun n t ht => h3 _ t (hI ht))
    (fun n => (sobolevSize_mono (prod_mono hI le_rfl)).trans (hC _)) (fun t₀ ht₀ ε hε =>
      (h4 t₀ ht₀ ε hε).imp fun δ h => ⟨h.1, fun n => h.2 _⟩) h5 h2 hk (hcpt a' b')
        (prod_mono (Icc_subset_Ioo ha3 hb3) le_rfl)

end FurtherProofs.MonopoleKnot
