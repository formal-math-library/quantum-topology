/-
Monopole trajectories converge in Coulomb gauge.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.DiracSystem
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.EquiSmall
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.GaugeFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.PathLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.SlabGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Terms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.Quadratic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.Rellich

/-!
# Convergence in Coulomb gauge

A trajectory of bounded energy is, in a gauge that depends on the time, a solution of an elliptic
system with a quadratic term.  The energy does not concentrate, so the solutions converge with all
derivatives.

## Main results

* `FurtherProofs.MonopoleKnot.IsTameFamily.tendsto_sobolevSize_slabField`: solutions which
  converge in square mean converge with all derivatives.
* `FurtherProofs.MonopoleKnot.IsTameFamily.exists_subseq_coulomb`: sequences of trajectories of
  bounded energy have such subsequences.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Manifold MeasureTheory Module Filter MonopoleFloer SeibergWitten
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
include hu hu0

section Gauge

variable {θ : ℝ → Y → ℝ}
  (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2)
  {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) {z : ℝ → MonopoleFloer.Field Y} {I : Set ℝ} {n : ℕ}
include hθ hg hp

omit [T2Space Y] [CompactSpace Y] in
/-- The flow equation in the gauge of `θ` and `g`. -/
theorem IsTameFamily.gaugeVelocity_add_gradient (hz : IsFlowOn he u (p n) I z) {t : ℝ}
    (ht : t ∈ I) : gaugeVelocity he u (phaseTime θ) (turnPath he u θ g z) t +
      gradient he u (fun _ => 0) (turnPath he u θ g z t) = -p n t (turnPath he u θ g z t) := by
  have hgt := phaseTurn_mem_gaugeGroup hθ hg t
  have hzt := isSmoothField_slice hz.1 t
  have h1 := gradient_gaugeField_of_equivariant (q := p n t) hu0 (contMDiff_direction he u hu hu0)
    hgt hzt (hp.apply_gaugeField n t _ hgt _ hzt)
  rw [gaugeVelocity_turnPath he hu0 hθ hg hz.1, hz.2 t ht, turnField_neg, ← h1, gradient_eq_add,
    neg_add_rev]
  exact neg_add_cancel_right _ _

omit [T2Space Y] [CompactSpace Y] hp in
/-- The energy of a slice is gauge invariant. -/
theorem sliceEnergy_turnPath (hz : IsSmoothFamily z) (t : ℝ) :
    sliceEnergy he u (turnPath he u θ g z t) = sliceEnergy he u (z t) :=
  integral_congr_ae (ae_of_all _ fun y => sliceDensity_gaugeField he hu hu0
    (phaseTurn_mem_gaugeGroup hθ hg t) (isSmoothField_slice hz t) y)

end Gauge

include hp in
/-- The energy does not concentrate in short times, in any gauge. -/
theorem IsTameFamily.exists_integral_le (E : ℝ) {a a' b' b : ℝ} (ha : a < a') (hb : b' < b)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ n z, IsFlowOn he u (p n) (Icc a b) z →
      ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 z t) ^ 2 ≤ E → ∀ t₀ ∈ Icc a' b',
        ∫ t in (t₀ - δ)..(t₀ + δ), (sliceEnergy he u (z t) + fieldNorm e 0 (timeDeriv 1 z t) ^ 2) ≤
          ε := by
  obtain ⟨B, hB⟩ := hp.linear_bound
  obtain ⟨δ, hδ, -, h⟩ := exists_integral_sliceEnergy_le he hu hu0 B E hε
    (lt_min (sub_pos.2 ha) (sub_pos.2 hb))
  refine ⟨δ, hδ, fun n z hz hE t₀ ht₀ => ?_⟩
  set r := min (a' - a) (b - b')
  have hr1 : r ≤ a' - a := min_le_left _ _
  have hr2 : r ≤ b - b' := min_le_right _ _
  have hr0 : 0 < r := lt_min (sub_pos.2 ha) (sub_pos.2 hb)
  have hI : Icc (t₀ - r) (t₀ + r) ⊆ Icc a b :=
    Icc_subset_Icc (by linarith [ht₀.1]) (by linarith [ht₀.2])
  have hf : Continuous fun t => fieldNorm e 0 (timeDeriv 1 z t) ^ 2 :=
    continuous_fieldNorm_sq he (MonopoleFloer.isSmoothFamily_timeDeriv hz.1 1) 0
  refine h z (fun t => p n t (z t)) t₀ hz.1 (isSmoothField_slice (hp.smooth n z hz.1))
    (fun t ht => ⟨hz.2 t (hI ht), hB n t _ (isSmoothField_slice hz.1 t)⟩) ?_
  exact (intervalIntegral.integral_mono_interval (by linarith [ht₀.1]) (by linarith)
    (by linarith [ht₀.2])
    (ae_of_all _ fun t => sq_nonneg _) (hf.intervalIntegrable _ _)).trans hE

omit [CompactSpace Y] hu hu0 in
include he in
/-- The norm of paths is bounded by the norm with time components. -/
private theorem exists_sobolevSize_zero_le {K : Set (ℝ × Y)} (hK : IsCompact K) (k : ℕ) :
    ∃ C : ℝ≥0, ∀ (c c' : ℝ → Y → ℝ) (w w' : ℝ → MonopoleFloer.Field Y),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, PairSpace) ∞ (slabField c w - slabField c' w') →
        sobolevSize (cylinderFrame e) K k (slabField 0 w - slabField 0 w') ≤
          C * sobolevSize (cylinderFrame e) K k (slabField c w - slabField c' w') := by
  obtain ⟨C, hC⟩ := exists_sobolevSize_apply_le (isLocalFrameOn_cylinderFrame he) hK
    (contMDiff_const (c := fieldToPair ∘L pairToField)) k
  refine ⟨C, fun c c' w w' h => (congrArg _ (funext fun x => ?_)).trans_le (hC _ h)⟩
  exact (map_sub (fieldToPair ∘L pairToField) (slabField c w x) (slabField c' w' x)).symm

set_option maxSynthPendingDepth 3 in
include hp in
/-- Solutions of the flow equation in Coulomb gauge converge with one derivative more than the
perturbations are tame, if they are bounded with one derivative, their energy does not concentrate,
and they and the terms of the perturbation converge in square mean. -/
theorem IsTameFamily.tendsto_sobolevSize_slabField {a b : ℝ} {l : ℕ → ℕ}
    (hl : Tendsto l atTop atTop) {c : ℕ → ℝ → Y → ℝ} {w : ℕ → ℝ → MonopoleFloer.Field Y}
    (hc : ∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c n p.1 p.2)
    (hw : ∀ n, IsSmoothFamily (w n))
    (hdiv : ∀ n x, x.1 ∈ Icc a b → slabDivergence he (c n) (w n) x = 0)
    (hflow : ∀ n, ∀ t ∈ Icc a b, gaugeVelocity he u (c n) (w n) t +
      gradient he u (fun _ => 0) (w n t) = -p (l n) t (w n t)) {D : ℝ≥0}
    (hD : ∀ n, sobolevSize (cylinderFrame e) (Icc a b ×ˢ univ) 1 (slabField (c n) (w n)) ≤ D)
    (hE : ∀ t₀ ∈ Ioo a b, ∀ ε > 0, ∃ δ > 0, ∀ n, ∫ t in (t₀ - δ)..(t₀ + δ),
      (sliceEnergy he u (w n t) + fieldNorm e 0 (gaugeVelocity he u (c n) (w n) t) ^ 2) ≤ ε)
    (h0 : Tendsto (fun m : ℕ × ℕ => sobolevSize (cylinderFrame e) (Icc a b ×ˢ univ) 0
      (slabField (c m.1) (w m.1) - slabField (c m.2) (w m.2))) atTop (𝓝 0))
    (hp0 : Tendsto (fun m : ℕ × ℕ => sobolevSize (cylinderFrame e) (Icc a b ×ˢ univ) 0
      ((slabField 0 fun t => p (l m.1) t (w m.1 t)) - slabField 0 fun t => p (l m.2) t (w m.2 t)))
        atTop (𝓝 0)) {k : ℕ} (hk : k ≤ m + 1) {K : Set (ℝ × Y)} (hK : IsCompact K)
    (hKab : K ⊆ Ioo a b ×ˢ univ) :
    Tendsto (fun m : ℕ × ℕ => sobolevSize (cylinderFrame e) K k
      (slabField (c m.1) (w m.1) - slabField (c m.2) (w m.2))) atTop (𝓝 0) := by
  have hce := isLocalFrameOn_cylinderFrame he
  have hsub : Ioo a b ×ˢ (univ : Set Y) ⊆ Icc a b ×ˢ univ := prod_mono Ioo_subset_Icc_self le_rfl
  have hswap : Tendsto (Prod.swap : ℕ × ℕ → ℕ × ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_prod_swap
  obtain ⟨γ, Z, q, s, hγ, hZ, hq, -, heq⟩ := exists_diracSystem he u hu hu0
  let v (n : ℕ) : ℝ × Y → PairSpace := slabField (c n) (w n)
  let P (n : ℕ) : ℝ × Y → PairSpace := slabField 0 fun t => p (l n) t (w n t)
  let S (n : ℕ) (x : ℝ × Y) : PairSpace := ∑ i, γ i (frameDeriv (cylinderFrame e) i (v n) x) +
    Z x (v n x) + q x (v n x) (v n x)
  have hv (n : ℕ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, PairSpace) ∞ (v n) :=
    contMDiff_slabField (hc n) (hw n)
  have hs (n : ℕ) (x : ℝ × Y) : S n x = ∑ i, γ i (frameDeriv (cylinderFrame e) i (v n) x) +
    Z x (v n x) + q x (v n x) (v n x) := rfl
  have hS (n : ℕ) (x : ℝ × Y) (hx : x ∈ Icc a b ×ˢ univ) : S n x = -P n x - s x := by
    refine eq_sub_of_add_eq ((heq (c n) (w n) (hc n) (hw n) x).trans ?_)
    have h := hflow n x.1 hx.1
    refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_)
      (congrFun (congrArg Prod.snd h) x.2))
    refine Fin.cases ?_ (fun i => congrFun (congrFun (congrArg Prod.fst h) x.2) i) i
    simpa [P, slabField] using hdiv n x hx.1
  have hSP {k : ℕ} {L : Set (ℝ × Y)} (hL : L ⊆ Ioo a b ×ˢ univ) (hLc : IsCompact L) (h : Tendsto
      (fun m : ℕ × ℕ => sobolevSize (cylinderFrame e) L k (P m.1 - P m.2)) atTop (𝓝 0)) :
      Tendsto (fun m : ℕ × ℕ => sobolevSize (cylinderFrame e) L k (S m.1 - S m.2)) atTop (𝓝 0) := by
    refine (h.comp hswap).congr fun m => (sobolevSize_congr_of_subset hLc.measurableSet
      (isOpen_Ioo.prod isOpen_univ) hL (fun x hx => ?_) _)
    simp only [Pi.sub_apply, hS _ x (hsub hx), Prod.fst_swap, Prod.snd_swap]
    abel
  refine tendsto_sobolevSize_of_quadratic (U := Ioo a b ×ˢ univ) (v := v) (s := S) (by simp) hce hγ
    hZ hq (isOpen_Ioo.prod isOpen_univ) hv hs (fun L hL _ => ?_) (fun L hL _ => ?_)
      (fun L hL _ => ?_) (fun L hL hLc => ?_) k (fun j hj hjk h L hL hLc => ?_) hK hKab
  · exact isEquiSmall_slabField he hu hu0 hc hw hdiv h0 hE hL
  · exact ⟨D, fun n => (sobolevSize_mono (hL.trans hsub)).trans (hD n)⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
      fun m => sobolevSize_mono (hL.trans hsub)
  · exact hSP hL hLc (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp0
      (fun _ => zero_le) fun m => sobolevSize_mono (hL.trans hsub))
  · have hjm : (j : ℕ∞) ≤ m := (ENat.add_le_add_iff_right ENat.one_ne_top).1
      (le_trans (by exact_mod_cast hjk) hk)
    refine hSP hL hLc (hp.tendsto_sobolevSize he hj hjm hl hw (fun L hL hLc => ?_) hLc hL)
    obtain ⟨B, hB⟩ := exists_sobolevSize_zero_le he hLc j
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
      fun m => hB (c m.1) (c m.2) _ _ ((hv m.1).sub (hv m.2))
    simpa using ENNReal.Tendsto.const_mul (h L hL hLc) (.inr ENNReal.coe_ne_top)

include hp in
/-- **Trajectories converge in Coulomb gauge**: a subsequence of trajectories of bounded energy,
each moved by a gauge transformation that depends on the time, is Cauchy over the compact sets of a
shorter slab, with one derivative more than the perturbations are tame. -/
theorem IsTameFamily.exists_subseq_coulomb (E : ℝ) {a a' b' b : ℝ} (ha : a < a') (hab : a' ≤ b')
    (hb : b' < b) {z : ℕ → ℝ → MonopoleFloer.Field Y}
    (hz : ∀ n, IsFlowOn he u (p n) (Icc a b) (z n))
    (hE : ∀ n, ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2 ≤ E) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (g : ℕ → Y → ℂ) (θ : ℕ → ℝ → Y → ℝ), (∀ n, g n ∈ gaugeGroup Y) ∧
      (∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ n p.1 p.2) ∧
      ∀ k : ℕ, k ≤ m + 1 → ∀ K ⊆ Ioo a' b' ×ˢ univ, IsCompact K →
        Tendsto (fun m : ℕ × ℕ => sobolevSize (cylinderFrame e) K k
          (slabField (phaseTime (θ m.1)) (turnPath he u (θ m.1) (g m.1) (z (φ m.1))) -
            slabField (phaseTime (θ m.2)) (turnPath he u (θ m.2) (g m.2) (z (φ m.2)))))
              atTop (𝓝 0) := by
  obtain ⟨a₁, ha1, h⟩ := exists_between ha
  obtain ⟨a₂, ha2, ha3⟩ := exists_between h
  obtain ⟨b₁, h, hb1⟩ := exists_between hb
  obtain ⟨b₂, hb3, hb2⟩ := exists_between h
  have hce := isLocalFrameOn_cylinderFrame he
  have hcpt (s t : ℝ) : IsCompact (Icc s t ×ˢ (univ : Set Y)) := isCompact_Icc.prod isCompact_univ
  have hint (s t : ℝ) : interior (Icc s t ×ˢ (univ : Set Y)) = Ioo s t ×ˢ univ := by
    rw [interior_prod_eq, interior_Icc, interior_univ]
  obtain ⟨C, hC⟩ := hp.exists_coulomb he hu hu0 E ha1 (b' := b₁) (by linarith) hb1
  choose g hg θ hθ hdiv hC using fun n => hC n (z n) (hz n) (hE n)
  have hw (n : ℕ) := isSmoothFamily_turnPath he hu hu0 (hθ n) (hg n) (hz n).1
  have hc (n : ℕ) := contMDiff_phaseTime he (hθ n)
  obtain ⟨D, hD⟩ := hp.exists_sobolevSize_le he hu hu0 hc hw hC (hcpt a₂ b₂)
    (prod_mono (Icc_subset_Ioo ha2 hb2) le_rfl)
  obtain ⟨φ₁, hφ₁, h1⟩ := exists_subseq_sobolevSize hce (hcpt a' b') (hcpt a₁ b₁)
    ((prod_mono (Icc_subset_Ioo (ha2.trans ha3) (hb3.trans hb2)) le_rfl).trans (hint a₁ b₁).ge)
    (fun n => contMDiff_slabField (hc n) (hw n)) hC
  obtain ⟨φ₂, hφ₂, h2⟩ := exists_subseq_sobolevSize hce (hcpt a' b') (hcpt a₂ b₂)
    ((prod_mono (Icc_subset_Ioo ha3 hb3) le_rfl).trans (hint a₂ b₂).ge)
    (fun n => contMDiff_slabField contMDiff_const (hp.smooth (φ₁ n) _ (hw _))) fun n => hD _
  have hI : Icc a' b' ⊆ Icc a₁ b₁ := Icc_subset_Icc (by linarith) (by linarith)
  have hmap : Tendsto (Prod.map φ₂ φ₂) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact hφ₂.tendsto_atTop.prodMap hφ₂.tendsto_atTop
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, fun n => g (φ₁ (φ₂ n)), fun n => θ (φ₁ (φ₂ n)), fun n => hg _,
    fun n => hθ _, fun k hk K hK hKc => ?_⟩
  have h3 := h1.comp hmap
  refine hp.tendsto_sobolevSize_slabField he hu hu0 (hφ₁.comp hφ₂).tendsto_atTop
    (c := fun n => phaseTime (θ (φ₁ (φ₂ n)))) (w := fun n => turnPath he u (θ (φ₁ (φ₂ n)))
      (g (φ₁ (φ₂ n))) (z (φ₁ (φ₂ n)))) (fun n => hc _) (fun n => hw _)
    (fun n x hx => hdiv _ x (hI hx)) (fun n t ht => ?_)
    (fun n => (sobolevSize_mono (prod_mono hI le_rfl)).trans (hC _)) (fun t₀ ht₀ ε hε => ?_) h3 h2
    hk hKc hK
  · exact hp.gaugeVelocity_add_gradient he hu hu0 (hθ _) (hg _) (hz _)
      (Icc_subset_Icc ha1.le hb1.le (hI ht))
  · obtain ⟨δ, hδ, h⟩ := hp.exists_integral_le he hu hu0 E ha hb hε
    refine ⟨δ, hδ, fun n => Eq.trans_le ?_ (h _ _ (hz (φ₁ (φ₂ n))) (hE _) t₀
      (Ioo_subset_Icc_self ht₀))⟩
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [sliceEnergy_turnPath he hu hu0 (hθ _) (hg _) (hz _).1,
      gaugeVelocity_turnPath he hu0 (hθ _) (hg _) (hz _).1,
      fieldNorm_zero_turnField hu0 (phaseTurn_mem_gaugeGroup (hθ _) (hg _) t)]

end FurtherProofs.MonopoleKnot
