/-
The gauge in which trajectories converge near one time of concentration serves for the next ones.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.Between
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.FlowBetween
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.GaugeLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Main
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# One gauge for several windows of time

Trajectories converge near each time of concentration in some gauge.  In the middle between two of
these times they are near the limits of both pieces, so the quotients of the gauge transformations
converge, and one gauge serves for all pieces.

## Main results

* `FurtherProofs.MonopoleKnot.IsMorse.exists_subseq_next`: from one window to the next one.
* `FurtherProofs.MonopoleKnot.IsMorse.exists_common_gauge`: finitely many windows.
-/

open scoped Manifold ContDiff Topology
open Set Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {Ω : Set (MonopoleFloer.Field Y)}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  [ConnectedSpace Y] (hM : IsMorse he u q Ω)
include hu hu0 hq hM

/-- **The gauge of one window serves for the next one**: if trajectories converge near the times
`τ n`, and near the times `τ' n` in another gauge, and are quiet in between, a subsequence converges
near the times `τ' n` as well. -/
theorem IsMorse.exists_subseq_next : ∃ η > 0, ∀ (z : ℕ → ℝ → MonopoleFloer.Field Y) (τ τ' : ℕ → ℝ)
    (w w' : ℝ → MonopoleFloer.Field Y) (g : ℕ → Y → ℂ) (J : Set ℝ) (R E : ℝ), 3 ≤ R →
    Tendsto (fun n => τ' n - τ n) atTop atTop →
    (∀ᶠ n in atTop, IsFlowBetween he u q Ω E (τ n) (τ' n) (z n) ∧
      ∀ t ∈ Icc (τ n + R) (τ' n - R), localEnergy e (z n) t ≤ η) →
    (∀ n, IsSmoothFamily (z n)) → (∀ n, g n ∈ gaugeGroup Y) → IsSmoothFamily w →
    IsSmoothFamily w' → TendsToPath e (Ici 0) (fun n s => z n (τ n + s)) w → Iic 0 ⊆ J →
    TendsToPath e J (fun n s => gaugeField he u (g n) (z n (τ' n + s))) w' →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w'', IsSmoothFamily w'' ∧
      TendsToPath e J (fun n s => z (φ n) (τ' (φ n) + s)) w'' := by
  obtain ⟨η₁, hη₁, h₁⟩ := hM.exists_forall_near hu hu0 hq
  obtain ⟨η₂, hη₂, h₂⟩ := hM.exists_forall_near' hu hu0 hq
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun z τ τ' w w' g J R E hR hτ hE hz hg hw hw' h hJ h' => ?_⟩
  have hG {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) {z : ℝ → MonopoleFloer.Field Y}
      (hz : IsSmoothFamily z) : IsSmoothFamily fun t => gaugeField he u g (z t) :=
    isSmoothFamily_gaugeField he hu hu0 hz (G := fun _ => g) (hg.1.comp contMDiff_snd) fun _ => hg.2
  set Z := fun n t => gaugeField he u (g n) (z n t)
  have hZ (n : ℕ) : IsSmoothFamily (Z n) := hG (hg n) (hz n)
  -- the limits of the pieces
  obtain ⟨x, hx, hwx⟩ := (hM.exists_tendsToField_of_tendsToPath hu hu0 hq ordConnected_Ici hz hw h
    fun a ha b hb hab => by
      filter_upwards [hE, hτ.eventually_ge_atTop b] with n h3 h4
      exact h3.1.mono (le_add_of_nonneg_right (mem_Ici.1 ha)) (add_le_add le_rfl hab)
          (le_sub_iff_add_le'.1 h4)).1
          subset_rfl
  obtain ⟨x', hx', hwx'⟩ := (hM.exists_tendsToField_of_tendsToPath hu hu0 hq ordConnected_Iic hZ
    hw' (h'.mono hJ) fun a ha b hb hab => by
      filter_upwards [hE, hτ.eventually_ge_atTop (-a)] with n h3 h4
      exact (h3.1.gaugeField hu hu0 hq hM.toIsRegion (hg n)).mono (by linarith)
          (add_le_add le_rfl hab)
        (add_le_of_le_of_nonpos le_rfl (mem_Iic.1 hb))).2 subset_rfl
  -- the pairs in the middle
  set m := fun n => (τ n + τ' n) / 2 with hm
  have h3 (k : ℕ) : Tendsto (fun n => fieldNorm e k (z n (m n) - x)) atTop (𝓝 0) := by
    refine tendsto_fieldNorm_zero fun ε hε => ?_
    obtain ⟨S, hS⟩ := h₁ z τ w x hz hw hx h hwx R k ε hε
    filter_upwards [hS, hE, hτ.eventually_ge_atTop (2 * (|S| + R))] with n h3 h4 h5
    have hS' := le_abs_self S
    exact h3 (τ' n - R) (h4.1.1.mono (Icc_subset_Icc (by linarith)
        (le_sub_iff_add_le.1 (sub_le_sub le_rfl hR))))
      (fun t ht => (h4.2 t ht).trans (min_le_left _ _)) (m n)
      ⟨by linarith [congrFun hm n], by linarith [congrFun hm n]⟩
  have h4 (k : ℕ) : Tendsto (fun n => fieldNorm e k (Z n (m n) - x')) atTop (𝓝 0) := by
    refine tendsto_fieldNorm_zero fun ε hε => ?_
    obtain ⟨S, hS⟩ := h₂ Z τ' w' x' hZ hw' hx' (h'.mono hJ) hwx' R k ε hε
    filter_upwards [hS, hE, hτ.eventually_ge_atTop (2 * (|S| + R))] with n h3 h4 h5
    have hS' := le_abs_self S
    exact h3 (τ n + R) ((h4.1.gaugeField hu hu0 hq hM.toIsRegion (hg n)).1.mono
      (Icc_subset_Icc (by linarith) (le_sub_iff_add_le.1 (sub_le_sub le_rfl hR))))
      (fun t ht => (localEnergy_gaugeField (hz n) hu0 (hg n) t).trans_le
        ((h4.2 t ht).trans (min_le_right _ _))) (m n)
      ⟨by linarith [congrFun hm n], by linarith [congrFun hm n]⟩
  -- so the quotients of the gauge transformations converge
  have hinv (n : ℕ) (t : ℝ) : gaugeField he u (fun y => (g n y)⁻¹) (Z n t) = z n t := by
    have h5 (y : Y) : g n y * (g n y)⁻¹ = 1 :=
      mul_inv_cancel₀ (norm_ne_zero_iff.1 (by simp [(hg n).2 y]))
    simp only [Z, gaugeField_gaugeField hu0 (inv_mem_gaugeGroup (hg n)) (hg n), h5, gaugeField_one]
  obtain ⟨φ, hφ, κ, hκ, -, hact⟩ := exists_subseq_gaugeGroup he hu hu0 zero_lt_one
    (z := fun n _ => Z n (m n)) (w := fun _ => x') (w' := fun _ => x)
    (fun n => isSmoothFamily_const (isSmoothField_slice (hZ n) _)) (isSmoothFamily_const hx')
    (isSmoothFamily_const hx) (g := fun n y => (g n y)⁻¹) (fun n => inv_mem_gaugeGroup (hg n))
    (tendsToPath_const he (fun n => isSmoothField_slice (hZ n) _) hx' h4 _) (by
      simpa only [hinv] using tendsToPath_const he (fun n => isSmoothField_slice (hz n) _) hx h3 _)
  have h5 := hact J (fun n s => Z (φ n) (τ' (φ n) + s)) w' (fun n => by
    simpa only [add_comm] using isSmoothFamily_shift (hZ (φ n)) (τ' (φ n))) hw'
      (h'.comp hφ.tendsto_atTop)
  simp only [hinv] at h5
  exact ⟨φ, hφ, _, hG hκ hw', h5⟩

/-- **One gauge for all windows.** -/
theorem IsMorse.exists_common_gauge : ∃ η > 0, ∀ {N : ℕ} {z : ℕ → ℝ → MonopoleFloer.Field Y}
    {τ : Fin (N + 1) → ℕ → ℝ} {J : Fin (N + 1) → Set ℝ} {R E : ℝ}, 3 ≤ R →
    (∀ n, IsSmoothFamily (z n)) →
    (∀ i, IsClosed (J i) ∧ (J i).OrdConnected ∧ (J i).Nonempty) →
    (∀ i, ∀ a ∈ J i, ∀ b ∈ J i, a ≤ b → ∀ᶠ n in atTop,
      IsFlowBetween he u q Ω E (τ i n + (a - 1)) (τ i n + (b + 1)) (z n)) →
    (∀ i : Fin N, Ici 0 ⊆ J i.castSucc ∧ Iic 0 ⊆ J i.succ ∧
      Tendsto (fun n => τ i.succ n - τ i.castSucc n) atTop atTop ∧
      ∀ᶠ n in atTop, IsFlowBetween he u q Ω E (τ i.castSucc n) (τ i.succ n) (z n) ∧
        ∀ t ∈ Icc (τ i.castSucc n + R) (τ i.succ n - R), localEnergy e (z n) t ≤ η) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → Y → ℂ, (∀ n, g n ∈ gaugeGroup Y) ∧
      ∀ i, ∃ w, IsSmoothFamily w ∧
        TendsToPath e (J i) (fun n s => gaugeField he u (g n) (z (φ n) (τ i (φ n) + s))) w := by
  obtain ⟨η, hη, h⟩ := hM.exists_subseq_next hu hu0 hq
  refine ⟨η, hη, fun {N z τ J R E} hR hz hJ hE hnext => ?_⟩
  have hG {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) {z : ℝ → MonopoleFloer.Field Y}
      (hz : IsSmoothFamily z) : IsSmoothFamily fun t => gaugeField he u g (z t) :=
    isSmoothFamily_gaugeField he hu hu0 hz (G := fun _ => g) (hg.1.comp contMDiff_snd) fun _ => hg.2
  -- each window in some gauge
  have h1 (i : Fin (N + 1)) {φ : ℕ → ℕ} (hφ : StrictMono φ) {g : ℕ → Y → ℂ}
      (hg : ∀ n, g n ∈ gaugeGroup Y) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ h : ℕ → Y → ℂ,
        (∀ n, h n ∈ gaugeGroup Y) ∧ ∃ w, IsSmoothFamily w ∧ TendsToPath e (J i)
          (fun n s => gaugeField he u (h n) (gaugeField he u (g (ψ n))
            (z (φ (ψ n)) (τ i (φ (ψ n)) + s)))) w :=
    (isTameFamily_const he hu hu0 hq).exists_tendsToPath he hu hu0 (hJ i).1 (hJ i).2.1 (hJ i).2.2
      (E := fun _ _ => E) (z := fun n s => gaugeField he u (g n) (z (φ n) (τ i (φ n) + s)))
      (fun n => by
        simpa only [add_comm] using isSmoothFamily_shift (hG (hg n) (hz (φ n))) (τ i (φ n)))
      fun a ha b hb hab => (hφ.tendsto_atTop.eventually (hE i a ha b hb hab)).mono fun n hn =>
        have h2 := (hn.gaugeField hu hu0 hq hM.toIsRegion (hg n)).shift
        ⟨h2.1.1, h2.2⟩
  suffices h2 : ∀ m ≤ N, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → Y → ℂ, (∀ n, g n ∈ gaugeGroup Y) ∧
      ∀ i : Fin (N + 1), i ≤ m → ∃ w, IsSmoothFamily w ∧
        TendsToPath e (J i) (fun n s => gaugeField he u (g n) (z (φ n) (τ i (φ n) + s))) w by
    obtain ⟨φ, hφ, g, hg, h⟩ := h2 N le_rfl
    exact ⟨φ, hφ, g, hg, fun i => h i i.is_le⟩
  intro m hm
  induction m with
  | zero =>
    obtain ⟨ψ, hψ, g, hg, w, hw, hlim⟩ := h1 0 strictMono_id (g := fun _ _ => 1)
      fun _ => const_mem_gaugeGroup norm_one
    refine ⟨ψ, hψ, g, hg, fun i hi => ?_⟩
    obtain rfl : i = 0 := Fin.ext (by simpa using hi)
    simp only [gaugeField_one] at hlim
    exact ⟨w, hw, hlim⟩
  | succ m ih =>
    obtain ⟨φ, hφ, g, hg, hφ'⟩ := ih (by omega)
    set i : Fin N := ⟨m, hm⟩
    obtain ⟨w, hw, hlim⟩ := hφ' i.castSucc le_rfl
    obtain ⟨ψ, hψ, k, hk, w', hw', hlim'⟩ := h1 i.succ hφ hg
    have hφψ := (hφ.comp hψ).tendsto_atTop
    obtain ⟨hJ1, hJ2, hi, hE'⟩ := hnext i
    obtain ⟨χ, hχ, w'', hw'', hlim''⟩ := h
      (fun n t => gaugeField he u (g (ψ n)) (z (φ (ψ n)) t)) (fun n => τ i.castSucc (φ (ψ n)))
      (fun n => τ i.succ (φ (ψ n))) w w' k (J i.succ) R E hR (hi.comp hφψ)
      ((hφψ.eventually hE').mono fun n hn =>
        ⟨hn.1.gaugeField hu hu0 hq hM.toIsRegion (hg (ψ n)), fun t ht =>
          (localEnergy_gaugeField (hz _) hu0 (hg (ψ n)) t).trans_le (hn.2 t ht)⟩)
      (fun n => hG (hg (ψ n)) (hz _)) hk hw hw' ((hlim.comp hψ.tendsto_atTop).mono hJ1) hJ2 hlim'
    refine ⟨fun n => φ (ψ (χ n)), (hφ.comp hψ).comp hχ, fun n => g (ψ (χ n)), fun n => hg _,
      fun j hj => ?_⟩
    rcases Nat.le_succ_iff.1 hj with hj | hj
    · obtain ⟨w, hw, hlim⟩ := hφ' j hj
      exact ⟨w, hw, hlim.comp (hψ.comp hχ).tendsto_atTop⟩
    · obtain rfl : j = i.succ := Fin.ext hj
      exact ⟨w'', hw'', hlim''⟩

end FurtherProofs.MonopoleKnot
