/-
Ordered families with shrunk boxes and scaled fields.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Across.Orbits
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Across.TimeChange
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.UnitBand

/-!
# Scaled families

Multiplying the members of an ordered family by positive functions which are `1` near the critical
points and on the boxes gives an ordered family with the same orbits.  Changing the boxes by
linear maps of the two factors keeps the connections up to the directions.

## Main results

* `HandleCalculus.Cerf.IsOrderedFamily.exists_scaled`: the scaled family;
* `HandleCalculus.Cerf.IsOrderedFamily.exists_gap`: values just below that of a centre;
* `HandleCalculus.Cerf.isConnection_prodCongr_iff`: connections in changed boxes.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

open GeneralPosition Rechart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {m : ℕ}
  {g : M → ℝ} {a b : ℝ} {W : P → M → EuclideanSpace ℝ (Fin 4)} {ψ : P → ℝ → M → M}
  {c : Fin m → ℂ × ℂ → M}

/-- A linear change of the two factors commutes with the flow of boxes. -/
theorem boxFlow_prodCongr (A B : ℂ ≃L[ℝ] ℂ) (t : ℝ) (p : ℂ × ℂ) :
    boxFlow t ((A.prodCongr B) p) = (A.prodCongr B) (boxFlow t p) := by
  simp only [boxFlow_apply, ContinuousLinearEquiv.prodCongr_apply, map_smul]

/-- A change of the two factors which does not stretch keeps the domain. -/
theorem prodCongr_mem_boxDomain {A B : ℂ ≃L[ℝ] ℂ} (hA : ∀ z, ‖A z‖ ≤ ‖z‖)
    (hB : ∀ z, ‖B z‖ ≤ ‖z‖) {p : ℂ × ℂ} (hp : p ∈ boxDomain) :
    (A.prodCongr B) p ∈ (boxDomain : Set (ℂ × ℂ)) :=
  ⟨(hA p.1).trans_lt hp.1, (hB p.2).trans_lt hp.2⟩

/-- The end of an orbit out along a changed second axis is that along its direction. -/
theorem isConnection_prodCongr_iff {φ : ℝ → M → M}
    {X : M → EuclideanSpace ℝ (Fin 4)} (hφ : IsFlowOf φ X) {cl ck : ℂ × ℂ → M}
    (hl : IsFlowBox φ cl) {A B : ℂ ≃L[ℝ] ℂ} (hB : ∀ z, ‖B z‖ ≤ ‖z‖) (L : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ))
    {e : ℂ} (he : ‖e‖ = 1) :
    IsConnection φ (fun p => cl ((A.prodCongr B) p)) (fun p => ck (L p)) e ↔
      IsConnection φ cl ck (‖B e‖⁻¹ • B e) := by
  have h0 : 0 < ‖B e‖ := norm_pos_iff.2 ((map_ne_zero_iff B B.injective).2 (by
    rintro rfl
    simp at he))
  have hu : ‖‖B e‖⁻¹ • B e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
  have hBe : ((0 : ℂ), B e) ∈ boxDomain := ⟨by simp, ((hB e).trans he.le).trans_lt one_lt_two⟩
  have e1 : φ (-Real.log ‖B e‖) (cl (0, B e)) = cl (0, ‖B e‖⁻¹ • B e) := by
    have h : boxFlow (-Real.log ‖B e‖) ((0 : ℂ), B e) = (0, ‖B e‖⁻¹ • B e) := by
      rw [boxFlow_apply, smul_zero, Real.exp_neg, Real.exp_log h0]
    rw [hl.flow_eq _ hBe _ (by rw [h]; exact ⟨by simp, hu.trans_lt one_lt_two⟩), h]
  simp only [IsConnection, he, hu, true_and, map_zero, ContinuousLinearEquiv.prodCongr_apply]
  rw [← e1, (tendsto_flow_iff hφ (-Real.log ‖B e‖)).1]

namespace IsOrderedFamily

variable (F : IsOrderedFamily g a b W ψ c)
include F

/-- Multiples by positive functions which are `1` near the critical points and on the boxes form
an ordered family with the same orbits. -/
theorem exists_scaled [T2Space M] [CompactSpace M] {Q : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] {σ : Q → P} (hσ : ContDiff ℝ ∞ σ) {ρ : Q → M → ℝ}
    (hρ : ContMDiff (𝓘(ℝ, Q).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun z : Q × M => ρ z.1 z.2)
    (hpos : ∀ q x, 0 < ρ q x)
    (hcrit : ∀ p, IsCriticalPoint (𝓡 4) g p → ∀ᶠ x in 𝓝 p, ∀ q, ρ q x = 1)
    (hbox : ∀ i, ∀ p ∈ boxDomain, ∀ q, ρ q (c i p) = 1) :
    ∃ φ, IsOrderedFamily g a b (fun q x => ρ q x • W (σ q) x) φ c ∧
      ∀ q x, ∃ τ : ℝ ≃o ℝ, τ 0 = 0 ∧ ∀ s, φ q s x = ψ (σ q) (τ s) x := by
  have G := F.comp hσ
  have hs : IsSmoothFieldFamily fun q x => ρ q x • W (σ q) x := by
    refine (hρ.smul_section G.smooth).congr fun z => ?_
    congr 1
    show ((0 : Q), ρ z.1 z.2 • W (σ z.1) z.2) = ρ z.1 z.2 • ((0 : Q), W (σ z.1) z.2)
    simp
  have hρq : ∀ q, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (ρ q) := fun q =>
    hρ.comp (contMDiff_const.prodMk contMDiff_id)
  have hpg : ∀ q, IsPseudoGradient g fun x => ρ q x • W (σ q) x := fun q => by
    refine ⟨(hρq q).smul_section (F.pseudo _).contMDiff_field, fun p hp => ?_, fun x hx => ?_⟩
    · show ρ q p • W (σ q) p = 0
      rw [(F.pseudo _).eq_zero p hp, smul_zero]
    · rw [map_smul]
      exact mul_pos (hpos q x) ((F.pseudo _).pos x hx)
  choose φ hφ using fun q => exists_isFlowOf (hpg q).contMDiff_field
  obtain ⟨i, hi, hv⟩ := F.exists_index
  have hlin : ∀ q p j, IsLinearZero (W (σ q)) p j →
      IsLinearZero (fun x => ρ q x • W (σ q) x) p j := fun q p j hj => by
    refine hj.congr ((hcrit p ((F.pseudo _).eq_zero_iff.1 hj.field_eq_zero)).mono fun x hx => ?_)
    simp [hx q]
  refine ⟨φ, ⟨F.isMorse, hs, hφ, hpg, ⟨i, fun q z => hlin q _ _ (hi (σ q) z), hv⟩, fun p hp => ?_,
    fun q j => isFlowBox_of_eqOn (F.isFlowBox (σ q) j) (F.isFlow _) (hφ q)
      (hpg q).contMDiff_field ?_, F.disjoint, fun p => ⟨fun h => ?_, fun h => ?_⟩⟩, fun q x =>
    exists_timeChange (F.isFlow (σ q)) (hφ q) (hpg q).contMDiff_field (hρq q).continuous (hpos q)
      (fun y => rfl) x⟩
  · filter_upwards [hcrit p hp, F.eventuallyEq p hp] with x hx hx' q
    rw [hx q, hx 0, hx' (σ q), hx' (σ 0)]
  · rintro _ ⟨p, hp, rfl⟩
    simp [hbox j p hp q]
  · refine (F.centre' (σ 0) p).1 (h.congr ?_)
    filter_upwards [hcrit p ((hpg 0).eq_zero_iff.1 h.field_eq_zero)] with x hx
    simp [hx 0]
  · exact hlin 0 p 2 ((F.centre' (σ 0) p).2 h)

/-- Values just below that of a centre, above those of all lower centres and without critical
values up to it. -/
theorem exists_gap [CompactSpace M] (k : Fin m) :
    ∃ w v v' w', a < w ∧ w < v ∧ v < v' ∧ v' < w' ∧ w' < g (c k 0) ∧
      (∀ i, g (c i 0) < g (c k 0) → g (c i 0) < w) ∧
      ∀ p, IsCriticalPoint (𝓡 4) g p → g p ∉ Ico w (g (c k 0)) := by
  set γ := g (c k 0)
  set S : Set ℝ := insert a (g '' {p | IsCriticalPoint (𝓡 4) g p} ∩ Iio γ)
  have hfin : S.Finite :=
    ((F.isMorse.finite_setOf_isCriticalPoint.image g).inter_of_left _).insert a
  obtain ⟨m₀, hm₀, hmax⟩ := hfin.exists_maximal (insert_nonempty _ _)
  have hle : ∀ t ∈ S, t ≤ m₀ := fun t ht => (le_total t m₀).elim id fun h => hmax ht h
  have hm : m₀ < γ := by
    rcases hm₀ with rfl | h
    · exact (F.middle k).1
    · exact h.2
  have ha : a ≤ m₀ := hle a (mem_insert _ _)
  set d := (γ - m₀) / 5
  have hd : 0 < d := div_pos (sub_pos.2 hm) (by norm_num)
  refine ⟨m₀ + d, m₀ + 2 * d, m₀ + 3 * d, m₀ + 4 * d, by linarith, by linarith, by linarith,
    by linarith, by linarith [show 5 * d = γ - m₀ by simp only [d]; ring], fun i hi => ?_,
    fun p hp hI => ?_⟩
  · linarith [hle _ (mem_insert_of_mem _ ⟨mem_image_of_mem g (F.critical i), hi⟩)]
  · linarith [hI.1, hle _ (mem_insert_of_mem _ ⟨mem_image_of_mem g hp, hI.2⟩)]

end IsOrderedFamily

end HandleCalculus.Cerf

end
