/-
The sign of a straight crossing of two arcs of a disc against the order of their ends.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.MatchingSplit
import Canon.Lemmas.FoamCategories.Lasagna.DrawingCode.Orientation

/-!
# The turn at a crossing and the order of the ends

Two arcs across the unit disc that cross straight once are carried onto chords by a homeomorphism
that is a scaling far out, so isotopic to the identity and orientation preserving.  Hence the
second arc crosses from right to left exactly if it ends to the left of the chord of the first,
also when the ends are read through such a homeomorphism of the disc.

## Main results

* `FloerLinks.MovePlacement.exists_planeIsotopy_of_scaling`: isotopy to the identity.
* `FloerLinks.MovePlacement.turn_iff_chordSide`: the sign against the ends.
-/

open Set Metric Filter Topology Jordan FoamCat ComplexConjugate
open FoamCat.DrawingCode

noncomputable section

namespace FloerLinks.MovePlacement

/-- A homeomorphism of the plane that is a scaling far out is the end of an isotopy of the
plane. -/
theorem exists_planeIsotopy_of_scaling {G : ℂ ≃ₜ ℂ} {l R : ℝ} (hl : 0 < l)
    (hG : ∀ z : ℂ, R ≤ ‖z‖ → G z = l • z) :
    ∃ ψ : PlaneIsotopy, ∀ x,
      ψ.toFun 1 x = Complex.equivRealProdCLM (G (Complex.equivRealProdCLM.symm x)) := by
  classical
  have hl0 : l⁻¹ ≠ 0 := inv_ne_zero hl.ne'
  -- without the scaling the homeomorphism moves every point a bounded amount
  set G₁ := G.trans (Homeomorph.smulOfNeZero l⁻¹ hl0)
  have hG₁ : ∀ z : ℂ, R ≤ ‖z‖ → G₁ z = z := fun z hz => by
    rw [Homeomorph.trans_apply, hG z hz]
    exact inv_smul_smul₀ hl.ne' z
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ z, ‖G₁ z - z‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      (G₁.continuous.sub continuous_id).continuousOn
    refine ⟨max M 0, fun z => ?_⟩
    by_cases hz : R ≤ ‖z‖
    · simp [hG₁ z hz]
    · exact (hM z (mem_closedBall_zero_iff.2 (le_of_not_ge hz))).trans (le_max_left _ _)
  let A : ℝ → ℂ ≃ₜ ℂ := fun t => if ht : t = 0 then Homeomorph.refl ℂ else
    (Homeomorph.smulOfNeZero t ht).symm.trans (G₁.trans (Homeomorph.smulOfNeZero t ht))
  have hA : ∀ (t : ℝ) (z : ℂ), A t z = if t = 0 then z else t • G₁ (t⁻¹ • z) := fun t z => by
    by_cases ht : t = 0 <;> simp [A, ht, Homeomorph.trans_apply]
  have hAc : Continuous fun p : ℝ × ℂ => A p.1 p.2 := by
    refine continuous_iff_continuousAt.2 fun ⟨t, z⟩ => ?_
    by_cases ht : t = 0
    · subst ht
      rw [ContinuousAt, show A (0, z).1 (0, z).2 = z by simp [hA]]
      have hb : ∀ p : ℝ × ℂ, ‖A p.1 p.2 - z‖ ≤ |p.1| * M + ‖p.2 - z‖ := by
        rintro ⟨u, w⟩
        refine (norm_sub_le_norm_sub_add_norm_sub _ w _).trans (add_le_add ?_ le_rfl)
        rw [hA]
        split_ifs with hu
        · simp [show u = 0 from hu]
        · have : u • G₁ (u⁻¹ • w) - w = u • (G₁ (u⁻¹ • w) - u⁻¹ • w) := by
            rw [smul_sub, smul_smul, mul_inv_cancel₀ hu, one_smul]
          rw [this, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg u)
      refine tendsto_iff_norm_sub_tendsto_zero.2
        (squeeze_zero (fun _ => norm_nonneg _) hb ?_)
      exact ((by fun_prop : Continuous fun p : ℝ × ℂ => |p.1| * M + ‖p.2 - z‖).tendsto' (0, z) 0
        (by simp))
    · have hnear : ∀ᶠ p : ℝ × ℂ in 𝓝 (t, z), p.1 • G₁ (p.1⁻¹ • p.2) = A p.1 p.2 := by
        filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
          (isOpen_compl_singleton.mem_nhds (show t ∈ ({0}ᶜ : Set ℝ) from ht))] with p hp
        rw [hA, if_neg (show p.1 ≠ 0 from hp)]
      refine ContinuousAt.congr ?_ hnear
      exact continuousAt_fst.smul (G₁.continuous.continuousAt.comp
        ((continuousAt_fst.inv₀ ht).smul continuousAt_snd))
  let S : ℝ → ℂ ≃ₜ ℂ := fun t =>
    Homeomorph.smulOfNeZero (Real.exp (t * Real.log l)) (Real.exp_pos _).ne'
  set e := Complex.equivRealProdCLM.toHomeomorph
  refine ⟨⟨fun t => e.symm.trans (((A t).trans (S t)).trans e), ?_, fun x => ?_⟩, fun x => ?_⟩
  · refine e.continuous.comp ?_
    show Continuous fun p : ℝ × ℝ × ℝ => Real.exp (p.1 * Real.log l) • A p.1 (e.symm p.2)
    exact (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => Real.exp (p.1 * Real.log l)).smul
      (hAc.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
  · show e (S 0 (A 0 (e.symm x))) = x
    simp [S, hA]
  · show e (S 1 (A 1 (e.symm x))) = e (G (e.symm x))
    refine congrArg e ?_
    simp only [S, hA, if_neg one_ne_zero, one_mul, Real.exp_log hl, inv_one, one_smul]
    exact smul_inv_smul₀ hl.ne' _

/-- A map that is increasing on a straight piece and takes it onto a line carries that line. -/
theorem carriesLine_of_param {g : ℂ ≃ₜ ℂ} {α : ℝ → ℂ} {φ : ℝ → ℝ} {s : ℝ} {v b d : ℂ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hv : ∀ᶠ u in 𝓝 (0 : ℝ), α (s + u) = α s + u • v)
    (hφc : ContinuousOn φ (Icc 0 1)) (hφm : StrictMonoOn φ (Icc 0 1))
    (hg : ∀ u ∈ Icc (0 : ℝ) 1, g (α u) = b + φ u • d) :
    CarriesLine ((Complex.equivRealProdCLM.toHomeomorph.symm.trans g).trans
        Complex.equivRealProdCLM.toHomeomorph)
      (Complex.equivRealProdCLM (α s)) (Complex.equivRealProdCLM v)
      (Complex.equivRealProdCLM d) := by
  set e := Complex.equivRealProdCLM
  have hin : ∀ᶠ u in 𝓝 (0 : ℝ), s + u ∈ Icc (0 : ℝ) 1 := by
    have ht : Tendsto (fun u : ℝ => s + u) (𝓝 0) (𝓝 s) :=
      (by fun_prop : Continuous fun u : ℝ => s + u).tendsto' 0 s (add_zero s)
    exact ht.eventually (mem_nhds_iff.2 ⟨Ioo 0 1, Ioo_subset_Icc_self, isOpen_Ioo, hs⟩)
  have hs' := Ioo_subset_Icc_self hs
  have happ : ∀ y, ((e.toHomeomorph.symm.trans g).trans e.toHomeomorph) y = e (g (e.symm y)) :=
    fun _ => rfl
  have hgs : ∀ u : ℝ, s + u ∈ Icc (0 : ℝ) 1 →
      g (α (s + u)) = g (α s) + (φ (s + u) - φ s) • d := fun u hu => by
    rw [hg _ hu, hg _ hs', sub_smul]
    abel
  refine ⟨?_, ?_⟩
  · filter_upwards [hin, hv] with a ha hva
    refine ⟨φ (s + a) - φ s, ?_, ?_⟩
    · simp only [happ, ← map_smul, ← map_add, e.symm_apply_apply, ← hva, hgs a ha]
    · rcases le_total 0 a with h0 | h0
      · exact mul_nonneg (sub_nonneg.2 (hφm.monotoneOn hs' ha (by linarith))) h0
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.2 (hφm.monotoneOn ha hs' (by linarith))) h0
  · obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hin.and hv)
    have hp : s + δ / 2 ∈ Icc (0 : ℝ) 1 := (hball (y := δ / 2)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)).1
    have hm : s - δ / 2 ∈ Icc (0 : ℝ) 1 := by
      have := (hball (y := -(δ / 2))
        (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ)]; linarith)).1
      simpa [← sub_eq_add_neg] using this
    have h₁ : 0 < φ (s + δ / 2) - φ s := sub_pos.2 (hφm hs' hp (by linarith))
    have h₂ : φ (s - δ / 2) - φ s < 0 := sub_neg.2 (hφm hm hs' (by linarith))
    filter_upwards [Ioo_mem_nhds h₂ h₁] with c hc
    obtain ⟨u, hu, hue⟩ := intermediate_value_Icc (show s - δ / 2 ≤ s + δ / 2 by linarith)
      (hφc.mono (Icc_subset_Icc hm.1 hp.2))
      (show φ s + c ∈ Icc (φ (s - δ / 2)) (φ (s + δ / 2)) from
        ⟨by linarith [hc.1], by linarith [hc.2]⟩)
    obtain ⟨hu01, huv⟩ := hball (y := u - s)
      (by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hu.1, hu.2])
    refine ⟨u - s, ?_⟩
    rw [Homeomorph.symm_apply_eq, happ, happ]
    simp only [← map_smul, ← map_add, e.symm_apply_apply, ← huv]
    rw [hgs _ hu01, show φ (s + (u - s)) - φ s = c by rw [add_sub_cancel, hue]; ring]

/-- A chord of the unit circle runs inside. -/
theorem segment_subset_ball_union {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hne : p ≠ q) :
    segment ℝ p q ⊆ ball 0 1 ∪ {p, q} := fun z hz => by
  rw [← insert_endpoints_openSegment] at hz
  rcases hz with rfl | rfl | hz
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl (openSegment_subset_ball_of_ne (mem_closedBall_zero_iff.2 hp.le)
      (mem_closedBall_zero_iff.2 hq.le) hne hz)

/-- Points on the two rim arcs of a crosscut of the disc are on opposite sides of its chord. -/
theorem chordSide_pos_iff_neg {K K' L : Set ℂ} {p q x y : ℂ}
    (h : IsCut (sphere 0 1) K K' L p q) (hx : x ∈ K) (hx' : x ∉ ({p, q} : Set ℂ)) (hy : y ∈ K')
    (hy' : y ∉ ({p, q} : Set ℂ)) :
    chordSide p q x ≠ 0 ∧ chordSide p q y ≠ 0 ∧
      (0 < chordSide p q x ↔ chordSide p q y < 0) := by
  have hp : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 h.left_mem
  have hq : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 h.right_mem
  have hne := h.left.ne
  have h0 : IsCut (sphere 0 1) (leftRim p q) (leftRim q p) (segment ℝ p q) p q :=
    isCut_leftRim (isArc_segment hne) hp hq (segment_subset_ball_union hp hq hne)
  have which : ∀ {A B : Set ℂ}, IsCut (sphere 0 1) A B L p q →
      A = leftRim p q ∨ A = leftRim q p := by
    intro A B hA
    have hsub : A \ {p, q} ⊆ {z | 0 < chordSide p q z} ∪ {z | chordSide p q z < 0} :=
      fun z hz => (lt_or_gt_of_ne fun h0 =>
        hz.2 (mem_pair_of_chordSide hp hq hne (hA.left_subset hz.1) h0)).symm
    rcases hA.left.isPreconnected_diff.subset_or_subset
      (isOpen_lt continuous_const (continuous_chordSide p q))
      (isOpen_lt (continuous_chordSide p q) continuous_const)
      (disjoint_left.2 fun z (h1 : 0 < chordSide p q z) (h2 : chordSide p q z < 0) => h1.not_gt h2)
      hsub with h' | h'
    · refine Or.inl (hA.left.eq_of_subset h0.left fun z hz => ⟨hA.left_subset hz, ?_⟩)
      by_cases hz' : z ∈ ({p, q} : Set ℂ)
      · rcases hz' with rfl | rfl <;> simp [chordSide_left, chordSide_right]
      · exact le_of_lt (show 0 < chordSide p q z from h' ⟨hz, hz'⟩)
    · refine Or.inr (hA.left.eq_of_subset h0.right fun z hz => ⟨hA.left_subset hz, ?_⟩)
      show 0 ≤ chordSide q p z
      rw [chordSide_swap p q, neg_nonneg]
      by_cases hz' : z ∈ ({p, q} : Set ℂ)
      · rcases hz' with rfl | rfl <;> simp [chordSide_left, chordSide_right]
      · exact le_of_lt (show chordSide p q z < 0 from h' ⟨hz, hz'⟩)
  have hx0 : chordSide p q x ≠ 0 := fun h' =>
    hx' (mem_pair_of_chordSide hp hq hne (h.left_subset hx) h')
  have hy0 : chordSide p q y ≠ 0 := fun h' =>
    hy' (mem_pair_of_chordSide hp hq hne (h.right_subset hy) h')
  refine ⟨hx0, hy0, ?_⟩
  have both : ∀ {a b : ℂ}, ‖a‖ = 1 → ‖b‖ = 1 → a ≠ b → sphere (0 : ℂ) 1 = leftRim a b →
      False := fun {a b} ha hb hab he => by
    obtain ⟨z, hz, hpos⟩ := exists_rim_left hb ha hab.symm
    have h1 : 0 ≤ chordSide a b z := (he ▸ hz : z ∈ leftRim a b).2
    rw [chordSide_swap b a] at h1
    linarith
  rcases which h with hK | hK <;> rcases which h.symm with hK' | hK'
  · exact (both hp hq hne (by rw [← h.union_eq, hK, hK', union_self])).elim
  · have h1 : 0 ≤ chordSide p q x := (hK ▸ hx).2
    have h2 : 0 ≤ chordSide q p y := (hK' ▸ hy).2
    rw [chordSide_swap p q] at h2
    exact iff_of_true (h1.lt_of_ne hx0.symm) (lt_of_le_of_ne (by linarith) hy0)
  · have h1 : 0 ≤ chordSide q p x := (hK ▸ hx).2
    have h2 : 0 ≤ chordSide p q y := (hK' ▸ hy).2
    rw [chordSide_swap p q] at h1
    exact iff_of_false (by linarith) h2.not_gt
  · exact (both hq hp hne.symm (by rw [← h.union_eq, hK, hK', union_self])).elim

/-- Points on one rim arc of a crosscut of the disc are on one side of its chord. -/
theorem chordSide_pos_iff_pos {K K' L : Set ℂ} {p q x y : ℂ}
    (h : IsCut (sphere 0 1) K K' L p q) (hx : x ∈ K) (hx' : x ∉ ({p, q} : Set ℂ)) (hy : y ∈ K)
    (hy' : y ∉ ({p, q} : Set ℂ)) : 0 < chordSide p q x ↔ 0 < chordSide p q y := by
  obtain ⟨z, hz, hz'⟩ := closure_nonempty_iff.1 ⟨p, h.right.left_mem_closure_diff⟩
  exact (chordSide_pos_iff_neg h hx hx' hz hz').2.2.trans
    (chordSide_pos_iff_neg h hy hy' hz hz').2.2.symm

variable {α : Fin 2 → ℝ → ℂ} {P : Set ((Fin 2 × ℝ) × Fin 2 × ℝ)} {s t : ℝ} {J₁ J₂ : Set ℂ}

/-- The two halves of the second of two arcs that cross once. -/
theorem IsUnitArcs.halves_of_pair (h : IsUnitArcs α P) (hP : P = {((0, s), 1, t)})
    (hc : IsCut (sphere 0 1) J₁ J₂ (α 0 '' Icc 0 1) (α 0 0) (α 0 1)) (hJ : α 1 0 ∈ J₁) :
    IsHalf α P J₁ J₂ 0 1 0 t s ∧ α 1 '' Ioo t 1 ⊆ inside (J₂ ∪ α 0 '' Icc 0 1) ∧
      α 1 1 ∈ J₂ := by
  obtain ⟨hs, ht, -, hst⟩ := h.mem ((0, s), 1, t) (by simp [hP])
  dsimp only at hs ht hst
  have hinj : ∀ i, InjOn (α i) (Icc 0 1) := fun i => h.injOn fun p hp => by
    subst hP
    rw [mem_singleton_iff.1 hp]
    intro hi
    subst hi
    simp
  have honly : ∀ y ∈ Icc (0 : ℝ) 1, α 1 y ∈ α 0 '' Icc 0 1 → y = t := by
    rintro y hy ⟨u, hu, he⟩
    rcases h.meet 0 1 u hu y hy he (by simp) with hp | hp <;> simp [hP] at hp
    exact hp.2
  have hH : IsHalf α P J₁ J₂ 0 1 0 t s := ⟨h, hc, hinj 0, hinj 1, by decide, Or.inl rfl, ht, hs,
    hst.symm, fun y hy hm => by
      rw [uIoo_of_lt ht.1] at hy
      exact hy.2.ne (honly y ⟨hy.1.le, hy.2.le.trans ht.2.le⟩ hm), hJ⟩
  obtain ⟨v, w, hvw, hd⟩ := h.cross ((0, s), 1, t) (by simp [hP])
  have hfree : ∀ y ∈ uIoo t 1, α 1 y ∉ α 0 '' Icc 0 1 := fun y hy hm => by
    rw [uIoo_of_lt ht.2] at hy
    exact hy.1.ne' (honly y ⟨ht.1.le.trans hy.1.le, hy.2.le⟩ hm)
  have h₂ := crossing_sides hc (z := α 0 s) (v := v) (f := 0) (y := 1) hst.symm
    (by rw [inside_sphere one_pos, mem_ball_zero_iff]; exact h.norm_lt 0 s hs)
    (mem_image_of_mem _ (Ioo_subset_Icc_self hs))
    (h.eventually_on_line (hinj 0) (Ioo_subset_Icc_self hs) rfl (hvw.mono fun u hu => hu.1))
    hd (hvw.mono fun u hu => hu.2) (by rw [uIoo_of_lt one_pos]; exact ht)
    ((h.continuousOn 1).mono (uIoo_subset_uIcc_self.trans
      (uIcc_subset_Icc (Ioo_subset_Icc_self ht) (by simp))))
    (by rw [uIoo_of_lt ht.2]; exact h.image_Ioo_subset 1 ht.1.le le_rfl) hfree hH.subset_inside
  refine ⟨hH, by rwa [uIoo_of_lt ht.2] at h₂, h.end_mem hc.symm (by decide) (Or.inr rfl)
    (Ioo_subset_Icc_self ht) ht.2.ne' (hinj 1) (fun y hy => hfree y (uIoo_comm t 1 ▸ hy))
    (uIoo_comm t 1 ▸ h₂)⟩

/-- **The sign of a crossing against the ends.**  Of two arcs that cross straight once the second
crosses from right to left exactly if its last end is to the left of the chord of the first, the
ends being read through a homeomorphism of the disc that is a scaling far out. -/
theorem turn_iff_chordSide (h : IsUnitArcs α P) (hP : P = {((0, s), 1, t)}) {v w : ℂ}
    (hvw : IsUnitStraight α ((0, s), 1, t) v w) (hd : (w * conj v).im ≠ 0) {T : ℂ ≃ₜ ℂ}
    {l R : ℝ} (hl : 0 < l) (hTfar : ∀ z : ℂ, R ≤ ‖z‖ → T z = l • z)
    (hT : T '' closedBall 0 1 = closedBall 0 1) :
    (0 < (w * conj v).im ↔ 0 < chordSide (T (α 0 0)) (T (α 0 1)) (T (α 1 1))) ∧
      chordSide (T (α 0 0)) (T (α 0 1)) (T (α 1 1)) ≠ 0 ∧
      (0 < chordSide (T (α 0 0)) (T (α 0 1)) (T (α 1 1)) ↔
        chordSide (T (α 0 0)) (T (α 0 1)) (T (α 1 0)) < 0) := by
  have hinj : ∀ i, InjOn (α i) (Icc 0 1) := fun i => h.injOn fun p hp => by
    subst hP
    rw [mem_singleton_iff.1 hp]
    intro hi
    subst hi
    simp
  obtain ⟨hs, ht, -, hst⟩ := h.mem ((0, s), 1, t) (by simp [hP])
  dsimp only at hs ht hst
  have hTs := image_sphere_of_image_closedBall hT
  have hn : ∀ i, ‖T (α i 0)‖ = 1 ∧ ‖T (α i 1)‖ = 1 := fun i =>
    ⟨mem_sphere_zero_iff_norm.1 (hTs ▸ mem_image_of_mem T
      (mem_sphere_zero_iff_norm.2 (h.norm_ends i).1)),
    mem_sphere_zero_iff_norm.1 (hTs ▸ mem_image_of_mem T
      (mem_sphere_zero_iff_norm.2 (h.norm_ends i).2))⟩
  obtain ⟨J₁, J₂, hc, hJ⟩ : ∃ J₁ J₂, IsCut (sphere 0 1) J₁ J₂ (α 0 '' Icc 0 1) (α 0 0) (α 0 1) ∧
      α 1 0 ∈ J₁ := by
    have hc := h.isCut (hinj 0)
    rcases (hc.union_eq.symm ▸ mem_sphere_zero_iff_norm.2 (h.norm_ends 1).1 :
      α 1 0 ∈ _ ∪ _) with hm | hm
    exacts [⟨_, _, hc, hm⟩, ⟨_, _, hc.symm, hm⟩]
  obtain ⟨hH, hmid, hb₁⟩ := h.halves_of_pair hP hc hJ
  set a₀ := T (α 0 0)
  set a₁ := T (α 0 1)
  set b₀ := T (α 1 0)
  set b₁ := T (α 1 1)
  have ha : a₀ ≠ a₁ := fun he => by
    have := hinj 0 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) (T.injective he)
    norm_num at this
  have hseg : IsArc (segment ℝ a₀ a₁) a₀ a₁ := isArc_segment ha
  have hc' : IsCut (sphere 0 1) (T '' J₁) (T '' J₂) (segment ℝ a₀ a₁) a₀ a₁ :=
    isCut_rim_image hTs hc hseg (by
      rw [inside_sphere one_pos]; exact segment_subset_ball_union (hn 0).1 (hn 0).2 ha)
  have hend : ∀ {u : ℝ}, u = 0 ∨ u = 1 → T (α 1 u) ∉ ({a₀, a₁} : Set ℂ) := by
    rintro u hu (he | he)
    · exact absurd (h.eq_of_end hu (left_mem_Icc.2 zero_le_one) (T.injective he)).1 (by decide)
    · exact absurd (h.eq_of_end hu (right_mem_Icc.2 zero_le_one) (T.injective he)).1 (by decide)
  obtain ⟨hf₀, hf₁, hopp⟩ := chordSide_pos_iff_neg hc' (x := b₀) (y := b₁)
    (mem_image_of_mem T hJ) (hend (Or.inl rfl)) (mem_image_of_mem T hb₁) (hend (Or.inr rfl))
  set f₀ := chordSide a₀ a₁ b₀
  set f₁ := chordSide a₀ a₁ b₁
  have hsign : (0 < f₁ ↔ f₀ < 0) ∧ f₀ - f₁ ≠ 0 := by
    rcases hf₀.lt_or_gt with h0 | h0 <;> rcases hf₁.lt_or_gt with h1 | h1
    · exact absurd (hopp.2 h1) h0.not_gt
    · exact ⟨iff_of_true h1 h0, by linarith⟩
    · exact ⟨iff_of_false h1.not_gt h0.not_gt, by linarith⟩
    · exact absurd (hopp.1 h0) h1.not_gt
  refine ⟨?_, hf₁, hsign.1⟩
  -- the chords
  set t₀ := f₀ / (f₀ - f₁) with ht₀
  have ht₀' : t₀ ∈ Ioo (0 : ℝ) 1 := by
    rcases hf₀.lt_or_gt with h0 | h0
    · have h1 : 0 < f₁ := hsign.1.2 h0
      exact ⟨div_pos_of_neg_of_neg h0 (by linarith),
        (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩
    · have h1 : f₁ < 0 := hopp.1 h0
      exact ⟨div_pos h0 (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  set z := (1 - t₀) • b₀ + t₀ • b₁
  have hz0 : chordSide a₀ a₁ z = 0 := by
    rw [chordSide_combination a₀ a₁ b₀ b₁ (by ring), ht₀]
    field_simp [hsign.2]
    ring
  have hb : b₀ ≠ b₁ := fun he => hsign.2 (by simp only [f₀, f₁, he, sub_self])
  have hzball : z ∈ ball (0 : ℂ) 1 := openSegment_subset_ball_of_ne
    (mem_closedBall_zero_iff.2 (hn 1).1.le) (mem_closedBall_zero_iff.2 (hn 1).2.le) hb
    ⟨1 - t₀, t₀, by linarith [ht₀'.2], ht₀'.1, by ring, rfl⟩
  obtain ⟨s₀, hs₀, hzs⟩ : ∃ s₀ ∈ Ioo (0 : ℝ) 1, z = (1 - s₀) • a₀ + s₀ • a₁ := by
    have hint : interior (closedBall (0 : ℂ) 1) = ball 0 1 := interior_closedBall _ one_ne_zero
    rcases mem_pair_of_chordSide_eq_zero (convex_closedBall (0 : ℂ) 1) ha
      (by simpa [hint] using (hn 0).1.ge) (by simpa [hint] using (hn 0).2.ge)
      (hint.symm ▸ openSegment_subset_ball_of_ne (mem_closedBall_zero_iff.2 (hn 0).1.le)
        (mem_closedBall_zero_iff.2 (hn 0).2.le) ha)
      (ball_subset_closedBall hzball) hz0 with ⟨u, u', hu, hu', huu, he⟩ | he
    · exact ⟨u', ⟨hu', by linarith⟩, by rw [← he, show 1 - u' = u by linarith]⟩
    · exfalso
      rcases he with he | he <;> rw [he, mem_ball_zero_iff] at hzball
      exacts [hzball.ne (hn 0).1, hzball.ne (hn 0).2]
  set β : Fin 2 → ℝ → ℂ := ![fun u => a₀ + u • (a₁ - a₀), fun u => b₀ + u • (b₁ - b₀)]
  have hline : ∀ (x y : ℂ) (u : ℝ), x + u • (y - x) = (1 - u) • x + u • y := fun x y u => by
    rw [smul_sub, sub_smul, one_smul]
    abel
  have hinline : ∀ (x y : ℂ) (u : ℝ), u ∈ Ioo (0 : ℝ) 1 → ‖x‖ = 1 → ‖y‖ = 1 → x ≠ y →
      ‖x + u • (y - x)‖ < 1 := fun x y u hu hx hy hxy => by
    rw [hline, ← mem_ball_zero_iff]
    exact openSegment_subset_ball_of_ne (mem_closedBall_zero_iff.2 hx.le)
      (mem_closedBall_zero_iff.2 hy.le) hxy ⟨1 - u, u, by linarith [hu.2], hu.1, by ring, rfl⟩
  have hdir : ((b₁ - b₀) * conj (a₁ - a₀)).im = f₁ - f₀ := by
    simp only [f₀, f₁, chordSide, ← Complex.sub_im, ← sub_mul, sub_sub_sub_cancel_right]
  have hβcross : ∀ u v : ℝ, β 0 u = β 1 v → u = s₀ ∧ v = t₀ := by
    intro u v he
    simp only [β, Matrix.cons_val_zero, Matrix.cons_val_one, hline] at he
    have hv : v = t₀ := by
      have h1 : chordSide a₀ a₁ ((1 - v) • b₀ + v • b₁) = 0 := by
        rw [← he, chordSide_combination a₀ a₁ a₀ a₁ (by ring), chordSide_left, chordSide_right]
        ring
      rw [chordSide_combination a₀ a₁ b₀ b₁ (by ring)] at h1
      rw [ht₀, eq_div_iff hsign.2]
      linarith [show (1 - v) * f₀ + v * f₁ = 0 from h1]
    refine ⟨?_, hv⟩
    subst hv
    have h2 : (u - s₀) • (a₁ - a₀) = 0 := by
      have : (1 - u) • a₀ + u • a₁ = (1 - s₀) • a₀ + s₀ • a₁ := he.trans hzs
      rw [← hline, ← hline] at this
      rw [sub_smul, sub_eq_zero]
      exact add_left_cancel this
    rcases smul_eq_zero.1 h2 with h3 | h3
    exacts [sub_eq_zero.1 h3, absurd (sub_eq_zero.1 h3).symm ha]
  have h' : IsUnitArcs β {((0, s₀), 1, t₀)} := by
    refine ⟨fun i => ?_, fun i => ?_, fun i u hu => ?_, fun i j u hu v hv he hne => ?_,
      fun p hp => ?_, fun p hp => ?_⟩
    · fin_cases i
      · exact (by fun_prop : Continuous fun u : ℝ => a₀ + u • (a₁ - a₀)).continuousOn
      · exact (by fun_prop : Continuous fun u : ℝ => b₀ + u • (b₁ - b₀)).continuousOn
    · fin_cases i <;> simp [β, (hn 0).1, (hn 0).2, (hn 1).1, (hn 1).2, a₀, a₁, b₀, b₁]
    · fin_cases i
      · exact hinline _ _ u hu (hn 0).1 (hn 0).2 ha
      · exact hinline _ _ u hu (hn 1).1 (hn 1).2 hb
    · fin_cases i <;> fin_cases j
      · refine absurd (smul_left_injective ℝ (sub_ne_zero.2 ha.symm) ?_) fun e =>
          hne (congrArg (Prod.mk _) e)
        exact add_left_cancel he
      · obtain ⟨rfl, rfl⟩ := hβcross u v he
        exact Or.inl rfl
      · obtain ⟨rfl, rfl⟩ := hβcross v u he.symm
        exact Or.inr rfl
      · refine absurd (smul_left_injective ℝ (sub_ne_zero.2 hb.symm) ?_) fun e =>
          hne (congrArg (Prod.mk _) e)
        exact add_left_cancel he
    · rw [mem_singleton_iff.1 hp]
      refine ⟨hs₀, ht₀', by simp, ?_⟩
      show a₀ + s₀ • (a₁ - a₀) = b₀ + t₀ • (b₁ - b₀)
      rw [hline, hline, ← hzs]
    · rw [mem_singleton_iff.1 hp]
      refine ⟨a₁ - a₀, b₁ - b₀, Eventually.of_forall fun u => ?_, ?_⟩
      · constructor <;>
          simp only [β, Matrix.cons_val_zero, Matrix.cons_val_one, add_smul, add_assoc]
      · rw [hdir]
        exact fun he => hsign.2 (by linarith)
  -- the two systems are carried onto one another
  have hends : ∀ i, T (α i 0) = β i 0 ∧ T (α i 1) = β i 1 := by
    intro i
    fin_cases i <;> simp [β, a₀, a₁, b₀, b₁]
  obtain ⟨π₀, hπ₀, hv₀⟩ := exists_reparam (ι := Unit) (p := fun _ => s) (q := fun _ => s₀)
    (fun _ => hs) (fun _ => hs₀) (fun _ _ hlt => absurd hlt (lt_irrefl s)) (fun _ _ _ => rfl)
  obtain ⟨π₁, hπ₁, hv₁⟩ := exists_reparam (ι := Unit) (p := fun _ => t) (q := fun _ => t₀)
    (fun _ => ht) (fun _ => ht₀') (fun _ _ hlt => absurd hlt (lt_irrefl t)) (fun _ _ _ => rfl)
  have hπs : π₀ s = s₀ := hv₀ ()
  have hπt : π₁ t = t₀ := hv₁ ()
  set π : Fin 2 → ℝ → ℝ := ![π₀, π₁]
  obtain ⟨F, hFc, hFi, hFs, hF⟩ := exists_skeletonMap (π := π) h h' hT hends
    (Fin.forall_fin_two.2 ⟨hπ₀, hπ₁⟩) (by rw [hP, image_singleton]; simp [π, hπs, hπt])
  have hc'' : IsCut (sphere 0 1) (T '' J₁) (T '' J₂) (β 0 '' Icc 0 1) (β 0 0) (β 0 1) := by
    have he : β 0 '' Icc (0 : ℝ) 1 = segment ℝ a₀ a₁ := by
      rw [segment_eq_image']
      rfl
    rw [he, ← (hends 0).1, ← (hends 0).2]
    exact hc'
  obtain ⟨hK, hmid', -⟩ := h'.halves_of_pair rfl hc'' ((hends 1).1 ▸ mem_image_of_mem T hJ)
  set W : Set ℂ := sphere 0 1 ∪ ⋃ i, α i '' Icc 0 1
  have hW : ∀ i, α i '' Icc 0 1 ⊆ W := fun i =>
    subset_union_of_subset_right (subset_iUnion (fun j => α j '' Icc 0 1) i) _
  have hA : F '' (α 0 '' Icc 0 1) = β 0 '' Icc 0 1 := by
    rw [image_piece hπ₀.1 hπ₀.2.1 (hF 0) le_rfl zero_le_one le_rfl, hπ₀.2.2.1, hπ₀.2.2.2]
  have hcon : α 1 t ∈ α 0 '' Icc 0 1 := hst ▸ mem_image_of_mem _ (Ioo_subset_Icc_self hs)
  have ht01 := Ioo_subset_Icc_self ht
  have harc₂ := isArc_image_uIcc (h.continuousOn 1) (hinj 1) ht01 (right_mem_Icc.2 zero_le_one)
    ht.2.ne
  have fam₁ : IsPieceFamily F W (J₁ ∪ α 0 '' Icc 0 1) (T '' J₁ ∪ β 0 '' Icc 0 1) Finset.univ
      (fun _ : Unit => α 1 '' uIcc 0 t) (fun _ => α 1 0) (fun _ => α 0 s) := by
    refine ⟨fun _ _ => hH.isArc.1,
      fun _ _ => (image_mono (uIcc_subset_Icc (by simp) ht01)).trans (hW 1),
      fun _ _ => ⟨Or.inl hJ, Or.inr (mem_image_of_mem _ (Ioo_subset_Icc_self hs))⟩,
      fun _ _ => hH.isArc.2.subset.trans hH.subset_inside, fun _ _ => ?_,
      fun i _ j _ hne => absurd (Subsingleton.elim i j) hne⟩
    rw [hH.isArc.2]
    refine (image_piece_uIcc hπ₁.1 hπ₁.2.1 (hF 1) (by simp) ht01).2.trans ?_
    rw [hπ₁.2.2.1, hπt]
    exact hK.subset_inside
  have fam₂ : IsPieceFamily F W (J₂ ∪ α 0 '' Icc 0 1) (T '' J₂ ∪ β 0 '' Icc 0 1) Finset.univ
      (fun _ : Unit => α 1 '' uIcc t 1) (fun _ => α 1 t) (fun _ => α 1 1) := by
    refine ⟨fun _ _ => harc₂.1,
      fun _ _ => (image_mono (uIcc_subset_Icc ht01 (by simp))).trans (hW 1),
      fun _ _ => ⟨Or.inr hcon, Or.inl hb₁⟩, fun _ _ => ?_, fun _ _ => ?_,
      fun i _ j _ hne => absurd (Subsingleton.elim i j) hne⟩
    · rw [harc₂.2, uIoo_of_lt ht.2]
      exact hmid
    · rw [harc₂.2]
      refine (image_piece_uIcc hπ₁.1 hπ₁.2.1 (hF 1) ht01 (by simp)).2.trans ?_
      rw [hπt, hπ₁.2.2.2, uIoo_of_lt ht₀'.2]
      exact hmid'
  have hJi : ∀ K ⊆ sphere (0 : ℂ) 1, F '' K = T '' K := fun K hK => (hFs.mono hK).image_eq
  obtain ⟨H₁, h₁c, h₁i, h₁m, h₁J, h₁K⟩ := fam₁.exists_homeomorph_cell hc.isJordanCurve_left
    hc''.isJordanCurve_left hFc hFi
    (union_subset (hc.left_subset.trans subset_union_left) (hW 0))
    (by rw [image_union, hA, hJi _ hc.left_subset])
  obtain ⟨H₂, h₂c, h₂i, h₂m, h₂J, h₂K⟩ := fam₂.exists_homeomorph_cell hc.isJordanCurve_right
    hc''.isJordanCurve_right hFc hFi
    (union_subset (hc.right_subset.trans subset_union_left) (hW 0))
    (by rw [image_union, hA, hJi _ hc.right_subset])
  obtain ⟨H, hHc, hHi, hHm, he₁, he₂⟩ := exists_glue_cells hc hc'' hA h₁c h₁i h₁m
    (h₁J.mono subset_union_right) h₂c h₂i h₂m (h₂J.mono subset_union_right)
  obtain ⟨G, hG, hGH⟩ := exists_homeomorph_after hT hHc hHi hHm fun x hx => by
    rw [← hFs hx]
    rw [← hc.union_eq] at hx
    rcases hx with hx | hx
    · exact (he₁ (Or.inr (Or.inl hx))).trans (h₁J (Or.inl hx))
    · exact (he₂ (Or.inr (Or.inl hx))).trans (h₂J (Or.inl hx))
  have hG₀ : ∀ u ∈ Icc (0 : ℝ) 1, (T.trans G) (α 0 u) = a₀ + π₀ u • (a₁ - a₀) := by
    intro u hu
    have hm := mem_image_of_mem (α 0) hu
    refine (hGH (mem_closedBall_zero_iff.2 (h.norm_le 0 hu))).trans ?_
    rw [he₁ (Or.inr (Or.inr hm)), h₁J (Or.inr hm), hF 0 u hu]
    simp [β, π]
  have hG₁ : ∀ u ∈ Icc (0 : ℝ) 1, (T.trans G) (α 1 u) = b₀ + π₁ u • (b₁ - b₀) := by
    intro u hu
    refine (hGH (mem_closedBall_zero_iff.2 (h.norm_le 1 hu))).trans ?_
    have hval : F (α 1 u) = b₀ + π₁ u • (b₁ - b₀) := by rw [hF 1 u hu]; simp [β, π]
    rcases le_total u t with hle | hle
    · have hm : α 1 u ∈ α 1 '' uIcc 0 t :=
        mem_image_of_mem _ (by rw [uIcc_of_le ht.1.le]; exact ⟨hu.1, hle⟩)
      rw [he₁ (fam₁.subset_cell (i := ()) (Finset.mem_univ _) hm),
        h₁K () (Finset.mem_univ _) hm, hval]
    · have hm : α 1 u ∈ α 1 '' uIcc t 1 :=
        mem_image_of_mem _ (by rw [uIcc_of_le ht.2.le]; exact ⟨hle, hu.2⟩)
      rw [he₂ (fam₂.subset_cell (i := ()) (Finset.mem_univ _) hm),
        h₂K () (Finset.mem_univ _) hm, hval]
  -- far out the homeomorphism is the scaling
  have hfar : ∀ x : ℂ, max R (max 2 (2 / l)) ≤ ‖x‖ → (T.trans G) x = l • x := fun x hx => by
    have hxR : R ≤ ‖x‖ := (le_max_left _ _).trans hx
    have hxl : 2 ≤ l * ‖x‖ := by
      have := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
      rwa [div_le_iff₀ hl, mul_comm] at this
    rw [Homeomorph.trans_apply, hTfar x hxR]
    refine hG _ ?_
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hl.le]
    linarith
  obtain ⟨ψ, hψ⟩ := exists_planeIsotopy_of_scaling hl hfar
  have key := det2_pos_iff_of_isotopy
    (g := (Complex.equivRealProdCLM.toHomeomorph.symm.trans (T.trans G)).trans
      Complex.equivRealProdCLM.toHomeomorph) ψ hψ
    (p := Complex.equivRealProdCLM (α 0 s)) (U := Complex.equivRealProdCLM v)
    (V := Complex.equivRealProdCLM w) (U' := Complex.equivRealProdCLM (a₁ - a₀))
    (V' := Complex.equivRealProdCLM (b₁ - b₀))
  have hdet : ∀ x y : ℂ, GlFoam.det2 (Complex.equivRealProdCLM x) (Complex.equivRealProdCLM y) =
      (y * conj x).im := fun x y => by
    simp [GlFoam.det2, Complex.mul_im]
    ring
  simp only [hdet, hdir] at key
  rw [key hd (fun he => hsign.2 (by linarith))
    (carriesLine_of_param hs (hvw.mono fun u hu => hu.1) hπ₀.1 hπ₀.2.1 hG₀)
    (hst ▸ carriesLine_of_param ht (hvw.mono fun u hu => hu.2) hπ₁.1 hπ₁.2.1 hG₁)]
  constructor
  · intro hpos
    rcases hf₁.lt_or_gt with h1 | h1
    · linarith [hopp.2 h1]
    · exact h1
  · intro h1
    linarith [hsign.1.1 h1]

/-- A crossing in the chart of the unit disc, with its sign. -/
theorem IsArcs.exists_unitStraight {a : ℕ} {c : ℝ × ℝ} {r : ℝ} {γ : Fin a → ℝ → ℝ × ℝ}
    {P : Set ((Fin a × ℝ) × Fin a × ℝ)} (h : IsArcs c r γ P) {p : (Fin a × ℝ) × Fin a × ℝ}
    (hp : p ∈ P) :
    ∃ v w, IsUnitStraight (fun i u => unitChart c h.pos (γ i u)) p v w ∧ (w * conj v).im ≠ 0 ∧
      (IsLeftTurn γ p ↔ 0 < (w * conj v).im) := by
  obtain ⟨v, w, ⟨δ, hδ, hvw⟩, hd⟩ := h.cross p hp
  refine ⟨unitVelocity r v, unitVelocity r w, ?_, ?_, ?_⟩
  · filter_upwards [closedBall_mem_nhds (0 : ℝ) hδ] with u hu
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hu
    exact ⟨by rw [(hvw u hu).1, unitChart_add_smul], by rw [(hvw u hu).2, unitChart_add_smul]⟩
  · rw [im_unitVelocity]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero h.pos.ne')) hd
  · rw [im_unitVelocity, mul_pos_iff_of_pos_left (pow_pos (inv_pos.2 h.pos) 2)]
    refine ⟨?_, fun hpos => ⟨v, w, ⟨δ, hδ, hvw⟩, hpos⟩⟩
    rintro ⟨v', w', ⟨δ', hδ', hvw'⟩, hpos⟩
    have hε : 0 < min δ δ' := lt_min hδ hδ'
    have hu : |min δ δ'| ≤ δ ∧ |min δ δ'| ≤ δ' := by
      rw [abs_of_pos hε]; exact ⟨min_le_left _ _, min_le_right _ _⟩
    obtain ⟨e₁, e₂⟩ := hvw _ hu.1
    obtain ⟨f₁, f₂⟩ := hvw' _ hu.2
    rwa [smul_right_injective (ℝ × ℝ) hε.ne' (add_left_cancel (e₁.symm.trans f₁)),
      smul_right_injective (ℝ × ℝ) hε.ne' (add_left_cancel (e₂.symm.trans f₂))]

end FloerLinks.MovePlacement

end
