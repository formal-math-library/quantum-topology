/-
The two maps of a double torus to the circle and the curves of the lower torus.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.LabelCrossing
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Laws

/-!
# The first map of a double torus crosses the second

The first of the two maps of a double torus to the circle which belong to the lower torus is one off
a band around a closed curve, on which the second one has degree one.  The Dehn twist along this
curve divides the second map by the first one.

## Main results

* `FurtherProofs.PropertyP.IsDoubleTorus.symm`: the two tori are exchanged.
* `FurtherProofs.PropertyP.IsTorusLabel.exists_twist`
* `FurtherProofs.PropertyP.IsTorusLabel.isCrossing`
-/

open scoped ContDiff Manifold Topology
open Set Function Real

noncomputable section

namespace FurtherProofs.PropertyP

section Turns

/-- The turn as a step. -/
theorem turns_eq_smoothTransition {y : ℝ} (hy : y ∈ Icc (1 / 8) (7 / 8)) :
    turns y = smoothTransition (4 * y - 3 / 2) := by
  rw [turns_eq (q := 1) (by push_cast; linarith [hy.1]) (by push_cast; linarith [hy.2])]
  norm_num
  congr 1
  ring

/-- A number is near a whole number, or in the middle of an interval. -/
theorem fract_mem_or_abs_sub_le (c y : ℝ) :
    Int.fract y ∈ Ioo c (1 - c) ∨ ∃ m : ℤ, |y - m| ≤ c := by
  have h1 := Int.fract_nonneg y
  have h2 := Int.fract_lt_one y
  rcases le_or_gt (Int.fract y) c with h3 | h3
  · exact Or.inr ⟨⌊y⌋, by rwa [Int.self_sub_floor, abs_of_nonneg h1]⟩
  rcases le_or_gt (1 - c) (Int.fract y) with h4 | h4
  · refine Or.inr ⟨⌊y⌋ + 1, ?_⟩
    rw [Int.cast_add, Int.cast_one, ← sub_sub, Int.self_sub_floor, abs_sub_comm, abs_of_pos] <;>
    linarith
  · exact Or.inl ⟨h3, h4⟩

/-- The turn is a whole number, or it is regular. -/
theorem abs_sub_le_or_hasDerivAt_turns (y : ℝ) : (∃ m : ℤ, |y - m| ≤ 3 / 8) ∨
    (∃ m : ℤ, turns y - m ∈ Ioo 0 1) ∧ ∃ d ≠ 0, HasDerivAt turns d y := by
  refine (fract_mem_or_abs_sub_le (3 / 8) y).symm.imp_right fun ⟨h4, h5⟩ => ?_
  have h3 : y = Int.fract y + ⌊y⌋ := (Int.fract_add_floor y).symm
  have h6 : 0 < 4 * Int.fract y - 3 / 2 := by linarith
  have h7 : 4 * Int.fract y - 3 / 2 < 1 := by linarith
  refine ⟨⟨⌊y⌋, ?_⟩, 4 * deriv smoothTransition (4 * Int.fract y - 3 / 2),
    mul_ne_zero (by norm_num) (deriv_smoothTransition_pos h6 h7).ne', ?_⟩
  · have h8 : turns y = turns (Int.fract y) + ⌊y⌋ := by rw [← turns_add_int, Int.fract_add_floor]
    rw [h8, add_sub_cancel_right, turns_eq_smoothTransition ⟨by linarith, by linarith⟩]
    exact ⟨smoothTransition.pos_of_pos h6, smoothTransition.lt_one_of_lt_one h7⟩
  · have h8 : turns =ᶠ[𝓝 y] fun x => smoothTransition (4 * (x - ⌊y⌋) - 3 / 2) + ⌊y⌋ := by
      have h9 : Ioo (⌊y⌋ + 1 / 8 : ℝ) (⌊y⌋ + 7 / 8) ∈ 𝓝 y :=
        Ioo_mem_nhds (by linarith) (by linarith)
      filter_upwards [h9] with x hx
      rw [← turns_eq_smoothTransition ⟨by linarith [hx.1], by linarith [hx.2]⟩, ← turns_add_int,
        sub_add_cancel]
    have h9 : HasDerivAt (fun x : ℝ => 4 * (x - ⌊y⌋) - 3 / 2) 4 y := by
      simpa using (((hasDerivAt_id y).sub_const (⌊y⌋ : ℝ)).const_mul 4).sub_const (3 / 2)
    have h10 := ((smoothTransition.contDiff (n := 1)).differentiable (by simp)
      (4 * (y - ⌊y⌋) - 3 / 2)).hasDerivAt.comp y h9
    rw [Int.self_sub_floor, mul_comm] at h10
    exact (h10.add_const _).congr_of_eventuallyEq h8

theorem exp_turns_eq_one {y : ℝ} {m : ℤ} (h : |y - m| ≤ 3 / 8) :
    Circle.exp (2 * π * turns y) = 1 := by
  have h1 := turns_add_int (y - m) m
  rw [sub_add_cancel, turns_eq_zero h, zero_add] at h1
  rw [h1, Circle.exp_two_pi_mul_int]

/-- A turn is a whole number about the integers only. -/
theorem exp_turns_eq_one_iff {y : ℝ} :
    Circle.exp (2 * π * turns y) = 1 ↔ ∃ m : ℤ, |y - m| ≤ 3 / 8 := by
  refine ⟨fun h => (abs_sub_le_or_hasDerivAt_turns y).resolve_right fun ⟨⟨m, h0, h1⟩, _⟩ => ?_,
    fun ⟨m, h⟩ => exp_turns_eq_one h⟩
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (h.trans Circle.exp_zero.symm)
  have h2 : turns y = n := by
    have h3 : 2 * π * turns y = 2 * π * n := by linarith
    exact mul_left_cancel₀ (by positivity) h3
  rw [h2] at h0 h1
  have h3 : 0 < n - m := by exact_mod_cast h0
  have h4 : n - m < 1 := by exact_mod_cast h1
  omega

end Turns

section Symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {R : Type*} [TopologicalSpace R] [ChartedSpace H R]
  {up low : ℂ → R} {α : Fin 2 → R → Circle}

/-- The two tori may be exchanged. -/
theorem IsDoubleTorus.symm (h : IsDoubleTorus I up low) : IsDoubleTorus I low up where
  isHoledTorus_up := h.isHoledTorus_low
  isHoledTorus_low := h.isHoledTorus_up
  eq_iff z z' hz hz' := by
    rw [eq_comm, h.eq_iff z' z hz' hz]
    constructor <;> rintro ⟨w, hw, m, n, m', n', h1, h2⟩ <;>
      exact ⟨ringInversion w, ringInversion_mem hw, m', n', m, n, by
        simpa only [ringInversion_ringInversion hw] using h2, by
          simpa only [ringInversion_ringInversion hw] using h1⟩
  exists_eq x := (h.exists_eq x).imp fun _ hz => hz.imp_right Or.symm

/-- **A twist of the lower torus** divides the second map by the first one, up to a square. -/
theorem IsTorusLabel.exists_twist (hα : IsTorusLabel I up low α) (h : IsDoubleTorus I up low) :
    ∃ (Φ : R ≃ₘ^∞⟮I, I⟯ R) (θ : R → ℝ), (∀ z ∈ widePlane, Φ (up z) = up z) ∧ Continuous θ ∧
      ∀ x, α 0 (Φ.symm x) = α 0 x ∧
        α 1 (Φ.symm x) = Circle.exp (2 * π * θ x) * (α 1 x * (α 0 x)⁻¹) := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := h.exists_lowerTwist (p := 1) (q := 0) (by simp) (by simp)
  set T := planeTwist 1 0 (-1) with hT
  have hT1 : ∀ z ∈ holedPlane, T z ∈ holedPlane := fun z hz =>
    planeTwist_mem (by simp) (by simp) _ hz
  have hT2 : ∀ z ∈ holedPlane, Φ.symm (low z) = low (T z) := fun z hz => Φ.injective <|
    (Φ.apply_symm_apply _).trans ((congrArg low (planeTwist_neg 1 0 (-1) z).symm).trans
      (hΦ' _ (hT1 z hz)).symm)
  have hTr : ∀ z, (T z).re = z.re := fun z => by simp [hT, planeTwist]
  let G : ℂ → ℝ := fun z => turns (T z).im - turns z.im + turns z.re
  have hG : ContDiff ℝ ∞ G := ((contDiff_turns.comp (Complex.imCLM.contDiff.comp
    (contDiff_planeTwist 1 0 (-1)))).sub (contDiff_turns.comp Complex.imCLM.contDiff)).add
      (contDiff_turns.comp Complex.reCLM.contDiff)
  obtain ⟨θ, hθ, h1, h2⟩ := h.exists_map (K := 𝓘(ℝ, ℝ)) (F := fun _ => (0 : ℝ)) contMDiffOn_const
    (fun _ _ _ _ => rfl) hG.contMDiff.contMDiffOn (fun z _ m n => by
      simp only [G, hT, planeTwist_add, Complex.add_re, Complex.add_im, turns_add_int]
      push_cast
      ring) fun w hw hw' => by
      have h1 : turns (ringInversion w).re = 0 := turns_ringInversion hw hw' 0
      have h2 : turns (ringInversion w).im = 0 := turns_ringInversion hw hw' 1
      simp only [G, hT, planeTwist_eq_self (p := 1) (q := 0) (by simp) (by simp) _
        (abs_add_abs_ringInversion_le hw'), h1, h2, sub_self, add_zero]
  refine ⟨Φ, θ, hΦ, hθ.continuous, fun x => ?_⟩
  obtain ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ := h.exists_eq_or x
  · have h3 : Φ.symm (up z) = up z := Φ.injective ((Φ.apply_symm_apply _).trans (hΦ z hz).symm)
    rw [h3, h1 z hz, hα.apply_up 0 z hz, hα.apply_up 1 z hz]
    simp
  · rw [hT2 z hz, h2 z hz]
    simp only [G, hα.apply_low _ _ hz, hα.apply_low _ _ (hT1 z hz), ← Circle.exp_neg,
      ← Circle.exp_add, Matrix.cons_val_zero, Matrix.cons_val_one, hTr, true_and]
    congr 1
    ring

end Symm

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {up low : ℂ → S} {α : Fin 2 → S → Circle}

/-- The points where the first map is one. -/
theorem IsTorusLabel.isConnected (hα : IsTorusLabel (𝓡 2) up low α)
    (h : IsDoubleTorus (𝓡 2) up low) : IsConnected {x | α 0 x = 1} := by
  have hl := h.isHoledTorus_low
  have hu := h.isHoledTorus_up
  let U : Set ℂ := {z | z.re ∈ Ioo (1 / 5) (1 - 1 / 5)} ∪ {z | z.im ∈ Ioo (1 / 5) (1 - 1 / 5)}
  let L : Set ℂ := {z | z.re ∈ Ioc (1 / 8) (3 / 8)} ∪ ({z | z.re ∈ Icc (-(3 / 8)) (3 / 8)} ∩
    {z | z.im ∈ Ioo (1 / 8) (1 - 1 / 8)}) ∪ {z | z.re ∈ Ico (-(3 / 8)) (-(1 / 8))}
  have hre : ∀ {s : Set ℝ}, Convex ℝ s → Convex ℝ {z : ℂ | z.re ∈ s} := fun h =>
    h.linear_preimage Complex.reLm
  have him : ∀ {s : Set ℝ}, Convex ℝ s → Convex ℝ {z : ℂ | z.im ∈ s} := fun h =>
    h.linear_preimage Complex.imLm
  have hU : IsPreconnected U := by
    refine (hre (convex_Ioo _ _)).isPreconnected.union ⟨1 / 2, 1 / 2⟩ ?_ ?_
      (him (convex_Ioo _ _)).isPreconnected <;>
    constructor <;> norm_num
  have hL : IsPreconnected L := by
    refine ((hre (convex_Ioc _ _)).isPreconnected.union ⟨1 / 4, 1 / 2⟩ ?_ ?_
      ((hre (convex_Icc _ _)).inter (him (convex_Ioo _ _))).isPreconnected).union
        ⟨-(1 / 4), 1 / 2⟩ (Or.inr ?_) ?_ (hre (convex_Ico _ _)).isPreconnected
    · constructor <;> norm_num
    · refine ⟨?_, ?_⟩ <;> constructor <;> norm_num
    · refine ⟨?_, ?_⟩ <;> constructor <;> norm_num
    · constructor <;> norm_num
  have hUw : U ⊆ widePlane := fun z hz m n => hz.imp
    (fun h => lt_abs_sub_intCast_of_lt h.1 h.2 m) fun h => lt_abs_sub_intCast_of_lt h.1 h.2 n
  have hLh : L ⊆ holedPlane := fun z hz m n => by
    rcases hz with (h | h) | h
    · exact Or.inl (lt_abs_sub_intCast ⟨h.1, by linarith [h.2]⟩ m)
    · exact Or.inr (lt_abs_sub_intCast_of_lt h.2.1 h.2.2 n)
    · have h1 := lt_abs_sub_intCast (r := -z.re) ⟨by linarith [h.2], by linarith [h.1]⟩ (-m)
      rw [Int.cast_neg, neg_sub_neg, abs_sub_comm] at h1
      exact Or.inl h1
  have hLa : ∀ z ∈ L, |z.re - (0 : ℤ)| ≤ 3 / 8 := fun z hz => by
    rw [Int.cast_zero, sub_zero, abs_le]
    rcases hz with (h | h) | h
    · exact ⟨by linarith [h.1], h.2⟩
    · exact h.1
    · exact ⟨h.1, by linarith [h.2]⟩
  have h1 : {x | α 0 x = 1} = up '' U ∪ low '' L := by
    refine Subset.antisymm (fun x hx => ?_) (union_subset ?_ ?_)
    · obtain ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ := h.exists_eq_or x
      · refine Or.inl ⟨z + ⟨(-⌊z.re⌋ : ℤ), (-⌊z.im⌋ : ℤ)⟩, ?_, hu.add_eq (widePlane_subset hz) _ _⟩
        rcases fract_mem_or_abs_sub_le (1 / 5) z.re with h1 | ⟨m, hm⟩
        · exact Or.inl (by simpa [← sub_eq_add_neg] using h1)
        rcases fract_mem_or_abs_sub_le (1 / 5) z.im with h1 | ⟨n, hn⟩
        · exact Or.inr (by simpa [← sub_eq_add_neg] using h1)
        · exact ((hz m n).elim hm.not_gt hn.not_gt).elim
      · obtain ⟨m, hm⟩ := exp_turns_eq_one_iff.1 ((hα.apply_low 0 z hz).symm.trans hx)
        refine Or.inr ⟨z + ⟨(-m : ℤ), (-⌊z.im⌋ : ℤ)⟩, ?_, hl.add_eq hz _ _⟩
        have h1 := abs_le.1 hm
        rcases fract_mem_or_abs_sub_le (1 / 8) z.im with h2 | ⟨n, hn⟩
        · exact Or.inl (Or.inr ⟨by simpa [← sub_eq_add_neg] using h1,
            by simpa [← sub_eq_add_neg] using h2⟩)
        rcases lt_abs.1 ((hz m n).resolve_right hn.not_gt) with h2 | h2
        · exact Or.inl (Or.inl (by simpa [← sub_eq_add_neg] using And.intro h2 h1.2))
        · exact Or.inr (by simpa [← sub_eq_add_neg] using And.intro h1.1 (lt_neg_of_lt_neg h2))
    · rintro _ ⟨z, hz, rfl⟩
      exact hα.apply_up 0 z (hUw hz)
    · rintro _ ⟨z, hz, rfl⟩
      exact (hα.apply_low 0 z (hLh hz)).trans (exp_turns_eq_one (hLa z hz))
  have h2 : up (1 / 4) = low (1 / 4) := by
    have h3 : (1 / 4 : ℂ) ∈ gluingRing := by constructor <;> norm_num [Complex.normSq_apply]
    rw [h.up_eq h3, ringInversion]
    norm_num [Complex.normSq_apply]
  have h3 : (1 / 4 : ℂ) ∈ U := Or.inl (by constructor <;> norm_num)
  have h4 : (1 / 4 : ℂ) ∈ L := Or.inl (Or.inl (by constructor <;> norm_num))
  rw [h1]
  exact ⟨⟨up (1 / 4), Or.inl ⟨_, h3, rfl⟩⟩, (hU.image _ (hu.continuousOn.mono
    (hUw.trans widePlane_subset))).union (up (1 / 4)) ⟨_, h3, rfl⟩ ⟨_, h4, h2.symm⟩
      (hL.image _ (hl.continuousOn.mono hLh))⟩

/-- **The first map crosses the second.** -/
theorem IsTorusLabel.isCrossing (hα : IsTorusLabel (𝓡 2) up low α)
    (h : IsDoubleTorus (𝓡 2) up low) :
    IsCrossing (fun x => (α 0 x : ℂ)) fun x => (α 1 x : ℂ) := by
  have := Fact.mk Complex.finrank_real_complex
  have hl := h.isHoledTorus_low
  have hu := h.isHoledTorus_up
  have hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x => (α 0 x : ℂ) :=
    contMDiff_coe_sphere.comp (hα.contMDiff 0)
  have hdeg : ∀ {γ : S → Circle} {c : ℝ → S}, (∀ t, γ (c t) = Circle.exp (2 * π * turns t)) →
      HasDegree (fun x => (γ x : ℂ)) c 1 := fun hγ => by
    refine ⟨turns, contDiff_turns.continuous, fun t => by simpa using turns_add_int t 1, fun t =>
      (congrArg Subtype.val (hγ t)).trans ((Circle.coe_exp _).trans ?_)⟩
    push_cast
    rfl
  have hneg : ∀ x, (α 0 x : ℂ) = -1 ↔ α 0 x = -1 := fun x => by
    rw [← Circle.coe_inj]
    rfl
  have hz : ∀ t : ℝ, (⟨1 / 2, t⟩ : ℂ) ∈ holedPlane := fun t m n =>
    Or.inl (lt_abs_sub_intCast (by norm_num) m)
  have hz' : ∀ t : ℝ, (⟨t, 1 / 2⟩ : ℂ) ∈ holedPlane := fun t m n =>
    Or.inr (lt_abs_sub_intCast (by norm_num) n)
  have hc : Continuous fun t : ℝ => (⟨1 / 2, t⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have hc' : Continuous fun t : ℝ => (⟨t, 1 / 2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hp : ∀ {p : ℂ → S}, IsHoledTorus (𝓡 2) p → Periodic (fun t => p ⟨t, 1 / 2⟩) 1 :=
    fun {p} hp t => (congrArg p (by simp [Complex.ext_iff])).trans (hp.add_eq (hz' t) 1 0)
  refine ⟨hg, fun x => (α 0 x).norm_coe, fun s hs => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ := h.exists_eq_or s
    · exact absurd (by rw [hα.apply_up 0 z hz, Circle.coe_one]) hs
    rw [Ne, Circle.coe_eq_one, hα.apply_low 0 z hz] at hs
    obtain ⟨d, hd, hd'⟩ := ((abs_sub_le_or_hasDerivAt_turns z.re).resolve_left fun ⟨m, hm⟩ =>
      hs (exp_turns_eq_one hm)).2
    let F : ℝ → ℂ := fun y => Complex.exp (2 * π * turns y * Complex.I)
    have h1 : HasDerivAt F (F z.re * (2 * π * d * Complex.I)) z.re :=
      ((hd'.ofReal_comp.const_mul _).mul_const _).cexp
    have h2 : (fun x => (α 0 x : ℂ)) ∘ low =ᶠ[𝓝 z] F ∘ Complex.re := by
      filter_upwards [isOpen_holedPlane.mem_nhds hz] with w hw
      refine (congrArg Subtype.val (hα.apply_low 0 w hw)).trans ((Circle.coe_exp _).trans ?_)
      push_cast
      rfl
    have h3 := mfderiv_comp z (hg.mdifferentiableAt (by simp))
      ((hl.isLocalDiffeomorphAt z hz).contMDiffAt.mdifferentiableAt (by simp))
    have h4 := h1.hasFDerivAt.comp z (f := Complex.re) Complex.reCLM.hasFDerivAt
    intro h5
    rw [h2.mfderiv_eq, mfderiv_eq_fderiv, h4.fderiv, h5] at h3
    have h6 : (1 : ℝ) • (F z.re * (2 * π * d * Complex.I)) = 0 := DFunLike.congr_fun h3 (1 : ℂ)
    simp [F, hd, Complex.exp_ne_zero, pi_ne_zero] at h6
  · rw [show {s | (α 0 s : ℂ) = 1} = {x | α 0 x = 1} from Set.ext fun x => Circle.coe_eq_one]
    exact hα.isConnected h
  · have hm : ∀ t : ℝ, (α 0 (low ⟨1 / 2, t⟩) : ℂ) = -1 := fun t => by
      rw [hneg, hα.apply_low 0 _ (hz t)]
      exact exp_turns_eq_neg_one_iff.2 ⟨0, by simp⟩
    refine ⟨fun t => low ⟨1 / 2, t⟩, ⟨hl.continuousOn.comp_continuous hc hz, fun t =>
      (congrArg low (by simp [Complex.ext_iff])).trans (hl.add_eq (hz t) 0 1), hm⟩,
        fun t ht t' ht' htt' => ?_, (range_subset_iff.2 hm).antisymm fun s hs => ?_,
          hdeg fun t => hα.apply_low 1 _ (hz t)⟩
    · obtain ⟨m, n, h1⟩ := (hl.eq_iff _ _ (hz t) (hz t')).1 htt'
      have h2 : t' = t + n := congrArg Complex.im h1
      have h3 : -1 < n := by exact_mod_cast (by linarith [ht.2, ht'.1] : (-1 : ℝ) < n)
      have h4 : n < 1 := by exact_mod_cast (by linarith [ht.1, ht'.2] : (n : ℝ) < 1)
      obtain rfl : n = 0 := by omega
      simpa using h2.symm
    · have hs' := (hneg s).1 hs
      obtain ⟨z, hz', rfl⟩ | ⟨z, hz', rfl⟩ := h.exists_eq_or s
      · rw [hα.apply_up 0 z hz'] at hs'
        exact absurd (congrArg Subtype.val hs') (by norm_num)
      · rw [hα.apply_low 0 z hz'] at hs'
        obtain ⟨n, hn⟩ := exp_turns_eq_neg_one_iff.1 hs'
        refine ⟨z.im, (hl.add_eq (hz z.im) n 0).symm.trans (congrArg low ?_)⟩
        exact Complex.ext hn.symm (by simp)
  · exact ⟨fun t => low ⟨t, 1 / 2⟩, ⟨hl.continuousOn.comp_continuous hc' hz', hp hl,
      fun _ => mem_univ _⟩, hdeg fun t => hα.apply_low 0 _ (hz' t)⟩
  · obtain ⟨β, hβ⟩ := h.symm.exists_isTorusLabel
    refine ⟨fun x => β 0 x, fun t => up ⟨t, 1 / 2⟩, (contMDiff_coe_sphere.comp
      (hβ.contMDiff 0)).continuous, fun x => (β 0 x).norm_coe, fun s hs => ?_,
        ⟨hu.continuousOn.comp_continuous hc' hz', hp hu, fun t => ?_⟩,
          hdeg fun t => hβ.apply_low 0 _ (hz' t)⟩
    · obtain ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ := h.symm.exists_eq_or s
      · exact absurd (Circle.coe_eq_one.2 (hβ.apply_up 0 z hz)) hs
      · refine Circle.coe_eq_one.2 (hα.apply_up 0 z fun m n => Or.inl (lt_of_not_ge fun h1 =>
          hs (Circle.coe_eq_one.2 ((hβ.apply_low 0 z hz).trans (exp_turns_eq_one (h1.trans ?_))))))
        norm_num
    · exact Circle.coe_eq_one.2 (hα.apply_up 0 _ fun m n => Or.inr (lt_abs_sub_intCast_of_lt
        (by norm_num) (by norm_num) n))

end FurtherProofs.PropertyP
