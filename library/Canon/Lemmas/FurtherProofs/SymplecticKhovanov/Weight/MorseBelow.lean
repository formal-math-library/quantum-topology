/-
A Morse function with a given set of dimension one below its critical points.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.Descent
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.GeneralPosition

/-!
# Sets of dimension one below the critical points

If a Morse function on a submanifold has no critical point of index one, then a compact set of
dimension one is moved below all critical points except the minimum.

## Main results

* `SymplecticKhovanov.IsMorseOn.exists_between`: the minimum lies below the other critical points.
* `SymplecticKhovanov.IsMorseOn.exists_below`: the motion.
-/

open Set Filter Function Module Topology HigherBord
open scoped ContDiff

noncomputable section

namespace SymplecticKhovanov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V G B P : Set E} {f : E → ℝ}
  {i : E → ℕ} {d : ℕ} {e p : E}

/-- A critical point of positive index is not a minimum. -/
theorem IsMorseOn.exists_lt (hf : IsMorseOn V f P i) (C : GraphChart d V p) (hp : p ∈ P)
    (hi : i p ≠ 0) : ∃ y ∈ V, f y < f p := by
  obtain ⟨A, N, hAN, hN, hdec⟩ := hf.exists_linear C hp
  have : Nontrivial N := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : N)
  replace hv0 : v ≠ 0 := fun h => hv0 (Subtype.ext h)
  have h1 : Tendsto (fun r : ℝ => ((0 : ℝ), r • v)) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 ((h1.eventually hdec).and
    ((Continuous.tendsto' (by fun_prop) (0 : ℝ) (0 : EuclideanSpace ℝ (Fin d)) (by simp) :
      Tendsto (fun r : ℝ => r • v) (𝓝 0) (𝓝 0)).eventually
        (Metric.ball_mem_nhds _ C.radius_pos)))
  have hd : ∀ r, HasDerivAt (fun r : ℝ => (f ∘ C.param) (r • v))
      (fderiv ℝ (f ∘ C.param) (r • v) v) r := fun r => by
    have h3 : HasDerivAt (fun r : ℝ => r • v) v r := by simpa using (hasDerivAt_id r).smul_const v
    exact ((hf.contDiff.comp C.contDiff_param).differentiable (by simp)
      (r • v)).hasFDerivAt.comp_hasDerivAt r h3
  obtain ⟨r, hr, hr'⟩ := exists_hasDerivAt_eq_slope _ _ (half_pos hδ)
    (fun r _ => (hd r).continuousAt.continuousWithinAt) fun r _ => hd r
  have h3 := (h2 r (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hr.1]
    exact hr.2.trans (half_lt_self hδ))).1 (smul_ne_zero hr.1.ne' hv0)
  have h4 : N.projection A hAN (r • v) = r • v :=
    Submodule.projection_apply_of_mem_left hAN (N.smul_mem r hv)
  simp only [zero_smul, add_zero, h4, two_smul, add_sub_cancel_right, map_smul, smul_eq_mul] at h3
  have h5 : fderiv ℝ (f ∘ C.param) (r • v) v < 0 := (pos_iff_neg_of_mul_neg h3).1 hr.1
  rw [hr', div_lt_iff₀ (by linarith), zero_mul, sub_neg, zero_smul, comp_apply, comp_apply,
    C.param_zero] at h5
  exact ⟨_, (C.param_mem (h2 (δ / 2) (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ)).2).1, h5⟩

/-- **The minimum** lies below the other critical points. -/
theorem IsMorseOn.exists_between [FiniteDimensional ℝ E] (hf : IsMorseOn V f P i)
    (hV : IsSubmanifold d V) (hK : ∀ c, ∃ K ⊆ V, IsCompact K ∧ ∀ y ∈ V, f y ≤ c → y ∈ K)
    (he : e ∈ P) (he0 : ∀ p ∈ P, i p = 0 → p = e) :
    ∃ c, f e < c ∧ ∀ p ∈ P, i p ≠ 0 → c < f p := by
  obtain ⟨K, hKV, hKc, hKf⟩ := hK (f e)
  have heV := hf.subset he
  obtain ⟨m, hmK, hm⟩ := hKc.exists_isMinOn ⟨e, hKf e heV le_rfl⟩
    hf.contDiff.continuous.continuousOn
  have hmV : ∀ y ∈ V, f m ≤ f y := fun y hy => by
    rcases le_total (f y) (f e) with h | h
    · exact hm (hKf y hy h)
    · exact (hm (hKf e heV le_rfl)).trans h
  obtain ⟨h, h', hh, hle, hlt, -⟩ := hf.exists_descent hV hKc hKV
  have hmP := hlt m hmK (le_antisymm (hle m (hKV hmK)) (hmV _ (hh.mapsTo (hKV hmK))))
  have hlt' : ∀ p ∈ P, i p ≠ 0 → f m < f p := fun p hp hi => by
    obtain ⟨C⟩ := hV.exists_graphChart (hf.subset hp)
    obtain ⟨y, hy, hyp⟩ := hf.exists_lt C hp hi
    exact (hmV y hy).trans_lt hyp
  have hme : m = e := he0 m hmP (by_contra fun h => (hlt' m hmP h).false)
  subst hme
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ P, i p ≠ 0 → f m + ε < f p :=
    hf.finite.eventually_all.2 fun p hp => eventually_imp_distrib_left.2 fun hi =>
      (Tendsto.eventually_lt_const (hlt' p hp hi) (Continuous.tendsto' (by fun_prop) _ _
        (add_zero _))).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, h2, hε⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨f m + ε, lt_add_of_pos_right _ hε, h2⟩

/-- **A set of dimension one below the critical points.** If there is no critical point of index
one, then a compact set of dimension one is moved below all critical points except the minimum;
moreover the minimum is moved off a given thin set. -/
theorem IsMorseOn.exists_below [FiniteDimensional ℝ E] (hf : IsMorseOn V f P i)
    (hV : IsSubmanifold d V) (hd : 2 ≤ d)
    (hK : ∀ c, ∃ K ⊆ V, IsCompact K ∧ ∀ y ∈ V, f y ≤ c → y ∈ K) (hi : ∀ p ∈ P, i p ≠ 1)
    (he : e ∈ P) (he0 : ∀ p ∈ P, i p = 0 → p = e) (hGV : G ⊆ V) (hG : IsCompact G)
    {γ : ℕ → ℝ → E} (hγ : ∀ j, ContDiff ℝ 1 (γ j)) (hGγ : G ⊆ ⋃ j, range (γ j))
    (hB : V ⊆ closure (V \ B)) :
    ∃ h h', IsMotion V univ h h' ∧ (∀ y ∈ G, ∀ p ∈ P, i p ≠ 0 → f (h y) < f p) ∧ h' e ∉ B := by
  have hfc := hf.contDiff.continuous
  obtain ⟨c, hec, hc⟩ := hf.exists_between hV hK he he0
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, ∀ y ∈ G, f y < c₁ := by
    obtain ⟨a, ha⟩ := hG.bddAbove_image hfc.continuousOn
    exact ⟨a + 1, fun y hy => (ha (mem_image_of_mem f hy)).trans_lt (lt_add_one a)⟩
  obtain ⟨K, hKV, hKc, hKf⟩ := hK c₁
  obtain ⟨h, h', hh, hle, hlt, hP⟩ := hf.exists_descent hV hKc hKV
  -- the points that do not come down
  obtain ⟨σ, hσ, hS⟩ := exists_discs hh hfc hf.finite hKc hKf hle hlt hKV (fun p hp => (hP p hp).1)
    (c := c) (k := d - 2) fun p hp hcp => (hP p hp).2 _ (by
      have h1 : i p ≠ 0 := fun h1 => (hcp.trans_lt (he0 p hp h1 ▸ hec)).false
      have h2 := hi p hp
      omega)
  have hit : ∀ n, Continuous h^[n] := fun n => (hh.iterate n).contDiff.continuous
  have : Countable P := hf.finite.countable.to_subtype
  obtain ⟨g, g', hg, hgG⟩ := exists_motion_disjoint (W := {y | f y < c₁})
    (S := {y | f y ≤ c₁} ∩ ⋂ n, {y | c ≤ f (h^[n] y)}) hV hGV hG (isOpen_lt hfc continuous_const)
    hc₁ hγ hGγ ((isClosed_le hfc continuous_const).inter (isClosed_iInter fun n =>
      isClosed_le continuous_const (hfc.comp (hit n)))) (fun j => (hσ j).of_le (by simp))
    (fun y hy => mem_iUnion.2 (hS y hy.2 hy.1.1 (mem_iInter.1 hy.1.2))) (by omega)
  -- all points come down in finitely many steps
  obtain ⟨n, hn⟩ : ∃ n, ∀ y ∈ G, f (h^[n] (g y)) < c := by
    have hanti : ∀ y ∈ V, Antitone fun n => f (h^[n] y) := fun y hy =>
      antitone_nat_of_succ_le fun n => by
        rw [iterate_succ_apply']
        exact hle _ (hh.mapsTo.iterate n hy)
    obtain ⟨t, ht⟩ := hG.elim_finite_subcover (fun n => {y | f (h^[n] (g y)) < c})
      (fun n => isOpen_lt (hfc.comp ((hit n).comp hg.contDiff.continuous)) continuous_const)
      fun y hy => by
        obtain ⟨h1, h2⟩ := hgG hy
        have h3 : ∃ n, f (h^[n] (g y)) < c := by
          by_contra h3
          push Not at h3
          exact h2 ⟨le_of_lt (show f (g y) < c₁ from h1), mem_iInter.2 h3⟩
        exact mem_iUnion.2 h3
    refine ⟨t.sup id, fun y hy => ?_⟩
    obtain ⟨m, hm, hmy⟩ := mem_iUnion₂.1 (ht hy)
    exact (hanti _ (hg.mapsTo (hGV hy)) (Finset.le_sup (f := id) hm)).trans_lt hmy
  have hk := (hh.iterate n).comp hg
  set k := h^[n] ∘ g with hk'
  set k' := g' ∘ h'^[n] with hk''
  -- the minimum is moved
  have heV := hk.mapsTo_inv (hf.subset he)
  have hO : IsOpen {y | f (k y) < c} := isOpen_lt (hfc.comp hk.contDiff.continuous) continuous_const
  have heO : k' e ∈ {y | f (k y) < c} := by
    change f (k (k' e)) < c
    rwa [hk.rightInverse]
  obtain ⟨C⟩ := hV.exists_graphChart heV
  obtain ⟨U, hU, -, τ, τ', hτ, -, -, -, hτU⟩ := exists_translation C (hO.mem_nhds heO)
  have h1 : Tendsto (fun y => C.proj (y - k' e)) (𝓝 (k' e)) (𝓝 0) :=
    Continuous.tendsto' (C.proj.continuous.comp (by fun_prop)) _ _ (by simp)
  obtain ⟨y, ⟨hyV, hyB⟩, hyτ, hyU⟩ := ((mem_closure_iff_frequently.1 (hB heV)).and_eventually
    ((h1.eventually hτ).and hU)).exists
  refine ⟨k ∘ τ' (C.proj (y - k' e)), τ (C.proj (y - k' e)) ∘ k', (hk.comp hyτ.symm).mono
    (subset_univ _), fun z hz p hp hip => ?_, ?_⟩
  · refine lt_trans ?_ (hc p hp hip)
    by_cases h2 : τ' (C.proj (y - k' e)) z = z
    · rw [comp_apply, h2]
      exact hn z hz
    · obtain ⟨L, hL, -, hL'⟩ := hyτ.symm.exists_isCompact
      exact hyτ.symm.mapsTo_self (hL (not_not.1 fun h3 => h2 (hL' z h3)))
  · rw [comp_apply, hτU y ⟨hyU, hyV⟩]
    exact hyB

end SymplecticKhovanov
