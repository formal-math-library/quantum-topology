/-
Pushed pairs extended over a simplex lying in a patch.
-/
import Canon.Lemmas.HandleCalculus.LineField.Proofs.Pairs
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Extending pushed pairs

In a patch pushed pairs extend over a point, over a segment from its two ends, as distinct pairs
of deviations with nonzero normal parts form a connected cone, and along a retraction onto the
part where they are given, which leaves one singular point in a triangle.

## Main results

* `HandleCalculus.LineField.exists_pairs_point`: a single point.
* `HandleCalculus.LineField.exists_pairs_segment`: a segment.
* `HandleCalculus.LineField.exists_pairs_retract`: a set retracting onto the given part.
-/

noncomputable section

open Set Topology Filter Geometry Geometry.SimplicialComplex Function

namespace HandleCalculus.LineField

/-- Two distinct deviations from the plane of a patch, both with nonzero normal part. -/
def deviationPairs : Set ((Fin 4 → ℝ) × (Fin 4 → ℝ)) :=
  {p | normalCoord p.1 ≠ 0 ∧ normalCoord p.2 ≠ 0 ∧ p.1 ≠ p.2}

/-- Such pairs are not zero. -/
theorem norm_pos_of_mem_deviationPairs {p : (Fin 4 → ℝ) × (Fin 4 → ℝ)} (h : p ∈ deviationPairs) :
    0 < ‖p‖ :=
  norm_pos_iff.2 fun e ↦ h.2.2 (by simp [e])

/-- Such pairs form a cone. -/
theorem smul_mem_deviationPairs {p : (Fin 4 → ℝ) × (Fin 4 → ℝ)} (h : p ∈ deviationPairs) {c : ℝ}
    (hc : c ≠ 0) : c • p ∈ deviationPairs := by
  have hn : ∀ q, normalCoord (c • q) = c * normalCoord q := fun q ↦ by
    apply Complex.ext <;> simp [normalCoord]
  exact ⟨by simp [hn, hc, h.1], by simp [hn, hc, h.2.1],
    fun e ↦ h.2.2 (smul_right_injective _ hc e)⟩

/-- Such pairs form a connected set: the normal parts are made different by stretching one of
them, and pairs of different nonzero numbers form a connected set. -/
theorem isPathConnected_deviationPairs : IsPathConnected deviationPairs := by
  let ι : ℂ → Fin 4 → ℝ := fun n ↦ ![0, 0, n.re, n.im]
  let F : ℂ × ℂ → (Fin 4 → ℝ) × (Fin 4 → ℝ) := fun w ↦ (ι w.1, ι (w.1 * w.2))
  have hι : Continuous ι := continuous_pi fun i ↦ by fin_cases i <;> simp [ι] <;> fun_prop
  have hnι : ∀ n, normalCoord (ι n) = n := fun n ↦ rfl
  have hlin : ∀ (a b : ℝ) (p q : Fin 4 → ℝ),
      normalCoord (a • p + b • q) = a * normalCoord p + b * normalCoord q := fun a b p q ↦ by
    apply Complex.ext <;> simp [normalCoord]
  set D := ({0}ᶜ : Set ℂ) ×ˢ ({0, 1}ᶜ : Set ℂ)
  have hrank : 1 < Module.rank ℝ ℂ := by simp [Complex.rank_real_complex]
  have hD : IsPathConnected (F '' D) :=
    ((isPathConnected_compl_singleton_of_one_lt_rank hrank 0).prod
      ((toFinite _).countable.isPathConnected_compl_of_one_lt_rank hrank)).image
      ((hι.comp continuous_fst).prodMk (hι.comp (continuous_fst.mul continuous_snd)))
  have hFM : F '' D ⊆ deviationPairs := by
    rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    simp only [mem_compl_iff, mem_singleton_iff, mem_insert_iff, not_or] at ha hb
    exact ⟨ha, mul_ne_zero ha hb.1,
      fun e ↦ hb.2 (mul_left_cancel₀ ha (by simpa [F, hnι] using (congrArg normalCoord e).symm))⟩
  -- pairs with different normal parts are joined to pairs without plane parts
  have hflat : ∀ p ∈ deviationPairs, normalCoord p.1 ≠ normalCoord p.2 →
      ∃ q ∈ F '' D, JoinedIn deviationPairs p q := by
    intro p hp hne
    refine ⟨F (normalCoord p.1, normalCoord p.2 / normalCoord p.1),
      mem_image_of_mem F ⟨hp.1, ?_⟩, JoinedIn.ofLine
        (f := fun t ↦ (1 - t) • p + t • F (normalCoord p.1, normalCoord p.2 / normalCoord p.1))
        (by fun_prop) (by simp) (by simp) ?_⟩
    · simp [div_eq_one_iff_eq hp.1, hp.1, hp.2.1, Ne.symm hne]
    · rintro _ ⟨t, -, rfl⟩
      have h : ∀ (q : Fin 4 → ℝ), normalCoord ((1 - t) • q + t • ι (normalCoord q)) =
          normalCoord q := fun q ↦ by rw [hlin, hnι]; push_cast; ring
      simp only [F, mul_div_cancel₀ _ hp.1]
      refine ⟨by simpa [h] using hp.1, by simpa [h] using hp.2.1, fun e ↦ hne ?_⟩
      simpa [h] using congrArg normalCoord e
  obtain ⟨x, hx⟩ := hD.nonempty
  refine ⟨x, hFM hx, fun {p} hp ↦ JoinedIn.symm ?_⟩
  have hrest : ∀ q ∈ deviationPairs, normalCoord q.1 ≠ normalCoord q.2 →
      JoinedIn deviationPairs q x := fun q hq hne ↦ by
    obtain ⟨r, hr, hqr⟩ := hflat q hq hne
    exact hqr.trans ((hD.joinedIn r hr x hx).mono hFM)
  by_cases hne : normalCoord p.1 = normalCoord p.2
  swap
  · exact hrest p hp hne
  -- the first normal part is doubled
  let G : ℝ → (Fin 4 → ℝ) × (Fin 4 → ℝ) := fun t ↦ (p.1 + t • ι (normalCoord p.1), p.2)
  have hGn : ∀ t, normalCoord (G t).1 = (1 + t : ℝ) * normalCoord p.1 := fun t ↦ by
    have := hlin 1 t p.1 (ι (normalCoord p.1))
    rw [one_smul, hnι] at this
    rw [show normalCoord (G t).1 = normalCoord (p.1 + t • ι (normalCoord p.1)) from rfl, this]
    push_cast; ring
  have hne1 : normalCoord (G 1).1 ≠ normalCoord (G 1).2 := fun e ↦ hp.1 (by
    rw [hGn, show (G 1).2 = p.2 from rfl, ← hne] at e
    push_cast at e
    linear_combination e)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, G t ∈ deviationPairs := fun t ht ↦ by
    have ht1 : ((1 + t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith [ht.1])
    refine ⟨by rw [hGn]; exact mul_ne_zero ht1 hp.1, hp.2.1, fun e ↦ ?_⟩
    rcases eq_or_ne t 0 with rfl | ht0
    · exact hp.2.2 (by simpa [G] using e)
    · have e' := congrArg normalCoord e
      rw [hGn, show (G t).2 = p.2 from rfl, ← hne] at e'
      push_cast at e'
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 ht0) hp.1 (by linear_combination e')
  exact (JoinedIn.ofLine (f := G) (by fun_prop) (by simp [G]) rfl
    (by rintro _ ⟨t, ht, rfl⟩; exact hmem t ht)).trans (hrest _ (hmem 1 (right_mem_Icc.2 zero_le_one)) hne1)

/-- Two curves of distinct deviations from the origin are joined by a family of such curves no
longer in norm. -/
theorem exists_interpolation {ε : ℝ} (hε : 0 < ε) {A B : ℝ → (Fin 4 → ℝ) × (Fin 4 → ℝ)}
    (hA : ContinuousOn A (Icc 0 ε)) (hB : ContinuousOn B (Icc 0 ε)) (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hAM : ∀ s ∈ Ioc 0 ε, A s ∈ deviationPairs) (hBM : ∀ s ∈ Ioc 0 ε, B s ∈ deviationPairs) :
    ∃ D : ℝ × ℝ → (Fin 4 → ℝ) × (Fin 4 → ℝ), ContinuousOn D (Icc 0 1 ×ˢ Icc 0 ε) ∧
      (∀ s ∈ Icc 0 ε, D (0, s) = A s ∧ D (1, s) = B s) ∧ (∀ t, D (t, 0) = 0) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioc 0 ε, D (t, s) ∈ deviationPairs) ∧
          ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 ε, ‖D (t, s)‖ ≤ max ‖A s‖ ‖B s‖ := by
  let NA : ℝ → (Fin 4 → ℝ) × (Fin 4 → ℝ) := fun s ↦ ‖A s‖⁻¹ • A s
  let NB : ℝ → (Fin 4 → ℝ) × (Fin 4 → ℝ) := fun s ↦ ‖B s‖⁻¹ • B s
  have hunit : ∀ {p : (Fin 4 → ℝ) × (Fin 4 → ℝ)}, p ∈ deviationPairs →
      ‖p‖⁻¹ • p ∈ deviationPairs ∧ ‖‖p‖⁻¹ • p‖ = 1 := fun {p} hp ↦
    ⟨smul_mem_deviationPairs hp (inv_ne_zero (norm_pos_of_mem_deviationPairs hp).ne'), by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_of_mem_deviationPairs hp).ne']⟩
  have hεI : ε ∈ Ioc 0 ε := right_mem_Ioc.2 hε
  have hJ : JoinedIn deviationPairs (NA ε) (NB ε) :=
    isPathConnected_deviationPairs.joinedIn _ (hunit (hAM ε hεI)).1 _ (hunit (hBM ε hεI)).1
  let Γ : ℝ → (Fin 4 → ℝ) × (Fin 4 → ℝ) := fun t ↦
    ‖hJ.somePath.extend t‖⁻¹ • hJ.somePath.extend t
  have hext : ∀ t, hJ.somePath.extend t ∈ deviationPairs := fun t ↦ hJ.somePath_mem _
  have hΓc : Continuous Γ := (hJ.somePath.continuous_extend.norm.inv₀ fun t ↦
    (norm_pos_of_mem_deviationPairs (hext t)).ne').smul hJ.somePath.continuous_extend
  have hΓ0 : ∀ t ≤ 0, Γ t = NA ε := fun t ht ↦ by
    simp only [Γ, hJ.somePath.extend_of_le_zero ht, NA, (hunit (hAM ε hεI)).2, inv_one, one_smul]
  have hΓ1 : ∀ t ≥ 1, Γ t = NB ε := fun t ht ↦ by
    simp only [Γ, hJ.somePath.extend_of_one_le ht, NB, (hunit (hBM ε hεI)).2, inv_one, one_smul]
  -- the two directions, joined
  let L : ℝ → (Fin 4 → ℝ) × (Fin 4 → ℝ) := fun x ↦
    NA (min x ε) + (Γ (x - ε) - NA ε) + (NB (min (2 * ε + 1 - x) ε) - NB ε)
  have hLc : ContinuousOn L (Ioo 0 (2 * ε + 1)) := by
    have hN : ∀ {C : ℝ → (Fin 4 → ℝ) × (Fin 4 → ℝ)}, ContinuousOn C (Icc 0 ε) →
        (∀ s ∈ Ioc 0 ε, C s ∈ deviationPairs) →
          ContinuousOn (fun s ↦ ‖C s‖⁻¹ • C s) (Ioc 0 ε) := fun hC hCM ↦
      ((hC.mono Ioc_subset_Icc_self).norm.inv₀ fun s hs ↦
        (norm_pos_of_mem_deviationPairs (hCM s hs)).ne').smul (hC.mono Ioc_subset_Icc_self)
    refine (((hN hA hAM).comp (by fun_prop) fun x hx ↦ ?_).add
      ((hΓc.comp (by fun_prop)).continuousOn.sub continuousOn_const)).add
      (((hN hB hBM).comp (by fun_prop) fun x hx ↦ ?_).sub continuousOn_const)
    · exact ⟨lt_min hx.1 hε, min_le_right _ _⟩
    · exact ⟨lt_min (by linarith [hx.2]) hε, min_le_right _ _⟩
  have hLA : ∀ x ≤ ε, L x = NA x := fun x hx ↦ by
    simp only [L, min_eq_left hx, hΓ0 _ (sub_nonpos.2 hx),
      min_eq_right (show ε ≤ 2 * ε + 1 - x by linarith), sub_self, add_zero]
  have hLB : ∀ x, ε + 1 ≤ x → L x = NB (2 * ε + 1 - x) := fun x hx ↦ by
    simp only [L, min_eq_right (show ε ≤ x by linarith), hΓ1 (x - ε) (by linarith),
      min_eq_left (show 2 * ε + 1 - x ≤ ε by linarith)]
    abel
  have hLM : ∀ x ∈ Ioo 0 (2 * ε + 1), L x ∈ deviationPairs ∧ ‖L x‖ = 1 := fun x hx ↦ by
    rcases le_total x ε with h1 | h1
    · rw [hLA x h1]; exact hunit (hAM x ⟨hx.1, h1⟩)
    · rcases le_total (ε + 1) x with h2 | h2
      · rw [hLB x h2]; exact hunit (hBM _ ⟨by linarith [hx.2], by linarith⟩)
      · have e : L x = Γ (x - ε) := by
          simp only [L, min_eq_right h1, min_eq_right (show ε ≤ 2 * ε + 1 - x by linarith)]
          abel
        rw [e]; exact hunit (hext _)
  let c : ℝ × ℝ → ℝ := fun p ↦ (1 - p.1) * ‖A p.2‖ + p.1 * ‖B p.2‖
  let x : ℝ × ℝ → ℝ := fun p ↦ (1 - p.1) * p.2 + p.1 * (2 * ε + 1 - p.2)
  have hx : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioc 0 ε, x (t, s) ∈ Ioo 0 (2 * ε + 1) := fun t ht s hs ↦ by
    simpa [x] using (convex_Ioo (0 : ℝ) (2 * ε + 1)) (x := s) ⟨hs.1, by linarith [hs.2]⟩
      (y := 2 * ε + 1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      (a := 1 - t) (b := t) (by linarith [ht.2]) ht.1 (by ring)
  have hzero : ∀ t, c (t, 0) • L (x (t, 0)) = 0 := fun t ↦ by simp [c, hA0, hB0]
  have hnorm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 ε,
      ‖c (t, s) • L (x (t, s))‖ ≤ max ‖A s‖ ‖B s‖ := by
    intro t ht s hs
    rcases hs.1.eq_or_lt with rfl | hs0
    · simp [hzero]
    rw [norm_smul, (hLM _ (hx t ht s ⟨hs0, hs.2⟩)).2, mul_one, Real.norm_of_nonneg
      (add_nonneg (mul_nonneg (sub_nonneg.2 ht.2) (norm_nonneg _))
        (mul_nonneg ht.1 (norm_nonneg _)))]
    exact Convex.combo_le_max _ _ (sub_nonneg.2 ht.2) ht.1 (by ring)
  refine ⟨fun p ↦ c p • L (x p), ?_, fun s hs ↦ ?_, hzero, fun t ht s hs ↦ ?_, hnorm⟩
  · have hfst : MapsTo Prod.snd (Icc (0 : ℝ) 1 ×ˢ Icc 0 ε) (Icc 0 ε) := fun p hp ↦ hp.2
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    rcases hs.1.eq_or_lt with rfl | hs0
    · rw [ContinuousWithinAt, hzero]
      refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun p hp ↦
        hnorm p.1 hp.1 p.2 hp.2) ?_
      simpa [ContinuousWithinAt, comp_def, hA0, hB0] using
        (continuous_max.comp_continuousOn ((hA.comp continuousOn_snd hfst).norm.prodMk
          (hB.comp continuousOn_snd hfst).norm)) (t, 0) ⟨ht, le_rfl, hε.le⟩
    · have hc : ContinuousOn c (Icc 0 1 ×ˢ Icc 0 ε) :=
        ((continuousOn_const.sub continuousOn_fst).mul (hA.comp continuousOn_snd hfst).norm).add
          (continuousOn_fst.mul (hB.comp continuousOn_snd hfst).norm)
      have hcx : ContinuousOn (fun p ↦ c p • L (x p)) (Icc 0 1 ×ˢ Ioc 0 ε) :=
        (hc.mono (prod_mono Subset.rfl Ioc_subset_Icc_self)).smul
          (hLc.comp (by fun_prop) fun p hp ↦ hx p.1 hp.1 p.2 hp.2)
      refine (hcx (t, s) ⟨ht, hs0, hs.2⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (continuous_snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hs0))] with p hp hp0
      exact ⟨hp.1, hp0, hp.2.2⟩
  · rcases hs.1.eq_or_lt with rfl | hs0
    · simp [hzero, hA0, hB0]
    · have hnA := norm_pos_of_mem_deviationPairs (hAM s ⟨hs0, hs.2⟩)
      have hnB := norm_pos_of_mem_deviationPairs (hBM s ⟨hs0, hs.2⟩)
      constructor
      · simp [c, x, hLA s hs.2, NA, smul_smul, hnA.ne']
      · simp [c, x, hLB (2 * ε + 1 - s) (by linarith [hs.2]), NB, smul_smul, hnB.ne']
  · refine smul_mem_deviationPairs (hLM _ (hx t ht s hs)).1 ?_
    have h1 := norm_pos_of_mem_deviationPairs (hAM s hs)
    have h2 := norm_pos_of_mem_deviationPairs (hBM s hs)
    simp only [c]
    rcases ht.1.eq_or_lt with rfl | ht0
    · simpa using h1.ne'
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) h1.le) (mul_pos ht0 h2)).ne'

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  {W X : Set E} {f : V → E} {g : (Fin 4 → ℝ) → E} {O : Set E} {K T : Set V}
  {P : V → ℝ → Sym2 E}

/-- A deviation with nonzero normal part from a point of the sheet leads off `X`. -/
theorem IsPatch.move (hg : IsPatch W X g O) {e : E} (he : e ∈ O ∩ W) (heX : e ∈ X)
    {d : Fin 4 → ℝ} (hd : ‖invFunOn g (Icc (-1) 1) e + d‖ ≤ 1) :
    g (invFunOn g (Icc (-1) 1) e + d) ∈ W ∧
      (g (invFunOn g (Icc (-1) 1) e + d) ∈ X ↔ normalCoord d = 0) := by
  have hmem := mem_cube_of_norm_le hd
  obtain ⟨h2, h3⟩ := (hg.mem_iff_inverse he).1 heX
  refine ⟨hg.image_subset (mem_image_of_mem g hmem), (hg.mem_iff _ hmem).trans ?_⟩
  simp [normalCoord, Complex.ext_iff, h2, h3]

/-- Pushed pairs are extended over a further point. -/
theorem exists_pairs_point (hg : IsPatch W X g O) (hXW : X ⊆ W) (hK : IsClosed K) {v : V}
    (hv : v ∉ K) (hvO : f v ∈ O ∩ X) {S : Set V}
    (h : ∀ y ∈ K, y ∉ S → HasPairs W X f K P y) :
    ∃ P', EqOn P' P K ∧ ∀ y ∈ insert v K, y ∉ S → HasPairs W X f (insert v K) P' y := by
  classical
  have he : f v ∈ O ∩ W := ⟨hvO.1, hXW hvO.2⟩
  obtain ⟨hkc, hgk, hkn⟩ := hg.inverse_spec he
  let d : ℝ → Fin 4 → ℝ := fun s ↦ ![0, 0, s, 0]
  have hd : ∀ s ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      ‖invFunOn g (Icc (-1) 1) (f v) + d s‖ ≤ 1 := fun s hs ↦ by
    refine (norm_add_le _ _).trans ?_
    have : ‖d s‖ ≤ 1 / 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ by
      fin_cases i <;> simp [d]
      exact abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    linarith
  let A : ℝ → E := fun s ↦ g (invFunOn g (Icc (-1) 1) (f v) + d s)
  let P' : V → ℝ → Sym2 E := fun z s ↦ if z = v then s(A s, A (-s)) else P z s
  have hP' : ∀ z ∈ K, P' z = P z := fun z hz ↦ funext fun s ↦
    if_neg (fun hzv : z = v ↦ hv (hzv ▸ hz))
  refine ⟨P', hP', fun y hy hyS ↦ ?_⟩
  rcases hy with rfl | hy
  · have hnhds : ({y} : Set V) ∈ 𝓝[insert y K] y := by
      refine mem_nhdsWithin.2 ⟨Kᶜ, hK.isOpen_compl, hv, ?_⟩
      rintro z ⟨hz, rfl | hzK⟩
      exacts [rfl, absurd hzK hz]
    refine ⟨{y}, hnhds, 1 / 2, one_half_pos, fun p ↦ (A p.2, A (-p.2)), ?_, ?_, ?_⟩
    · have hA : ContinuousOn A (Icc (-(1 / 2)) (1 / 2)) := by
        refine hg.isPL.continuousOn.comp (continuous_const.add ?_).continuousOn
          fun s hs ↦ mem_cube_of_norm_le (hd s hs)
        exact continuous_pi fun i ↦ by fin_cases i <;> simp only [d] <;> fun_prop
      refine (hA.comp continuous_snd.continuousOn fun p hp ↦ ?_).prodMk
        (hA.comp continuous_snd.neg.continuousOn fun p hp ↦ ?_)
      · exact ⟨by linarith [hp.2.1], hp.2.2⟩
      · exact ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩
    · intro z hz
      have : d 0 = 0 := funext fun i ↦ by fin_cases i <;> rfl
      simp [A, this, hgk, mem_singleton_iff.1 hz]
    · intro z hz s hs
      obtain rfl : z = y := hz
      have hne : ∀ s : ℝ, s ≠ 0 → normalCoord (d s) ≠ 0 := fun s hs h0 ↦
        hs (by simpa [normalCoord, d, Complex.ext_iff] using h0)
      obtain ⟨w1, x1⟩ := hg.move he hvO.2 (hd s ⟨by linarith [hs.1], hs.2⟩)
      obtain ⟨w2, x2⟩ := hg.move he hvO.2 (hd (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      refine ⟨⟨w1, fun h ↦ hne s hs.1.ne' (x1.1 h)⟩,
        ⟨w2, fun h ↦ hne (-s) (neg_ne_zero.2 hs.1.ne') (x2.1 h)⟩, if_pos rfl, fun e ↦ ?_⟩
      have h2 := congrFun (hg.isPL.1 (mem_cube_of_norm_le (hd s ⟨by linarith [hs.1], hs.2⟩))
        (mem_cube_of_norm_le (hd (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)) e) 2
      simp [d] at h2
      linarith [hs.1]
  · have hne : y ≠ v := fun h ↦ hv (h ▸ hy)
    rw [← union_singleton]
    exact (((h y hy hyS).congr (eventually_nhdsWithin_of_forall hP'))).union_of_notMem
      isClosed_singleton hne

variable [NormedSpace ℝ V]

/-- Pushed pairs given at the two ends of a segment in a patch are extended over it. -/
theorem exists_pairs_segment (hg : IsPatch W X g O) (hXW : X ⊆ W) (hK : IsClosed K) {u v : V}
    (huv : u ≠ v) (hKT : K ∩ segment ℝ u v = {u, v}) (hfc : ContinuousOn f (segment ℝ u v))
    (hfO : MapsTo f (segment ℝ u v) (O ∩ X)) {S : Set V} (hu : u ∉ S) (hv : v ∉ S)
    (h : ∀ y ∈ K, y ∉ S → HasPairs W X f K P y) :
    ∃ P', EqOn P' P K ∧
      ∀ y ∈ K ∪ segment ℝ u v, y ∉ S → HasPairs W X f (K ∪ segment ℝ u v) P' y := by
  classical
  let k := invFunOn g (Icc (-1 : Fin 4 → ℝ) 1)
  have huK : u ∈ K := (hKT.superset (Or.inl rfl)).1
  have hvK : v ∈ K := (hKT.superset (Or.inr rfl)).1
  have hT : IsClosed (segment ℝ u v) := by
    rw [← convexHull_pair]; exact (toFinite _).isClosed_convexHull ℝ
  have huT := left_mem_segment ℝ u v
  have hvT := right_mem_segment ℝ u v
  have hfW : MapsTo f (segment ℝ u v) (O ∩ W) := fun z hz ↦ ⟨(hfO hz).1, hXW (hfO hz).2⟩
  obtain ⟨M, hM, εu, hεu, Au, hAu, hAu0, hAuO, hAuP⟩ :=
    (h u huK hu).exists_mapsTo huK hg.isOpen (hfO huT).1
  obtain ⟨N, hN, εv, hεv, Av, hAv, hAv0, hAvO, hAvP⟩ :=
    (h v hvK hv).exists_mapsTo hvK hg.isOpen (hfO hvT).1
  obtain ⟨ε, hε, hεu', hεv'⟩ : ∃ ε > 0, ε ≤ εu ∧ ε ≤ εv :=
    ⟨min εu εv, lt_min hεu hεv, min_le_left _ _, min_le_right _ _⟩
  have hdev : ∀ (w : V) (A : ℝ → E), w ∈ segment ℝ u v → ContinuousOn A (Icc 0 ε) →
      A 0 = f w → (∀ s ∈ Icc 0 ε, A s ∈ O) → (∀ s ∈ Ioc 0 ε, A s ∈ W \ X) →
        ContinuousOn (fun s ↦ k (A s) - k (f w)) (Icc 0 ε) ∧ k (A 0) - k (f w) = 0 ∧
        (∀ s ∈ Ioc 0 ε, normalCoord (k (A s) - k (f w)) ≠ 0) ∧
        (∀ s ∈ Icc 0 ε, ‖k (A s) - k (f w)‖ ≤ 1 / 2) ∧
        ∀ s ∈ Icc 0 ε, g (k (f w) + (k (A s) - k (f w))) = A s := by
    intro w A hw hA hA0 hAO hAX
    have hmem : ∀ s ∈ Icc 0 ε, A s ∈ O ∩ W := fun s hs ↦ by
      rcases hs.1.eq_or_lt with rfl | hs0
      · rw [hA0]; exact hfW hw
      · exact ⟨hAO s hs, (hAX s ⟨hs0, hs.2⟩).1⟩
    refine ⟨(hg.continuousOn_inverse.comp hA hmem).sub continuousOn_const, by simp [hA0],
      fun s hs h0 ↦ (hAX s hs).2 ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · obtain ⟨h2, h3⟩ := (hg.mem_iff_inverse (hfW hw)).1 (hfO hw).2
      refine (hg.mem_iff_inverse (hmem s (Ioc_subset_Icc_self hs))).2 ?_
      simpa [normalCoord, Complex.ext_iff, k, h2, h3] using h0
    · exact (norm_sub_le _ _).trans
        (by linarith [(hg.inverse_spec (hmem s hs)).2.2, (hg.inverse_spec (hfW hw)).2.2])
    · rw [add_sub_cancel]
      exact (hg.inverse_spec (hmem s hs)).2.1
  have huM : u ∈ M := mem_of_mem_nhdsWithin huK hM
  have hvN : v ∈ N := mem_of_mem_nhdsWithin hvK hN
  have hsl : ∀ (w : V) (A : V × ℝ → E × E) (M : Set V) (ε' : ℝ), w ∈ M → ε ≤ ε' →
      ContinuousOn A (M ×ˢ Icc 0 ε') → ContinuousOn (fun s ↦ A (w, s)) (Icc 0 ε) :=
    fun w A M ε' hw hle hA ↦ hA.comp (continuous_const.prodMk continuous_id).continuousOn
      fun s hs ↦ ⟨hw, hs.1, hs.2.trans hle⟩
  have hu' := hsl u Au M εu huM hεu' hAu
  have hv' := hsl v Av N εv hvN hεv' hAv
  obtain ⟨c1, z1, n1, b1, g1⟩ := hdev u (fun s ↦ (Au (u, s)).1) huT hu'.fst
    (by simp [hAu0 u huM]) (fun s hs ↦ (hAuO ⟨huM, hs.1, hs.2.trans hεu'⟩).1)
    fun s hs ↦ (hAuP u huM s ⟨hs.1, hs.2.trans hεu'⟩).1
  obtain ⟨c2, z2, n2, b2, g2⟩ := hdev u (fun s ↦ (Au (u, s)).2) huT hu'.snd
    (by simp [hAu0 u huM]) (fun s hs ↦ (hAuO ⟨huM, hs.1, hs.2.trans hεu'⟩).2)
    fun s hs ↦ (hAuP u huM s ⟨hs.1, hs.2.trans hεu'⟩).2.1
  obtain ⟨c1', z1', n1', b1', g1'⟩ := hdev v (fun s ↦ (Av (v, s)).1) hvT hv'.fst
    (by simp [hAv0 v hvN]) (fun s hs ↦ (hAvO ⟨hvN, hs.1, hs.2.trans hεv'⟩).1)
    fun s hs ↦ (hAvP v hvN s ⟨hs.1, hs.2.trans hεv'⟩).1
  obtain ⟨c2', z2', n2', b2', g2'⟩ := hdev v (fun s ↦ (Av (v, s)).2) hvT hv'.snd
    (by simp [hAv0 v hvN]) (fun s hs ↦ (hAvO ⟨hvN, hs.1, hs.2.trans hεv'⟩).2)
    fun s hs ↦ (hAvP v hvN s ⟨hs.1, hs.2.trans hεv'⟩).2.1
  obtain ⟨Q, hQc, hQe, hQ0, hQM, hQb⟩ := exists_interpolation hε
    (A := fun s ↦ (k (Au (u, s)).1 - k (f u), k (Au (u, s)).2 - k (f u)))
    (B := fun s ↦ (k (Av (v, s)).1 - k (f v), k (Av (v, s)).2 - k (f v)))
    (c1.prodMk c2) (c1'.prodMk c2') (Prod.ext z1 z2) (Prod.ext z1' z2')
    (fun s hs ↦ ⟨n1 s hs, n2 s hs, fun e ↦ (hAuP u huM s ⟨hs.1, hs.2.trans hεu'⟩).2.2.2 (by
      rw [← g1 s (Ioc_subset_Icc_self hs), ← g2 s (Ioc_subset_Icc_self hs)]
      exact congrArg (fun d ↦ g (k (f u) + d)) e)⟩)
    (fun s hs ↦ ⟨n1' s hs, n2' s hs, fun e ↦ (hAvP v hvN s ⟨hs.1, hs.2.trans hεv'⟩).2.2.2 (by
      rw [← g1' s (Ioc_subset_Icc_self hs), ← g2' s (Ioc_subset_Icc_self hs)]
      exact congrArg (fun d ↦ g (k (f v) + d)) e)⟩)
  let D : ℝ × ℝ → Fin 4 → ℝ := fun p ↦ (Q p).1
  let D' : ℝ × ℝ → Fin 4 → ℝ := fun p ↦ (Q p).2
  have hD : ContinuousOn D (Icc 0 1 ×ˢ Icc 0 ε) := hQc.fst
  have hD' : ContinuousOn D' (Icc 0 1 ×ˢ Icc 0 ε) := hQc.snd
  let τ : V → ℝ := fun z ↦ ‖z - u‖ / ‖v - u‖
  have hτ : Continuous τ := (continuous_id.sub continuous_const).norm.div_const _
  have hτmem : ∀ z ∈ segment ℝ u v, τ z ∈ Icc (0 : ℝ) 1 := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := segment_eq_image' ℝ u v ▸ hz
    simp [τ, norm_smul, abs_of_nonneg ha.1, norm_ne_zero_iff.2 (sub_ne_zero.2 huv.symm), ha.1,
      ha.2]
  have hτu : τ u = 0 := by simp [τ]
  have hτv : τ v = 1 := by simp [τ, norm_ne_zero_iff.2 (sub_ne_zero.2 huv.symm)]
  let B : V × ℝ → E × E := fun p ↦
    (g (k (f p.1) + D (τ p.1, p.2)), g (k (f p.1) + D' (τ p.1, p.2)))
  have hnorm : ∀ z ∈ segment ℝ u v, ∀ s ∈ Icc 0 ε,
      ‖k (f z) + D (τ z, s)‖ ≤ 1 ∧ ‖k (f z) + D' (τ z, s)‖ ≤ 1 := fun z hz s hs ↦ by
    have hn := (hg.inverse_spec (hfW hz)).2.2
    have hQn : ‖Q (τ z, s)‖ ≤ 1 / 2 := (hQb _ (hτmem z hz) s hs).trans <| max_le
      (norm_prod_le_iff.2 ⟨b1 s hs, b2 s hs⟩) (norm_prod_le_iff.2 ⟨b1' s hs, b2' s hs⟩)
    exact ⟨(norm_add_le _ _).trans (by linarith [norm_fst_le (Q (τ z, s))] :
        ‖k (f z)‖ + ‖D (τ z, s)‖ ≤ 1),
      (norm_add_le _ _).trans (by linarith [norm_snd_le (Q (τ z, s))] :
        ‖k (f z)‖ + ‖D' (τ z, s)‖ ≤ 1)⟩
  have hB : ContinuousOn B (segment ℝ u v ×ˢ Icc 0 ε) := by
    have hkf : ContinuousOn (fun p : V × ℝ ↦ k (f p.1)) (segment ℝ u v ×ˢ Icc 0 ε) :=
      (hg.continuousOn_inverse.comp hfc hfW).comp continuous_fst.continuousOn fun p hp ↦ hp.1
    have harg : ContinuousOn (fun p : V × ℝ ↦ (τ p.1, p.2)) (segment ℝ u v ×ˢ Icc 0 ε) :=
      ((hτ.comp continuous_fst).prodMk continuous_snd).continuousOn
    exact (hg.isPL.continuousOn.comp (hkf.add (hD.comp harg fun p hp ↦ ⟨hτmem _ hp.1, hp.2⟩))
        fun p hp ↦ mem_cube_of_norm_le (hnorm _ hp.1 _ hp.2).1).prodMk
      (hg.isPL.continuousOn.comp (hkf.add (hD'.comp harg fun p hp ↦ ⟨hτmem _ hp.1, hp.2⟩))
        fun p hp ↦ mem_cube_of_norm_le (hnorm _ hp.1 _ hp.2).2)
  have hB0 : ∀ z ∈ segment ℝ u v, B (z, 0) = (f z, f z) := fun z hz ↦ by
    simp [B, D, D', k, hQ0, (hg.inverse_spec (hfW hz)).2.1]
  have hBW : ∀ z ∈ segment ℝ u v, ∀ s ∈ Ioc 0 ε, (B (z, s)).1 ∈ W \ X ∧
      (B (z, s)).2 ∈ W \ X ∧ (B (z, s)).1 ≠ (B (z, s)).2 := fun z hz s hs ↦ by
    obtain ⟨w1, x1⟩ := hg.move (hfW hz) (hfO hz).2 (hnorm z hz s (Ioc_subset_Icc_self hs)).1
    obtain ⟨w2, x2⟩ := hg.move (hfW hz) (hfO hz).2 (hnorm z hz s (Ioc_subset_Icc_self hs)).2
    obtain ⟨m1, m2, m3⟩ := hQM _ (hτmem z hz) s hs
    exact ⟨⟨w1, fun hx ↦ m1 (x1.1 hx)⟩, ⟨w2, fun hx ↦ m2 (x2.1 hx)⟩, fun e ↦ m3 <|
      add_left_cancel (hg.isPL.1 (mem_cube_of_norm_le (hnorm z hz s (Ioc_subset_Icc_self hs)).1)
        (mem_cube_of_norm_le (hnorm z hz s (Ioc_subset_Icc_self hs)).2) e)⟩
  have hBu : ∀ s ∈ Icc 0 ε, B (u, s) = Au (u, s) := fun s hs ↦ by
    simp only [B, D, D', hτu, (hQe s hs).1, g1 s hs, g2 s hs]
  have hBv : ∀ s ∈ Icc 0 ε, B (v, s) = Av (v, s) := fun s hs ↦ by
    simp only [B, D, D', hτv, (hQe s hs).2, g1' s hs, g2' s hs]
  let P' : V → ℝ → Sym2 E := fun z s ↦
    if z ∈ K then P z s else s((B (z, s)).1, (B (z, s)).2)
  have hP' : ∀ z ∈ K, P' z = P z := fun z hz ↦ funext fun s ↦ if_pos hz
  have hBP : ∀ z ∈ segment ℝ u v, ∀ s ∈ Ioc 0 ε,
      P' z s = s((B (z, s)).1, (B (z, s)).2) := by
    intro z hz s hs
    by_cases hzK : z ∈ K
    · rw [show P' z s = P z s from if_pos hzK]
      rcases (hKT ▸ ⟨hzK, hz⟩ : z ∈ ({u, v} : Set V)) with rfl | rfl
      · rw [hBu s (Ioc_subset_Icc_self hs)]
        exact (hAuP _ huM s ⟨hs.1, hs.2.trans hεu'⟩).2.2.1
      · rw [hBv s (Ioc_subset_Icc_self hs)]
        exact (hAvP _ hvN s ⟨hs.1, hs.2.trans hεv'⟩).2.2.1
    · exact if_neg hzK
  refine ⟨P', hP', fun y hy hyS ↦ ?_⟩
  by_cases hyT : y ∈ segment ℝ u v
  · by_cases hyK : y ∈ K
    · have hend : ∀ (w x : V) (A : V × ℝ → E × E) (M : Set V) (ε' : ℝ), M ∈ 𝓝[K] w → ε ≤ ε' →
          w ≠ x → ({u, v} : Set V) = {w, x} → ContinuousOn A (M ×ˢ Icc 0 ε') →
          (∀ z ∈ M, A (z, 0) = (f z, f z)) → (∀ z ∈ M, ∀ s ∈ Ioc 0 ε', (A (z, s)).1 ∈ W \ X ∧
            (A (z, s)).2 ∈ W \ X ∧ P z s = s((A (z, s)).1, (A (z, s)).2) ∧
              (A (z, s)).1 ≠ (A (z, s)).2) →
          (∀ s ∈ Icc 0 ε, B (w, s) = A (w, s)) →
            HasPairs W X f (K ∪ segment ℝ u v) P' w := by
        intro w x A M ε' hM hle hwx hset hA hA0 hAP hBw
        refine hasPairs_union hK hT (inter_mem hM self_mem_nhdsWithin)
          (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hwx)))
          hε (hA.mono (prod_mono inter_subset_left (Icc_subset_Icc le_rfl hle)))
          (fun z hz ↦ hA0 z hz.1) (fun z hz s hs ↦ ?_)
          (hB.mono (prod_mono inter_subset_left Subset.rfl)) (fun z hz ↦ hB0 z hz.1)
          (fun z hz s hs ↦ ⟨(hBW z hz.1 s hs).1, (hBW z hz.1 s hs).2.1, hBP z hz.1 s hs,
            (hBW z hz.1 s hs).2.2⟩) ?_
        · obtain ⟨e1, e2, e3, e4⟩ := hAP z hz.1 s ⟨hs.1, hs.2.trans hle⟩
          exact ⟨e1, e2, by rw [hP' z hz.2, e3], e4⟩
        · rintro z ⟨-, -, hzx⟩ hzKT s hs
          rcases (hset ▸ hKT ▸ hzKT : z ∈ ({w, x} : Set V)) with rfl | hzx'
          · exact (hBw s hs).symm
          · exact absurd hzx' hzx
      rcases (hKT ▸ ⟨hyK, hyT⟩ : y ∈ ({u, v} : Set V)) with rfl | rfl
      · exact hend _ v Au M εu hM hεu' huv rfl hAu hAu0 hAuP hBu
      · exact hend _ u Av N εv hN hεv' huv.symm (pair_comm _ _) hAv hAv0 hAvP hBv
    · refine HasPairs.of_mem_nhdsWithin ⟨segment ℝ u v, self_mem_nhdsWithin, ε, hε, B, hB, hB0,
        fun z hz s hs ↦ ⟨(hBW z hz s hs).1, (hBW z hz s hs).2.1, hBP z hz s hs,
          (hBW z hz s hs).2.2⟩⟩
        (mem_nhdsWithin.2 ⟨Kᶜ, hK.isOpen_compl, hyK, ?_⟩)
      rintro z ⟨hz, hzK | hzT⟩
      exacts [absurd hzK hz, hzT]
  · have hyK : y ∈ K := hy.resolve_right hyT
    exact ((h y hyK hyS).congr (eventually_nhdsWithin_of_forall hP')).union_of_notMem hT hyT

omit [NormedSpace ℝ V] in
/-- Pushed pairs are extended along a retraction of `T` without the point `c` onto `K ∩ T`. -/
theorem exists_pairs_retract (hg : IsPatch W X g O) (hXW : X ⊆ W) (hK : IsClosed K)
    (hT : IsClosed T) (hfc : ContinuousOn f T) (hfO : MapsTo f T (O ∩ X)) {c : V}
    {r : V → V} (hr : ContinuousOn r (T \ {c})) (hrm : MapsTo r (T \ {c}) (K ∩ T))
    (hrid : ∀ z ∈ K ∩ T, r z = z) {S : Set V} (hS : ∀ z ∈ K ∩ T, z ∉ S)
    (h : ∀ y ∈ K, y ∉ S → HasPairs W X f K P y) :
    ∃ P', EqOn P' P K ∧ ∀ y ∈ K ∪ T, y ∉ S → y ≠ c → HasPairs W X f (K ∪ T) P' y := by
  classical
  let k := invFunOn g (Icc (-1 : Fin 4 → ℝ) 1)
  have hfW : MapsTo f T (O ∩ W) := fun z hz ↦ ⟨(hfO hz).1, hXW (hfO hz).2⟩
  let sh : V → E → E := fun z e ↦ g (k e - k (f (r z)) + k (f z))
  have hsh : ∀ z ∈ T \ {c}, ∀ e ∈ O ∩ W, sh z e ∈ W ∧ (e ∉ X → sh z e ∉ X) ∧
      k e - k (f (r z)) + k (f z) ∈ Icc (-1 : Fin 4 → ℝ) 1 := by
    intro z hz e he
    have hp : r z ∈ T := (hrm hz).2
    obtain ⟨a2, a3⟩ := (hg.mem_iff_inverse (hfW hp)).1 (hfO hp).2
    obtain ⟨b2, b3⟩ := (hg.mem_iff_inverse (hfW hz.1)).1 (hfO hz.1).2
    have hn : ‖k e - k (f (r z)) + k (f z)‖ ≤ 1 := by
      refine (norm_add_le _ _).trans ?_
      linarith [norm_sub_le (k e) (k (f (r z))), (hg.inverse_spec he).2.2,
        (hg.inverse_spec (hfW hp)).2.2, (hg.inverse_spec (hfW hz.1)).2.2]
    refine ⟨hg.image_subset (mem_image_of_mem g (mem_cube_of_norm_le hn)), fun heX hX ↦ heX ?_,
      mem_cube_of_norm_le hn⟩
    refine (hg.mem_iff_inverse he).2 ?_
    simpa [k, a2, a3, b2, b3] using (hg.mem_iff _ (mem_cube_of_norm_le hn)).1 hX
  let P' : V → ℝ → Sym2 E := fun z s ↦
    if z ∈ K then P z s else (P (r z) s).map (sh z)
  have hP' : ∀ z ∈ K, P' z = P z := fun z hz ↦ funext fun s ↦ if_pos hz
  refine ⟨P', hP', fun y hy hyS hyc ↦ ?_⟩
  by_cases hyT : y ∈ T
  swap
  · have hyK : y ∈ K := hy.resolve_right hyT
    exact ((h y hyK hyS).congr (eventually_nhdsWithin_of_forall hP')).union_of_notMem hT hyT
  have hp := hrm ⟨hyT, hyc⟩
  obtain ⟨M, hM, ε, hε, A, hA, hA0, hAO, hAP⟩ :=
    (h (r y) hp.1 (hS _ hp)).exists_mapsTo hp.1 hg.isOpen (hfO hp.2).1
  let N : Set V := (T \ {c}) ∩ r ⁻¹' M
  have hN : N ∈ 𝓝[T] y := by
    have h1 : T \ {c} ∈ 𝓝[T] y :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hyc))
    exact inter_mem h1 (nhdsWithin_le_of_mem h1 (tendsto_nhdsWithin_iff.2
      ⟨hr y ⟨hyT, hyc⟩, eventually_nhdsWithin_of_forall fun z hz ↦ (hrm hz).1⟩ hM))
  have hAW : ∀ z ∈ N, ∀ s ∈ Icc 0 ε, (A (r z, s)).1 ∈ O ∩ W ∧ (A (r z, s)).2 ∈ O ∩ W := by
    intro z hz s hs
    rcases hs.1.eq_or_lt with rfl | hs0
    · rw [hA0 _ hz.2]
      exact ⟨hfW (hrm hz.1).2, hfW (hrm hz.1).2⟩
    · have hmem : (r z, s) ∈ M ×ˢ Icc 0 ε := ⟨hz.2, hs⟩
      exact ⟨⟨(hAO hmem).1, (hAP _ hz.2 s ⟨hs0, hs.2⟩).1.1⟩,
        ⟨(hAO hmem).2, (hAP _ hz.2 s ⟨hs0, hs.2⟩).2.1.1⟩⟩
  let B : V × ℝ → E × E := fun p ↦
    (sh p.1 (A (r p.1, p.2)).1, sh p.1 (A (r p.1, p.2)).2)
  have hB : ContinuousOn B (N ×ˢ Icc 0 ε) := by
    have hN' : N ⊆ T \ {c} := inter_subset_left
    have hkf : ContinuousOn (fun p : V × ℝ ↦ k (f p.1)) (N ×ˢ Icc 0 ε) :=
      (hg.continuousOn_inverse.comp (hfc.mono (hN'.trans sdiff_subset))
        fun z hz ↦ hfW (hN' hz).1).comp continuous_fst.continuousOn fun p hp ↦ hp.1
    have hr' : ContinuousOn (fun p : V × ℝ ↦ r p.1) (N ×ˢ Icc 0 ε) :=
      (hr.mono hN').comp continuous_fst.continuousOn fun p hp ↦ hp.1
    have hkr : ContinuousOn (fun p : V × ℝ ↦ k (f (r p.1))) (N ×ˢ Icc 0 ε) :=
      hg.continuousOn_inverse.comp (hfc.comp hr' fun p hp ↦ (hrm (hN' hp.1)).2)
        fun p hp ↦ hfW (hrm (hN' hp.1)).2
    have hψ : ContinuousOn (fun p : V × ℝ ↦ A (r p.1, p.2)) (N ×ˢ Icc 0 ε) :=
      hA.comp (hr'.prodMk continuous_snd.continuousOn) fun p hp ↦ ⟨hp.1.2, hp.2⟩
    have hcube : ∀ z ∈ N, ∀ e ∈ O ∩ W, k e - k (f (r z)) + k (f z) ∈ Icc (-1 : Fin 4 → ℝ) 1 :=
      fun z hz e he ↦ mem_cube_of_norm_le <| (norm_add_le _ _).trans (by
        linarith [norm_sub_le (k e) (k (f (r z))), (hg.inverse_spec he).2.2,
          (hg.inverse_spec (hfW (hrm hz.1).2)).2.2, (hg.inverse_spec (hfW hz.1.1)).2.2])
    exact (hg.isPL.continuousOn.comp
        (((hg.continuousOn_inverse.comp hψ.fst fun p hp ↦ (hAW _ hp.1 _ hp.2).1).sub hkr).add hkf)
        fun p hp ↦ hcube _ hp.1 _ (hAW _ hp.1 _ hp.2).1).prodMk
      (hg.isPL.continuousOn.comp
        (((hg.continuousOn_inverse.comp hψ.snd fun p hp ↦ (hAW _ hp.1 _ hp.2).2).sub hkr).add hkf)
        fun p hp ↦ hcube _ hp.1 _ (hAW _ hp.1 _ hp.2).2)
  have hB0 : ∀ z ∈ N, B (z, 0) = (f z, f z) := fun z hz ↦ by
    simp [B, sh, k, hA0 _ hz.2, (hg.inverse_spec (hfW hz.1.1)).2.1]
  have hBK : ∀ z ∈ N, z ∈ K → ∀ s ∈ Icc 0 ε, B (z, s) = A (z, s) := fun z hz hzK s hs ↦ by
    have hrz : r z = z := hrid z ⟨hzK, hz.1.1⟩
    obtain ⟨e1, e2⟩ := hAW z hz s hs
    rw [hrz] at e1 e2
    simp [B, sh, k, hrz, (hg.inverse_spec e1).2.1, (hg.inverse_spec e2).2.1]
  have hBP : ∀ z ∈ N, ∀ s ∈ Ioc 0 ε,
      (B (z, s)).1 ∈ W \ X ∧ (B (z, s)).2 ∈ W \ X ∧ P' z s = s((B (z, s)).1, (B (z, s)).2) ∧
        (B (z, s)).1 ≠ (B (z, s)).2 := by
    intro z hz s hs
    obtain ⟨e1, e2, e3, e4⟩ := hAP _ hz.2 s hs
    obtain ⟨o1, o2⟩ := hAW z hz s (Ioc_subset_Icc_self hs)
    obtain ⟨s1, t1, u1⟩ := hsh z hz.1 _ o1
    obtain ⟨s2, t2, u2⟩ := hsh z hz.1 _ o2
    refine ⟨⟨s1, t1 e1.2⟩, ⟨s2, t2 e2.2⟩, ?_, fun e ↦ e4 ?_⟩
    rotate_left
    · have := sub_left_inj.1 (add_right_cancel (hg.isPL.1 u1 u2 e))
      rw [← (hg.inverse_spec o1).2.1, ← (hg.inverse_spec o2).2.1]
      exact congrArg g this
    by_cases hzK : z ∈ K
    · rw [show P' z s = P z s from if_pos hzK, hBK z hz hzK s (Ioc_subset_Icc_self hs)]
      have hrz : r z = z := hrid z ⟨hzK, hz.1.1⟩
      rwa [hrz] at e3
    · rw [show P' z s = (P (r z) s).map (sh z) from if_neg hzK, e3]
      rfl
  by_cases hyK : y ∈ K
  · have hry : r y = y := hrid y ⟨hyK, hyT⟩
    rw [hry] at hM
    exact hasPairs_union hK hT (inter_mem hM self_mem_nhdsWithin) hN hε
      (hA.mono (prod_mono inter_subset_left Subset.rfl)) (fun z hz ↦ hA0 z hz.1)
      (fun z hz s hs ↦ by
        obtain ⟨e1, e2, e3, e4⟩ := hAP z hz.1 s hs
        exact ⟨e1, e2, by rw [hP' z hz.2, e3], e4⟩)
      hB hB0 hBP fun z hz hzKT s hs ↦ (hBK z hz.2 hzKT.1 s hs).symm
  · refine HasPairs.of_mem_nhdsWithin ⟨N, hN, ε, hε, B, hB, hB0, hBP⟩
      (mem_nhdsWithin.2 ⟨Kᶜ, hK.isOpen_compl, hyK, ?_⟩)
    rintro z ⟨hz, hzK | hzT⟩
    exacts [absurd hzK hz, hzT]

end HandleCalculus.LineField

end
