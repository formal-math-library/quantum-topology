import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.BordismPresentation.Generation.Morse.NormalForm
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Points of smaller value near a saddle

Near a point where the differential of a real function does not vanish, and near a non-degenerate
critical point of index at least two, the points of smaller value form, in arbitrarily small open
neighbourhoods, a non-empty path-connected set.  No normal form of the function is used: along a
negative subspace the function is concave, along a positive one convex.

## Main results

* `FurtherProofs.DInvariant.isPathConnected_of_forall_segment`: path connectedness through a
  slice.
* `FurtherProofs.DInvariant.exists_isPathConnected_sublevel_of_regular`,
  `FurtherProofs.DInvariant.exists_isPathConnected_sublevel_of_saddle`. -/

open Set Filter Metric Topology

noncomputable section

namespace FurtherProofs.DInvariant

/-- A subset of a product every point of which is joined to the slice at `σ` inside its fibre
is path-connected when its part in the slice is. -/
theorem isPathConnected_of_forall_segment {P B : Type*} [TopologicalSpace P]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {S : Set (P × B)} {T : Set P} {σ : B}
    (hT : IsPathConnected T) (hTS : ∀ a ∈ T, (a, σ) ∈ S)
    (hS : ∀ z ∈ S, z.1 ∈ T ∧ ∀ b ∈ segment ℝ z.2 σ, (z.1, b) ∈ S) : IsPathConnected S := by
  obtain ⟨a₀, ha₀, hj⟩ := hT
  refine ⟨(a₀, σ), hTS a₀ ha₀, fun {z} hz => ?_⟩
  obtain ⟨hzT, hseg⟩ := hS z hz
  have h1 : JoinedIn S (a₀, σ) (z.1, σ) :=
    ((hj hzT).map (f := fun a => (a, σ)) (continuous_id.prodMk continuous_const)).mono
      (by rintro _ ⟨a, ha, rfl⟩; exact hTS a ha)
  have h2 : JoinedIn S (z.1, σ) z :=
    ((JoinedIn.of_segment_subset (subset_refl (segment ℝ σ z.2))).map (f := fun b => (z.1, b))
      (continuous_const.prodMk continuous_id)).mono
      (by rintro _ ⟨b, hb, rfl⟩; exact hseg b (segment_symm ℝ σ z.2 ▸ hb))
  exact h1.trans h2

end FurtherProofs.DInvariant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ} {p : E}

namespace FurtherProofs.DInvariant

/-- Along a segment where the function is differentiable the derivative is the differential. -/
private theorem hasDerivAt_line {z u : E} {t : ℝ} {f' : E →L[ℝ] ℝ}
    (h : HasFDerivAt g f' (z + t • u)) : HasDerivAt (fun s : ℝ => g (z + s • u)) (f' u) t := by
  refine h.comp_hasDerivAt t ?_
  simpa using ((hasDerivAt_id t).smul_const u).const_add z

/-- Along a segment where the differential is differentiable the second derivative is the second
differential. -/
private theorem hasDerivAt_fderiv_line {z u : E} {t : ℝ} {f'' : E →L[ℝ] E →L[ℝ] ℝ}
    (h : HasFDerivAt (fderiv ℝ g) f'' (z + t • u)) :
    HasDerivAt (fun s : ℝ => fderiv ℝ g (z + s • u) u) (f'' u u) t := by
  have hl : HasDerivAt (fun s : ℝ => z + s • u) u t := by
    simpa using ((hasDerivAt_id t).smul_const u).const_add z
  have h2 : HasFDerivAt (fun x => fderiv ℝ g x u) (f''.flip u) (z + t • u) :=
    (h.clm_apply (hasFDerivAt_const u _)).congr_fderiv (by simp)
  exact h2.comp_hasDerivAt t hl

/-- **Regular points**: the points of smaller value near a point with non-zero differential. -/
theorem exists_isPathConnected_sublevel_of_regular (hg : ContDiffAt ℝ 1 g p)
    (hd : fderiv ℝ g p ≠ 0) {N : Set E} (hN : N ∈ 𝓝 p) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ U ⊆ N ∧ IsPathConnected (U ∩ {z | g z < g p}) := by
  set L := fderiv ℝ g p
  obtain ⟨v, hv⟩ : ∃ v, 0 < L v := by
    by_contra! h
    exact hd (ContinuousLinearMap.ext fun u => le_antisymm (h u) (by simpa using h (-u)))
  have hev : ∀ᶠ z in 𝓝 p, z ∈ N ∧ ContDiffAt ℝ 1 g z ∧ 0 < fderiv ℝ g z v := by
    refine (show ∀ᶠ z in 𝓝 p, z ∈ N from hN).and ((hg.eventually (by simp)).and ?_)
    have hcont : ContinuousAt (fun z => fderiv ℝ g z v) p :=
      ((ContinuousLinearMap.apply ℝ ℝ v).continuous.continuousAt).comp
        (hg.fderiv_right (m := 0) le_rfl).continuousAt
    exact hcont.eventually (eventually_gt_nhds hv)
  let K : Submodule ℝ E := LinearMap.ker L.toLinearMap
  let Φ : ↥K × ℝ → E := fun q => p + (q.1 : E) + q.2 • v
  have hΦ : Continuous Φ := by fun_prop
  obtain ⟨ρ, hρ, hρP⟩ := Metric.eventually_nhds_iff.1 hev
  set R := ρ / (2 * (‖v‖ + 1)) with hRdef
  have hR : 0 < R := by positivity
  have hΦball : ∀ q : K × ℝ, ‖(q.1 : E)‖ < ρ / 2 → |q.2| ≤ R → dist (Φ q) p < ρ := by
    intro q hq hq'
    rw [dist_eq_norm, show Φ q - p = (q.1 : E) + q.2 • v by simp [Φ, add_assoc]]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_eq_abs]
    have : |q.2| * ‖v‖ ≤ R * (‖v‖ + 1) :=
      mul_le_mul hq' (by linarith) (norm_nonneg _) hR.le
    rw [show R * (‖v‖ + 1) = ρ / 2 by rw [hRdef]; field_simp] at this
    linarith
  -- strictly increasing along `v`
  have hmono : ∀ w : K, ‖(w : E)‖ < ρ / 2 →
      StrictMonoOn (fun s : ℝ => g (p + (w : E) + s • v)) (Icc (-R) R) := fun w hw => by
    have hC : ∀ s ∈ Icc (-R) R, ContDiffAt ℝ 1 g (Φ (w, s)) ∧ 0 < fderiv ℝ g (Φ (w, s)) v :=
      fun s hs => (hρP (hΦball (w, s) hw (abs_le.2 hs))).2
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (f' := fun s => fderiv ℝ g (Φ (w, s)) v) (fun s hs => ?_)
      (fun s hs => ?_) fun s hs => (hC s (interior_subset hs)).2
    · exact (hasDerivAt_line (((hC s hs).1.differentiableAt one_ne_zero).hasFDerivAt)
        ).continuousAt.continuousWithinAt
    · exact (hasDerivAt_line
        (((hC s (interior_subset hs)).1.differentiableAt one_ne_zero).hasFDerivAt)).hasDerivWithinAt
  -- a lower slice
  have h0 : ‖((0 : ↥K) : E)‖ < ρ / 2 := by simpa using half_pos hρ
  have hσlt : g (p + (-(R / 2)) • v) < g p := by
    have h1 := hmono 0 h0 (show -(R / 2) ∈ Icc (-R) R from
      ⟨by linarith, by linarith⟩) (show (0 : ℝ) ∈ Icc (-R) R from ⟨by linarith, hR.le⟩)
      (by linarith)
    simpa using h1
  have hσcont : ContinuousAt (fun w : E => g (p + w + (-(R / 2)) • v)) 0 := by
    refine ContinuousAt.comp ?_ (by fun_prop)
    have h := (hρP (hΦball (0, -(R / 2)) h0
      (by rw [abs_neg, abs_of_pos (half_pos hR)]; linarith))).2.1.continuousAt
    simpa [Φ] using h
  obtain ⟨r₀, hr₀, hr₀lt⟩ := Metric.eventually_nhds_iff.1
    (hσcont.eventually (eventually_lt_nhds (by simpa using hσlt)))
  set r := min r₀ (ρ / 2)
  have hr : 0 < r := lt_min hr₀ (half_pos hρ)
  -- the neighbourhood: coordinates `L / L v` and the rest
  let s : E → ℝ := fun z => L (z - p) / L v
  let w : E → E := fun z => z - p - s z • v
  have hwK : ∀ z, L (w z) = 0 := fun z => by
    simp [w, s, div_mul_cancel₀ _ hv.ne']
  have hback : ∀ z, Φ (⟨w z, hwK z⟩, s z) = z := fun z => by simp [Φ, w]; abel
  refine ⟨{z | |s z| < R ∧ ‖w z‖ < r}, ?_, by simp [s, w, hR, hr], fun z hz => ?_, ?_⟩
  · have hs : Continuous s := by fun_prop
    exact (isOpen_lt hs.abs continuous_const).inter
      (isOpen_lt (by fun_prop : Continuous fun z => ‖w z‖) continuous_const)
  · rw [← hback z]
    exact (hρP (hΦball (⟨w z, hwK z⟩, s z) (hz.2.trans_le (min_le_right _ _)) hz.1.le)).1
  · have hS : IsPathConnected
        {q : K × ℝ | ‖(q.1 : E)‖ < r ∧ |q.2| < R ∧ g (Φ q) < g p} := by
      refine isPathConnected_of_forall_segment (T := {w : K | ‖(w : E)‖ < r}) (σ := -(R / 2))
        ?_ (fun a ha => ⟨ha, by rw [abs_neg, abs_of_pos (half_pos hR)]; linarith,
          hr₀lt (by simpa [dist_eq_norm] using ha.trans_le (min_le_left _ _))⟩) fun q hq => ?_
      · rw [show {w : K | ‖(w : E)‖ < r} = ball 0 r by ext; simp]
        exact (convex_ball 0 r).isPathConnected ⟨0, mem_ball_self hr⟩
      · refine ⟨hq.1, fun b hb => ⟨hq.1, ?_, ?_⟩⟩
        · obtain ⟨h1, h2⟩ := abs_lt.1 hq.2.1
          exact abs_lt.2 ((convex_Ioo (-R) R).segment_subset ⟨h1, h2⟩
            ⟨by linarith, by linarith⟩ hb)
        · have hm := hmono q.1 (hq.1.trans_le (min_le_right _ _))
          have hbI : b ∈ Icc (-R) R := (convex_Icc (-R) R).segment_subset (abs_le.1 hq.2.1.le)
            ⟨by linarith, by linarith⟩ hb
          rw [segment_eq_uIcc] at hb
          rcases le_sup_iff.1 hb.2 with hle | hle
          · exact (hm.monotoneOn hbI (abs_le.1 hq.2.1.le) hle).trans_lt hq.2.2
          · exact (hm.monotoneOn hbI ⟨by linarith, by linarith⟩ hle).trans_lt
              (hr₀lt (by simpa [dist_eq_norm] using hq.1.trans_le (min_le_left _ _)))
    convert hS.image hΦ using 1
    ext z
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨(⟨w z, hwK z⟩, s z), ⟨h2, h1, by rw [hback]; exact h3⟩, hback z⟩
    · rintro ⟨⟨⟨a, ha⟩, b⟩, ⟨h1, h2, h3⟩, rfl⟩
      have hsb : s (Φ (⟨a, ha⟩, b)) = b := by
        simp [s, Φ, add_assoc, show L a = 0 from ha, hv.ne']
      have hwb : w (Φ (⟨a, ha⟩, b)) = a := by
        rw [show w (Φ (⟨a, ha⟩, b)) = Φ (⟨a, ha⟩, b) - p - s (Φ (⟨a, ha⟩, b)) • v from rfl, hsb]
        simp [Φ, add_assoc]
      exact ⟨⟨by rw [hsb]; exact h2, by rw [hwb]; exact h1⟩, h3⟩

end FurtherProofs.DInvariant

open FurtherProofs.DInvariant.BordismPresentation.Handle (quad)

namespace FurtherProofs.DInvariant

/-- In coordinates in which the second derivative is `2 (‖y‖² - ‖x‖²)` the function decreases
strictly off the origin along the first factor and is convex along the second, on a small ball. -/
private theorem exists_concave_convex (hg : ContDiffAt ℝ 2 g p) (hd : fderiv ℝ g p = 0)
    {k l : ℕ} (B : E ≃L[ℝ] EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l))
    (hB : ∀ u, (1 / 2) * fderiv ℝ (fderiv ℝ g) p u u = quad (B u)) {N : Set E} (hN : N ∈ 𝓝 p) :
    ∃ δ > 0, (∀ x, ‖x‖ < δ → p + B.symm x ∈ N) ∧
      (∀ a, ‖a‖ < δ → a ≠ 0 → g (p + B.symm (a, 0)) < g p) ∧
      ∀ a b, ‖a‖ < δ → ‖b‖ < δ →
        ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t : ℝ => g (p + B.symm (a, t • b))) ∧
        g p ≤ g (p + B.symm (0, b)) := by
  set H := fderiv ℝ (fderiv ℝ g) p
  let A : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l) →L[ℝ] E := B.symm
  set c := ‖A‖ + 1 with hcdef
  have hc : 0 < c := by positivity
  have hev : ∀ᶠ z in 𝓝 p, z ∈ N ∧ ContDiffAt ℝ 2 g z ∧
      ‖fderiv ℝ (fderiv ℝ g) z - H‖ < 1 / c ^ 2 := by
    refine (show ∀ᶠ z in 𝓝 p, z ∈ N from hN).and ((hg.eventually (by simp)).and ?_)
    have hcont : ContinuousAt (fderiv ℝ (fderiv ℝ g)) p :=
      ((hg.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) le_rfl).continuousAt
    filter_upwards [hcont.eventually (ball_mem_nhds H (by positivity : (0 : ℝ) < 1 / c ^ 2))]
      with z hz
    exact lt_of_eq_of_lt (dist_eq_norm (E := E →L[ℝ] E →L[ℝ] ℝ) _ H).symm hz
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1 ((show ContinuousAt
    (fun x => p + A x) 0 by fun_prop).tendsto.eventually (show ∀ᶠ z in 𝓝 (p + A 0), _ from by
      rw [map_zero, add_zero]; exact hev))
  have hP : ∀ x, ‖x‖ < δ → p + A x ∈ N ∧ ContDiffAt ℝ 2 g (p + A x) ∧
      ‖fderiv ℝ (fderiv ℝ g) (p + A x) - H‖ < 1 / c ^ 2 := fun x hx => hδP (by simpa using hx)
  -- second derivatives along the two factors
  have hQ : ∀ x d, ‖x‖ < δ →
      |fderiv ℝ (fderiv ℝ g) (p + A x) (A d) (A d) - 2 * quad d| ≤ ‖d‖ ^ 2 := by
    intro x d hx
    have h1 : 2 * quad d = H (A d) (A d) := by
      have e := hB (A d)
      rw [show B (A d) = d from B.apply_symm_apply d] at e
      linarith
    rw [h1]
    refine le_trans (le_of_eq_of_le (by simp [Real.norm_eq_abs])
      ((fderiv ℝ (fderiv ℝ g) (p + A x) - H).le_opNorm₂ (A d) (A d))) ?_
    have hA : ‖A d‖ ≤ c * ‖d‖ := (A.le_opNorm d).trans (by
      rw [hcdef]
      nlinarith [norm_nonneg d])
    calc ‖fderiv ℝ (fderiv ℝ g) (p + A x) - H‖ * ‖A d‖ * ‖A d‖
        ≤ (1 / c ^ 2) * (c * ‖d‖) * (c * ‖d‖) := by gcongr; exact (hP x hx).2.2.le
      _ = ‖d‖ ^ 2 := by field_simp
  let γ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l) →
      EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l) → ℝ → ℝ :=
    fun x d t => g (p + A (x + t • d))
  have hd1 : ∀ x d t, ‖x + t • d‖ < δ →
      HasDerivAt (γ x d) (fderiv ℝ g (p + A (x + t • d)) (A d)) t ∧
      HasDerivAt (fun t => fderiv ℝ g (p + A (x + t • d)) (A d))
        (fderiv ℝ (fderiv ℝ g) (p + A (x + t • d)) (A d) (A d)) t := by
    intro x d t hx
    obtain ⟨-, hC, -⟩ := hP _ hx
    have e : ∀ s : ℝ, p + A (x + s • d) = (p + A x) + s • A d := fun s => by
      rw [map_add, map_smul, add_assoc]
    have hf1 := (hC.differentiableAt (by norm_num)).hasFDerivAt
    have hf2 := ((hC.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    simp only [γ, e] at hf1 hf2 ⊢
    exact ⟨hasDerivAt_line hf1, hasDerivAt_fderiv_line hf2⟩
  -- concave along the negative factor
  have hA0 : ∀ a : EuclideanSpace ℝ (Fin k), ‖a‖ < δ → a ≠ 0 → g (p + A (a, 0)) < g p := by
    intro a ha hne
    have hball : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) + t • (a, 0)‖ < δ := by
      intro t ht
      rw [zero_add, norm_smul, Real.norm_of_nonneg ht.1]
      refine lt_of_le_of_lt ?_ ha
      simpa [Prod.norm_def] using mul_le_of_le_one_left (norm_nonneg a) ht.2
    have hanti : StrictAntiOn
        (fun t : ℝ => fderiv ℝ g (p + A (0 + t • (a, 0))) (A (a, 0))) (Icc 0 1) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
        (fun t ht => (hd1 0 (a, 0) t (hball t ht)).2.continuousAt.continuousWithinAt)
        (fun t ht => (hd1 0 (a, 0) t (hball t (interior_subset ht))).2.hasDerivWithinAt)
        fun t ht => ?_
      have h := abs_le.1 (hQ _ (a, 0) (hball t (interior_subset ht)))
      have hn : 0 < ‖a‖ := norm_pos_iff.2 hne
      simp only [quad, norm_zero, Prod.norm_def] at h
      rw [max_eq_left hn.le] at h
      nlinarith [h.2]
    have hz : fderiv ℝ g (p + A (0 + (0 : ℝ) • (a, 0))) (A (a, 0)) = 0 := by simp [hd]
    have hmain : StrictAntiOn (γ 0 (a, 0)) (Icc 0 1) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
        (fun t ht => (hd1 0 (a, 0) t (hball t ht)).1.continuousAt.continuousWithinAt)
        (fun t ht => (hd1 0 (a, 0) t (hball t (interior_subset ht))).1.hasDerivWithinAt)
        fun t ht => ?_
      rw [interior_Icc] at ht
      have := hanti (left_mem_Icc.2 zero_le_one) ⟨ht.1.le, ht.2.le⟩ ht.1
      simp only at this
      rwa [hz] at this
    simpa [γ] using hmain (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  -- convex along the positive factor
  have hconv : ∀ (a : EuclideanSpace ℝ (Fin k)) (b : EuclideanSpace ℝ (Fin l)),
      ‖a‖ < δ → ‖b‖ < δ → ConvexOn ℝ (Icc 0 1) (γ (a, 0) (0, b)) ∧
        (a = 0 → MonotoneOn (γ (a, 0) (0, b)) (Icc 0 1)) := by
    intro a b ha hb
    have hball : ∀ t ∈ Icc (0 : ℝ) 1, ‖((a, 0) : EuclideanSpace ℝ (Fin k) ×
        EuclideanSpace ℝ (Fin l)) + t • (0, b)‖ < δ := by
      intro t ht
      simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add, Prod.norm_def]
      refine max_lt ha ?_
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg b) ht.2).trans_lt hb
    have hpos : ∀ t ∈ interior (Icc (0 : ℝ) 1),
        0 ≤ fderiv ℝ (fderiv ℝ g) (p + A ((a, 0) + t • (0, b))) (A (0, b)) (A (0, b)) := by
      intro t ht
      have h := abs_le.1 (hQ _ (0, b) (hball t (interior_subset ht)))
      simp only [quad, norm_zero, Prod.norm_def] at h
      rw [max_eq_right (norm_nonneg b)] at h
      nlinarith [h.1, sq_nonneg ‖b‖]
    refine ⟨convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (fun t ht => (hd1 _ _ t (hball t ht)).1.continuousAt.continuousWithinAt)
      (fun t ht => (hd1 _ _ t (hball t (interior_subset ht))).1.hasDerivWithinAt)
      (fun t ht => (hd1 _ _ t (hball t (interior_subset ht))).2.hasDerivWithinAt) hpos, ?_⟩
    rintro rfl
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1)
      (fun t ht => (hd1 _ _ t (hball t ht)).2.continuousAt.continuousWithinAt)
      (fun t ht => (hd1 _ _ t (hball t (interior_subset ht))).2.hasDerivWithinAt) hpos
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht => (hd1 _ _ t (hball t ht)).1.continuousAt.continuousWithinAt)
      (fun t ht => (hd1 _ _ t (hball t (interior_subset ht))).1.hasDerivWithinAt)
      fun t ht => le_of_eq_of_le ?_
        (hmono (left_mem_Icc.2 zero_le_one) (interior_subset ht) (interior_subset ht).1)
    simp [hd, Prod.mk_zero_zero]
  refine ⟨δ, hδ, fun x hx => (hP x hx).1, hA0, fun a b ha hb => ⟨?_, ?_⟩⟩
  · have h := (hconv a b ha hb).1
    simp only [γ, A, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add] at h
    exact h
  · have h := (hconv 0 b (by simpa using hδ) hb).2 rfl (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one) zero_le_one
    simp only [γ, A, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add, one_smul] at h
    rw [zero_smul, Prod.mk_zero_zero, map_zero, add_zero] at h
    exact h

/-- **Saddles of index at least two**: the points of smaller value near a non-degenerate critical
point at which some plane is negative for the second derivative. -/
theorem exists_isPathConnected_sublevel_of_saddle [FiniteDimensional ℝ E]
    (hg : ContDiffAt ℝ 2 g p) (hd : fderiv ℝ g p = 0)
    (hinj : Function.Injective (fderiv ℝ (fderiv ℝ g) p))
    (hneg : ∃ V : Submodule ℝ E, 2 ≤ Module.finrank ℝ V ∧
      ∀ v ∈ V, v ≠ 0 → fderiv ℝ (fderiv ℝ g) p v v < 0)
    {N : Set E} (hN : N ∈ 𝓝 p) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ U ⊆ N ∧ IsPathConnected (U ∩ {z | g z < g p}) := by
  set H := fderiv ℝ (fderiv ℝ g) p
  have hsymm : ∀ a b, H a b = H b a :=
    (hg.isSymmSndFDerivAt (by simp)).eq
  obtain ⟨k, l, B, -, hB⟩ := BordismPresentation.exists_equiv_quad hsymm hinj
  -- at least two negative coordinates
  have hk : 2 ≤ k := by
    obtain ⟨V, hV, hVneg⟩ := hneg
    let π : V →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
      (LinearMap.fst ℝ _ _).comp (B.toLinearMap.comp V.subtype)
    have hπ : Function.Injective π := (injective_iff_map_eq_zero _).2 fun u hu => by
      by_contra h0
      have h1 := hVneg u u.2 (by simpa using h0)
      have h2 := hB u
      have hu' : (B (u : E)).1 = 0 := hu
      simp [quad, hu'] at h2
      nlinarith [sq_nonneg ‖(B (u : E)).2‖]
    simpa using hV.trans (LinearMap.finrank_le_finrank_of_injective hπ)
  obtain ⟨δ, hδ, hP, hA0, hconv⟩ := exists_concave_convex hg hd B hB hN
  refine ⟨(fun z => B (z - p)) ⁻¹' ball 0 δ, isOpen_ball.preimage (by fun_prop), by simp [hδ],
    fun z hz => ?_, ?_⟩
  · have h := hP (B (z - p)) (by simpa using hz)
    simpa using h
  have hk' : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin k)) := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (show 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) by simp; omega)
  have hT : IsPathConnected {a : EuclideanSpace ℝ (Fin k) | a ≠ 0 ∧ ‖a‖ < δ} := by
    have e : {a : EuclideanSpace ℝ (Fin k) | a ≠ 0 ∧ ‖a‖ < δ} =
        (fun q : ℝ × EuclideanSpace ℝ (Fin k) => q.1 • q.2) '' (Ioo 0 δ ×ˢ sphere 0 1) := by
      ext a
      constructor
      · rintro ⟨hne, ha⟩
        exact ⟨(‖a‖, ‖a‖⁻¹ • a), ⟨⟨norm_pos_iff.2 hne, ha⟩, by simp [norm_smul, hne]⟩,
          by simp [smul_smul, hne]⟩
      · rintro ⟨⟨t, v⟩, ⟨⟨ht0, ht⟩, hv⟩, rfl⟩
        have hv1 : ‖v‖ = 1 := by simpa using hv
        exact ⟨smul_ne_zero ht0.ne' (norm_pos_iff.1 (hv1 ▸ one_pos)),
          by simpa [norm_smul, hv1, abs_of_pos ht0] using ht⟩
    rw [e]
    exact (((convex_Ioo _ _).isPathConnected (nonempty_Ioo.2 hδ)).prod
      (isPathConnected_sphere hk' 0 zero_le_one)).image (continuous_fst.smul continuous_snd)
  have hS : IsPathConnected {x : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l) |
      ‖x‖ < δ ∧ g (p + B.symm x) < g p} := by
    refine isPathConnected_of_forall_segment (σ := 0) hT
      (fun a ha => ⟨by simpa [Prod.norm_def, hδ] using ha.2, hA0 a ha.2 ha.1⟩) fun x hx => ?_
    obtain ⟨ha, hb⟩ : ‖x.1‖ < δ ∧ ‖x.2‖ < δ :=
      ⟨(norm_fst_le x).trans_lt hx.1, (norm_snd_le x).trans_lt hx.1⟩
    have hne : x.1 ≠ 0 := fun h0 => by
      have h := (hconv 0 x.2 (by simpa using hδ) hb).2
      rw [show ((0 : EuclideanSpace ℝ (Fin k)), x.2) = x from Prod.ext h0.symm rfl] at h
      exact h.not_gt hx.2
    refine ⟨⟨hne, ha⟩, fun b hb' => ?_⟩
    rw [segment_eq_image] at hb'
    obtain ⟨θ, hθ, rfl⟩ := hb'
    have hθ' : 1 - θ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    simp only [smul_zero, add_zero]
    refine ⟨?_, ?_⟩
    · rw [Prod.norm_def]
      refine max_lt ha ?_
      simp only [norm_smul, Real.norm_of_nonneg hθ'.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hθ'.2).trans_lt hb
    · refine lt_of_le_of_lt ((hconv x.1 x.2 ha hb).1.le_max_of_mem_Icc
        (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) hθ') (max_lt ?_ ?_)
      · simpa using hA0 x.1 ha hne
      · simpa using hx.2
  convert hS.image (f := fun x => p + B.symm x) (by fun_prop) using 1
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨B (z - p), ⟨by simpa using h1, by simpa using h2⟩, by simp⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨by simpa using h1, h2⟩

end FurtherProofs.DInvariant
