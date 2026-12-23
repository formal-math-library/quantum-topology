/-
Small diffeomorphisms of space are cut along planes.
-/
import Canon.Lemmas.FurtherProofs.SmoothIsotopy.Proofs.Approximation
import Canon.Lemmas.FurtherProofs.SmoothIsotopy.Proofs.ThickSurface

/-!
# Cutting a small diffeomorphism along a plane

A diffeomorphism of space which moves no point far and has support in a compact part of an open set
agrees above a plane with a diffeomorphism that is the identity below the plane and has support in
the open set.

Route: the support meets the plane in the interior of a planar domain.  Between the part of the edge
of the thickened domain above the plane, moved by the diffeomorphism, and the part below the plane
lies a side which is homotopy equivalent to the thickened domain, relative to the edges.  So
Waldhausen's theorem gives a homeomorphism of the two, which extends the diffeomorphism above and
the identity below, and it can be made smooth.

## Main results

* `FurtherProofs.SmoothIsotopy.exists_cut`
-/

noncomputable section

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

namespace FurtherProofs.SmoothIsotopy

open Canon Canon.Chartwise
open Canon.Smoothing (regularSet)

/-- Euclidean 3-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Two maps of space that are inverse to each other and match the functions `k` and `h`, except
well inside the sides of `h` and `k`, can be changed inside to inverse homeomorphisms. -/
theorem exists_homeomorph_of_core {h k : E3 → ℝ} (hh : IsCompactSide h) {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hc : IsCompact {x | -κ₀ ≤ h x}) (hb : ∀ κ : ℝ, SpheresBoundBalls {x | -κ < h x})
    (hk : IsCompactSide k) (hkb : SpheresBoundBalls {x | 0 < k x}) {F G : E3 → E3}
    (hF : Continuous F) (hG : Continuous G)
    (hcore : ∀ p, (h (F p) = k p ∧ G (F p) = p ∧ k (G p) = h p ∧ F (G p) = p) ∨
      (0 < h p ∧ 0 < k p ∧ 0 < h (F p) ∧ 0 < k (G p) ∧
        (∀ z ∈ segment ℝ (G (F p)) p, 0 < k z) ∧ ∀ z ∈ segment ℝ (F (G p)) p, 0 < h z)) :
    ∃ θ : E3 ≃ₜ E3, ∀ p, h p ≤ 0 → θ p = G p := by
  classical
  have hkF : ∀ p, k p ≤ 0 → h (F p) = k p ∧ G (F p) = p := fun p hp =>
    (hcore p).elim (fun h => ⟨h.1, h.2.1⟩) fun h => absurd h.2.1 hp.not_gt
  have hhG : ∀ p, h p ≤ 0 → k (G p) = h p ∧ F (G p) = p := fun p hp =>
    (hcore p).elim (fun h => ⟨h.2.2.1, h.2.2.2⟩) fun h => absurd h.1 hp.not_gt
  obtain ⟨H, hH⟩ := exists_homeomorph_of_segment hh hκ₀ hc hb hk hkb hF hG
    (fun p hp => (hcore p).elim (fun h => h.1 ▸ hp) fun h => h.2.2.1.le)
    (fun p hp => (hcore p).elim (fun h => h.2.2.1 ▸ hp) fun h => h.2.2.2.1.le)
    (fun p hp => ⟨(hkF p hp.le).1.trans hp, (hkF p hp.le).2⟩)
    (fun p hp => ⟨(hhG p hp.le).1.trans hp, (hhG p hp.le).2⟩)
    (fun p hp z hz => (hcore p).elim (fun h => by
      rw [h.2.1, segment_same] at hz
      exact hz ▸ hp) fun h => (h.2.2.2.2.1 z hz).le)
    (fun p hp z hz => (hcore p).elim (fun h => by
      rw [h.2.2.2, segment_same] at hz
      exact hz ▸ hp) fun h => (h.2.2.2.2.2 z hz).le)
  have hHs : ∀ p : {x // 0 ≤ h x}, h p = 0 → (H.symm p : E3) = G p := fun p hp => by
    have h1 := hhG p hp.le
    have h2 : H ⟨G p, (h1.1.trans hp).ge⟩ = p := Subtype.ext ((hH _ (h1.1.trans hp)).trans h1.2)
    rw [← h2, H.symm_apply_apply, h2]
  have hhc := hh.contMDiff.continuous
  have hkc := hk.contMDiff.continuous
  -- gluing a map of a side with a map of the rest
  have glue : ∀ {m : E3 → ℝ} (φ : {x // 0 ≤ m x} → E3) (ψ : E3 → E3), Continuous m → Continuous φ →
      Continuous ψ → (∀ x : {x // 0 ≤ m x}, m x = 0 → φ x = ψ x) →
      Continuous fun x => if hx : 0 ≤ m x then φ ⟨x, hx⟩ else ψ x := by
    intro m φ ψ hm hφ hψ he
    rw [← continuousOn_univ, show (univ : Set E3) = {x | 0 ≤ m x} ∪ {x | m x ≤ 0} from
      (eq_univ_of_forall fun x => le_total 0 (m x)).symm]
    refine ContinuousOn.union_of_isClosed ?_ (hψ.continuousOn.congr fun x hx => ?_)
      (isClosed_le continuous_const hm) (isClosed_le hm continuous_const)
    · rw [continuousOn_iff_continuous_domRestrict]
      refine hφ.congr fun x => ?_
      change φ x = if hx : 0 ≤ m x then φ ⟨x, hx⟩ else ψ x
      rw [dif_pos (show 0 ≤ m x from x.2)]
    · by_cases hx0 : 0 ≤ m x
      · exact (dif_pos hx0).trans (he ⟨x, hx0⟩ (le_antisymm hx hx0))
      · exact dif_neg hx0
  let θ : E3 ≃ₜ E3 :=
    { toFun := fun x => if hx : 0 ≤ h x then (H.symm ⟨x, hx⟩ : E3) else G x
      invFun := fun x => if hx : 0 ≤ k x then (H ⟨x, hx⟩ : E3) else F x
      left_inv := fun x => by
        by_cases hx : 0 ≤ h x
        · simp only [dif_pos hx]
          rw [dif_pos (H.symm ⟨x, hx⟩).2, Subtype.coe_eta, H.apply_symm_apply]
        · have h1 := hhG x (not_le.1 hx).le
          simp only [dif_neg hx]
          rw [dif_neg (by rwa [h1.1]), h1.2]
      right_inv := fun x => by
        by_cases hx : 0 ≤ k x
        · simp only [dif_pos hx]
          rw [dif_pos (H ⟨x, hx⟩).2, Subtype.coe_eta, H.symm_apply_apply]
        · have h1 := hkF x (not_le.1 hx).le
          simp only [dif_neg hx]
          rw [dif_neg (by rwa [h1.1]), h1.2]
      continuous_toFun := glue (fun x => (H.symm x : E3)) G hhc (by fun_prop) hG hHs
      continuous_invFun := glue (fun x => (H x : E3)) F hkc (by fun_prop) hF hH }
  refine ⟨θ, fun p hp => ?_⟩
  show (if hx : 0 ≤ h p then (H.symm ⟨p, hx⟩ : E3) else G p) = G p
  by_cases hx : 0 ≤ h p
  · rw [dif_pos hx]
    exact hHs ⟨p, hx⟩ (le_antisymm hp hx)
  · exact dif_neg hx

variable {e : E3} {π : E3 →L[ℝ] ℝ}

/-- **The cut.** Above the plane `π = c` a small diffeomorphism with support in a compact part `C`
of an open set agrees with a diffeomorphism that is the identity below the plane and has support in
another compact part, which depends on `C` and the plane only. -/
theorem exists_cut (he : π e = 1) {C V : Set E3} (hC : IsCompact C) (hV : IsOpen V) (hCV : C ⊆ V)
    (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∃ D ⊆ V, IsCompact D ∧ ∀ d : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3, (∀ x ∉ C, d x = x) →
      (∀ x, dist (d x) x ≤ η) → ∃ θ : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3, (∀ x ∉ D, θ x = x) ∧
        (∀ x, c + ε ≤ π x → θ x = d x) ∧ ∀ x, π x ≤ c - ε → θ x = x := by
  -- the thickened domain
  have hVε : IsOpen (V ∩ {p | |π p - c| < ε}) :=
    hV.inter (isOpen_lt (by fun_prop) continuous_const)
  obtain ⟨κ, hκ, u, hu, hK0, hsub⟩ := exists_isPlanarDomain (c := c) he
    (hC.inter_right (isClosed_eq π.continuous continuous_const)) (fun p hp => hp.2) hVε
    fun p hp => ⟨hCV hp.1, by
      have : π p = c := hp.2
      simpa [this] using hε⟩
  obtain ⟨δ, hδ, hthick⟩ := hu.exists_thick_subset he hVε hsub
  set h := thick π c δ u
  have hh : IsCompactSide h := hu.isCompactSide_thick he hκ.le hδ
  have hhc := hh.contMDiff.continuous
  have huc := hu.contDiff.continuous
  -- where the support meets the plane the domain is thick
  obtain ⟨μ, hμ, hCμ⟩ : ∃ μ > 0, ∀ p ∈ C, μ ≤ max |π p - c| (u p) := by
    rcases C.eq_empty_or_nonempty with hCe | hne
    · exact ⟨1, one_pos, by simp [hCe]⟩
    obtain ⟨m, hm, hle⟩ := hC.exists_isMinOn hne
      (f := fun p => max |π p - c| (u p)) (by fun_prop)
    refine ⟨_, ?_, fun p hp => hle hp⟩
    by_cases h0 : π m = c
    · exact lt_max_of_lt_right (by linarith [hK0 m ⟨hm, h0⟩])
    · exact lt_max_of_lt_left (abs_pos.2 (sub_ne_zero.2 h0))
  obtain ⟨a, ha, haε, haμ, haδ⟩ : ∃ a > 0, a ≤ ε ∧ 2 * a < μ ∧ (2 * a / δ) ^ 2 ≤ μ / 4 := by
    have hm : 0 < min 1 μ := lt_min one_pos hμ
    refine ⟨min (min (μ / 4) ε) (δ * min 1 μ / 4), by positivity,
      (min_le_left _ _).trans (min_le_right _ _), ?_, ?_⟩
    · have := (min_le_left (min (μ / 4) ε) (δ * min 1 μ / 4)).trans (min_le_left _ _)
      linarith
    · have h1 : 2 * min (min (μ / 4) ε) (δ * min 1 μ / 4) / δ ≤ min 1 μ / 2 := by
        rw [div_le_iff₀ hδ]
        linarith [min_le_right (min (μ / 4) ε) (δ * min 1 μ / 4)]
      have h2 : 0 ≤ 2 * min (min (μ / 4) ε) (δ * min 1 μ / 4) / δ := by positivity
      nlinarith [min_le_left 1 μ, min_le_right 1 μ]
  obtain ⟨ρ, hρ, huc'⟩ := Metric.mem_uniformity_dist.1
    (hh.isCompact.uniformContinuousAt_of_continuousAt h (fun x _ => hhc.continuousAt)
      (Metric.dist_mem_uniformity (show 0 < μ / 2 by positivity)))
  have hcoreh : ∀ p q, |π p - c| < 2 * a → μ ≤ u p → dist p q < ρ → 0 < h q := by
    intro p q hp hup hpq
    have h1 : μ / 2 < h p := by
      have h2 : ((π p - c) / δ) ^ 2 ≤ (2 * a / δ) ^ 2 := by
        rw [div_pow, div_pow]
        gcongr ?_ / δ ^ 2
        exact sq_le_sq' (by linarith [(abs_lt.1 hp).1]) (abs_lt.1 hp).2.le
      have h3 : h p = u p - ((π p - c) / δ) ^ 2 := rfl
      linarith
    have h4 : dist (h p) (h q) < μ / 2 := huc' hpq (show 0 ≤ h p by linarith)
    rw [Real.dist_eq] at h4
    linarith [(abs_lt.1 h4).2]
  -- the cut-off
  let l : E3 → ℝ := fun p => Real.smoothTransition (1 / 2 - (π p - c) / (2 * a))
  have hl : ContDiff ℝ ∞ l := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hl0 : ∀ p, a ≤ π p - c → l p = 0 := fun p hp => Real.smoothTransition.zero_of_nonpos (by
    have : 1 / 2 ≤ (π p - c) / (2 * a) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith)
  have hl1 : ∀ p, π p - c ≤ -a → l p = 1 := fun p hp => Real.smoothTransition.one_of_one_le (by
    have : (π p - c) / (2 * a) ≤ -(1 / 2) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith)
  have hlm : ∀ p, l p ∈ Icc (0 : ℝ) 1 := fun p =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  -- the size of the diffeomorphisms
  obtain ⟨η, hη, hηρ, hηa⟩ : ∃ η > 0, 5 * η < ρ ∧ ‖π‖ * η ≤ a / 2 := by
    have := norm_nonneg π
    refine ⟨min (ρ / 6) (a / (2 * (‖π‖ + 1))), by positivity, ?_, ?_⟩
    · linarith [min_le_left (ρ / 6) (a / (2 * (‖π‖ + 1)))]
    · calc ‖π‖ * min (ρ / 6) (a / (2 * (‖π‖ + 1)))
          ≤ (‖π‖ + 1) * (a / (2 * (‖π‖ + 1))) := by
            gcongr
            exacts [by linarith, min_le_right _ _]
        _ = a / 2 := by field_simp
  refine ⟨η, hη, C ∪ {p | -κ ≤ h p}, union_subset hCV (hthick.trans inter_subset_left),
    hC.union (hu.isCompact_thick he hδ), fun d hdC hd => ?_⟩
  have hd' : ∀ x, dist (d.symm x) x ≤ η := fun x => by
    have := hd (d.symm x)
    rwa [d.apply_symm_apply, dist_comm] at this
  have hdC' : ∀ x ∉ C, d.symm x = x := fun x hx => d.symm_apply_eq.2 (hdC x hx).symm
  have hπ : ∀ x y, dist y x ≤ η → |π y - π x| ≤ a / 2 := fun x y hxy => by
    rw [← map_sub, ← Real.norm_eq_abs]
    refine (π.le_opNorm _).trans (hηa.trans' ?_)
    gcongr
    rwa [← dist_eq_norm]
  -- between the diffeomorphism and the identity
  let F : E3 → E3 := fun p => d.symm p + l p • (p - d.symm p)
  let G : E3 → E3 := fun p => d p + l p • (p - d p)
  let k : E3 → ℝ := fun p => h (d.symm p) + l p * (h p - h (d.symm p))
  have hup : ∀ p, a ≤ π p - c → F p = d.symm p ∧ G p = d p ∧ k p = h (d.symm p) := fun p hp => by
    simp [F, G, k, hl0 p hp]
  have hfix : ∀ p, π p - c < -a ∨ p ∉ C → F p = p ∧ G p = p ∧ k p = h p := by
    rintro p (hp | hp)
    · simp [F, G, k, hl1 p hp.le]
    · simp [F, G, k, hdC p hp, hdC' p hp]
  have htri : ∀ p, 2 * a ≤ π p - c ∨ (π p - c < -a ∨ p ∉ C) ∨ |π p - c| < 2 * a ∧ μ ≤ u p := by
    intro p
    by_cases hp : p ∈ C
    · by_cases hpa : |π p - c| < 2 * a
      · exact .inr (.inr ⟨hpa, (le_max_iff.1 (hCμ p hp)).resolve_left (by linarith)⟩)
      · rcases le_abs'.1 (not_lt.1 hpa) with h1 | h1
        exacts [.inr (.inl (.inl (by linarith))), .inl h1]
    · exact .inr (.inl (.inr hp))
  have hFd : ∀ p, dist (F p) p ≤ η := fun p => by
    rw [dist_eq_norm, show F p - p = (1 - l p) • (d.symm p - p) by
      simp only [F, sub_smul, one_smul, smul_sub]; abel, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 (hlm p).2), ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg (by linarith [(hlm p).1])).trans (hd' p)
  have hGd : ∀ p, dist (G p) p ≤ η := fun p => by
    rw [dist_eq_norm, show G p - p = (1 - l p) • (d p - p) by
      simp only [G, sub_smul, one_smul, smul_sub]; abel, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 (hlm p).2), ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg (by linarith [(hlm p).1])).trans (hd p)
  have hkpos : ∀ q, 0 < h q → 0 < h (d.symm q) → 0 < k q := fun q h1 h2 => by
    rw [show k q = (1 - l q) * h (d.symm q) + l q * h q by simp only [k]; ring]
    rcases (hlm q).1.eq_or_lt with h0 | h0
    · rw [← h0]
      simpa using h2
    · have := mul_nonneg (sub_nonneg.2 (hlm q).2) h2.le
      have := mul_pos h0 h1
      linarith
  have hside : ∀ p, (h (F p) = k p ∧ G (F p) = p ∧ k (G p) = h p ∧ F (G p) = p) ∨
      (0 < h p ∧ 0 < k p ∧ 0 < h (F p) ∧ 0 < k (G p) ∧
        (∀ z ∈ segment ℝ (G (F p)) p, 0 < k z) ∧ ∀ z ∈ segment ℝ (F (G p)) p, 0 < h z) := by
    intro p
    rcases htri p with hp | hp | ⟨hp, hup'⟩
    · left
      have h1 := hup p (by linarith)
      have h2 := hup (d.symm p) (by linarith [(abs_le.1 (hπ p _ (hd' p))).1])
      have h3 := hup (d p) (by linarith [(abs_le.1 (hπ p _ (hd p))).1])
      refine ⟨by rw [h1.1, h1.2.2], by rw [h1.1, h2.2.1, d.apply_symm_apply],
        by rw [h1.2.1, h3.2.2, d.symm_apply_apply], by rw [h1.2.1, h3.1, d.symm_apply_apply]⟩
    · left
      have h1 := hfix p hp
      refine ⟨by rw [h1.1, h1.2.2], by rw [h1.1, h1.2.1], by rw [h1.2.1, h1.2.2],
        by rw [h1.2.1, h1.1]⟩
    · right
      have hh' : ∀ q, dist q p ≤ 4 * η → 0 < h q := fun q hq =>
        hcoreh p q hp hup' (by rw [dist_comm]; linarith)
      have hk' : ∀ q, dist q p ≤ 3 * η → 0 < k q := fun q hq =>
        hkpos q (hh' q (by linarith)) (hh' _ (by linarith [dist_triangle (d.symm q) q p, hd' q]))
      refine ⟨hh' p (by simpa using hη.le), hk' p (by simpa using hη.le),
        hh' _ (by linarith [hFd p]), hk' _ (by linarith [hGd p]), fun z hz => hk' z ?_,
        fun z hz => hh' z ?_⟩
      · exact mem_closedBall.1 ((convex_closedBall p (3 * η)).segment_subset
          (mem_closedBall.2 (by linarith [dist_triangle (G (F p)) (F p) p, hGd (F p), hFd p]))
          (mem_closedBall_self (by positivity)) hz)
      · exact mem_closedBall.1 ((convex_closedBall p (4 * η)).segment_subset
          (mem_closedBall.2 (by linarith [dist_triangle (F (G p)) (G p) p, hFd (G p), hGd p]))
          (mem_closedBall_self (by positivity)) hz)
  have hhs : ContDiff ℝ ∞ h := hh.contMDiff.contDiff
  have hds : ContDiff ℝ ∞ d := d.contMDiff.contDiff
  have hds' : ContDiff ℝ ∞ d.symm := d.symm.contMDiff.contDiff
  have hF : Continuous F := by fun_prop
  have hG : Continuous G := by fun_prop
  have hks : ContDiff ℝ ∞ k := (hhs.comp hds').add (hl.mul (hhs.sub (hhs.comp hds')))
  -- near a point off the inside the maps are the given ones
  have hnear : ∀ p, h p ≤ 0 ∨ k p ≤ 0 →
      (∀ᶠ q in 𝓝 p, G q = d q ∧ k q = h (d.symm q)) ∨ ∀ᶠ q in 𝓝 p, G q = q ∧ k q = h q := by
    intro p hp
    rcases htri p with h1 | h1 | ⟨h1, h2⟩
    · left
      filter_upwards [(isOpen_lt continuous_const (π.continuous.sub continuous_const)).mem_nhds
        (show a < π p - c by linarith)] with q hq
      exact (hup q (le_of_lt hq)).2
    · right
      have : IsOpen {q | π q - c < -a ∨ q ∉ C} :=
        (isOpen_lt (π.continuous.sub continuous_const) continuous_const).union
          hC.isClosed.isOpen_compl
      filter_upwards [this.mem_nhds h1] with q hq
      exact (hfix q hq).2
    · have h3 : ∀ q, dist q p ≤ η → 0 < h q := fun q hq =>
        hcoreh p q h1 h2 (by rw [dist_comm]; linarith)
      have h4 := h3 p (by simpa using hη.le)
      exact absurd hp (not_or.2 ⟨h4.not_ge, (hkpos p h4 (h3 _ (hd' p))).not_ge⟩)
  have hk : IsCompactSide k := by
    refine ⟨hks.contMDiff, fun p hp h0 => ?_, ?_⟩
    · replace h0 : fderiv ℝ k p = 0 := by
        rw [mfderiv_eq_fderiv] at h0
        exact h0
      have hreg : ∀ q, h q = 0 → fderiv ℝ h q ≠ 0 := fun q hq h1 => hh.regular q hq (by
        rw [mfderiv_eq_fderiv]
        exact h1)
      rcases hnear p (.inr hp.le) with hq | hq
      · have hkp : k =ᶠ[𝓝 p] h ∘ d.symm := hq.mono fun q hq => hq.2
        rw [hkp.fderiv_eq] at h0
        refine hreg (d.symm p) (hkp.eq_of_nhds.symm.trans hp) ?_
        have h1 : h = (h ∘ d.symm) ∘ d := funext fun x => by simp
        rw [h1, fderiv_comp _ ((hhs.comp hds').differentiable (by simp) _)
          (hds.differentiable (by simp) _), d.apply_symm_apply, h0]
        exact ContinuousLinearMap.zero_comp _
      · have hkp : k =ᶠ[𝓝 p] h := hq.mono fun q hq => hq.2
        rw [hkp.fderiv_eq] at h0
        exact hreg p (hkp.eq_of_nhds.symm.trans hp) h0
    · refine (hh.isCompact.union (hh.isCompact.image d.continuous)).of_isClosed_subset
        (isClosed_le continuous_const hks.continuous) fun p hp => ?_
      by_contra hn
      rw [mem_union, not_or] at hn
      have h1 : h p < 0 := not_le.1 hn.1
      have h2 : h (d.symm p) < 0 := not_le.1 fun h2 => hn.2 ⟨_, h2, d.apply_symm_apply p⟩
      have h3 : 0 ≤ h (d.symm p) + l p * (h p - h (d.symm p)) := hp
      rcases (hlm p).1.eq_or_lt with h0 | h0
      · rw [← h0] at h3
        linarith
      · have := mul_neg_of_pos_of_neg h0 h1
        have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hlm p).2) h2.le
        linarith
  have hkb : SpheresBoundBalls {p | 0 < k p} := by
    refine spheresBoundBalls_of_escape fun p hp => ?_
    have hp0 : k p ≤ 0 := not_lt.1 hp
    have hFp : h (F p) = k p ∧ G (F p) = p :=
      (hside p).elim (fun h => ⟨h.1, h.2.1⟩) fun h => absurd h.2.1 hp
    obtain ⟨s, hs, hs0⟩ := exists_sign (π (F p) - c)
    refine ⟨G '' ((fun t : ℝ => F p + (s * t) • e) '' Ici 0),
      (isPreconnected_Ici.image _ (by fun_prop)).image _ hG.continuousOn,
      ⟨F p, ⟨0, mem_Ici.2 le_rfl, by simp⟩, hFp.2⟩, ?_, fun hb => ?_⟩
    · rw [disjoint_left]
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩ hpos
      have h1 : h (F p + (s * t) • e) ≤ 0 :=
        (hu.thick_ray_le he hs hs0 ht).trans (hFp.1.trans_le hp0)
      rcases hside (F p + (s * t) • e) with h2 | h2
      · exact (h2.2.2.1.trans_le h1).not_gt hpos
      · exact h1.not_gt h2.1
    · refine not_isBounded_ray he (F p) hs ?_
      obtain ⟨R, hR⟩ := hb.exists_norm_le
      refine isBounded_iff_forall_norm_le.2 ⟨R + η, fun x hx => ?_⟩
      have h1 := hR _ (mem_image_of_mem G hx)
      have h2 := norm_le_norm_add_norm_sub' x (G x)
      rw [← dist_eq_norm, dist_comm] at h2
      linarith [hGd x]
  -- the homeomorphism, made smooth
  obtain ⟨θ₀, hθ₀⟩ := exists_homeomorph_of_core hh hκ (hu.isCompact_thick he hδ)
    (hu.spheresBoundBalls_thick he) hk hkb hF hG hside
  have hreg : {p | h p < 0} ⊆ regularSet θ₀ := fun p (hp : h p < 0) => by
    have h1 : ∀ᶠ q in 𝓝 p, θ₀ q = G q := by
      filter_upwards [(isOpen_lt hhc continuous_const).mem_nhds hp] with q hq
      exact hθ₀ q (le_of_lt hq)
    rcases hnear p (.inl hp.le) with h2 | h2
    · exact (d.isLocalDiffeomorph p).congr_of_eventuallyEq
        (h1.and h2 |>.mono fun q hq => hq.1.trans hq.2.1)
    · exact ((Diffeomorph.refl (𝓡 3) E3 ∞).isLocalDiffeomorph p).congr_of_eventuallyEq
        (h1.and h2 |>.mono fun q hq => hq.1.trans hq.2.1)
  obtain ⟨r, hr, hrh⟩ := hh.isCompact.exists_cthickening_subset_open
    (isOpen_lt continuous_const hhc : IsOpen {p | -κ < h p}) fun p (hp : 0 ≤ h p) =>
      show -κ < h p by linarith
  obtain ⟨θ, hθ, -⟩ := exists_diffeomorph_near_rel θ₀ (F := {p | h p ≤ -κ})
    (hu.isCompact_thick he hδ) (eq_univ_of_forall fun p => le_total (-κ) (h p)) hr
    (fun p (hp : h p ≤ -κ) q hq => hreg (show h q < 0 from not_le.1 fun h0 => hp.not_gt
      (hrh (mem_cthickening_of_dist_le p q r _ h0 (by rw [dist_comm]; exact hq))))) one_pos
  have hθG : ∀ p, h p ≤ -κ → θ p = G p := fun p hp => (hθ hp).trans (hθ₀ p (by linarith))
  have hout : ∀ p, ε ≤ |π p - c| → h p ≤ -κ := fun p hp => not_lt.1 fun h1 =>
    (hthick (show -κ ≤ h p from h1.le)).2.not_ge hp
  refine ⟨θ, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [mem_union, not_or] at hx
    rw [hθG x (le_of_lt (not_le.1 hx.2)), (hfix x (.inr hx.1)).2.1]
  · rw [hθG x (hout x (by rw [abs_of_nonneg (by linarith)]; linarith)), (hup x (by linarith)).2.1]
  · rw [hθG x (hout x (by rw [abs_of_nonpos (by linarith)]; linarith))]
    simp [G, hl1 x (by linarith)]

end FurtherProofs.SmoothIsotopy

end
