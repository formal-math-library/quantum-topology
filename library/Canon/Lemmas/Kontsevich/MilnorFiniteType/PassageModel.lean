/-
The model of a crossing: circles around one branch before and after a double point.
-/
import Canon.Lemmas.FundamentalGroup.CocycleExtension
import Canon.Lemmas.FundamentalGroup.TubeLoops
import Canon.Lemmas.FundamentalGroup.VanKampenCollar
import Canon.Lemmas.Topology.SquarePath

/-!
# Circles around a branch near a resolved double point, in coordinates

In the coordinates `(s, z)` of a chart of one branch at a double point the branch of a resolution
is a graph `z = μ s` of real values and the other branch, a closed set `O`, meets the plane
`z.im = 0` only at `(s₀, ν)`, with `ν ≠ μ s₀`. Of the two sides of the graph in this plane, the
one that does not contain `(s₀, ν)` is free of both branches, so a fixed band on this side
carries a circle around the branch after the double point to one before it.

## Main definitions and results

* `Passage.band`: the fixed path from one circle to the other on a given side.
* `VanKampen.IsCocycleOn.circle_mul_band`: the circles are conjugate by the band.
-/

open Set Filter unitInterval FundamentalGroup VanKampen
open scoped Real Topology

noncomputable section

namespace Passage

/-- The translation of the second coordinate by a continuous function of the first. -/
def translate (μ : C(ℝ, ℝ)) : ℝ × ℂ ≃ₜ ℝ × ℂ where
  toFun q := (q.1, q.2 + μ q.1)
  invFun q := (q.1, q.2 - μ q.1)
  left_inv q := by simp
  right_inv q := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The value of a translation. -/
theorem translate_apply (μ : C(ℝ, ℝ)) (q : ℝ × ℂ) : translate μ q = (q.1, q.2 + μ q.1) :=
  rfl

/-- The upper half circle from `(s, r)` to `(s, -r)`, or the constant path at `(s, r)` on the
positive side. -/
def arc (side : Bool) (s r : ℝ) : Path ((s, (r : ℂ)) : ℝ × ℂ) (s, if side then (r : ℂ) else -r) where
  toFun t := (s, if side then (r : ℂ) else Complex.exp (π * (t : ℝ) * Complex.I) * r)
  continuous_toFun := Continuous.prodMk continuous_const <| by
    cases side <;> simp <;> fun_prop
  source' := by cases side <;> simp
  target' := by cases side <;> simp [Complex.exp_pi_mul_I]

/-- The value of a half circle. -/
theorem arc_apply (side : Bool) (s r : ℝ) (t : I) :
    arc side s r t = (s, if side then (r : ℂ) else Complex.exp (π * (t : ℝ) * Complex.I) * r) :=
  rfl

/-- The band on the side `side` from the circle at `s₁` to the circle at `s₂`. -/
def band (side : Bool) (s₁ s₂ r : ℝ) : Path ((s₁, (r : ℂ)) : ℝ × ℂ) (s₂, (r : ℂ)) :=
  (arc side s₁ r).trans ((Path.segment (s₁, if side then (r : ℂ) else -r)
    (s₂, if side then (r : ℂ) else -r)).trans (arc side s₂ r).symm)

/-- A set closed in `ℝ × ℂ` that misses a compact segment of the axis misses a thin tube
around it. -/
theorem exists_thin_radius {O : Set (ℝ × ℂ)} (hO : IsClosed O) {a b : ℝ}
    (h : ∀ s ∈ Icc a b, ((s, 0) : ℝ × ℂ) ∉ O) :
    ∃ r > 0, ∀ s ∈ Icc a b, ∀ z : ℂ, ‖z‖ < r → (s, z) ∉ O := by
  obtain ⟨r, hr, hsub⟩ := (isCompact_Icc.prod isCompact_singleton).exists_thickening_subset_open
    hO.isOpen_compl (show Icc a b ×ˢ {(0 : ℂ)} ⊆ Oᶜ from fun q hq => by
      obtain ⟨hq1, hq2⟩ := hq
      rw [mem_compl_iff, ← Prod.mk.eta (p := q), mem_singleton_iff.1 hq2]
      exact h _ hq1)
  refine ⟨r, hr, fun s hs z hz => hsub (Metric.mem_thickening_iff.2
    ⟨(s, 0), ⟨hs, rfl⟩, ?_⟩)⟩
  simpa [Prod.dist_eq, dist_zero_right] using hz

end Passage

namespace VanKampen

open Passage

variable {H : Type*} [Group H] {Ω : Set (ℝ × ℂ)} {Ψ : ∀ a b : ℝ × ℂ, Path a b → H}

/-- **The crossing in coordinates.** Let `O` be closed and meet the plane `z.im = 0` inside the
cylinder only at `(s₀, ν)`, away from the two end cylinders around `s₁ < s₀` and `s₂ > s₀`, and
let the cylinder minus `O` and the graph of `μ` lie in `Ω`. Then for the side `side` of the graph
that does not contain `(s₀, ν)` the circle at `s₂` times the band equals the band times the
circle at `s₁`, for every cocycle on `Ω`. -/
theorem IsCocycleOn.circle_mul_band (h : IsCocycleOn Ω Ψ) {O : Set (ℝ × ℂ)} (hO : IsClosed O)
    {μ : C(ℝ, ℝ)} {ν s₀ s₁ s₂ δ r : ℝ} (hδ : 0 < δ) (h01 : s₁ + δ < s₀) (h02 : s₀ + δ < s₂)
    (hr : 0 < r) (hμ : ∀ s, |μ s| < r / 4)
    (hΩ : ∀ s ∈ Ioo (s₁ - δ) (s₂ + δ), ∀ z : ℂ, ‖z‖ < 2 * r → z ≠ μ s → (s, z) ∉ O →
      (s, z) ∈ Ω)
    (hplane : ∀ s ∈ Ioo (s₁ - δ) (s₂ + δ), ∀ x : ℝ, |x| < 2 * r → ((s, (x : ℂ)) ∈ O) →
      s = s₀ ∧ x = ν)
    (hend : ∀ s, |s - s₁| < δ ∨ |s - s₂| < δ → ∀ z : ℂ, ‖z‖ < 2 * r → (s, z) ∉ O)
    (side : Bool) (hσ : if side then ν < μ s₀ else μ s₀ < ν) :
    Ψ _ _ (tubeCircle (s₂, (r : ℂ))) * Ψ _ _ (band side s₂ s₁ r) =
      Ψ _ _ (band side s₂ s₁ r) * Ψ _ _ (tubeCircle (s₁, (r : ℂ))) := by
  set Θ := translate μ with hΘdef
  set Ψ' : ∀ a b : ℝ × ℂ, Path a b → H := fun _ _ p => Ψ _ _ (p.map Θ.continuous) with hΨ'
  set Ω' : Set (ℝ × ℂ) := Θ ⁻¹' Ω with hΩ'
  have h' : IsCocycleOn Ω' Ψ' := h.comap Θ.continuous
  have hsub : ∀ {s : ℝ}, |s - s₁| < δ ∨ |s - s₂| < δ → s ∈ Ioo (s₁ - δ) (s₂ + δ) := by
    intro s hs
    rcases hs with hs | hs <;> rw [abs_lt] at hs <;>
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hnorm : ∀ s (w : ℂ), ‖w‖ < 3 * r / 2 → ‖w + μ s‖ < 2 * r := fun s w hw => by
    refine (norm_add_le _ _).trans_lt ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [hμ s]
  -- the end tubes
  have hendT : ∀ s' : ℝ, s' = s₁ ∨ s' = s₂ →
      puncturedTube (Ioo (s' - δ) (s' + δ)) (3 * r / 2) ⊆ Ω' := by
    intro s' hs' q hq
    obtain ⟨hq1, hq2, hq3⟩ := hq
    have hnear : |q.1 - s₁| < δ ∨ |q.1 - s₂| < δ := by
      rcases hs' with rfl | rfl
      · exact Or.inl (abs_lt.2 ⟨by linarith [hq1.1], by linarith [hq1.2]⟩)
      · exact Or.inr (abs_lt.2 ⟨by linarith [hq1.1], by linarith [hq1.2]⟩)
    exact hΩ q.1 (hsub hnear) _ (hnorm _ _ hq3) (fun he => hq2 (by simpa using he))
      (hend q.1 hnear _ (hnorm _ _ hq3))
  -- the half plane
  let sg : ℝ := if side then 1 else -1
  have hsg : sg = 1 ∨ sg = -1 := by cases side <;> simp [sg]
  let P : Set (ℝ × ℂ) :=
    {q | q.1 ∈ Ioo (s₁ - δ) (s₂ + δ) ∧ q.2.im = 0 ∧ 0 < sg * q.2.re ∧ sg * q.2.re < 3 * r / 2}
  have hPc : Convex ℝ P := by
    rintro x ⟨hx1, hx2, hx3, hx4⟩ y ⟨hy1, hy2, hy3, hy4⟩ a b ha hb hab
    obtain rfl : a = 1 - b := by linarith
    refine ⟨(convex_Ioo _ _) hx1 hy1 ha hb hab, by simp [hx2, hy2], ?_, ?_⟩
    · have : sg * ((1 - b) • x + b • y).2.re =
          (1 - b) * (sg * x.2.re) + b * (sg * y.2.re) := by simp; ring
      rw [this]
      rcases eq_or_lt_of_le hb with rfl | hb'
      · simpa using hx3
      · have := mul_pos hb' hy3
        have := mul_nonneg ha hx3.le
        linarith
    · have : sg * ((1 - b) • x + b • y).2.re =
          (1 - b) * (sg * x.2.re) + b * (sg * y.2.re) := by simp; ring
      rw [this]
      rcases eq_or_lt_of_le hb with rfl | hb'
      · simpa using hx4
      · have := mul_lt_mul_of_pos_left hy4 hb'
        have := mul_le_mul_of_nonneg_left hx4.le ha
        nlinarith
  have hPsub : P ⊆ Ω' := by
    rintro q ⟨hq1, hq2, hq3, hq4⟩
    have e : q.2 = (q.2.re : ℂ) := Complex.ext (by simp) (by simp [hq2])
    have hn : ‖q.2‖ < 3 * r / 2 := by
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      rcases hsg with h1 | h1 <;> rw [h1] at hq3 hq4 <;> constructor <;> linarith
    refine hΩ q.1 hq1 _ (hnorm _ _ hn) (fun he => ?_) fun hmem => ?_
    · have : q.2 = 0 := by simpa using he
      rw [this] at hq3
      simp at hq3
    · rw [e, ← Complex.ofReal_add] at hmem
      obtain ⟨hs, hx⟩ := hplane q.1 hq1 _ (by
        have := hnorm q.1 _ hn
        rwa [e, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at this) hmem
      rw [hs] at hx
      cases side <;> simp [sg] at hσ hq3 <;> linarith
  -- the thin tube
  obtain ⟨η, hη, hthin⟩ : ∃ η > 0, ∀ s ∈ Icc s₁ s₂, ∀ w : ℂ, ‖w‖ < η → Θ (s, w) ∉ O := by
    refine exists_thin_radius (hO.preimage Θ.continuous) fun s hs hmem => ?_
    have hs' : s ∈ Ioo (s₁ - δ) (s₂ + δ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [mem_preimage, hΘdef, translate_apply, zero_add] at hmem
    obtain ⟨hs0, hx⟩ := hplane s hs' _ (by linarith [hμ s]) hmem
    rw [hs0] at hx
    cases side <;> simp at hσ <;> linarith
  set η' := min η r with hη'
  have hη'0 : 0 < η' := lt_min hη hr
  have hthinT : puncturedTube (Icc s₁ s₂) η' ⊆ Ω' := by
    rintro q ⟨hq1, hq2, hq3⟩
    refine hΩ q.1 ⟨by linarith [hq1.1], by linarith [hq1.2]⟩ _
      (hnorm _ _ (hq3.trans_le ((min_le_right _ _).trans (by linarith))))
      (fun he => hq2 (by simpa using he)) ?_
    exact hthin q.1 hq1 q.2 (hq3.trans_le (min_le_left _ _))
  -- the points
  let c : ℂ := if side then (r : ℂ) else -r
  have hc : c = ((sg * r : ℝ) : ℂ) := by cases side <;> simp [c, sg]
  let A : ℝ → ℝ × ℂ := fun s => (s, c - μ s)
  let B : ℝ → ℝ × ℂ := fun s => (s, ((sg * (η' / 2) : ℝ) : ℂ))
  have hA : ∀ s, s ∈ Ioo (s₁ - δ) (s₂ + δ) → A s ∈ P := fun s hs => by
    refine ⟨hs, by simp [A, hc], ?_, ?_⟩ <;>
      simp only [A, hc, Complex.sub_re, Complex.ofReal_re] <;>
      rcases hsg with h1 | h1 <;> rw [h1] <;> have := abs_lt.1 (hμ s) <;> linarith
  have hB : ∀ s, s ∈ Ioo (s₁ - δ) (s₂ + δ) → B s ∈ P := fun s hs => by
    have := min_le_right η r
    refine ⟨hs, by simp [B], ?_, ?_⟩ <;>
      simp only [B, Complex.ofReal_re] <;>
      rcases hsg with h1 | h1 <;> rw [h1] <;> linarith
  have hm1 : s₁ ∈ Ioo (s₁ - δ) (s₂ + δ) := hsub (Or.inl (by simpa using hδ))
  have hm2 : s₂ ∈ Ioo (s₁ - δ) (s₂ + δ) := hsub (Or.inr (by simpa using hδ))
  -- segments inside the half plane
  have hseg : ∀ {x y}, x ∈ P → y ∈ P → ∀ t, Path.segment x y t ∈ P := fun hx hy t => by
    rw [Path.segment_apply]
    exact hPc.lineMap_mem hx hy t.2
  have hne : ∀ {x}, x ∈ P → x.2 ≠ 0 := fun hx he => by
    have := hx.2.2.1
    rw [he] at this
    simp at this
  have hnormP : ∀ {x}, x ∈ P → ‖x.2‖ = sg * x.2.re := fun {x} hx => by
    have e : x.2 = (x.2.re : ℂ) := Complex.ext (by simp) (by simp [hx.2.1])
    conv_lhs => rw [e, Complex.norm_real, Real.norm_eq_abs]
    have := hx.2.2.1
    rcases hsg with h1 | h1 <;> rw [h1] at this ⊢
    · rw [abs_of_pos (by linarith)]; ring
    · rw [abs_of_neg (by linarith)]; ring
  -- conjugations
  have hAB : ∀ s', s' = s₁ ∨ s' = s₂ → Ψ' _ _ (tubeCircle (A s')) =
      Ψ' _ _ (Path.segment (A s') (B s')) * Ψ' _ _ (tubeCircle (B s')) *
        (Ψ' _ _ (Path.segment (A s') (B s')))⁻¹ := by
    intro s' hs'
    have hm : s' ∈ Ioo (s₁ - δ) (s₂ + δ) := by rcases hs' with rfl | rfl <;> assumption
    refine h'.tubeCircle_eq_conj (convex_Ioo _ _) (hendT s' hs') _ fun t => ?_
    have hx := hseg (hA s' hm) (hB s' hm) t
    refine ⟨?_, hne hx, by rw [hnormP hx]; exact hx.2.2.2⟩
    rw [Path.segment_apply]
    simp only [A, B, AffineMap.lineMap_apply_module, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    constructor <;> nlinarith [hδ]
  have hBB : Ψ' _ _ (tubeCircle (B s₂)) = Ψ' _ _ (Path.segment (B s₂) (B s₁)) *
      Ψ' _ _ (tubeCircle (B s₁)) * (Ψ' _ _ (Path.segment (B s₂) (B s₁)))⁻¹ := by
    refine h'.tubeCircle_eq_conj (convex_Icc _ _) hthinT _ fun t => ?_
    refine ⟨?_, hne (hseg (hB _ hm2) (hB _ hm1) t), ?_⟩
    · rw [Path.segment_apply]
      exact (convex_Icc s₁ s₂).lineMap_mem (right_mem_Icc.2 (by linarith))
        (left_mem_Icc.2 (by linarith)) t.2 |> fun hh => by
          simpa [B, AffineMap.lineMap_apply_module] using hh
    · rw [Path.segment_apply]
      simp only [B, AffineMap.lineMap_apply_module, Prod.smul_mk, Prod.mk_add_mk, ← add_smul,
        sub_add_cancel, one_smul, Complex.norm_real, Real.norm_eq_abs]
      rcases hsg with h1 | h1 <;> rw [h1] <;> simp [abs_of_pos, hη'0]
  have hloop : ∀ {x y : ℝ × ℂ} (p q : Path x y), (∀ t, p t ∈ P) → (∀ t, q t ∈ P) →
      Ψ' _ _ p = Ψ' _ _ q := fun p q hp hq =>
    h'.eq_of_loops hPsub (fun a l hl => h'.eq_one_of_convex hPc hPsub l hl) p q hp hq
  have hsegA : Ψ' _ _ (Path.segment (A s₂) (B s₂)) * Ψ' _ _ (Path.segment (B s₂) (B s₁)) *
      (Ψ' _ _ (Path.segment (A s₁) (B s₁)))⁻¹ = Ψ' _ _ (Path.segment (A s₂) (A s₁)) := by
    have hin : ∀ {x y} (p : Path x y), (∀ t, p t ∈ P) → ∀ t, p t ∈ Ω' :=
      fun p hp t => hPsub (hp t)
    have e := hloop ((Path.segment (A s₂) (A s₁)).trans (Path.segment (A s₁) (B s₁)))
      ((Path.segment (A s₂) (B s₂)).trans (Path.segment (B s₂) (B s₁)))
      (Path.trans_mem (hseg (hA _ hm2) (hA _ hm1)) (hseg (hA _ hm1) (hB _ hm1)))
      (Path.trans_mem (hseg (hA _ hm2) (hB _ hm2)) (hseg (hB _ hm2) (hB _ hm1)))
    rw [h'.1 _ _ (hin _ (hseg (hA _ hm2) (hA _ hm1))) (hin _ (hseg (hA _ hm1) (hB _ hm1))),
      h'.1 _ _ (hin _ (hseg (hA _ hm2) (hB _ hm2))) (hin _ (hseg (hB _ hm2) (hB _ hm1)))] at e
    rw [← e, mul_inv_cancel_right]
  have hAA : Ψ' _ _ (tubeCircle (A s₂)) * Ψ' _ _ (Path.segment (A s₂) (A s₁)) =
      Ψ' _ _ (Path.segment (A s₂) (A s₁)) * Ψ' _ _ (tubeCircle (A s₁)) := by
    rw [hAB s₂ (Or.inr rfl), hAB s₁ (Or.inl rfl), hBB, ← hsegA]
    group
  -- circles and bands in the first coordinates
  have hcircle : ∀ s', s' = s₁ ∨ s' = s₂ → ∀ x : ℝ, |x| = r →
      Ψ' _ _ (tubeCircle ((s', (x : ℂ) - μ s') : ℝ × ℂ)) =
        Ψ _ _ (tubeCircle ((s', (x : ℂ)) : ℝ × ℂ)) := by
    intro s' hs' x hx
    have hm : s' ∈ Ioo (s₁ - δ) (s₂ + δ) := by rcases hs' with rfl | rfl <;> assumption
    have hnear : |s' - s₁| < δ ∨ |s' - s₂| < δ := by
      rcases hs' with rfl | rfl <;> simp [hδ]
    let F : I → Path ((s', (x : ℂ)) : ℝ × ℂ) (s', (x : ℂ)) := fun u =>
      { toFun := fun t => (s', (x - (u : ℝ) * μ s' : ℂ) *
          Complex.exp (2 * π * (t : ℝ) * Complex.I) + ((u : ℝ) * μ s' : ℂ))
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    have hF : ∀ u t, F u t ∈ Ω := fun u t => by
      have hu : |(u : ℝ) * μ s'| < r / 4 := by
        rw [abs_mul, abs_of_nonneg u.2.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) u.2.2).trans_lt (hμ s')
      have hN : ∀ y : ℂ, ‖y * Complex.exp (2 * π * (t : ℝ) * Complex.I)‖ = ‖y‖ := fun y => by
        rw [norm_mul, Complex.norm_exp]
        simp
      have hy : ‖(x - (u : ℝ) * μ s' : ℂ)‖ ≤ r + r / 4 ∧
          3 * r / 4 ≤ ‖(x - (u : ℝ) * μ s' : ℂ)‖ := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have h1 := abs_sub x ((u : ℝ) * μ s')
        have h2 := abs_sub_abs_le_abs_sub x ((u : ℝ) * μ s')
        constructor <;> linarith
      have hu' : ‖((u : ℝ) * μ s' : ℂ)‖ < r / 4 := by
        rwa [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
      refine hΩ s' hm _ ?_ (fun he => ?_) (hend s' hnear _ ?_)
      · refine (norm_add_le _ _).trans_lt ?_
        rw [hN]
        linarith [hy.1]
      · have e : (x - (u : ℝ) * μ s' : ℂ) * Complex.exp (2 * π * (t : ℝ) * Complex.I) =
            ((μ s' - (u : ℝ) * μ s' : ℝ) : ℂ) := by
          push_cast
          linear_combination he
        have h3 := congrArg norm e
        rw [hN, Complex.norm_real, Real.norm_eq_abs] at h3
        have h4 : |μ s' - (u : ℝ) * μ s'| ≤ |μ s'| := by
          rw [show μ s' - (u : ℝ) * μ s' = (1 - u) * μ s' by ring, abs_mul,
            abs_of_nonneg (by linarith [u.2.2] : 0 ≤ 1 - (u : ℝ))]
          exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [u.2.1])
        linarith [hμ s', hy.2]
      · refine (norm_add_le _ _).trans_lt ?_
        rw [hN]
        linarith [hy.1]
    have hFc : Continuous fun q : I × I => F q.1 q.2 := by
      change Continuous fun q : I × I => ((s', (x - (q.1 : ℝ) * μ s' : ℂ) *
        Complex.exp (2 * π * (q.2 : ℝ) * Complex.I) + ((q.1 : ℝ) * μ s' : ℂ)) : ℝ × ℂ)
      fun_prop
    have key : Ψ _ _ (F 1) = Ψ _ _ (F 0) := by
      have hc' : Continuous fun q : I × I => (F q.1).subtypeMk (hF q.1) q.2 :=
        hFc.subtype_mk fun q => hF q.1 q.2
      let L : I → Path (⟨_, by simpa using hF 0 0⟩ : Ω) ⟨(s', (x : ℂ)), by simpa using hF 0 0⟩ :=
        fun u => (F u).subtypeMk (hF u)
      exact h.2 _ _ (hF 1) (hF 0) (Path.Homotopic.of_continuous_family L hc' 1 0)
    refine (congr_of_forall_eq Ψ _ (F 1) fun t => ?_).trans
      (key.trans (congr_of_forall_eq Ψ _ _ fun t => ?_))
    · change Θ (tubeCircle _ t) = _
      simp [Θ, translate_apply, tubeCircle_apply, F]
      ring
    · simp [tubeCircle_apply, F]
      ring
  -- the band
  have hArc : ∀ s', s' = s₁ ∨ s' = s₂ → ∃ Q : Path ((s', (r : ℂ) - μ s') : ℝ × ℂ) (A s'),
      (∀ t, Q t ∈ puncturedTube (Ioo (s' - δ) (s' + δ)) (3 * r / 2)) ∧
        (∀ t, Θ (Q t) = arc side s' r t) := by
    intro s' hs'
    refine ⟨((arc side s' r).map (Θ.symm.continuous)).cast ?_ ?_, fun t => ?_, fun t => ?_⟩
    · simp [Θ, translate]
    · exact Prod.ext rfl rfl
    · have hm := hμ s'
      have hnr : ‖(if side then (r : ℂ) else Complex.exp (π * (t : ℝ) * Complex.I) * r)‖ = r := by
        cases side <;> simp [Complex.norm_exp, abs_of_pos hr]
      change ((s', (if side then (r : ℂ) else Complex.exp (π * (t : ℝ) * Complex.I) * r) - μ s') :
        ℝ × ℂ) ∈ _
      refine ⟨⟨by linarith, by linarith⟩, fun he => ?_, ?_⟩
      · have := congrArg norm (sub_eq_zero.1 he)
        rw [hnr, Complex.norm_real, Real.norm_eq_abs] at this
        linarith
      · refine (norm_sub_le _ _).trans_lt ?_
        rw [hnr, Complex.norm_real, Real.norm_eq_abs]
        linarith
    · simp [Path.map_coe]
  have hQ : ∀ s', s' = s₁ ∨ s' = s₂ →
      Ψ _ _ (tubeCircle (s', (r : ℂ))) * Ψ _ _ (arc side s' r) =
        Ψ _ _ (arc side s' r) * Ψ' _ _ (tubeCircle (A s')) := by
    intro s' hs'
    obtain ⟨Q, hQT, hQa⟩ := hArc s' hs'
    have e := h'.tubeCircle_eq_conj (convex_Ioo _ _) (hendT s' hs') Q hQT
    rw [hcircle s' hs' r (abs_of_pos hr)] at e
    have hQ' : Ψ' _ _ Q = Ψ _ _ (arc side s' r) := congr_of_forall_eq Ψ _ _ fun t => hQa t
    rw [hQ'] at e
    rw [e, inv_mul_cancel_right]
  have hmid : Ψ' _ _ (Path.segment (A s₂) (A s₁)) =
      Ψ _ _ (Path.segment (s₂, c) (s₁, c) : Path ((s₂, c) : ℝ × ℂ) (s₁, c)) := by
    have hq : ∀ t, Θ.symm (Path.segment ((s₂, c) : ℝ × ℂ) (s₁, c) t) ∈ P := fun t => by
      have hs : (1 - (t : ℝ)) * s₂ + t * s₁ ∈ Ioo (s₁ - δ) (s₂ + δ) := by
        constructor <;> nlinarith [t.2.1, t.2.2]
      convert hA _ hs using 1
      simp [Path.segment_apply, AffineMap.lineMap_apply_module, Θ, translate, A, ← add_mul]
    refine (hloop _ (((Path.segment (s₂, c) (s₁, c)).map Θ.symm.continuous).cast
      (by simp [A, Θ, translate]) (by simp [A, Θ, translate])) (hseg (hA _ hm2) (hA _ hm1))
      fun t => hq t).trans (congr_of_forall_eq Ψ _ _ fun t => ?_)
    simp [Path.map_coe]
  -- all paths are in `Ω`
  have hin2 : ∀ s', s' = s₁ ∨ s' = s₂ → ∀ t, arc side s' r t ∈ Ω := fun s' hs' t => by
    obtain ⟨Q, hQT, hQa⟩ := hArc s' hs'
    rw [← hQa t]
    exact hendT s' hs' (hQT t)
  have hin3 : ∀ t, (Path.segment ((s₂, c) : ℝ × ℂ) (s₁, c)) t ∈ Ω := fun t => by
    have hs : (1 - (t : ℝ)) * s₂ + t * s₁ ∈ Ioo (s₁ - δ) (s₂ + δ) := by
      constructor <;> nlinarith [t.2.1, t.2.2]
    have := hPsub (hA _ hs)
    simpa [Path.segment_apply, AffineMap.lineMap_apply_module, A, hΩ', Θ, translate_apply,
      ← add_mul] using this
  have hband : Ψ _ _ (band side s₂ s₁ r) = Ψ _ _ (arc side s₂ r) *
      Ψ' _ _ (Path.segment (A s₂) (A s₁)) * (Ψ _ _ (arc side s₁ r))⁻¹ := by
    have hsym : Ψ _ _ (arc side s₁ r).symm = (Ψ _ _ (arc side s₁ r))⁻¹ :=
      h.symm _ (hin2 s₁ (Or.inl rfl))
    rw [hmid, ← hsym, band, h.1 _ _ (hin2 s₂ (Or.inr rfl))
      (Path.trans_mem hin3 (Path.symm_mem (hin2 s₁ (Or.inl rfl)))),
      h.1 _ _ hin3 (Path.symm_mem (hin2 s₁ (Or.inl rfl))), mul_assoc]
  rw [hband]
  have k1 := hQ s₁ (Or.inl rfl)
  have k2 := hQ s₂ (Or.inr rfl)
  calc Ψ _ _ (tubeCircle (s₂, (r : ℂ))) * (Ψ _ _ (arc side s₂ r) *
        Ψ' _ _ (Path.segment (A s₂) (A s₁)) * (Ψ _ _ (arc side s₁ r))⁻¹)
      = Ψ _ _ (arc side s₂ r) * (Ψ' _ _ (tubeCircle (A s₂)) *
          Ψ' _ _ (Path.segment (A s₂) (A s₁))) * (Ψ _ _ (arc side s₁ r))⁻¹ := by
        rw [← mul_assoc, ← mul_assoc, k2]
        group
    _ = Ψ _ _ (arc side s₂ r) * Ψ' _ _ (Path.segment (A s₂) (A s₁)) *
          (Ψ' _ _ (tubeCircle (A s₁)) * (Ψ _ _ (arc side s₁ r))⁻¹) := by
        rw [hAA]
        group
    _ = _ := by
        have : Ψ' _ _ (tubeCircle (A s₁)) * (Ψ _ _ (arc side s₁ r))⁻¹ =
            (Ψ _ _ (arc side s₁ r))⁻¹ * Ψ _ _ (tubeCircle (s₁, (r : ℂ))) := by
          rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← k1, mul_inv_cancel_right]
        rw [this]
        group

end VanKampen
