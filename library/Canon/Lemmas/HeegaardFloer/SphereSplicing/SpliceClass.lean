/-
The class of a splicing contains small splices.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.DiscHomotopy
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SmoothHomotopy
import Canon.Lemmas.HeegaardFloer.SphereSplicing.Node
import Canon.Lemmas.HeegaardFloer.SphereSplicing.SphereHomotopy
import Canon.Lemmas.HeegaardFloer.SphereSplicing.SpliceExists

/-!
# Every splicing can be made small

Let the map of a disk be that of another one with a sphere spliced in, up to homotopy.  Then its
class contains splices at every small scale: of a representative of the other class to which a
sphere can be attached, and of a smooth sphere homotopic to the given one.

## Main definitions

* `HeegaardFloer.SphereSplicing.IsDiskOf`: the maps of the strip in a class.

## Main results

* `HeegaardFloer.SphereSplicing.exists_isSplice_of_isSpliced`: the class of a splicing contains
  splices at every small scale.
-/

open Set Filter Topology HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open StripRep (distFrom)
open scoped Manifold ContDiff

noncomputable section

namespace HeegaardFloer.SphereSplicing

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Tα Tβ : Set X}
  {x y : X} {φ φ' : WhitneyClass Tα Tβ x y} {r r' : StripRep d X} {c : ℝ × ℝ} {ρ : ℝ}

/-- The strip map `u` is a disk of the class. -/
def IsDiskOf (φ : WhitneyClass Tα Tβ x y) (u : ℝ × ℝ → X) : Prop :=
  ∃ (v : C(Metric.closedBall (0 : ℂ) 1, X)) (h : IsWhitneyDisk Tα Tβ x y v),
    Quot.mk _ ⟨v, h⟩ = φ ∧ ∀ p ∈ strip, u p = diskExtension v (stripPoint p)

omit [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Being a disk of a class depends on the values on the strip. -/
theorem IsDiskOf.congr {u u' : ℝ × ℝ → X} (h : IsDiskOf φ u) (hu : ∀ p ∈ strip, u' p = u p) :
    IsDiskOf φ u' :=
  let ⟨v, hv, hφ, hvu⟩ := h
  ⟨v, hv, hφ, fun p hp => (hu p hp).trans (hvu p hp)⟩

/-- A homotopy inside a disc keeps the class. -/
theorem IsDiskOf.of_homotopy [T2Space X] (hr : r.IsOver φ)
    (hdisc : ∀ q, distFrom c q ≤ ρ → q ∈ Ioo (0 : ℝ) 1 ×ˢ univ) {H : ℝ → ℝ × ℝ → X}
    (hH : ContinuousOn (fun a : ℝ × ℝ × ℝ => H a.1 a.2) (Icc 0 1 ×ˢ strip))
    (hout : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ strip, ρ < distFrom c q → H τ q = r.map q)
    (h0 : IsDiskOf φ' (H 0)) : IsDiskOf φ' (H 1) := by
  obtain ⟨v, hv, rfl, hvH⟩ := h0
  have hedge : ∀ q : ℝ × ℝ, q.1 = 0 ∨ q.1 = 1 → ρ < distFrom c q := fun q hq => by
    by_contra h
    obtain ⟨h0, h1⟩ := (hdisc q (not_lt.1 h)).1
    rcases hq with hq | hq <;> rw [hq] at h0 h1 <;> exact lt_irrefl _ (by assumption)
  have hfar : ∀ q : ℝ × ℝ, |c.2| + ρ < |q.2| → ρ < distFrom c q := fun q hq => by
    have h2 := dist_le_distFrom c q
    have h3 : |q.2 - c.2| ≤ dist q c := by
      rw [← Real.dist_eq, Prod.dist_eq]
      exact le_max_right _ _
    linarith [abs_sub_abs_le_abs_sub q.2 c.2]
  have hend : ∀ {z : X} {σ : ℤˣ}, r.HasEnd z σ → ∀ U ∈ 𝓝 z, ∃ R : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1,
      ∀ q ∈ strip, R ≤ ((σ : ℤ) : ℝ) * q.2 → H τ q ∈ U := fun {z σ} he U hU => by
    obtain ⟨R, hR⟩ := exists_mem_of_hasEnd hr he hU
    refine ⟨max R (|c.2| + ρ + 1), fun τ hτ q hq h => ?_⟩
    have h1 : ((σ : ℤ) : ℝ) * q.2 ≤ |q.2| := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
    rw [hout τ hτ q hq (hfar q (by linarith [le_max_right R (|c.2| + ρ + 1)]))]
    exact hR q hq ((le_max_left _ _).trans h)
  have hx : ∀ U ∈ 𝓝 x, ∃ R : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ R,
      H τ (s, t) ∈ U := fun U hU => by
    obtain ⟨R, hR⟩ := hend hr.2.2.2.2.2.1 U hU
    exact ⟨-R, fun τ hτ s hs t ht => hR τ hτ _ ⟨hs, mem_univ _⟩ (by simp; linarith)⟩
  have hy : ∀ U ∈ 𝓝 y, ∃ R : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≥ R,
      H τ (s, t) ∈ U := fun U hU => by
    obtain ⟨R, hR⟩ := hend hr.2.2.2.2.2.2 U hU
    exact ⟨R, fun τ hτ s hs t ht => hR τ hτ _ ⟨hs, mem_univ _⟩ (by simpa using ht)⟩
  have he : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, H τ (1, t) ∈ Tα ∧ H τ (0, t) ∈ Tβ := fun τ hτ t => by
    rw [hout τ hτ _ ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩ (hedge _ (Or.inr rfl)),
      hout τ hτ _ ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩ (hedge _ (Or.inl rfl))]
    exact map_edge_mem hr t
  exact exists_disc_of_homotopy hH he hx hy hv
    (fun p hp => by rw [hvH p hp, stripForm_eq_diskExtension]) (right_mem_Icc.2 zero_le_one)

/-- A homotopy of spheres that are constant off a disc is one of the spliced maps. -/
theorem continuousOn_splicedMap (hr : r.IsOver φ) (hc : IsNode J r c ρ) {T : ℝ → ℂ → X} {R ε : ℝ}
    (hT : ContinuousOn (fun a : ℝ × ℂ => T a.1 a.2) (Icc 0 1 ×ˢ univ))
    (hx₀ : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z, R ≤ ‖z‖ → T τ z = r.map c) (hε : 0 < ε) (hR : R * ε ≤ ρ) :
    ContinuousOn (fun a : ℝ × ℝ × ℝ => splicedMap r (T a.1) c ρ ε a.2) (Icc 0 1 ×ˢ strip) := by
  classical
  have hd : Continuous fun a : ℝ × ℝ × ℝ => distFrom c a.2 :=
    (continuous_distFrom c).comp continuous_snd
  refine ContinuousOn.if (p := fun a : ℝ × ℝ × ℝ => distFrom c a.2 < ρ) (fun a ha => ?_) ?_ ?_
  · have hq : distFrom c a.2 = ρ := frontier_lt_subset_eq hd continuous_const ha.2
    rw [hc.map_eq _ hq.le]
    exact hx₀ _ ha.1.1 _ (by rwa [norm_zoom _ _ hε, hq, le_div_iff₀ hε])
  · exact hT.comp (f := fun a : ℝ × ℝ × ℝ => (a.1, zoom c ε a.2))
      (continuous_fst.prodMk ((contDiff_zoom c ε).continuous.comp continuous_snd)).continuousOn
      fun a ha => ⟨ha.1.1, mem_univ _⟩
  · exact ((continuousOn_map hr).comp continuousOn_snd fun a ha => ha.2).mono inter_subset_left

/-- A sphere that is constant off a disc is homotopic to a smooth one. -/
theorem exists_smooth_homotopy {T : ℂ → X} {x₀ : X} {R₀ R : ℝ}
    (hT : Continuous T) (hx₀ : ∀ z, R₀ ≤ ‖z‖ → T z = x₀) (hR : R₀ < R) :
    ∃ H : ℝ → ℂ → X, ContinuousOn (fun a : ℝ × ℂ => H a.1 a.2) (Icc 0 1 ×ˢ univ) ∧ H 0 = T ∧
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (H 1) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z, R ≤ ‖z‖ → H τ z = x₀ := by
  obtain ⟨H, hH, hH1⟩ := exists_smoothingHomotopy (V := Fin d → ℂ) (ι := Empty)
    (S := fun i => i.elim) (T := fun i => i.elim) (f := T) isClosed_univ (fun i => i.elim)
    (isClosed_le continuous_const continuous_norm : IsClosed {z : ℂ | R ≤ ‖z‖})
    (fun z => ⟨chartAt (Fin d → ℂ) z, IsManifold.chart_mem_maximalAtlas z, mem_chart_source _ z,
      fun i => i.elim⟩)
    hT.continuousOn (fun i => i.elim)
    (fun z hz => by
      rw [nhdsWithin_univ]
      have h : ∀ᶠ w in 𝓝 z, R₀ < ‖w‖ :=
        continuous_norm.continuousAt.eventually_const_lt (hR.trans_le hz.1)
      filter_upwards [h.eventually_nhds] with w hw
      exact ((contMDiffAt_const (c := x₀)).congr_of_eventuallyEq
        (hw.mono fun v hv => hx₀ v hv.le)).contMDiffWithinAt)
    (isCompact_closedBall (0 : ℂ) R) fun z _ => by
      rcases le_total R ‖z‖ with h | h
      exacts [Or.inl h, Or.inr (mem_closedBall_zero_iff.2 h)]
  exact ⟨H, hH.continuousOn, funext fun z => hH.zero (mem_univ z), contMDiffOn_univ.1 hH1,
    fun τ hτ z hz => (hH.fixed τ hτ ⟨hz, mem_univ _⟩).trans (hx₀ z (hR.le.trans hz))⟩

/-- The cut-off function with which a sphere is attached. -/
theorem isCutoff_attach (c : ℝ × ℝ) (hρ : 0 < ρ) :
    IsCutoff c ρ fun q => min 1 (2 - ρ / max (distFrom c q) (ρ / 2)) := by
  have hm (q : ℝ × ℝ) : 0 < max (distFrom c q) (ρ / 2) := lt_max_of_lt_right (half_pos hρ)
  refine ⟨continuous_const.min (continuous_const.sub (continuous_const.div
    ((continuous_distFrom c).max continuous_const) fun q => (hm q).ne')),
    fun q => ⟨le_min zero_le_one (sub_nonneg.2 ?_), min_le_left _ _⟩, fun q hq => ?_,
    fun q hq => ?_⟩
  · rw [div_le_iff₀ (hm q)]
    linarith [le_max_right (distFrom c q) (ρ / 2)]
  · rw [max_eq_right hq, div_div_cancel₀ hρ.ne', sub_self, min_eq_right zero_le_one]
  · have h0 : 0 < distFrom c q := hρ.trans_le hq
    have h1 : ρ / distFrom c q ≤ 1 := (div_le_one h0).2 hq
    rw [max_eq_left (by linarith), min_eq_left (by linarith)]

/-- Cut-off functions form a convex set. -/
theorem IsCutoff.combo {θ θ' : ℝ × ℝ → ℝ} (h : IsCutoff c ρ θ) (h' : IsCutoff c ρ θ') {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : IsCutoff c ρ fun q => (1 - τ) * θ q + τ * θ' q where
  continuous := (continuous_const.mul h.continuous).add (continuous_const.mul h'.continuous)
  mem q := convex_Icc (0 : ℝ) 1 (h.mem q) (h'.mem q) (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel _ _)
  eq_zero q hq := by rw [h.eq_zero q hq, h'.eq_zero q hq, mul_zero, mul_zero, add_zero]
  eq_one q hq := by rw [h.eq_one q hq, h'.eq_one q hq, mul_one, mul_one, sub_add_cancel]

/-- The class of a splicing contains, at small scales, the maps of a node with the sphere spliced
in. -/
theorem isDiskOf_splicedMap_blow [T2Space X] {T : C(OnePoint ℂ, X)} (hr : r.IsOver φ)
    (hr' : r'.IsOver φ') (h : StripRep.IsSpliced r.map r'.map T c ρ) {r₁ : StripRep d X}
    {θ : ℝ × ℝ → ℝ} (hθ : IsCutoff c ρ θ) (hmap : ∀ q, r₁.map q = r.map (c + θ q • (q - c))) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ ρ / 2) :
    IsDiskOf φ' (splicedMap r₁ (fun z => T (blow 1 1 z)) c (ρ / 2) ε) := by
  obtain ⟨hρ, hdisc, hT, H, hH, hHq⟩ := h
  -- the disc of the sphere, shrunk
  let e := Complex.equivRealProdCLM
  have hdist (q : ℝ × ℝ) : distFrom c q = ‖e.symm (q - c)‖ := by rw [map_sub]; rfl
  have hd := continuous_distFrom c
  let μ : ℝ × ℝ → ℝ := fun q => min 1 (2 - ρ / max (distFrom c q) (ρ / 2))
  have hμ : IsCutoff c ρ μ := isCutoff_attach c hρ
  let α : ℝ → ℝ := fun τ => (1 - τ) * (ρ / 2) + τ * ε
  let l : ℝ → ℝ × ℝ → ℝ := fun τ q => (1 - τ) * μ q + τ * θ q
  have hl : ∀ τ ∈ Icc (0 : ℝ) 1, IsCutoff c ρ (l τ) := fun τ hτ => hμ.combo hθ hτ
  have hα : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < α τ ∧ α τ ≤ ρ / 2 := fun τ hτ => by
    obtain ⟨h0, h1⟩ := hτ
    constructor <;> simp only [α] <;> nlinarith
  let K : ℝ → ℝ × ℝ → X := fun τ q => if distFrom c q < α τ then
    T (blow (α τ) 1 (e.symm (q - c))) else r.map (c + l τ q • (q - c))
  have hcs : c ∈ strip :=
    ⟨Ioo_subset_Icc_self (hdisc c (by simpa [distFrom] using hρ.le)).1, mem_univ _⟩
  have hK : ContinuousOn (fun a : ℝ × ℝ × ℝ => K a.1 a.2) (Icc 0 1 ×ˢ strip) := by
    have hαc : Continuous fun a : ℝ × ℝ × ℝ => α a.1 := by fun_prop
    have hlc : Continuous fun a : ℝ × ℝ × ℝ => l a.1 a.2 := by
      have h2 := hμ.continuous
      have h3 := hθ.continuous
      fun_prop
    refine ContinuousOn.if (fun a ha => ?_) ?_ ?_
    · have hq : distFrom c a.2 = α a.1 :=
        frontier_lt_subset_eq (hd.comp continuous_snd) hαc ha.2
      rw [(hl _ ha.1.1).eq_zero _ (hq.trans_le (hα _ ha.1.1).2), zero_smul, add_zero, blow,
        if_neg (by rw [one_mul, ← hdist, hq]; exact lt_irrefl _), hT]
    · exact T.continuous.comp_continuousOn (continuousOn_blow.comp
        (f := fun a : ℝ × ℝ × ℝ => (α a.1, (1 : ℝ), e.symm (a.2 - c)))
        (Continuous.continuousOn (by fun_prop)) fun a ha => (hα _ ha.1.1).1)
    · exact (continuousOn_map hr).comp (f := fun a : ℝ × ℝ × ℝ => c + l a.1 a.2 • (a.2 - c))
        (Continuous.continuousOn (by fun_prop)) fun a ha =>
          ((convex_Icc (0 : ℝ) 1).prod convex_univ).add_smul_sub_mem hcs ha.1.2
            ((hl _ ha.1.1).mem _)
  refine (IsDiskOf.of_homotopy hr hdisc hK (fun τ hτ q _ hq => ?_) ?_).congr fun q hq => ?_
  · refine (if_neg (by linarith [(hα τ hτ).2])).trans ?_
    rw [(hl τ hτ).eq_one q hq.le, one_smul, add_sub_cancel]
  · refine (IsDiskOf.of_homotopy (H := fun τ => H (1 - τ)) hr hdisc (hH.comp
      (f := fun a : ℝ × ℝ × ℝ => (1 - a.1, a.2)) (Continuous.continuousOn (by fun_prop))
      fun a ha => ⟨⟨sub_nonneg.2 ha.1.2, sub_le_self _ ha.1.1⟩, ha.2⟩)
      (fun τ hτ q hq hlt => (hHq q hq).2.2 hlt.le _ ⟨sub_nonneg.2 hτ.2, sub_le_self _ hτ.1⟩)
      (IsDiskOf.congr hr'.1 fun q hq => ?_)).congr fun q hq => ?_
    · rw [sub_zero, (hHq q hq).2.1]
    · have hα0 : α 0 = ρ / 2 := by simp [α]
      have hl0 : l 0 q = μ q := by simp [l]
      have hz : Complex.equivRealProd.symm q - Complex.equivRealProd.symm c = e.symm (q - c) := by
        rw [map_sub]
        rfl
      rw [sub_self, (hHq q hq).1, StripRep.attachSphere, hz, ← hdist]
      rcases lt_or_ge (distFrom c q) (ρ / 2) with h2 | h2
      · refine (if_pos (by rwa [hα0])).trans ?_
        rw [if_neg (by linarith), if_neg h2.not_ge, hα0, blow, one_mul, ← hdist, if_pos h2]
      · refine (if_neg (by rwa [hα0, not_lt])).trans ?_
        rw [hl0, if_pos h2]
        rcases lt_or_ge (distFrom c q) ρ with h3 | h3
        · have h4 : 1 < ρ / distFrom c q := (one_lt_div (by linarith)).2 h3
          rw [if_neg h3.not_ge]
          simp only [μ]
          rw [max_eq_left h2, min_eq_right (by linarith)]
        · rw [if_pos h3, hμ.eq_one q h3, one_smul, add_sub_cancel]
  · have hα1 : α 1 = ε := by simp [α]
    have hl1 : l 1 q = θ q := by simp [l]
    have hz : zoom c ε q = e.symm (q - c) / ε := by
      rw [zoom, map_sub]
      rfl
    rw [splicedMap, hz, blow_div hε, hmap]
    rcases lt_or_ge (distFrom c q) ε with h2 | h2
    · rw [if_pos (by linarith)]
      refine Eq.trans ?_ (if_pos (by rwa [hα1])).symm
      rw [hα1]
    · refine Eq.trans ?_ (if_neg (by rwa [hα1, not_lt])).symm
      rw [hl1]
      split_ifs with h3
      · rw [hθ.eq_zero q h3.le, zero_smul, add_zero, blow, one_mul, ← hdist, if_neg h2.not_gt, hT]
      · rfl

/-- **Every splicing can be made small.**  Let the map of `r'` be that of `r` with the sphere `T`
spliced in.  Then the class of `r` has a representative to which a sphere can be attached, and that
of `r'` contains, for a smooth sphere homotopic to `T` and at every small scale, a splice. -/
theorem exists_isSplice_of_isSpliced [NeZero d] [T2Space X] {T : C(OnePoint ℂ, X)}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hr : r.IsOver φ) (hr' : r'.IsOver φ')
    (h : StripRep.IsSpliced r.map r'.map T c ρ) :
    ∃ (r₁ : StripRep d X) (ρ₁ : ℝ) (S : C(OnePoint ℂ, X)) (n : ℕ) (s : ℤˣ), r₁.IsOver φ ∧
      IsNode J r₁ c ρ₁ ∧ S.Homotopic T ∧ ∀ a : Fin n → ℂ, (∀ k, ‖a k‖ < 2) → ∃ ε₀ > 0,
        ∀ ε ∈ Ioo 0 ε₀, ∃ r'' N, r''.IsOver φ' ∧
          IsSplice J r₁ r'' S (fun z => (∏ k, (z - a k)) ^ (s : ℤ)) c ρ₁ 2 ε N := by
  obtain ⟨r₁, θ, hr₁, hc, hθ, hmap⟩ := exists_isNode hJ hr h.1 h.2.1
  have hr₁c : r₁.map c = r.map c := by rw [hmap, sub_self, smul_zero, add_zero]
  have hTc : ∀ z : ℂ, 1 ≤ ‖z‖ → T (blow 1 1 z) = r₁.map c := fun z hz => by
    rw [blow, if_neg (by rwa [one_mul, not_lt]), h.2.2.1, hr₁c]
  obtain ⟨T₁, hTT, hT₁i, hT₁⟩ := exists_homotopic_blow T
  -- the sphere, smoothed
  obtain ⟨G, hG, hG0, hG1, hGR⟩ := exists_smooth_homotopy (d := d) (R := 3 / 2)
    ((T₁.continuous.comp OnePoint.continuous_coe).congr hT₁) hTc (by norm_num)
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  let S : C(OnePoint ℂ, X) := OnePoint.continuousMapMk ⟨G 1, hG1.continuous⟩ (r₁.map c) (by
    refine tendsto_const_nhds.congr' ?_
    rw [coclosedCompact_eq_cocompact]
    filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop (3 / 2)] with z hz
    exact (hGR 1 h1 z hz).symm)
  have hST : T₁.Homotopic S := homotopic_of_norm (G := fun a : unitInterval × ℂ => G a.1 a.2)
    (hG.comp_continuous (f := fun a : unitInterval × ℂ => ((a.1 : ℝ), a.2)) (by fun_prop)
      fun a => ⟨a.1.2, mem_univ _⟩)
    (fun U hU => ⟨3 / 2, fun t z hz => by
      show G t z ∈ U
      rw [hGR t t.2 z hz.le]
      exact mem_of_mem_nhds hU⟩)
    (fun z => (hT₁ z).trans (congrFun hG0 z).symm) (fun _ => rfl)
    (hT₁i.trans (h.2.2.1.trans hr₁c.symm)) rfl
  obtain ⟨n, s, H⟩ := exists_isSplice (S := S) hJ hr₁ hc hG1 (hGR 1 h1) two_pos (by norm_num)
  refine ⟨r₁, ρ / 2, S, n, s, hr₁, hc, hST.symm.trans hTT, fun a ha => ?_⟩
  obtain ⟨ε₀, hε₀, H⟩ := H a ha
  refine ⟨min ε₀ (ρ / 4), lt_min hε₀ (div_pos h.1 four_pos), fun ε hε => ?_⟩
  obtain ⟨hε1, hε2⟩ := lt_min_iff.1 hε.2
  obtain ⟨⟨_, r₂, hr₂, hr₂S⟩, H⟩ := H ε ⟨hε.1, hε1⟩
  have hdisk : IsDiskOf φ' (splicedMap r₁ (G 1) c (ρ / 2) ε) :=
    IsDiskOf.of_homotopy (H := fun τ => splicedMap r₁ (G τ) c (ρ / 2) ε) hr₁ h.2.1
      (continuousOn_splicedMap hr₁ hc hG hGR hε.1 (by linarith [h.1]))
      (fun τ _ q _ hq => if_neg (by linarith [h.1]))
      (hG0 ▸ isDiskOf_splicedMap_blow hr hr' h hθ hmap hε.1 (by linarith [h.1]))
  obtain ⟨B, N, hB, hs⟩ := H φ' r₂ ⟨hdisk.congr fun p _ => congrFun hr₂S p, hr₂.2⟩ hr₂S
  exact ⟨_, N, hB, hs⟩

end HeegaardFloer.SphereSplicing
