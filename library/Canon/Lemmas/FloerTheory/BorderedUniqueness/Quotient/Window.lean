/-
Triangle domains seen at a crossing from the two ends of a window.
-/
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Lemmas.FloerAnalysis.HS.TriangleJumps
import Canon.Lemmas.FloerAnalysis.HS.Windows

/-!
# The window of a crossing

A crossing of two families has a chart and a window on the first family, with two short paths
across that family at its ends.  A third closed set that misses the paths does not separate the
four quarters seen from there, so the alternating sum of a triangle domain there counts the point
of the first vertex at the crossing minus those of the last vertex in the window.

## Main results

* `FloerTheory.BorderedUniqueness.exists_window`: the chart, the window and the sum.
-/

open scoped Manifold Topology
open Set Filter Metric Complex HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open SymmetricProductSpace (points mk)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {d : ℕ}
  {a b : Fin d → Circle → Y}

open Classical in
/-- In a window shorter than a turn an angle counts once if it lies there modulo turns. -/
theorem windowCount_eq_ite {θ r : ℝ} (hr : 0 < r) (hr1 : r < 1) (σ : ℝ) :
    HS.windowCount (θ + r * (-(1 / 2))) (θ + r * (1 / 2)) σ =
      if ∃ u ∈ Ico (-(1 / 2) : ℝ) (1 / 2), Circle.exp σ = Circle.exp (θ + r * u) then 1 else 0 := by
  have hlen : θ + r * (1 / 2) < θ + r * (-(1 / 2)) + 2 * Real.pi := by
    nlinarith [Real.two_le_pi]
  split_ifs with h
  · obtain ⟨u, hu, he⟩ := h
    rw [HS.windowCount_eq_of_exp_eq he]
    exact HS.windowCount_eq_one hlen ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  · have hmod := toIcoMod_mem_Ico Real.two_pi_pos (θ + r * (-(1 / 2))) σ
    set σ' := toIcoMod Real.two_pi_pos (θ + r * (-(1 / 2))) σ with hσ'
    have he : Circle.exp σ = Circle.exp σ' :=
      Circle.exp_eq_exp.2 ⟨toIcoDiv Real.two_pi_pos (θ + r * (-(1 / 2))) σ, by
        rw [hσ', toIcoMod, zsmul_eq_mul]
        ring⟩
    rw [HS.windowCount_eq_of_exp_eq he]
    refine HS.windowCount_eq_zero (by nlinarith) ⟨?_, hmod.2⟩
    by_contra hlt
    refine h ⟨(σ' - θ) / r, ⟨?_, ?_⟩, by rw [he]; congr 1; field_simp; ring⟩
    · rw [le_div_iff₀ hr]; linarith [hmod.1]
    · rw [div_lt_iff₀ hr]; linarith [not_le.1 hlt]

open Classical in
/-- **The window of a crossing.**  Near the crossing `q` there are a positive chart, a
neighbourhood `V` and a compact set `K` off `b` such that every function on the regions of `a`,
`b` and a closed set `C` that misses `K`, with the jumps across `a` of an edge from a tuple on `b`
to a tuple on `C`, has at `q` the alternating sum one or zero as the first tuple holds `q`, less
one or zero as the second meets `V`. -/
theorem exists_window (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b) {q : Y}
    (hq : q ∈ circleSet a ∩ circleSet b) {W : Set Y} (hW : W ∈ 𝓝 q) :
    ∃ (Ψ : OpenPartialHomeomorph Y ℂ) (V K : Set Y), IsStraightening 1 q Ψ ∧
      (∀ z ∈ Ψ.source, (z ∈ circleSet a ↔ (Ψ z).im = 0) ∧ (z ∈ circleSet b ↔ (Ψ z).re = 0)) ∧
      Ψ.source ⊆ W ∧ IsOpen V ∧ q ∈ V ∧ V ⊆ W ∧ IsCompact K ∧ K ⊆ W ∧
      Disjoint K (circleSet b) ∧
      ∀ C, IsClosed C → Disjoint C K → ∀ f : Y → ℤ,
        (∀ u ∈ (circleSet a ∪ circleSet b ∪ C)ᶜ,
          ∀ u' ∈ connectedComponentIn (circleSet a ∪ circleSet b ∪ C)ᶜ u, f u' = f u) →
        ∀ x v : SymmetricProductSpace Y d, HS.HasEdgeJumps f a (circleSet b ∪ C) x v →
          (∀ z ∈ points x, z ∈ circleSet b) → (∀ z ∈ points v, z ∈ C) →
          CornerChart.alternatingSum f (CornerChart.onUniv Ψ) =
            (if q ∈ points x then 1 else 0) -
              if ∃ z ∈ points v, z ∈ V then 1 else 0 := by
  obtain ⟨hqa, hqb⟩ := hq
  obtain ⟨i, s, hs⟩ := mem_iUnion.1 hqa
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  subst hs
  obtain ⟨j, t, ht⟩ := mem_iUnion.1 hqb
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective t
  obtain ⟨r, -, Ψ, hr, hr1, -, -, hΨ, hΨW, hΨa, -, hax'⟩ :=
    exists_straightening_crossing (n := 1) one_ne_zero ha hb hab ha.contMDiff hb.contMDiff
      ht.symm hW
  have hax : ∀ z ∈ Ψ.source,
      (z ∈ circleSet a ↔ (Ψ z).im = 0) ∧ (z ∈ circleSet b ↔ (Ψ z).re = 0) := hax'
  have hball : ∀ {x y : ℝ}, x ^ 2 + y ^ 2 < 1 → (x : ℂ) + y * I ∈ Ψ.target := fun {x y} h => by
    rw [hΨ.target_eq]
    refine mem_ball_zero_iff.2 ((sq_lt_sq₀ (norm_nonneg _) zero_le_one).1 ?_)
    rwa [Complex.sq_norm, Complex.normSq_add_mul_I, one_pow]
  have hsq : ∀ {t : ℝ}, t ∈ Icc (-(1 / 2) : ℝ) (1 / 2) → t ^ 2 ≤ 1 / 4 := fun ht => by
    nlinarith [ht.1, ht.2]
  have hreal : ∀ {u : ℝ}, |u| < 1 → (u : ℂ) ∈ Ψ.target := fun {u} hu => by
    simpa [hΨ.target_eq, Complex.norm_real] using hu
  -- the points of `a` in the chart are those of its window
  have hon : ∀ {k : Fin d} {σ : ℝ}, a k (Circle.exp σ) ∈ Ψ.source →
      ∃ u : ℝ, (Ψ (a k (Circle.exp σ))).re = u ∧ |u| < 1 ∧ k = i ∧
        Circle.exp σ = Circle.exp (θ + r * u) := by
    intro k σ hz
    set z := a k (Circle.exp σ) with hzdef
    have him := (hax z hz).1.1 (mem_iUnion.2 ⟨k, _, rfl⟩)
    have hu : |(Ψ z).re| < 1 := (Complex.abs_re_le_norm _).trans_lt (by
      simpa [hΨ.target_eq] using Ψ.map_source hz)
    have heq : a k (Circle.exp σ) = a i (Circle.exp (θ + r * (Ψ z).re)) := by
      rw [← hΨa _ hu, show ((Ψ z).re : ℂ) = Ψ z by apply Complex.ext <;> simp [him],
        Ψ.left_inv hz]
    have hki : k = i := by
      by_contra hne
      exact disjoint_left.1 (ha.disjoint hne) ⟨_, rfl⟩ ⟨_, heq.symm⟩
    exact ⟨_, rfl, hu, hki, ha.injective i (hki ▸ heq)⟩
  have hmid : ∀ {u : ℝ}, |u| < 1 → (a i (Circle.exp (θ + r * u)) ∈ circleSet b ↔ u = 0) :=
    fun {u} hu => by
      have h := (hax _ (Ψ.map_target (hreal hu))).2
      rwa [Ψ.right_inv (hreal hu), hΨa u hu, Complex.ofReal_re] at h
  set seg : ℝ → Set Y := fun x₁ =>
    (fun t : ℝ => Ψ.symm ((x₁ : ℂ) + t * I)) '' Icc (-(1 / 2)) (1 / 2) with hseg
  have hsegball : ∀ {x₁ : ℝ}, x₁ ^ 2 = 1 / 4 → ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      (x₁ : ℂ) + t * I ∈ Ψ.target := fun hx t ht => hball (by linarith [hsq ht])
  have hsegW : ∀ {x₁ : ℝ}, x₁ ^ 2 = 1 / 4 → seg x₁ ⊆ Ψ.source := by
    rintro x₁ hx _ ⟨t, ht, rfl⟩
    exact Ψ.map_target (hsegball hx t ht)
  have hsegc : ∀ {x₁ : ℝ}, x₁ ^ 2 = 1 / 4 → IsCompact (seg x₁) := fun hx =>
    isCompact_Icc.image_of_continuousOn
      (Ψ.continuousOn_symm.comp (by fun_prop) (hsegball hx))
  have hsegb : ∀ {x₁ : ℝ}, x₁ ^ 2 = 1 / 4 → Disjoint (seg x₁) (circleSet b) := by
    refine fun {x₁} hx => disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ h
    have h0 := (hax _ (Ψ.map_target (hsegball hx t ht))).2.1 h
    rw [Ψ.right_inv (hsegball hx t ht)] at h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] at h0
    norm_num [h0] at hx
  have hpos : ((1 : ℝ) / 2) ^ 2 = 1 / 4 := by norm_num
  have hneg : (-((1 : ℝ) / 2)) ^ 2 = 1 / 4 := by norm_num
  set K := seg (1 / 2) ∪ seg (-(1 / 2)) with hKdef
  have hV : IsOpen (Ψ.source ∩ Ψ ⁻¹' {z : ℂ | |z.re| < 1 / 2}) :=
    Ψ.isOpen_inter_preimage (isOpen_lt (by fun_prop) continuous_const)
  refine ⟨Ψ, _, K, hΨ, hax, hΨW, hV, ⟨hΨ.mem_source, by simp [hΨ.map_self]⟩,
    inter_subset_left.trans hΨW, (hsegc hpos).union (hsegc hneg),
    union_subset ((hsegW hpos).trans hΨW) ((hsegW hneg).trans hΨW),
    disjoint_union_left.2 ⟨hsegb hpos, hsegb hneg⟩, ?_⟩
  intro C hC hCK f hf x v ⟨s, t, hs, ht', hj⟩ hxb hvC
  have hseg' : ∀ {x₁ : ℝ}, x₁ ^ 2 = 1 / 4 → seg x₁ ⊆ K → ∀ {l : ℤ},
      HasJump f (a i) (θ + r * x₁) l →
        f (Ψ.symm ((x₁ : ℂ) + (1 / 2 : ℝ) * I)) - f (Ψ.symm ((x₁ : ℂ) + (-(1 / 2) : ℝ) * I)) =
          l := by
    intro x₁ hx hxK l hl
    have hclosed : IsClosed (circleSet a ∪ circleSet b ∪ C) :=
      ((isClosed_iUnion_of_finite fun k => (isCompact_range (ha.continuous k)).isClosed).union
        (isClosed_iUnion_of_finite fun k => (isCompact_range (hb.continuous k)).isClosed)).union hC
    have hu : |x₁| < 1 := (sq_lt_one_iff_abs_lt_one x₁).1 (by rw [hx]; norm_num)
    refine HS.sub_eq_of_vertical hclosed hf (ha.injective i) (ha.contMDiff i)
      (ha.velocity_ne_zero i) one_ne_zero hΨ hr hΨa (by norm_num) (by rw [hx]; norm_num) hl ?_
      fun t ht ht0 => ?_
    · set y := Ψ.symm (x₁ : ℂ) with hy
      have hyK : y ∈ seg x₁ := ⟨0, by norm_num, by simp [hy]⟩
      filter_upwards [Ψ.open_source.mem_nhds (hsegW hx hyK),
        (isClosed_iUnion_of_finite fun k => (isCompact_range (hb.continuous k)).isClosed :
          IsClosed (circleSet b)).isOpen_compl.mem_nhds (disjoint_left.1 (hsegb hx) hyK),
        hC.isOpen_compl.mem_nhds (disjoint_right.1 hCK (hxK hyK))] with z hz hzb hzC h
      rcases h with (h | h) | h
      · obtain ⟨k, u, rfl⟩ := mem_iUnion.1 h
        obtain ⟨σ, rfl⟩ := Circle.exp_surjective u
        obtain ⟨-, -, -, rfl, -⟩ := hon hz
        exact ⟨_, rfl⟩
      · exact absurd h hzb
      · exact absurd h hzC
    · have hmem := hsegball hx t ht
      rintro ((h | h) | h)
      · have h0 := (hax _ (Ψ.map_target hmem)).1.1 h
        rw [Ψ.right_inv hmem] at h0
        exact ht0 (by simpa using h0)
      · exact disjoint_left.1 (hsegb hx) ⟨t, ht, rfl⟩ h
      · exact disjoint_left.1 hCK h (hxK ⟨t, ht, rfl⟩)
  have hend : ∀ {x₁ : ℝ}, x₁ ^ 2 = 1 / 4 → seg x₁ ⊆ K →
      a i (Circle.exp (θ + r * x₁)) ∉ circleSet b ∪ C := by
    intro x₁ hx hxK
    have hu : |x₁| < 1 := (sq_lt_one_iff_abs_lt_one x₁).1 (by rw [hx]; norm_num)
    have hmem : a i (Circle.exp (θ + r * x₁)) ∈ seg x₁ :=
      ⟨0, by norm_num, by simpa using hΨa x₁ hu⟩
    exact not_or.2 ⟨disjoint_left.1 (hsegb hx) hmem, disjoint_right.1 hCK (hxK hmem)⟩
  have h1 := hseg' hpos subset_union_left (hj i _ (hend hpos subset_union_left))
  have h2 := hseg' hneg subset_union_right (hj i _ (hend hneg subset_union_right))
  have hx : (a i (Circle.exp θ) ∈ points x) ↔
      ∃ u ∈ Ico (-(1 / 2) : ℝ) (1 / 2), Circle.exp (s i) = Circle.exp (θ + r * u) := by
    rw [← hs, SymmetricProductSpace.mem_points_mk]
    constructor
    · rintro ⟨k, hk⟩
      have hki : k = i := by
        by_contra hne
        exact disjoint_left.1 (ha.disjoint hne) ⟨_, rfl⟩ ⟨_, hk.symm⟩
      subst hki
      exact ⟨0, by norm_num, by simpa using ha.injective k hk⟩
    · rintro ⟨u, hu, he⟩
      have hu' : |u| < 1 := abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have h0 : u = 0 := (hmid hu').1 (he ▸ hxb _ (hs ▸
        SymmetricProductSpace.mem_points_mk.2 ⟨i, rfl⟩))
      exact ⟨i, by rw [he, h0, mul_zero, add_zero]⟩
  have hv : (∃ z ∈ points v, z ∈ Ψ.source ∩ Ψ ⁻¹' {z : ℂ | |z.re| < 1 / 2}) ↔
      ∃ u ∈ Ico (-(1 / 2) : ℝ) (1 / 2), Circle.exp (t i) = Circle.exp (θ + r * u) := by
    rw [← ht']
    constructor
    · rintro ⟨z, hz, hzs, hzV⟩
      obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hz
      obtain ⟨u, hu, -, rfl, he⟩ := hon hzs
      simp only [mem_preimage, mem_ofPred_eq, hu] at hzV
      exact ⟨u, ⟨(abs_lt.1 hzV).1.le, (abs_lt.1 hzV).2⟩, he⟩
    · rintro ⟨u, hu, he⟩
      have hu' : |u| < 1 := abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hz := SymmetricProductSpace.mem_points_mk (p := fun k => a k (Circle.exp (t k))).2
        ⟨i, rfl⟩
      have hne : u ≠ -(1 / 2) := by
        rintro rfl
        exact disjoint_left.1 hCK (hvC _ (ht' ▸ hz)) (Or.inr ⟨0, by norm_num, by
          rw [he, ← hΨa _ hu']; simp⟩)
      refine ⟨_, hz, ?_⟩
      rw [he, ← hΨa u hu']
      refine ⟨Ψ.map_target (hreal hu'), ?_⟩
      rw [mem_preimage, Ψ.right_inv (hreal hu'), mem_ofPred_eq, Complex.ofReal_re, abs_lt]
      exact ⟨lt_of_le_of_ne hu.1 hne.symm, hu.2⟩
  simp only [hx, hv, ← windowCount_eq_ite hr hr1]
  rw [← HS.crossCount_sub_crossCount, ← h1, ← h2]
  simp only [CornerChart.alternatingSum, quadrantPoint, CornerChart.onUniv_symm_apply]
  simp [show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
    show (3 : ZMod 4).val = 3 from rfl, pow_succ]
  ring_nf
  simp [Complex.I_sq]
  ring_nf

end FloerTheory.BorderedUniqueness

end
