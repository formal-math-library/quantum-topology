/-
Lemmas only: regions that reach into an open set and levels across a band.
-/
import Canon.Lemmas.FloerAnalysis.CLS.NoJumpConstant
import Canon.Lemmas.FloerAnalysis.Diag.Regions
import Canon.Lemmas.FloerAnalysis.HS.TriangleDifference
import Canon.Lemmas.FloerAnalysis.Stab.ModelTurns
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Jumps

/-!
# Regions that reach into an open set

If an open set holds the crossings of two families of curves and meets every curve, every region
of the two families reaches into it: the closure of one that did not would hold a whole curve.
Where a band leads from one of two disjoint open sets to the other, a function constant on the
regions that is zero outside both is zero between the levels in the band.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_mem_component_inter`: regions reach into the set.
* `FloerTheory.BorderedUniqueness.Lower.exists_finite_reps`: one point in each region that does.
* `FloerTheory.BorderedUniqueness.Lower.eq_zero_between_levels`: zero between the levels.
-/

open Set Function Filter Topology Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open Manifold3 (circleSet)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {a b c : Fin d → Circle → S}

/-- If the closure of a set that holds every connected set off the curves that meets it has no
crossing, it holds every curve that it meets. -/
private theorem range_subset_closure [RiemannSurface S] (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) {C : Set S} (hC : C ⊆ offCurves (range ∘ a) (range ∘ b))
    (hsat : ∀ T ⊆ offCurves (range ∘ a) (range ∘ b), IsPreconnected T → (T ∩ C).Nonempty → T ⊆ C)
    (hcl : ∀ x ∈ closure C, x ∈ circleSet a → x ∉ circleSet b) {k : Fin d}
    (hk : (range (a k) ∩ closure C).Nonempty) : range (a k) ⊆ closure C := by
  have hcont : Continuous fun θ : ℝ => a k (Circle.exp θ) := (ha.contMDiff k).continuous
  suffices hall : (fun θ : ℝ => a k (Circle.exp θ)) ⁻¹' closure C = univ by
    rintro _ ⟨z, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    exact hall.ge (mem_univ θ)
  refine IsClopen.eq_univ ⟨isClosed_closure.preimage hcont, ?_⟩ ?_
  swap
  · obtain ⟨_, ⟨z, rfl⟩, hz⟩ := hk
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    exact ⟨θ, hz⟩
  refine isOpen_iff_mem_nhds.2 fun θ hθ => ?_
  have hx : a k (Circle.exp θ) ∉ circleSet b := hcl _ hθ (mem_iUnion.2 ⟨k, _, rfl⟩)
  obtain ⟨r, χ, hr, -, hχ, hsrc, hcurve, haxis⟩ := exists_straightening_arc one_ne_zero ha
    ha.contMDiff k θ ((isClosed_iUnion_of_finite hb.isClosed_range).isOpen_compl.mem_nhds hx)
  obtain ⟨z, hzs, hzC⟩ := mem_closure_iff.1 hθ χ.source χ.open_source hχ.mem_source
  have hz0 : (χ z).im ≠ 0 := fun h => hC hzC (Or.inl ((haxis z hzs).2 h))
  set s := (χ z).im with hs
  have hpos : 0 < s * s := mul_self_pos.2 hz0
  set half : Set ℂ := ball 0 1 ∩ {w | 0 < s * w.im}
  have hmem : χ z ∈ half := ⟨hχ.target_eq ▸ χ.map_source hzs, hpos⟩
  have hhalf : IsPreconnected half :=
    ((convex_ball 0 1).inter
      (convex_halfSpace_gt (s • Complex.imCLM).toLinearMap.isLinear 0)).isPreconnected
  have hcs : ContinuousOn χ.symm (ball 0 1) := hχ.target_eq ▸ χ.continuousOn_symm
  have hsub : χ.symm '' half ⊆ offCurves (range ∘ a) (range ∘ b) := by
    rintro _ ⟨w, hw, rfl⟩
    have hwt : w ∈ χ.target := hχ.target_eq ▸ hw.1
    rintro (h | h)
    · have := (haxis _ (χ.map_target hwt)).1 h
      rw [χ.right_inv hwt] at this
      exact lt_irrefl (0 : ℝ) (by simpa [this] using hw.2)
    · exact hsrc (χ.map_target hwt) h
  have hT : χ.symm '' half ⊆ C := hsat _ hsub (hhalf.image _ (hcs.mono inter_subset_left))
    ⟨z, ⟨χ z, hmem, χ.left_inv hzs⟩, hzC⟩
  -- the points on the axis
  have haxisC : ∀ u : ℝ, |u| < 1 → a k (Circle.exp (θ + r * u)) ∈ closure C := fun u hu => by
    rw [← hcurve u hu]
    refine closure_mono hT ?_
    have hu' : (u : ℂ) ∈ ball (0 : ℂ) 1 := by simpa using hu
    refine ((hcs.continuousAt (isOpen_ball.mem_nhds hu')).continuousWithinAt).mem_closure_image ?_
    have ht : Tendsto (fun t : ℝ => (u : ℂ) + (t * s : ℝ) * Complex.I) (𝓝[>] 0) (𝓝 (u : ℂ)) :=
      ((show Continuous fun t : ℝ => (u : ℂ) + (t * s : ℝ) * Complex.I by fun_prop).tendsto' 0 _
        (by simp)).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [ht.eventually_mem (isOpen_ball.mem_nhds hu'), self_mem_nhdsWithin]
      with t h1 h2
    refine ⟨h1, ?_⟩
    show 0 < s * ((u : ℂ) + (t * s : ℝ) * Complex.I).im
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re]
    linarith [mul_pos (show (0 : ℝ) < t from h2) hpos]
  filter_upwards [Ioo_mem_nhds (show θ - r < θ by linarith) (show θ < θ + r by linarith)] with θ' hθ'
  have h := haxisC ((θ' - θ) / r) (by
    rw [abs_div, abs_of_pos hr, div_lt_one hr, abs_lt]
    exact ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩)
  rwa [mul_div_cancel₀ _ hr.ne', add_sub_cancel] at h

/-- **Regions reach into an open set** that holds the crossings and meets every curve. -/
theorem exists_mem_component_inter [RiemannSurface S] [PreconnectedSpace S] (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) {U : Set S} (hU : IsOpen U) (hne : U.Nonempty)
    (hab : circleSet a ∩ circleSet b ⊆ U) (haU : ∀ k, (range (a k) ∩ U).Nonempty)
    (hbU : ∀ k, (range (b k) ∩ U).Nonempty) {p : S}
    (hp : p ∈ offCurves (range ∘ a) (range ∘ b)) :
    (connectedComponentIn (offCurves (range ∘ a) (range ∘ b)) p ∩ U).Nonempty := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  set O := offCurves (range ∘ a) (range ∘ b) with hO
  set C := connectedComponentIn O p
  by_contra h
  have hd : Disjoint (closure C) U :=
    (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h)).closure_left hU
  have hOo : IsOpen O := ((isClosed_iUnion_of_finite ha.isClosed_range).union
    (isClosed_iUnion_of_finite hb.isClosed_range)).isOpen_compl
  have hsat : ∀ T ⊆ O, IsPreconnected T → (T ∩ C).Nonempty → T ⊆ C :=
    fun T hT hTp ⟨y, hyT, hyC⟩ =>
      (hTp.subset_connectedComponentIn hyT hT).trans_eq (connectedComponentIn_eq hyC).symm
  obtain ⟨x, hx, hxC⟩ : ∃ x ∈ closure C, x ∉ C := by
    by_contra hall
    push Not at hall
    have hcl : IsClosed C := closure_subset_iff_isClosed.1 hall
    obtain ⟨y, hy⟩ := hne
    have huniv := IsClopen.eq_univ (s := C) ⟨hcl, hOo.connectedComponentIn⟩
      ⟨p, mem_connectedComponentIn hp⟩
    exact disjoint_left.1 hd (subset_closure (huniv.ge (mem_univ y))) hy
  have hxO : x ∉ O := fun hxo => by
    obtain ⟨y, hyx, hyC⟩ :=
      mem_closure_iff.1 hx _ hOo.connectedComponentIn (mem_connectedComponentIn hxo)
    refine hxC ?_
    rw [show C = connectedComponentIn O x from
      (connectedComponentIn_eq hyC).trans (connectedComponentIn_eq hyx).symm]
    exact mem_connectedComponentIn hxo
  have hcross : ∀ y ∈ closure C, y ∈ circleSet a → y ∉ circleSet b :=
    fun y hy h₁ h₂ => disjoint_left.1 hd hy (hab ⟨h₁, h₂⟩)
  rcases not_not.1 hxO with hxa | hxb
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hxa
    obtain ⟨y, hy, hyU⟩ := haU k
    exact disjoint_left.1 hd (range_subset_closure ha hb (connectedComponentIn_subset _ _) hsat
      hcross ⟨x, hk, hx⟩ hy) hyU
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hxb
    obtain ⟨y, hy, hyU⟩ := hbU k
    refine disjoint_left.1 hd (range_subset_closure hb ha ?_ ?_ (fun z hz h₁ h₂ => hcross z hz h₂ h₁)
      ⟨x, hk, hx⟩ hy) hyU
    · exact (connectedComponentIn_subset _ _).trans_eq offCurves_swap.symm
    · exact fun T hT => hsat T (hT.trans_eq offCurves_swap)

omit [ChartedSpace ℂ S] in
/-- **Finitely many points** in an open set, off a set with empty interior, meet every region of
locally finitely many regions that reaches into it. -/
theorem exists_finite_reps [LocallyConnectedSpace S] [CompactSpace S] {C U Z : Set S}
    (hC : ∀ p : S, ∃ N ∈ 𝓝 p, ∃ P : Bool × Bool → Set S,
      (∀ σ, IsPreconnected (P σ) ∧ P σ ⊆ Cᶜ) ∧ N \ C ⊆ ⋃ σ, P σ)
    (hCc : IsClosed C) (hU : IsOpen U) (hZ : interior Z = ∅) :
    ∃ F : Set S, F.Finite ∧ F ⊆ (U \ Z) \ C ∧
      ∀ p ∉ C, (connectedComponentIn Cᶜ p ∩ U).Nonempty →
        ∃ q ∈ F, q ∈ connectedComponentIn Cᶜ p := by
  classical
  obtain ⟨B, hB, -, -, hmeet⟩ :=
    Diag.exists_finite_meets_compl hC finite_empty (empty_disjoint C)
  set pick : S → Set S := fun z =>
    if h : (connectedComponentIn Cᶜ z ∩ (U \ Z)).Nonempty then {h.some} else ∅ with hpick
  have hsub : ∀ z, pick z ⊆ connectedComponentIn Cᶜ z ∩ (U \ Z) := fun z => by
    simp only [hpick]
    split_ifs with h
    · exact singleton_subset_iff.2 h.some_mem
    · exact empty_subset _
  refine ⟨⋃ z ∈ B, pick z, hB.biUnion fun z _ => ?_, iUnion₂_subset fun z _ q hq =>
    ⟨(hsub z hq).2, connectedComponentIn_subset _ _ (hsub z hq).1⟩, fun p hp hpU => ?_⟩
  · simp only [hpick]
    split_ifs <;> simp
  obtain ⟨z, hzB, hz⟩ := hmeet p hp
  have heq := connectedComponentIn_eq hz
  obtain ⟨q, ⟨hqc, hqU⟩, hqZ⟩ := (interior_eq_empty_iff_dense_compl.1 hZ).inter_open_nonempty _
    (hCc.isOpen_compl.connectedComponentIn.inter hU) hpU
  have hne : (connectedComponentIn Cᶜ z ∩ (U \ Z)).Nonempty := ⟨q, heq ▸ hqc, hqU, hqZ⟩
  exact ⟨hne.some, mem_iUnion₂.2 ⟨z, hzB, by simp [hpick, hne]⟩, heq.symm ▸ hne.some_mem.1⟩

omit [ChartedSpace ℂ S] in
/-- **Zero between the levels.**  Over an interval of angles at whose ends a strip of a band is in
one of two disjoint open sets and in the other, and where the curves are on two levels, a function
constant on the regions that is zero outside both sets is zero off the levels. -/
theorem eq_zero_between_levels {G : ℝ × ℝ → S} (hG : Continuous G) {U V C : Set S} (hU : IsOpen U)
    (hV : IsOpen V) (hUV : Disjoint U V) {θa θb κ : ℝ} (hθ : θa ≤ θb) {lo hi : ℝ → ℝ}
    (hlo : Continuous lo) (hhi : Continuous hi)
    (hord : ∀ θ ∈ Icc θa θb, -κ < lo θ ∧ lo θ < hi θ ∧ hi θ < κ)
    (haU : ∀ t : ℝ, |t| < κ → G (θa, t) ∈ U) (hbV : ∀ t : ℝ, |t| < κ → G (θb, t) ∈ V)
    (hC : ∀ θ ∈ Icc θa θb, ∀ t : ℝ, |t| < κ → G (θ, t) ∈ C → t = lo θ ∨ t = hi θ)
    {f : S → ℤ} (hf : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, f v = f u)
    (h0 : ∀ q ∉ U ∪ V, q ∉ C → f q = 0) {θ t : ℝ} (hθI : θ ∈ Icc θa θb) (ht : |t| < κ)
    (htlo : t ≠ lo θ) (hthi : t ≠ hi θ) : f (G (θ, t)) = 0 := by
  obtain ⟨l, u, hl, hu, hlu, hlt, htu, hoff⟩ : ∃ l u : ℝ → ℝ, Continuous l ∧ Continuous u ∧
      (∀ x ∈ Icc θa θb, -κ ≤ l x ∧ l x < u x ∧ u x ≤ κ) ∧ l θ < t ∧ t < u θ ∧
      ∀ x ∈ Icc θa θb, ∀ y ∈ Ioo (l x) (u x), y ≠ lo x ∧ y ≠ hi x := by
    obtain ⟨ht1, ht2⟩ := abs_lt.1 ht
    rcases lt_or_gt_of_ne htlo with h | h
    · exact ⟨fun _ => -κ, lo, continuous_const, hlo,
        fun x hx => ⟨le_rfl, (hord x hx).1, by linarith [hord x hx]⟩, ht1, h, fun x hx y hy =>
          ⟨hy.2.ne, (hy.2.trans (hord x hx).2.1).ne⟩⟩
    rcases lt_or_gt_of_ne hthi with h' | h'
    · exact ⟨lo, hi, hlo, hhi, fun x hx => ⟨(hord x hx).1.le, (hord x hx).2.1, (hord x hx).2.2.le⟩,
        h, h', fun x _ y hy => ⟨hy.1.ne', hy.2.ne⟩⟩
    · exact ⟨hi, fun _ => κ, hhi, continuous_const,
        fun x hx => ⟨by linarith [hord x hx], (hord x hx).2.2, le_rfl⟩, h', ht2, fun x hx y hy =>
          ⟨((hord x hx).2.1.trans hy.1).ne', hy.1.ne'⟩⟩
  have hd : 0 < u θ - l θ := sub_pos.2 (hlu θ hθI).2.1
  obtain ⟨w, hw0, hw1, hwt⟩ : ∃ w : ℝ, 0 < w ∧ w < 1 ∧ l θ + w * (u θ - l θ) = t :=
    ⟨(t - l θ) / (u θ - l θ), div_pos (by linarith) hd, (div_lt_one hd).2 (by linarith),
      by rw [div_mul_cancel₀ _ hd.ne']; ring⟩
  set γ : ℝ → ℝ := fun x => l x + w * (u x - l x) with hγ
  have hγI : ∀ x ∈ Icc θa θb, γ x ∈ Ioo (l x) (u x) := fun x hx => by
    constructor <;> simp only [hγ] <;> nlinarith [(hlu x hx).2.1]
  have hγabs : ∀ x ∈ Icc θa θb, |γ x| < κ := fun x hx =>
    abs_lt.2 ⟨(hlu x hx).1.trans_lt (hγI x hx).1, (hγI x hx).2.trans_le (hlu x hx).2.2⟩
  set T := (fun x => G (x, γ x)) '' Icc θa θb
  have hTp : IsPreconnected T := isPreconnected_Icc.image _
    (hG.comp (continuous_id.prodMk (hl.add ((hu.sub hl).const_mul w)))).continuousOn
  have hTC : T ⊆ Cᶜ := by
    rintro _ ⟨x, hx, rfl⟩ h
    obtain ⟨h₁, h₂⟩ := hoff x hx _ (hγI x hx)
    exact (hC x hx _ (hγabs x hx) h).elim h₁ h₂
  obtain ⟨q, hqT, hq⟩ : ∃ q ∈ T, q ∉ U ∪ V := by
    by_contra hall
    push Not at hall
    obtain ⟨q, -, hqU, hqV⟩ := hTp U V hU hV hall
      ⟨_, ⟨θa, left_mem_Icc.2 hθ, rfl⟩, haU _ (hγabs _ (left_mem_Icc.2 hθ))⟩
      ⟨_, ⟨θb, right_mem_Icc.2 hθ, rfl⟩, hbV _ (hγabs _ (right_mem_Icc.2 hθ))⟩
    exact disjoint_left.1 hUV hqU hqV
  have hmem : G (θ, t) ∈ T := ⟨θ, hθI, by simp only [hγ]; rw [hwt]⟩
  rw [← h0 q hq (hTC hqT)]
  exact (hf _ (hTC hmem) q (hTp.subset_connectedComponentIn hmem hTC hqT)).symm

/-- A function that vanishes off three families near a point of the second does not jump there. -/
theorem hasJump_zero_of_eventually [RiemannSurface S] (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) {k : Fin d} {θ : ℝ} (hθa : ∀ l, b k (Circle.exp θ) ∉ range (a l))
    (hθc : ∀ l, b k (Circle.exp θ) ∉ range (c l)) {f : S → ℤ}
    (h0 : ∀ᶠ y in 𝓝 (b k (Circle.exp θ)),
      y ∉ circleSet a → y ∉ circleSet b → y ∉ circleSet c → f y = 0) :
    HasJump f (b k) θ 0 := by
  have ht := tendsto_sidePoint (b k) θ
  filter_upwards [Stab.eventually_sidePoint_mem_offCurves hb ha hθa,
    Stab.eventually_sidePoint_mem_offCurves hb hc hθc,
    nhdsWithin_le_nhds (ht.eventually h0),
    nhdsWithin_le_nhds ((continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually (ht.eventually h0))]
    with ε h₁ h₂ h₃ h₄
  rw [h₃ (fun h => h₁.1 (Or.inr h)) (fun h => h₁.1 (Or.inl h)) (fun h => h₂.1 (Or.inr h)),
    h₄ (fun h => h₁.2 (Or.inr h)) (fun h => h₁.2 (Or.inl h)) (fun h => h₂.2 (Or.inr h)), sub_zero]

end FloerTheory.BorderedUniqueness.Lower

end
