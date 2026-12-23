/-
Disjoint spheres of the three-sphere which separate the same points are isotopic.
-/
import Canon.Bridge.Proofs.Export.Manifold.RegularIsotopy
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Planar
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Sphere

/-!
# Parallel spheres

Two closed connected sets of the three-sphere are separated by many spheres.  Two disjoint ones
are parallel: the sphere of one bounds a ball inside a ball of the other, the shell between them
has a standard form, and the larger sphere is pushed through it to the smaller one without moving
the two sets.

## Main results

* `FurtherProofs.HaydenSundberg.Separates`: a set meets every connected set through two points.
* `FurtherProofs.HaydenSundberg.exists_isIsotopicToIdRel_level`: the levels of a bicollar.
* `FurtherProofs.HaydenSundberg.exists_isotopy_of_disjoint`: disjoint separating spheres.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherProofs.HaydenSundberg

open HandleCalculus (core)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The set `S` **separates** the points `x` and `y`: it meets every connected set through
them. -/
def Separates {X : Type*} [TopologicalSpace X] (S : Set X) (x y : X) : Prop :=
  ∀ A : Set X, IsPreconnected A → x ∈ A → y ∈ A → (A ∩ S).Nonempty

section Shift

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- A slide of the line near a point. -/
private def slide (a c t s : ℝ) : ℝ := s + t * (c * max 0 (1 - |s - a| / (|c| + 1)))

private theorem slide_self (a c t : ℝ) : slide a c t a = a + t * c := by simp [slide]

private theorem slide_far {a c t s : ℝ} (h : |c| + 1 ≤ |s - a|) : slide a c t s = s := by
  have : 1 - |s - a| / (|c| + 1) ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ (by positivity)]
    linarith
  simp [slide, max_eq_left this]

private theorem bijective_slide (a c : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Bijective (slide a c t) := by
  have hk : 0 < |c| + 1 := by positivity
  have hc : Continuous (slide a c t) := by unfold slide; fun_prop
  have hlip : ∀ s s', |max 0 (1 - |s - a| / (|c| + 1)) - max 0 (1 - |s' - a| / (|c| + 1))| ≤
      |s - s'| / (|c| + 1) := fun s s' => by
    have h := abs_max_sub_max_le_abs (1 - |s - a| / (|c| + 1)) (1 - |s' - a| / (|c| + 1)) 0
    rw [max_comm _ 0, max_comm _ 0] at h
    refine h.trans ?_
    rw [show 1 - |s - a| / (|c| + 1) - (1 - |s' - a| / (|c| + 1)) =
      (|s' - a| - |s - a|) / (|c| + 1) by ring, abs_div, abs_of_pos hk]
    refine div_le_div_of_nonneg_right ((abs_abs_sub_abs_le _ _).trans (le_of_eq ?_)) hk.le
    rw [show s' - a - (s - a) = s' - s by ring, abs_sub_comm]
  have hmono : StrictMono (slide a c t) := fun s s' hs => by
    have h1 := hlip s' s
    rw [abs_of_pos (sub_pos.2 hs)] at h1
    have h2 : |t * c| ≤ |c| := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg c) ht.2
    have h3 : |t * c * (max 0 (1 - |s' - a| / (|c| + 1)) - max 0 (1 - |s - a| / (|c| + 1)))| <
        s' - s := by
      rw [abs_mul]
      calc _ ≤ |c| * ((s' - s) / (|c| + 1)) := by gcongr
        _ < s' - s := by
          rw [mul_div_assoc', div_lt_iff₀ hk]
          nlinarith [sub_pos.2 hs]
    have := (abs_lt.1 h3).1
    unfold slide
    nlinarith
  refine ⟨hmono.injective, ?_⟩
  have hb : ∀ s, |slide a c t s - s| ≤ |c| := fun s => by
    have h1 : max 0 (1 - |s - a| / (|c| + 1)) ≤ 1 := max_le zero_le_one (by
      have : 0 ≤ |s - a| / (|c| + 1) := by positivity
      linarith)
    have h0 : 0 ≤ max 0 (1 - |s - a| / (|c| + 1)) := le_max_left _ _
    rw [slide, add_sub_cancel_left, abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg h0]
    calc _ ≤ 1 * (|c| * 1) := by gcongr; exact ht.2
      _ = |c| := by ring
  intro y
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (a := y - |c|) (b := y + |c|)
    (by linarith [abs_nonneg c]) hc.continuousOn (show y ∈ Icc _ _ from
      ⟨by linarith [(abs_le.1 (hb (y - |c|))).2], by linarith [(abs_le.1 (hb (y + |c|))).1]⟩)
  exact ⟨s, hs⟩

open scoped Classical in
/-- A level of a bicollar is carried to any other by an isotopy with compact support in the
collar. -/
theorem exists_isIsotopicToIdRel_level {j : S2 × ℝ → X} (hj : IsOpenEmbedding j) (a b : ℝ) :
    ∃ (f : X ≃ₜ X) (D : Set (S2 × ℝ)), IsCompact D ∧ Canon.IsIsotopicToIdRel (j '' D)ᶜ f ∧
      ∀ v, f (j (v, a)) = j (v, b) := by
  set c := b - a
  let D : Set (S2 × ℝ) := univ ×ˢ closedBall a (|c| + 1)
  have hD : IsCompact D := isCompact_univ.prod (isCompact_closedBall _ _)
  let τ : ℝ → S2 × ℝ → S2 × ℝ := fun t p => (p.1, slide a c t p.2)
  have hτ : ∀ t ∈ Icc (0 : ℝ) 1, Bijective (τ t) := fun t ht =>
    bijective_id.prodMap (bijective_slide a c ht)
  have hτD : ∀ t, ∀ p ∉ D, τ t p = p := fun t p hp => Prod.ext rfl (slide_far (by
    by_contra h
    exact hp ⟨trivial, by rw [mem_closedBall, Real.dist_eq]; exact (not_le.1 h).le⟩))
  let Φ : ℝ → X → X := fun t x => if h : x ∈ range j then j (τ t h.choose) else x
  have hΦj : ∀ t p, Φ t (j p) = j (τ t p) := fun t p => by
    have h : j p ∈ range j := ⟨p, rfl⟩
    simp only [Φ, dif_pos h, hj.injective h.choose_spec]
  have hΦout : ∀ t, ∀ x ∉ j '' D, Φ t x = x := fun t x hx => by
    by_cases h : x ∈ range j
    · obtain ⟨p, rfl⟩ := h
      rw [hΦj, hτD t p fun hp => hx ⟨p, hp, rfl⟩]
    · exact dif_neg h
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, Bijective (Φ t) := fun t ht => by
    constructor
    · intro x y hxy
      by_cases hx : x ∈ range j <;> by_cases hy : y ∈ range j
      · obtain ⟨p, rfl⟩ := hx
        obtain ⟨q, rfl⟩ := hy
        rw [hΦj, hΦj] at hxy
        rw [(hτ t ht).1 (hj.injective hxy)]
      · obtain ⟨p, rfl⟩ := hx
        rw [hΦj, show Φ t y = y from dif_neg hy] at hxy
        exact absurd ⟨_, hxy⟩ hy
      · obtain ⟨q, rfl⟩ := hy
        rw [hΦj, show Φ t x = x from dif_neg hx] at hxy
        exact absurd ⟨_, hxy.symm⟩ hx
      · rwa [show Φ t x = x from dif_neg hx, show Φ t y = y from dif_neg hy] at hxy
    · intro y
      by_cases hy : y ∈ range j
      · obtain ⟨q, rfl⟩ := hy
        obtain ⟨p, rfl⟩ := (hτ t ht).2 q
        exact ⟨j p, hΦj t p⟩
      · exact ⟨y, dif_neg hy⟩
  have hc : Continuous fun p : I × X => Φ p.1 p.2 := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t, x⟩
    by_cases hx : x ∈ range j
    · obtain ⟨p, rfl⟩ := hx
      have he : IsOpenEmbedding (Prod.map id j : I × (S2 × ℝ) → I × X) :=
        IsOpenEmbedding.id.prodMap hj
      refine (he.continuousAt_iff (x := (t, p))).1 (Continuous.continuousAt ?_)
      have : (fun p : I × X => Φ p.1 p.2) ∘ (Prod.map id j : I × (S2 × ℝ) → I × X) =
          fun q => j (τ q.1 q.2) := funext fun q => hΦj _ _
      rw [this]
      refine hj.continuous.comp ((continuous_fst.comp continuous_snd).prodMk ?_)
      unfold slide
      fun_prop
    · have hop : IsOpen {q : I × X | q.2 ∉ j '' D} :=
        (hD.image hj.continuous).isClosed.isOpen_compl.preimage continuous_snd
      exact continuousAt_snd.congr (eventually_of_mem (hop.mem_nhds
        (show x ∉ j '' D from fun h => hx (image_subset_range _ _ h))) fun q hq =>
          (hΦout q.1 q.2 hq).symm)
  let f : X ≃ₜ X := (show Continuous (Equiv.ofBijective _ (hb 1 ⟨zero_le_one, le_rfl⟩)) from
    hc.comp (continuous_const.prodMk continuous_id : Continuous fun x : X => ((1 : I), x))
    ).homeoOfEquivCompactToT2
  have h0 : ∀ x, Φ 0 x = x := fun x => by
    by_cases hx : x ∈ range j
    · obtain ⟨p, rfl⟩ := hx
      rw [hΦj]
      simp [τ, slide]
    · exact dif_neg hx
  refine ⟨f, D, hD, .of_bijective (fun t => Φ t) hc (fun t => hb t t.2) h0 (fun x => rfl)
    fun t x hx => hΦout t x hx, fun v => (hΦj 1 (v, a)).trans ?_⟩
  simp [τ, slide_self, c]

end Shift

section Balls

/-- The outside of a ball with coordinates of the three-sphere is connected. -/
private theorem isPreconnected_outside {i : E3 → S3} (hi : IsOpenEmbedding i) :
    IsPreconnected (i '' closedBall 0 1)ᶜ ∧ IsPreconnected (i '' ball 0 1)ᶜ := by
  obtain ⟨k, hk, -, hkc, hks⟩ := KneserMilnor.exists_ball_compl (Homeomorph.refl S3) hi
  refine ⟨?_, hkc ▸ (convex_closedBall _ _).isPreconnected.image k hk.continuous.continuousOn⟩
  have : (i '' closedBall 0 1)ᶜ = k '' ball 0 1 := by
    rw [← ball_union_sphere, image_union, compl_union, ← hkc, ← hks, ← sdiff_eq,
      ← image_sdiff hk.injective, closedBall_sdiff_sphere]
  rw [this]
  exact (convex_ball _ _).isPreconnected.image k hk.continuous.continuousOn

/-- A bicollared sphere of the three-sphere bounds a ball with coordinates off a connected set. -/
theorem exists_ballChart_disjoint {c : S2 × ℝ → S3} (hc : IsOpenEmbedding c) {A : Set S3}
    (hA : IsPreconnected A) (hd : Disjoint A (core c)) :
    ∃ i : E3 → S3, IsOpenEmbedding i ∧ i '' sphere 0 1 = core c ∧
      Disjoint A (i '' closedBall 0 1) := by
  obtain ⟨f, hf, hfo, hfS⟩ := Manifold3.exists_ball_of_bicollar_sphere hc
  obtain ⟨c₁, hc₁, hc₁S, hside⟩ : ∃ c₁ : S2 × ℝ → S3, IsOpenEmbedding c₁ ∧
      (range fun x => c₁ (x, 0)) = core c ∧ ∀ x t, 0 < t → c₁ (x, t) ∉ range f := by
    rcases KneserMilnor.exists_side_disjoint hc hf hfo hfS with h | h
    · exact ⟨c, hc, rfl, h⟩
    · refine ⟨fun q => c (q.1, -q.2), hc.comp
        (IsOpenEmbedding.id.prodMap (Homeomorph.neg ℝ).isOpenEmbedding), by simp [core],
        fun x t ht => h x (-t) (by linarith)⟩
  obtain ⟨i, hi, -, hiS, -⟩ := KneserMilnor.exists_ballChart hc₁ hf hfo
    (hfS.trans hc₁S.symm) hside
  rw [hc₁S] at hiS
  have hsplit : i '' closedBall 0 1 = i '' ball 0 1 ∪ core c := by
    rw [← hiS, ← image_union, ball_union_sphere]
  rcases (A ∩ i '' ball 0 1).eq_empty_or_nonempty with h | h
  · exact ⟨i, hi, hiS, hsplit ▸ (disjoint_iff_inter_eq_empty.2 h).union_right hd⟩
  obtain ⟨k, hk, -, hkc, hkS⟩ := KneserMilnor.exists_ball_compl (Homeomorph.refl S3) hi
  refine ⟨k, hk, hkS.trans hiS, ?_⟩
  rw [hkc, disjoint_compl_right_iff_subset]
  refine hA.subset_left_of_subset_union (hi.isOpenMap _ isOpen_ball)
    (((isCompact_closedBall _ _).image hi.continuous).isClosed.isOpen_compl)
    (disjoint_left.2 fun y hy hy' => hy' (image_mono ball_subset_closedBall hy))
    (fun y hy => ?_) h
  by_cases hyb : y ∈ i '' closedBall 0 1
  · exact .inl ((hsplit.subset hyb).resolve_right (disjoint_left.1 hd hy))
  · exact .inr hyb

/-- The boundary of a ball is isotopic to that of a smaller ball inside it, off a closed set
outside the large one and a closed set inside the small one. -/
private theorem exists_isotopy_of_nested {i i' : E3 → S3} (hi : IsOpenEmbedding i)
    (hi' : IsOpenEmbedding i') (hsub : i' '' closedBall 0 1 ⊆ i '' ball 0 1) {K K' : Set S3}
    (hK : IsClosed K) (hK' : IsClosed K') (hd : Disjoint K (i '' closedBall 0 1))
    (hs : K' ⊆ i' '' ball 0 1) :
    ∃ (θ : S3 ≃ₜ S3) (V : Set S3), IsOpen V ∧ K ∪ K' ⊆ V ∧ Canon.IsIsotopicToIdRel V θ ∧
      θ '' (i '' sphere 0 1) = i' '' sphere 0 1 := by
  set κ := OpenPartialHomeomorph.univUnitBall (E := E3)
  set r₀ : ℝ := (√2)⁻¹
  have hr0 : 0 < r₀ := by positivity
  have hr1 : r₀ < 1 := inv_lt_one_of_one_lt₀ (by
    rw [Real.lt_sqrt zero_le_one]; norm_num)
  have hκ1 : ∀ z : E3, ‖z‖ = 1 → κ z = r₀ • z := fun z hz => by
    rw [OpenPartialHomeomorph.univUnitBall_apply, hz]
    norm_num [r₀]
  have hκlt : ∀ z : E3, ‖z‖ < 1 → ‖κ z‖ < r₀ := fun z hz => by
    have h0 := norm_nonneg z
    have hk : 0 < √(1 + ‖z‖ ^ 2) := by positivity
    rw [OpenPartialHomeomorph.univUnitBall_apply, norm_smul, norm_inv,
      Real.norm_of_nonneg hk.le, inv_mul_lt_iff₀ hk, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)]
    refine lt_of_pow_lt_pow_left₀ 2 hk.le ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity)]
    nlinarith
  have hκo : IsOpenEmbedding κ := κ.isOpenEmbedding rfl
  obtain ⟨g, hg, ε, hε, hgk⟩ := KneserMilnor.exists_isMove_ball (hi.isOpenMap _ isOpen_ball)
    ((convex_ball (0 : E3) 1).isPreconnected.image i hi.continuous.continuousOn)
    (fun x hx => ⟨i, hi, image_subset_range _ _ hx⟩) hi' hsub (hi.comp hκo) (by
      rintro _ ⟨z, rfl⟩
      exact ⟨κ z, κ.map_source (mem_univ z), rfl⟩)
  have hεn : ∀ v : E3, ‖ε • v‖ = ‖v‖ := fun v => by rcases hε with rfl | rfl <;> simp
  have hgS : ∀ z : E3, ‖z‖ = 1 → g (i' z) = i (r₀ • ε • z) := fun z hz => by
    rw [hgk z (mem_closedBall_zero_iff.2 hz.le), comp_apply, hκ1 _ ((hεn z).trans hz)]
  -- the shell
  obtain ⟨r₁, ⟨hr1p, hr10⟩, hr1K⟩ := exists_pos_lt_subset_ball hr0
    ((g.isClosedMap _ hK').preimage hi.continuous) (show i ⁻¹' (g '' K') ⊆ ball 0 r₀ by
      rintro y ⟨x, hx, hxy⟩
      obtain ⟨z, hz, rfl⟩ := hs hx
      rw [hgk z (ball_subset_closedBall hz)] at hxy
      rw [← hi.injective hxy, mem_ball_zero_iff]
      exact hκlt _ (by rw [hεn]; exact mem_ball_zero_iff.1 hz))
  obtain ⟨δ, hδ, hδK⟩ := (isCompact_closedBall (0 : E3) 1).exists_cthickening_subset_open
    (hK.isOpen_compl.preimage hi.continuous) fun z hz h => disjoint_left.1 hd h ⟨z, hz, rfl⟩
  rw [cthickening_closedBall hδ.le zero_le_one] at hδK
  have hl1 : Real.log r₁ < 0 := Real.log_neg hr1p (hr10.trans hr1)
  have hl2 : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
  set m := (Real.log r₁ + Real.log (1 + δ)) / 2
  set R := (Real.log (1 + δ) - Real.log r₁) / 2
  have hR : 0 < R := by simp only [R]; linarith
  let w := OpenPartialHomeomorph.univBall m R
  have hw : IsOpenEmbedding w := w.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  have hwt : ∀ y : ℝ, Real.log r₁ < y → y < Real.log (1 + δ) → ∃ a, w a = y := fun y h1 h2 => by
    have hy : y ∈ w.target := by
      rw [OpenPartialHomeomorph.univBall_target m hR, Real.ball_eq_Ioo]
      constructor <;> simp only [m, R] <;> linarith
    exact ⟨w.symm y, w.right_inv hy⟩
  have hwr : ∀ a, Real.log r₁ < w a ∧ w a < Real.log (1 + δ) := fun a => by
    have h := w.map_source (x := a) (by
      rw [OpenPartialHomeomorph.univBall_source]; exact mem_univ a)
    rw [OpenPartialHomeomorph.univBall_target m hR, Real.ball_eq_Ioo] at h
    constructor
    · have := h.1; simp only [m, R] at this; linarith
    · have := h.2; simp only [m, R] at this; linarith
  obtain ⟨a, ha⟩ := hwt 0 hl1 hl2
  obtain ⟨b, hb⟩ := hwt (Real.log r₀) (Real.log_lt_log hr1p hr10)
    ((Real.log_neg hr0 hr1).trans hl2)
  obtain ⟨P, hP, hPv, -⟩ := Manifold3.RoundSphere.exists_isOpenEmbedding_radial E3
  let j : S2 × ℝ → S3 := i ∘ P ∘ Prod.map id w
  have hj : IsOpenEmbedding j := hi.comp (hP.comp (IsOpenEmbedding.id.prodMap hw))
  have hjv : ∀ v t, j (v, t) = i (Real.exp (w t) • (v : E3)) := fun v t => congrArg i (hPv _ _)
  have hja : ∀ v : S2, j (v, a) = i v := fun v => by rw [hjv, ha, Real.exp_zero, one_smul]
  have hjb : ∀ v : S2, j (v, b) = i (r₀ • (v : E3)) := fun v => by
    rw [hjv, hb, Real.exp_log hr0]
  obtain ⟨f, D, hD, hf, hfab⟩ := exists_isIsotopicToIdRel_level hj a b
  have hgout : ∀ x ∉ i '' ball 0 1, g x = x := fun x hx => hg.apply_of_notMem hx
  have hgi : ∀ v : E3, ‖v‖ = 1 → g (i v) = i v := fun v hv => hgout _ (by
    rintro ⟨z, hz, h⟩
    rw [hi.injective h] at hz
    exact (mem_ball_zero_iff.1 hz).ne hv)
  refine ⟨g.symm.symm.trans (f.trans g.symm), g.symm '' (j '' D)ᶜ,
    g.symm.isOpenMap _ (hD.image hj.continuous).isClosed.isOpen_compl, ?_, hf.conj g.symm, ?_⟩
  · have hjn : ∀ (v : S2) t, ‖Real.exp (w t) • (v : E3)‖ = Real.exp (w t) := fun v t => by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 v.2, mul_one, Real.norm_of_nonneg (by positivity)]
    intro x hx
    refine ⟨g x, ?_, g.symm_apply_apply x⟩
    rintro ⟨⟨v, t⟩, -, h⟩
    rw [hjv] at h
    rcases hx with hx | hx
    · rw [hgout x fun hx' => disjoint_left.1 hd hx (image_mono ball_subset_closedBall hx')] at h
      refine hδK (mem_closedBall_zero_iff.2 ?_) (show i _ ∈ K from h ▸ hx)
      rw [hjn, add_comm δ 1, ← Real.le_log_iff_exp_le (by linarith)]
      exact (hwr t).2.le
    · have h1 := mem_ball_zero_iff.1 (hr1K ⟨x, hx, h.symm⟩)
      rw [hjn, ← Real.lt_log_iff_exp_lt hr1p] at h1
      exact h1.not_gt (hwr t).1
  · ext x
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hv
      have h1 : f (i v) = i (r₀ • v) := by
        rw [← hja ⟨v, mem_sphere_zero_iff_norm.2 hv⟩, hfab, hjb]
      refine ⟨ε • v, mem_sphere_zero_iff_norm.2 ((hεn v).trans hv), ?_⟩
      show _ = g.symm (f (g (i v)))
      rw [hgi v hv, h1, Homeomorph.eq_symm_apply, hgS _ ((hεn v).trans hv), smul_smul ε ε,
        show ε * ε = 1 by rcases hε with rfl | rfl <;> norm_num, one_smul]
    · rintro ⟨z, hz, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hz
      have hz' := (hεn z).trans hz
      refine ⟨i (ε • z), ⟨_, mem_sphere_zero_iff_norm.2 hz', rfl⟩, ?_⟩
      show g.symm (f (g (i (ε • z)))) = _
      rw [hgi _ hz', ← hja ⟨ε • z, mem_sphere_zero_iff_norm.2 hz'⟩, hfab, hjb,
        Homeomorph.symm_apply_eq, hgS z hz]

/-- A connected set off the boundary of a ball which meets the ball lies inside it, and one which
is not contained in the ball lies outside. -/
private theorem subset_ball_or_outside {i : E3 → S3} (hi : IsOpenEmbedding i) {A : Set S3}
    (hA : IsPreconnected A) (hd : Disjoint A (i '' sphere 0 1)) :
    ((A ∩ i '' closedBall 0 1).Nonempty → A ⊆ i '' ball 0 1) ∧
      ((A ∩ (i '' closedBall 0 1)ᶜ).Nonempty → A ⊆ (i '' closedBall 0 1)ᶜ) := by
  have ho := hi.isOpenMap _ (isOpen_ball (x := (0 : E3)) (ε := 1))
  have hc := ((isCompact_closedBall (0 : E3) 1).image hi.continuous).isClosed.isOpen_compl
  have hdis : Disjoint (i '' ball 0 1) (i '' closedBall 0 1)ᶜ :=
    disjoint_compl_right_iff_subset.2 (image_mono ball_subset_closedBall)
  have hin : ∀ y ∈ A, y ∈ i '' closedBall 0 1 → y ∈ i '' ball 0 1 := fun y hy hyc => by
    rw [← ball_union_sphere, image_union] at hyc
    exact hyc.resolve_right (disjoint_left.1 hd hy)
  have hsub : A ⊆ i '' ball 0 1 ∪ (i '' closedBall 0 1)ᶜ := fun y hy =>
    (em (y ∈ i '' closedBall 0 1)).imp (hin y hy) id
  exact ⟨fun ⟨y, hy, hyc⟩ => hA.subset_left_of_subset_union ho hc hdis hsub ⟨y, hy, hin y hy hyc⟩,
    fun h => hA.subset_right_of_subset_union ho hc hdis hsub h⟩

/-- **Parallel spheres.** Two disjoint bicollared spheres of the three-sphere, each of which
separates the same two closed connected sets, are isotopic relative to a neighbourhood of these
sets. -/
theorem exists_isotopy_of_disjoint {c c' : S2 × ℝ → S3} (hc : IsOpenEmbedding c)
    (hc' : IsOpenEmbedding c') (hd : Disjoint (core c) (core c')) {K K' : Set S3}
    (hK : IsClosed K) (hK' : IsClosed K') (hKc : IsPreconnected K) (hKc' : IsPreconnected K')
    {x y : S3} (hx : x ∈ K) (hy : y ∈ K') (h₁ : Disjoint (K ∪ K') (core c))
    (h₂ : Disjoint (K ∪ K') (core c')) (hs : Separates (core c) x y)
    (hs' : Separates (core c') x y) :
    ∃ (θ : S3 ≃ₜ S3) (V : Set S3), IsOpen V ∧ K ∪ K' ⊆ V ∧ Canon.IsIsotopicToIdRel V θ ∧
      θ '' core c = core c' := by
  rw [disjoint_union_left] at h₁ h₂
  obtain ⟨i, hi, hiS, hiK⟩ := exists_ballChart_disjoint hc hKc h₁.1
  obtain ⟨i', hi', hiS', hiK'⟩ := exists_ballChart_disjoint hc' hKc h₂.1
  -- the second set lies in the balls
  have key : ∀ {i : E3 → S3}, IsOpenEmbedding i → Disjoint K (i '' closedBall 0 1) →
      Disjoint K' (i '' sphere 0 1) → Separates (i '' sphere 0 1) x y → K' ⊆ i '' ball 0 1 := by
    intro i hi hiK hiK' hs
    refine (subset_ball_or_outside hi hKc' hiK').1 ⟨y, hy, by_contra fun hyB => ?_⟩
    obtain ⟨z, hz, hz'⟩ := hs _ (isPreconnected_outside hi).1 (disjoint_left.1 hiK hx) hyB
    exact hz (image_mono sphere_subset_closedBall hz')
  rw [← hiS] at h₁ hs hd ⊢
  rw [← hiS'] at h₂ hs' hd ⊢
  have hin := key hi hiK h₁.2 hs
  have hin' := key hi' hiK' h₂.2 hs'
  by_cases hB : (i '' closedBall 0 1 ∩ i' '' sphere 0 1).Nonempty
  · have h3 : i' '' sphere 0 1 ⊆ i '' ball 0 1 := by
      refine (subset_ball_or_outside hi ((isPreconnected_sphere
        (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 1).image i' hi'.continuous.continuousOn)
        hd.symm).1 ?_
      rwa [inter_comm]
    have h4 := (subset_ball_or_outside hi' (isPreconnected_outside hi).2
      (disjoint_left.2 fun z hz hz' => hz (h3 hz'))).2 ⟨x, fun h => disjoint_left.1 hiK hx
        (image_mono ball_subset_closedBall h), disjoint_left.1 hiK' hx⟩
    exact exists_isotopy_of_nested hi hi' (compl_subset_compl.1 h4) hK hK' hiK hin'
  · have h4 := (subset_ball_or_outside hi' ((convex_closedBall (0 : E3) 1).isPreconnected.image i
      hi.continuous.continuousOn) (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hB))).1
      ⟨y, image_mono ball_subset_closedBall (hin hy), image_mono ball_subset_closedBall (hin' hy)⟩
    obtain ⟨θ, V, hV, hKV, hθ, hθi⟩ := exists_isotopy_of_nested hi' hi h4 hK hK' hiK' hin
    exact ⟨θ.symm, V, hV, hKV, hθ.symm, by
      rw [← hθi, Homeomorph.image_symm, preimage_image_eq _ θ.injective]⟩

end Balls

end FurtherProofs.HaydenSundberg
