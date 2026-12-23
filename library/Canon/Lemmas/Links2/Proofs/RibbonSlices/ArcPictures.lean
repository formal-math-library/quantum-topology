import Canon.Bridge.Proofs.Skein.Ribbon.ArcPicture
import Canon.Lemmas.Links2.Proofs.RibbonSlices.GraphPictures

/-!
# Pictures of smooth arcs

Finitely many disjoint smooth arcs, each with a colour and a direction, form a picture of a ribbon
graph.  It consists of regular curves, and the official conditions on a picture, that a plane is
transverse and that ribbons cross transversely, can be seen from the derivatives of the arcs.

## Main statements

* `Published2.Links.RibbonLayers.isRegularCurve_arcPicture`: smooth arcs are regular curves.
* `Published2.Links.RibbonLayers.isTransverseLevel_arcPicture_iff`,
  `Published2.Links.RibbonLayers.isTransverse_arcPicture_iff`: transverse planes and arcs.
* `Published2.Links.RibbonLayers.isStrands_arcPicture`: arcs that consist of given strands.
-/

noncomputable section

open CategoryTheory Set Topology
open Canon (TangleEnd)
open Canon.Skein (IsFramedLeft SpacePicture coord flatCoupon)
open Published2.Links.RibbonLevel (Coupon)
open Published2.RibbonSlices (IsRegularCurve IsTransverseLevel IsTransverse)
open RibbonSkein.OtherBridge (IsArcFamily arcPicture leftPoint ribbonSet_arcPicture)
open scoped Manifold ContDiff

universe v u

namespace Published2.Links.RibbonLayers

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- Finitely many disjoint embedded smooth arcs are regular curves. -/
theorem isRegularCurve_arcPicture {ι : Type*} [Finite ι]
    {γ : ι → ℝ → EuclideanSpace ℝ (Fin 3)} {J : ι → Set ℝ} {σ : ι → ℝ} (h : IsArcFamily γ J σ)
    (k : ι → V) (K : Set ((Icc (0 : ℝ × ℝ) 1 → EuclideanSpace ℝ (Fin 3)) ×
      Canon.CouponLabel V (Coupon V))) :
    IsRegularCurve (pictureFigure (arcPicture γ J σ k K)) := by
  have hJ : ∀ i, IsCompact (J i) := fun i => by
    obtain ⟨lo, hi, -, e⟩ := h.interval i
    exact e ▸ isCompact_Icc
  have hγJ : ∀ i, IsCompact (γ i '' J i) := fun i => (hJ i).image (h.contDiff i).continuous
  refine isRegularCurve_of_arcs (fun d hd => h.isFramedLeft hd) ?_ fun q hq => ?_
  · rw [ribbonSet_arcPicture]
    exact isCompact_iUnion hγJ
  · rw [ribbonSet_arcPicture] at hq ⊢
    obtain ⟨i, t₀, ht₀, rfl⟩ := mem_iUnion.1 hq
    obtain ⟨s, hs, hσ⟩ : ∃ s : ℝ, s * s = 1 ∧ 0 < σ i * s := by
      rcases lt_or_gt_of_ne (h.sign_ne_zero i) with h | h
      exacts [⟨-1, by norm_num, by linarith⟩, ⟨1, by norm_num, by linarith⟩]
    set J' := (fun t => s * (t - t₀)) '' J i
    have hJ' : ∀ x ∈ J', t₀ + s * x ∈ J i := by
      rintro _ ⟨t, ht, rfl⟩
      rw [← mul_assoc, hs, one_mul, add_sub_cancel]
      exact ht
    refine ⟨fun x => γ i (t₀ + s * x), J', (⋃ j : {j // j ≠ i}, γ j '' J j)ᶜ, k i,
      (h.contDiff i).comp (by fun_prop), by simp, ?_, (hJ i).image (by fun_prop),
      ⟨t₀, ht₀, by simp⟩, ?_, fun x hx y hy e => ?_, ?_, ?_⟩
    · obtain ⟨lo, hi, -, e⟩ := h.interval i
      have h1 : Continuous fun t : ℝ => s * (t - t₀) := by fun_prop
      exact ((e ▸ isPreconnected_Icc).image _ h1.continuousOn).ordConnected.convex
    · refine (isCompact_iUnion fun j : {j // j ≠ i} => hγJ j).isClosed.isOpen_compl.mem_nhds ?_
      intro hm
      obtain ⟨⟨j, hj⟩, t, ht, e⟩ := mem_iUnion.1 hm
      exact hj (h.injective j i t ht t₀ ht₀ (by simpa using e)).1
    · have := (h.injective i i _ (hJ' x hx) _ (hJ' y hy) e).2
      have hs0 : s ≠ 0 := fun h0 => by simp [h0] at hs
      simpa [hs0] using this
    · rintro z ⟨hz, hzN⟩
      obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hz
      obtain rfl : j = i := by_contra fun hj => hzN (mem_iUnion.2 ⟨⟨j, hj⟩, t, ht, rfl⟩)
      refine ⟨s * (t - t₀), ⟨t, ht, rfl⟩, ?_⟩
      simp only [← mul_assoc, hs, one_mul, add_sub_cancel]
    · rintro _ ⟨j, t, ht, r, hr, rfl⟩ x hx e
      obtain ⟨rfl, rfl⟩ := h.injective j i t ht _ (hJ' x hx) e
      refine ⟨rfl, r * (σ j * s), mul_pos hr hσ, ?_⟩
      have : deriv (fun x => γ j (t₀ + s * x)) x = s • deriv (γ j) (t₀ + s * x) := by
        have h1 := ((h.contDiff j).differentiable (by simp) (t₀ + s * x)).hasDerivAt
        have h2 : HasDerivAt (fun x => t₀ + s * x) s x := by
          simpa using ((hasDerivAt_id x).const_mul s).const_add t₀
        exact (h1.scomp x h2).deriv
      rw [this, smul_smul, mul_assoc, mul_assoc, hs, mul_one]
      rfl

section Arcs

variable {ι : Type*} {γ : ι → ℝ → EuclideanSpace ℝ (Fin 3)} {J : ι → Set ℝ} {σ : ι → ℝ} {k : ι → V}
  {K : Set ((Icc (0 : ℝ × ℝ) 1 → EuclideanSpace ℝ (Fin 3)) × Canon.CouponLabel V (Coupon V))}
  (h : IsArcFamily γ J σ)

/-- The coordinates of the velocity of a smooth arc. -/
theorem deriv_apply {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (h : ContDiff ℝ ∞ γ) (t : ℝ) (j : Fin 3) :
    deriv γ t j = deriv (fun t => γ t j) t :=
  ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t
    (h.differentiable (by simp) t).hasDerivAt).deriv.symm

include h in
/-- A plane is transverse to a picture of arcs if no arc is tangent to it and no coupon meets it. -/
theorem isTransverseLevel_arcPicture_iff {y : ℝ} :
    IsTransverseLevel (pictureFigure (arcPicture γ J σ k K)) y ↔
      (∀ i, ∀ t ∈ J i, γ i t 1 = y → deriv (γ i) t 1 ≠ 0) ∧ ∀ κ ∈ K, ∀ q, κ.1 q 1 ≠ y := by
  refine and_congr ⟨fun H i t ht hy h0 => ?_, ?_⟩ ⟨fun H κ hκ q => ?_, ?_⟩
  · have hd : leftPoint (γ i t) ((1 * σ i) • deriv (γ i) t) (k i) ∈
        (arcPicture γ J σ k K).ribbons := ⟨i, t, ht, 1, one_pos, rfl⟩
    refine H _ (mem_pictureFigure hd (h.isFramedLeft hd)) hy ?_
    change (1 * σ i) * deriv (γ i) t 1 = 0
    rw [h0, mul_zero]
  · rintro H _ ⟨_, ⟨i, t, ht, r, hr, rfl⟩, n, -, rfl⟩ hy
    exact mul_ne_zero (mul_ne_zero hr.ne' (h.sign_ne_zero i)) (H i t ht hy)
  · exact H _ ⟨κ, hκ, rfl⟩ (couponPoint q)
  · rintro H _ ⟨κ, hκ, rfl⟩ q
    exact H κ hκ _

include h in
/-- When the ribbons of a picture of arcs cross transversely. -/
theorem isTransverse_arcPicture_iff :
    IsTransverse (pictureFigure (arcPicture γ J σ k K)) ↔
      ∀ i, ∀ s ∈ J i, ∀ j, ∀ t ∈ J j, γ i s 0 = γ j t 0 → γ i s 1 = γ j t 1 → γ i s ≠ γ j t →
        deriv (γ i) s 0 * deriv (γ j) t 1 ≠ deriv (γ j) t 0 * deriv (γ i) s 1 := by
  constructor
  · intro H i s hs j t ht h0 h1 hne he
    have hd : ∀ i, ∀ t ∈ J i, leftPoint (γ i t) ((1 * σ i) • deriv (γ i) t) (k i) ∈
        (arcPicture γ J σ k K).ribbons := fun i t ht => ⟨i, t, ht, 1, one_pos, rfl⟩
    refine H _ (mem_pictureFigure (hd i s hs) (h.isFramedLeft (hd i s hs))) _
      (mem_pictureFigure (hd j t ht) (h.isFramedLeft (hd j t ht))) (Prod.ext h0 h1)
      (fun e => hne (place.injective e)) ?_
    change 1 * σ i * deriv (γ i) s 0 * (1 * σ j * deriv (γ j) t 1) =
      1 * σ j * deriv (γ j) t 0 * (1 * σ i * deriv (γ i) s 1)
    linear_combination σ i * σ j * he
  · rintro H _ ⟨_, ⟨i, s, hs, r, hr, rfl⟩, n, -, rfl⟩ _ ⟨_, ⟨j, t, ht, r', hr', rfl⟩, n', -, rfl⟩
      he hne he'
    refine H i s hs j t ht (congrArg Prod.fst he) (congrArg Prod.snd he)
      (fun e => hne (congrArg place e)) (mul_left_cancel₀ (mul_ne_zero
        (mul_ne_zero hr.ne' (h.sign_ne_zero i)) (mul_ne_zero hr'.ne' (h.sign_ne_zero j))) ?_)
    change r * σ i * deriv (γ i) s 0 * (r' * σ j * deriv (γ j) t 1) =
      r' * σ j * deriv (γ j) t 0 * (r * σ i * deriv (γ i) s 1) at he'
    linear_combination he'

include h in
/-- **Strands along arcs**: let the point of the arc `p i` at the parameter `τ i y` have the height
`y`.  If these points are all those of the arcs, they form the strands of the picture. -/
theorem isStrands_arcPicture {n : ℕ} {e : Fin n → TangleEnd V} {lo hi : Fin n → ℝ} {p : Fin n → ι}
    {τ : Fin n → ℝ → ℝ} (hτ : ∀ i, ContinuousOn (τ i) (Icc (lo i) (hi i)))
    (hmem : ∀ i, ∀ y ∈ Icc (lo i) (hi i), τ i y ∈ J (p i) ∧ γ (p i) (τ i y) 1 = y)
    (hex : ∀ j, ∀ t ∈ J j, ∃ i, ∃ y ∈ Icc (lo i) (hi i), p i = j ∧ τ i y = t)
    (hk : ∀ i, k (p i) = (e i).1) (hdir : ∀ i, ∀ y ∈ Ioo (lo i) (hi i),
      0 < RibbonGraphB.outward (e i).2 * (σ (p i) * deriv (γ (p i)) (τ i y) 1)) :
    Canon.Skein.IsStrands (arcPicture γ J σ k K) e lo hi fun i y => γ (p i) (τ i y) := by
  refine ⟨fun i => (h.contDiff _).continuous.comp_continuousOn (hτ i),
    fun i y hy => (hmem i y hy).2, ?_, fun d hd => ⟨h.isFramedLeft hd, fun i y hy he => ?_⟩⟩
  · rw [ribbonSet_arcPicture]
    refine subset_antisymm (iUnion_subset fun j => ?_) (iUnion_subset fun i => ?_)
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨i, y, hy, rfl, rfl⟩ := hex j t ht
      exact mem_iUnion.2 ⟨i, y, hy, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact mem_iUnion.2 ⟨p i, _, (hmem i y hy).1, rfl⟩
  · obtain ⟨j, t, ht, r, hr, rfl⟩ := hd
    obtain ⟨rfl, rfl⟩ := h.injective j (p i) t ht _ (hmem i y (Ioo_subset_Icc_self hy)).1 he
    refine ⟨hk i, (cond_iff_outward_mul_pos _ _).2 ?_⟩
    change 0 < _ * (r * σ (p i) * deriv (γ (p i)) (τ i y) 1)
    nlinarith [mul_pos hr (hdir i y hy)]

end Arcs

/-- A picture without coupons has flat coupons. -/
theorem hasFlatCoupons_of_eq_empty {P : SpacePicture V (Coupon V)} (h : P.coupons = ∅) :
    HasFlatCoupons P := by
  have (k) (hk : k ∈ P.coupons) : False := notMem_empty k (h ▸ hk)
  exact ⟨h ▸ injOn_empty _, fun k hk => (this k hk).elim, fun k hk => (this k hk).elim,
    fun k hk => (this k hk).elim, fun k hk => (this k hk).elim⟩

/-- Pictures of arcs between two heights are flat. -/
theorem isFlatPicture_arcPicture {ι : Type*} [Finite ι] {γ : ι → ℝ → EuclideanSpace ℝ (Fin 3)}
    {J : ι → Set ℝ} {σ : ι → ℝ} {k : ι → V} (h : IsArcFamily γ J σ) {a b : ℝ}
    (hJ : ∀ i, ∀ t ∈ J i, γ i t 1 ∈ Icc a b) : IsFlatPicture (arcPicture γ J σ k ∅) a b where
  isRegularCurve := isRegularCurve_arcPicture h k ∅
  isFramedLeft _ := h.isFramedLeft
  height_mem := by
    rintro z (hz | hz)
    · rw [ribbonSet_arcPicture] at hz
      obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hz
      exact hJ i t ht
    · obtain ⟨_, h, -⟩ := mem_iUnion₂.1 hz
      exact h.elim
  hasFlatCoupons := hasFlatCoupons_of_eq_empty rfl

/-- The signs of directions are units. -/
theorem outward_mul_self (ε : Bool) : RibbonGraphB.outward ε * RibbonGraphB.outward ε = 1 := by
  cases ε <;> simp [RibbonGraphB.outward]

end Published2.Links.RibbonLayers
