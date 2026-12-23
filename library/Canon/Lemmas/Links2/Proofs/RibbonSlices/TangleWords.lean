import Canon.Lemmas.Links2.Proofs.RibbonSlices.GraphPictures
import Canon.Lemmas.Links2.Proofs.RibbonSlices.PictureWords
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Sweep
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Slices of tangles of ribbons

A tangle of ribbons in space with flat coupons, the framing on the left and a generic projection is
cut into slices by heights without stationary points, double points and coupons.  These are the
planes that cut it in rows, so the slices are the official ones.

## Main statements

* `Published2.Links.RibbonLayers.isRegularCurve_ofGraph`,
  `Published2.Links.RibbonLayers.hasFlatCoupons_ofGraph`: the pictures of such tangles consist of
  regular curves and flat coupons.
* `Published2.Links.RibbonLayers.isQuietWordPicture_iff`: words of slices of tangles agree.
-/

noncomputable section

open CategoryTheory Set Topology
open Canon (SlicedTangle TangleEnd)
open Canon.Skein (IsFramedLeft RibbonPicture coord flatCoupon)
open Canon.Skein.RibbonTangle (IsDoublePoint IsGenericProjection IsLeftFramed IsQuiet
  IsQuietWordPicture Space Tangle contDiffOn_curve continuousOn_curve couponBand_eq
  coupon_height_mem curve_add_int curve_injOn exists_of_mem_ribbons exists_paramSet
  hasDerivWithinAt_coord hasDerivWithinAt_curve mem_ribbonSet_iff paramSet paramSet_subset speed)
open RibbonSkein.OtherBridge (squarePoint)
open Published2.Links.RibbonLevel (Coupon slice)
open Published2.RibbonSlices (IsRegularCurve IsTransverseLevel IsRowAt IsSliced IsTransverse
  exists_nhds_param)
open scoped Manifold ContDiff

universe v u

namespace Published2.Links.RibbonLayers

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {G : Tangle V (Coupon V)}

/-- Near each of its points a tangle is one smooth arc. -/
theorem isRegularCurve_ofGraph (hl : ∀ d ∈ (RibbonPicture.ofGraph G).ribbons, IsFramedLeft d) :
    IsRegularCurve (pictureFigure (RibbonPicture.ofGraph G)) := by
  have hdom (e : G.Strand) : Icc (0 : ℝ) 1 ⊆ G.domain e := by
    rcases e with i | i
    exacts [subset_univ _, subset_rfl]
  refine isRegularCurve_of_arcs hl ?_ fun q hq => ?_
  · have : (RibbonPicture.ofGraph G).ribbonSet = ⋃ e, G.curve e '' Icc (0 : ℝ) 1 := by
      ext z
      rw [mem_ribbonSet_iff, mem_iUnion]
      constructor
      · rintro ⟨i | i, t, ht, rfl⟩
        exacts [⟨_, t, ⟨ht.1, ht.2.le⟩, rfl⟩, ⟨_, t, ht, rfl⟩]
      · rintro ⟨e, t, ht, rfl⟩
        obtain ⟨t', ht', -, h, -⟩ := exists_paramSet G e (hdom e ht)
        exact ⟨e, t', ht', h⟩
    rw [this]
    exact isCompact_iUnion fun e => isCompact_Icc.image_of_continuousOn
      ((continuousOn_curve G e).mono (hdom e))
  · obtain ⟨e, t₀, ht₀, rfl⟩ := (mem_ribbonSet_iff G).1 hq
    -- every strand is run through once, a circle being opened opposite to the point
    let D : G.Strand → Set ℝ :=
      Sum.elim (fun _ => Icc (t₀ - 1 / 2) (t₀ + 1 / 2)) fun _ => Icc 0 1
    have hD (e) : D e ⊆ G.domain e := by
      rcases e with i | i
      exacts [subset_univ _, subset_rfl]
    have hint {k : ℤ} (h : |(k : ℝ)| < 1) : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h)
    have hinj : ∀ e', ∀ t ∈ D e', G.curve e' t = G.curve e t₀ → e' = e ∧ t = t₀ := by
      intro e' t ht h
      obtain ⟨rfl, k, rfl, hk, -⟩ := G.exists_shift_of_curve_eq (hD e' ht)
        (paramSet_subset G e ht₀) h
      obtain rfl : k = 0 := by
        rcases e' with i | i
        · refine hint (abs_lt.2 ⟨?_, ?_⟩) <;> linarith [ht.1, ht.2]
        · exact hk i rfl
      simp
    obtain ⟨α, β, hαβ, hJ₀, hJ, hDJ, hJinj⟩ : ∃ α β : ℝ, α < β ∧ t₀ ∈ Icc α β ∧
        Icc α β ⊆ G.domain e ∧ (∀ t ∈ D e, t ∈ Metric.ball t₀ (1 / 4) → t ∈ Icc α β) ∧
        InjOn (G.curve e) (Icc α β) := by
      rcases e with i | i
      · refine ⟨t₀ - 1 / 4, t₀ + 1 / 4, by linarith, ⟨by linarith, by linarith⟩, subset_univ _,
          fun t _ ht => ?_, fun t ht t' ht' h => ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
          constructor <;> linarith [ht.1, ht.2]
        · obtain ⟨-, k, rfl⟩ := G.isFramedLinkBand.injective i i t t' h
          obtain rfl : k = 0 := by
            refine hint (abs_lt.2 ⟨?_, ?_⟩) <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
          simp
      · exact ⟨0, 1, one_pos, ht₀, subset_rfl, fun t ht _ => ht,
          fun t ht t' ht' h => (curve_injOn G ht ht' h).2⟩
    obtain ⟨N, hN, hN'⟩ := exists_nhds_param (D := D) (c := G.curve) (δ := 1 / 4)
      (fun e => by rcases e with i | i <;> exact isCompact_Icc)
      (fun e => (continuousOn_curve G e).mono (hD e)) hinj (by norm_num)
    obtain ⟨g, hg, hgJ⟩ := Canon.exists_contDiff_eqOn_Icc hαβ ((contDiffOn_curve G e).mono hJ)
    have hmem {s : ℝ} : s ∈ Icc (α - t₀) (β - t₀) ↔ t₀ + s ∈ Icc α β := by
      rw [mem_Icc, mem_Icc, sub_le_iff_le_add', le_sub_iff_add_le']
    refine ⟨fun s => g (t₀ + s), Icc (α - t₀) (β - t₀), N, G.strandColour e,
      hg.comp (contDiff_const.add contDiff_id), ?_, convex_Icc _ _, isCompact_Icc, ?_, hN,
      fun s hs s' hs' h => ?_, ?_, ?_⟩
    · show g (t₀ + 0) = _
      rw [add_zero]
      exact hgJ hJ₀
    · rwa [hmem, add_zero]
    · rw [hmem] at hs hs'
      exact add_left_cancel (hJinj hs hs' ((hgJ hs).symm.trans (h.trans (hgJ hs'))))
    · rintro z ⟨hz, hzN⟩
      obtain ⟨e', t', ht', rfl⟩ := (mem_ribbonSet_iff G).1 hz
      obtain ⟨t, ht, hc⟩ : ∃ t ∈ D e', G.curve e' t = G.curve e' t' := by
        rcases e' with i | i
        · refine ⟨t' + ((-round (t' - t₀) : ℤ) : ℝ), ?_, curve_add_int G i t' _⟩
          have h1 := abs_le.1 (abs_sub_round (t' - t₀))
          push_cast
          constructor <;> linarith [h1.1, h1.2]
        · exact ⟨t', ht', rfl⟩
      obtain ⟨rfl, hb⟩ := hN' e' t ht (hc ▸ hzN)
      have htJ := hDJ t ht hb
      refine ⟨t - t₀, hmem.2 (by rwa [add_sub_cancel]), ?_⟩
      show g (t₀ + (t - t₀)) = _
      rw [add_sub_cancel, hgJ htJ, hc]
    · rintro _ ⟨e', t', ht', r, hr, rfl⟩ s hs h
      rw [hmem] at hs
      have hc : G.curve e' t' = G.curve e (t₀ + s) := h.trans (hgJ hs)
      refine ⟨congrArg _ (G.exists_shift_of_curve_eq ht' (hJ hs) hc).1, r, hr, ?_⟩
      have h1 : HasDerivWithinAt g (speed G e (t₀ + s)) (Icc α β) (t₀ + s) :=
        ((hasDerivWithinAt_curve G e (hJ hs)).mono hJ).congr hgJ (hgJ hs)
      have h2 : deriv (fun s => g (t₀ + s)) s = speed G e (t₀ + s) := by
        rw [deriv_comp_const_add]
        exact (uniqueDiffOn_Icc hαβ _ hs).eq_deriv _
          ((hg.differentiable (by simp) _).hasDerivAt.hasDerivWithinAt) h1
      rw [h2]
      exact congrArg (r • ·) (G.velocity_eq_of_curve_eq ht' (hJ hs) hc)

/-- A curve that leaves its end downwards or upwards passes through all heights near that of the end
on this side. -/
theorem eventually_exists_height {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContinuousOn c (Icc 0 1))
    {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) {v : ℝ}
    (hv : HasDerivWithinAt (fun t => c t 1) v (Icc 0 1) b) {N : Set (EuclideanSpace ℝ (Fin 3))}
    (hN : N ∈ 𝓝 (c b)) :
    ((1 / 2 - b) * v < 0 → ∀ᶠ y in 𝓝[<] c b 1, ∃ t ∈ Icc (0 : ℝ) 1, c t ∈ N ∧ c t 1 = y) ∧
      (0 < (1 / 2 - b) * v → ∀ᶠ y in 𝓝[>] c b 1, ∃ t ∈ Icc (0 : ℝ) 1, c t ∈ N ∧ c t 1 = y) := by
  have hh : ContinuousOn (fun t => c t 1) (Icc 0 1) := by
    have : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 1 := by fun_prop
    exact this.comp_continuousOn hc
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((hc b hb).preimage_mem_nhdsWithin hN)
  have key : ∀ t₁ ∈ Icc (0 : ℝ) 1, t₁ ∈ Metric.ball b ε → ∀ y ∈ uIcc (c t₁ 1) (c b 1),
      ∃ t ∈ Icc (0 : ℝ) 1, c t ∈ N ∧ c t 1 = y := by
    intro t₁ ht₁ hb₁ y hy
    have hsub : uIcc t₁ b ⊆ Icc 0 1 ∩ Metric.ball b ε := fun t ht =>
      ⟨ordConnected_Icc.uIcc_subset ht₁ hb ht,
        (convex_ball b ε).ordConnected.uIcc_subset hb₁ (Metric.mem_ball_self hε) ht⟩
    obtain ⟨t, ht, rfl⟩ := intermediate_value_uIcc (hh.mono fun t ht => (hsub ht).1) hy
    exact ⟨t, (hsub ht).1, hball ⟨(hsub ht).2, (hsub ht).1⟩, rfl⟩
  have hcone : 1 / 2 - b ∈ posTangentConeAt (Icc (0 : ℝ) 1) b := by
    refine mem_posTangentConeAt_of_segment_subset ?_
    rw [add_sub_cancel]
    exact (convex_Icc 0 1).segment_subset hb ⟨by norm_num, by norm_num⟩
  have hev : ∀ᶠ t in 𝓝[Icc 0 1] b, t ∈ Icc (0 : ℝ) 1 ∧ t ∈ Metric.ball b ε :=
    eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds b hε))
  constructor
  · intro h
    have hfr : ∃ᶠ t in 𝓝[Icc 0 1] b, c t 1 < c b 1 := by
      intro hmin
      have h1 : IsLocalMinOn (fun t => c t 1) (Icc 0 1) b := hmin.mono fun t ht => not_lt.1 ht
      have := h1.hasFDerivWithinAt_nonneg hv.hasFDerivWithinAt hcone
      simp at this
      linarith
    obtain ⟨t, hlt, ht, htb⟩ := (hfr.and_eventually hev).exists
    filter_upwards [Ioo_mem_nhdsLT hlt] with y hy
    exact key t ht htb y (Icc_subset_uIcc ⟨hy.1.le, hy.2.le⟩)
  · intro h
    have hfr : ∃ᶠ t in 𝓝[Icc 0 1] b, c b 1 < c t 1 := by
      intro hmin
      have h1 : IsLocalMaxOn (fun t => c t 1) (Icc 0 1) b := hmin.mono fun t ht => not_lt.1 ht
      have := h1.hasFDerivWithinAt_nonpos hv.hasFDerivWithinAt hcone
      simp at this
      linarith
    obtain ⟨t, hlt, ht, htb⟩ := (hfr.and_eventually hev).exists
    filter_upwards [Ioo_mem_nhdsGT hlt] with y hy
    exact key t ht htb y (Icc_subset_uIcc' ⟨hy.1.le, hy.2.le⟩)

/-- At each place of a flat coupon an arc of the tangle ends, with the colour and the direction of
the place. -/
theorem exists_end_of_port (hflat : Canon.Skein.RibbonTangle.HasFlatCoupons G)
    (c : Fin G.numCoupons) (p : (G.label c).Port) : ∃ (i : Fin G.numEdges) (b : Fin 2),
      G.edgeColour i = ((G.label c).portEnd p).1 ∧ decide (b = 1) = (G.label c).arrives p ∧
      G.curve (.inr i) ((b : ℕ) : ℝ) = G.coupon c ((G.label c).portPoint p) ∧
      0 < RibbonGraphB.outward ((G.label c).portEnd p).2 *
        speed G (.inr i) ((b : ℕ) : ℝ) 1 := by
  obtain ⟨⟨i, b⟩, hib⟩ := G.endpoint.surjective (.inl ⟨c, p⟩)
  obtain ⟨h1, h2, h3, a, e, ha, -, hv, -⟩ := G.attached i b c p hib
  obtain ⟨q, r, h, hr, hh, hq⟩ := hflat c
  have hv1 : speed G (.inr i) ((b : ℕ) : ℝ) 1 = a * h := by
    have : speed G (.inr i) ((b : ℕ) : ℝ) = a • ((r * (0 : ℝ)) • EuclideanSpace.single 0 1 +
        (h * (1 : ℝ)) • (EuclideanSpace.single 1 1 : Space)) := by
      rw [← Canon.Skein.RibbonTangle.differential_coupon_of_flat hq
        (Canon.CouponLabel.portPoint_mem _ p) ((0 : ℝ), (1 : ℝ))]
      exact hv
    rw [this]
    simp
  refine ⟨i, b, h1, h2, h3, ?_⟩
  rw [hv1, ← mul_assoc]
  refine mul_pos ?_ hh
  cases h4 : ((G.label c).portEnd p).2 <;> simpa [h4, RibbonGraphB.outward] using ha

/-- The two ways to say that the coupons of a tangle are flat agree. -/
theorem hasFlatCoupons_ofGraph (hflat : Canon.Skein.RibbonTangle.HasFlatCoupons G) :
    HasFlatCoupons (RibbonPicture.ofGraph G) where
  injOn := by
    rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩ h
    have h0 : (0 : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := left_mem_Icc.2 zero_le_one
    have := G.injOn_coupon (x₁ := (c, 0)) (x₂ := (c', 0)) h0 h0 (congrFun h ⟨0, h0⟩)
    obtain rfl : c = c' := congrArg Prod.fst this
    rfl
  flat := by
    rintro _ ⟨c, rfl⟩
    obtain ⟨q, r, h, hr, hh, hq⟩ := hflat c
    exact ⟨q, r, h, hr, hh, fun p => hq p p.2⟩
  exists_port := by
    rintro _ ⟨c, rfl⟩ q hq
    obtain ⟨i | i, t, ht, he⟩ := (mem_ribbonSet_iff G).1 hq
    · exact absurd ⟨_, q.2, he.symm⟩ (G.loop_notMem_coupon i t c)
    have ht' : t ∈ Icc (0 : ℝ) 1 := ht
    obtain ⟨b, rfl⟩ : ∃ b : Fin 2, t = ((b : ℕ) : ℝ) := by
      by_contra! hb
      exact G.edge_notMem_coupon i t ⟨ht'.1.lt_of_ne' (by simpa using hb 0),
        ht'.2.lt_of_ne (by simpa using hb 1)⟩ c ⟨_, q.2, he.symm⟩
    rcases h : G.endpoint (i, b) with ⟨c', p⟩ | k
    · obtain ⟨-, -, h3, -⟩ := G.attached i b c' p h
      have := G.injOn_coupon (x₁ := (c, q.1)) (x₂ := (c', (G.label c').portPoint p)) q.2
        (Canon.CouponLabel.portPoint_mem _ p) (he.symm.trans h3)
      obtain ⟨rfl, h5⟩ := Prod.mk.inj this
      exact ⟨p, h5⟩
    · exact absurd ⟨_, q.2, he.symm⟩ (G.end_notMem_coupon i b k h c)
  along := by
    rintro _ ⟨c, rfl⟩ q p hq _ ⟨e, t, ht, r, hr, rfl⟩ hd
    obtain ⟨i, b, h1, h2, h3, h4⟩ := exists_end_of_port hflat c p
    have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
    have he : G.curve e t = G.curve (.inr i) ((b : ℕ) : ℝ) := by
      rw [h3, ← hq]
      exact hd
    obtain rfl := (G.exists_shift_of_curve_eq ht hb he).1
    have h5 : coord 1 (⟨G.curve (.inr i) t, r • G.velocity (.inr i) t⟩ :
        TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) =
          r * speed G (.inr i) ((b : ℕ) : ℝ) 1 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => r * v 1) (G.velocity_eq_of_curve_eq ht hb he)
    refine ⟨h1, ?_⟩
    show 0 < _ * coord 1 (⟨G.curve (.inr i) t, r • G.velocity (.inr i) t⟩ :
        TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    rw [h5, mul_left_comm]
    exact mul_pos hr h4
  leg := by
    rintro _ ⟨c, rfl⟩ q p hq N hN
    obtain ⟨i, b, h1, h2, h3, h4⟩ := exists_end_of_port hflat c p
    have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
    have he : G.coupon c q = G.curve (.inr i) ((b : ℕ) : ℝ) := by rw [h3, hq]
    have hN' : N ∈ 𝓝 (G.curve (.inr i) ((b : ℕ) : ℝ)) := he ▸ hN
    obtain ⟨h5, h6⟩ := eventually_exists_height (continuousOn_curve G (.inr i)) hb
      (hasDerivWithinAt_coord G (.inr i) 1 hb) hN'
    have key {F : Filter ℝ} (h : ∀ᶠ y in F, ∃ t ∈ Icc (0 : ℝ) 1, G.curve (.inr i) t ∈ N ∧
        G.curve (.inr i) t 1 = y) : ∀ᶠ y in F, ∃ z ∈ (RibbonPicture.ofGraph G).ribbonSet,
          z ∈ N ∧ z 1 = y :=
      h.mono fun y ⟨t, ht, h⟩ => ⟨_, (mem_ribbonSet_iff G).2 ⟨.inr i, t, ht, rfl⟩, h⟩
    rw [← he] at h5 h6
    rcases p with j | j
    · refine key (h5 ?_)
      change decide (b = 1) = ((G.label c).bottom.get j).2 at h2
      change 0 < RibbonGraphB.outward ((G.label c).bottom.get j).2 * _ at h4
      rw [← h2] at h4
      fin_cases b <;> simp [RibbonGraphB.outward] at h4 ⊢ <;> linarith
    · refine key (h6 ?_)
      change decide (b = 1) = !((G.label c).top.get j).2 at h2
      change 0 < RibbonGraphB.outward ((G.label c).top.get j).2 * _ at h4
      rw [← Bool.not_not ((G.label c).top.get j).2, ← h2] at h4
      fin_cases b <;> simp [RibbonGraphB.outward] at h4 ⊢ <;> linarith

/-- Ribbons framed to the left, in the two versions. -/
theorem isFramedLeft_of_isLeftFramed (hl : IsLeftFramed G) :
    ∀ d ∈ (RibbonPicture.ofGraph G).ribbons, IsFramedLeft d := by
  rintro _ ⟨e, t, ht, r, hr, rfl⟩
  obtain ⟨h1, h2⟩ := hl e t ht
  refine ⟨h1, ?_⟩
  have h3 : ∀ j, coord j (⟨G.curve e t, r • G.velocity e t⟩ :
      TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) = r * speed G e t j := fun j => rfl
  have h4 : 0 < speed G e t 0 * coord 1 (G.band e t) - speed G e t 1 * coord 0 (G.band e t) := h2
  have := mul_pos hr h4
  show 0 < coord 0 (⟨G.curve e t, r • G.velocity e t⟩ :
      TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) * coord 1 (G.band e t) -
    coord 1 (⟨G.curve e t, r • G.velocity e t⟩ :
      TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) * coord 0 (G.band e t)
  rw [h3, h3]
  linarith

/-- Quiet heights are those of transverse planes. -/
theorem isTransverseLevel_of_isQuiet (hflat : Canon.Skein.RibbonTangle.HasFlatCoupons G) {c : ℝ}
    (h : IsQuiet G c) : IsTransverseLevel (pictureFigure (RibbonPicture.ofGraph G)) c := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨d, hd, n, -, rfl⟩ hc h0
    obtain ⟨e, t, ht, r, hr, -, h1, h2, -⟩ := exists_of_mem_ribbons G hd
    refine h.1 ⟨(e, t), ⟨ht, ?_⟩, ?_⟩
    · have h3 : r * speed G e t 1 = 0 := (h2 1).symm.trans h0
      exact (mul_eq_zero.1 h3).resolve_left hr.ne'
    · rw [← h1]
      exact hc
  · rintro _ ⟨_, ⟨c', rfl⟩, rfl⟩ q rfl
    exact h.2.2 c' (coupon_height_mem hflat c' (squarePoint q).2)

/-- Heights at which a plane cuts the tangle in a row are quiet. -/
theorem isQuiet_of_isRowAt (hflat : Canon.Skein.RibbonTangle.HasFlatCoupons G)
    (hl : IsLeftFramed G) {c : ℝ} {w : List (TangleEnd V)}
    (h : IsRowAt (pictureFigure (RibbonPicture.ofGraph G)) c w) : IsQuiet G c := by
  have hmem (a : G.Strand × ℝ) (ha : a.2 ∈ paramSet G a.1) := mem_pictureFigure
    (P := RibbonPicture.ofGraph G) ⟨a.1, a.2, paramSet_subset G _ ha, 1, one_pos, rfl⟩
      (isFramedLeft_of_isLeftFramed hl _ ⟨a.1, a.2, paramSet_subset G _ ha, 1, one_pos, rfl⟩)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, ⟨ha, h0⟩, rfl⟩
    refine h.1.1 _ (hmem a ha) rfl ?_
    show (1 : ℝ) * speed G a.1 a.2 1 = 0
    rw [h0, mul_zero]
  · rintro ⟨a, b, ⟨ha, hb, hne, h0, h1⟩, rfl⟩
    have h2 := (h.eq_of_snd_eq (hmem a ha) (hmem b hb) rfl h1.symm h0).1
    obtain ⟨h3, h4⟩ := curve_injOn G ha hb (place.injective h2)
    exact hne (Prod.ext h3 h4)
  · intro c' hc
    obtain ⟨q, r, h', hr, hh, hq⟩ := hflat c'
    rw [couponBand_eq hq] at hc
    have hp : ((0 : ℝ), (c - q 1) / h') ∈ Icc (0 : ℝ × ℝ) 1 :=
      ⟨⟨le_rfl, div_nonneg (sub_nonneg.2 hc.1) hh.le⟩, zero_le_one,
        (div_le_one hh).2 (sub_le_iff_le_add'.2 hc.2)⟩
    refine h.1.2.1 _ ⟨_, ⟨c', rfl⟩, rfl⟩ (couponPoint ⟨_, hp⟩) ?_
    show G.coupon c' (0, (c - q 1) / h') 1 = c
    rw [hq _ hp]
    simp [flatCoupon, mul_div_cancel₀ _ hh.ne']

/-- The ribbons of a tangle with generic projection cross transversely. -/
theorem isTransverse_ofGraph (hgen : IsGenericProjection G) :
    IsTransverse (pictureFigure (RibbonPicture.ofGraph G)) := by
  rintro _ ⟨d, hd, n, -, rfl⟩ _ ⟨d', hd', n', -, rfl⟩ he hne hs
  obtain ⟨e, t, ht, r, hr, -, h1, h2, -⟩ := exists_of_mem_ribbons G hd
  obtain ⟨e', t', ht', r', hr', -, h1', h2', -⟩ := exists_of_mem_ribbons G hd'
  have h0 : G.curve e t 0 = G.curve e' t' 0 := by
    rw [← h1, ← h1']
    exact congrArg Prod.fst he
  have h3 : G.curve e t 1 = G.curve e' t' 1 := by
    rw [← h1, ← h1']
    exact congrArg Prod.snd he
  have hab : IsDoublePoint G (e, t) (e', t') := by
    refine ⟨ht, ht', fun h => hne ?_, h0, h3⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact congrArg place (h1.trans h1'.symm)
  refine hgen.transversal _ _ hab (mul_left_cancel₀ (mul_ne_zero hr.ne' hr'.ne') ?_)
  have h4 : r * speed G e t 0 * (r' * speed G e' t' 1) =
      r' * speed G e' t' 0 * (r * speed G e t 1) := by
    rw [← h2, ← h2, ← h2', ← h2']
    exact hs
  show r * r' * (speed G e t 0 * speed G e' t' 1 - speed G e t 1 * speed G e' t' 0) = r * r' * 0
  linear_combination h4

/-- **Words of slices of tangles agree**: let a tangle have flat coupons, the framing on the left
and a generic projection.  Then slabs between quiet heights show the word `w` of slices from the row
`s` upwards if and only if officially horizontal planes cut the tangle into the slices `w` and the
lowest plane cuts it in the row `s`. -/
theorem isQuietWordPicture_iff (hflat : Canon.Skein.RibbonTangle.HasFlatCoupons G)
    (hl : IsLeftFramed G) (hgen : IsGenericProjection G)
    {w : List (SlicedTangle.Slice V (Coupon V))} {s t : List (TangleEnd V)}
    (hw : SlicedTangle.IsPath s w t) {a b : ℝ} (hab : a < b) (ha : IsQuiet G a) (hb : IsQuiet G b) :
    IsQuietWordPicture G w s a b ↔
      IsSliced (pictureFigure (RibbonPicture.ofGraph G)) a b (w.map slice) ∧
        IsRowAt (pictureFigure (RibbonPicture.ofGraph G)) a s := by
  have hl' := isFramedLeft_of_isLeftFramed hl
  have hT := isRegularCurve_ofGraph hl'
  have hP := hasFlatCoupons_ofGraph hflat
  have hT' : RibbonSlices.IsCouponed (pictureFigure (RibbonPicture.ofGraph G)) :=
    hT.mono fun _ _ h => h.elim
  have hreg {c} (hc : IsQuiet G c) := isTransverseLevel_of_isQuiet hflat hc
  induction w generalizing s a with
  | nil =>
    constructor
    · intro h
      have := (isVertical_slab_iff hT hl' hP hab (hreg ha) (hreg hb)).2 h
      exact ⟨⟨s, this⟩, this.2.1 a ⟨le_rfl, hab.le⟩⟩
    · rintro ⟨⟨l, h⟩, hs⟩
      obtain rfl := hs.unique (h.2.1 a ⟨le_rfl, hab.le⟩)
      exact (isVertical_slab_iff hT hl' hP hab (hreg ha) (hreg hb)).1 h
  | cons x w ih =>
    obtain ⟨rfl, hw⟩ := hw
    have hsrc : (slice x).left ++ (slice x).source ++ (slice x).right = x.src :=
      List.append_assoc _ _ _
    have htgt : (slice x).left ++ (slice x).target ++ (slice x).right = x.tgt :=
      List.append_assoc _ _ _
    rw [List.map_cons, RibbonSlices.isSliced_cons_iff hT']
    constructor
    · rintro ⟨c, hc, hq, h1, h2⟩
      have h3 := (isSlice_pictureFigure_iff hT hl' hP).2 ⟨h1, hreg ha, hreg hq,
        fun z hz z' hz' => isTransverse_ofGraph hgen z hz.1 z' hz'.1⟩
      exact ⟨⟨c, hc, h3, ((ih hw hc.2 hq).1 h2).1⟩, hsrc ▸ h3.isRowAt_bottom⟩
    · rintro ⟨⟨c, hc, h1, h2⟩, -⟩
      have hq := isQuiet_of_isRowAt hflat hl h1.isRowAt_top
      exact ⟨c, hc, hq, ((isSlice_pictureFigure_iff hT hl' hP).1 h1).1,
        (ih hw hc.2 hq).2 ⟨h2, htgt ▸ h1.isRowAt_top⟩⟩

end Published2.Links.RibbonLayers
