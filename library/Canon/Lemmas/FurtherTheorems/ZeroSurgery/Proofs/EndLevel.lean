/-
The sheets of a tight pair at the two ends of its levels.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.CurveEnds
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.EndCount
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.EndFibres
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.Layers

/-!
# The ends of the levels of a tight pair

Below the crossings at which the lift is `0` and above those at which it is `k + l` the first sheet
of a tight pair consists of pieces of Euler characteristic zero off the sutures and of pieces of
Euler characteristic one that cross the sutures twice.  Here the sutures are moved to the crossings
on the edge, to which the fibres of the band join them one by one.

## Main results

* `FurtherTheorems.ZeroSurgery.lift_mem_Ioo`
* `FurtherTheorems.ZeroSurgery.IsTightPair.isNeck_below`,
  `FurtherTheorems.ZeroSurgery.IsTightPair.isNeck_above`
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured Canon.Sutured.Piece
  Manifold3.DoubleSum
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ ψ φ₀ ψ₀ : N → ℂ} {v : N → ℝ} {V : Set N} {δ ζ η ρ : ℝ} {m : ℤ} {o : N → ℝ}
  {e : N × ℝ → N} {k l : ℕ}

/-- The level function of the pair in the other order. -/
theorem levelFun_symm {N : Type} (w : ℝ) (v : N → ℝ) (φ ψ : N → ℂ) :
    levelFun w (-v) ψ φ = -levelFun w v φ ψ := by
  ext x
  simp only [levelFun, Pi.neg_apply]
  ring

/-- The levels of the pair in the other order. -/
theorem levelSlice_neg (P : Piece N) (U : N → ℝ) (i : ℤ) :
    P.levelSlice (-U) i = P.levelSlice U (-i - 1) := by
  ext x
  refine and_congr_right fun _ => ?_
  rw [Pi.neg_apply]
  push_cast
  constructor <;> intro h <;> linarith

variable [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- On the first sheet the lift stays within the levels. -/
private theorem lift_mem_Ioo_left (hd : P.IsLiftedPair φ ψ v V) (hp : P.IsTransversePair φ ψ)
    {a b : ℤ} (h : ∃ w₀ > (0 : ℝ), ∀ w ∈ Ioo 0 w₀, ∀ i ∉ Icc a b,
      P.levelSlice (levelFun w v φ ψ) i = ∅) {x : N} (hx : x ∈ P.sheet φ) :
    v x ∈ Ioo (a : ℝ) (b + 1) := by
  obtain ⟨w₀, hw₀, h⟩ := h
  have key {x} (hx : x ∈ P.sheet φ) {i : ℤ} (h1 : (i : ℝ) < v x) (h2 : v x < i + 1) :
      i ∈ Icc a b := by
    by_contra hi
    obtain ⟨w, hw, hlt⟩ := exists_between (lt_min (lt_min hw₀ (show (0 : ℝ) < 1 / 4 by norm_num))
      (lt_min (sub_pos.2 h1) (sub_pos.2 h2)))
    simp only [lt_min_iff] at hlt
    exact (h w ⟨hw, hlt.1.1⟩ i hi).subset ⟨hx.1, (levelFun_eq_iff_left hd hw hlt.1.2.le hx.1 hx.2
      i).2 ⟨by linarith [hlt.2.1], by linarith [hlt.2.2]⟩⟩
  have hcast {i : ℤ} (hi : i ∈ Icc a b) : (a : ℝ) ≤ i ∧ (i : ℝ) ≤ b :=
    ⟨Int.cast_le.2 hi.1, Int.cast_le.2 hi.2⟩
  by_cases hψ : x ∈ P.sheet ψ
  · obtain ⟨r, hr, hr4, hbox⟩ := hp.exists_crossBox
    obtain ⟨-, e, he⟩ := hbox r ⟨hr, le_rfl⟩
    have hxb : x ∈ P.crossBox φ ψ r :=
      ⟨hx.1, by simp [hx.2, Canon.turn, hr], by simp [hψ.2, Canon.turn, hr]⟩
    obtain ⟨n, hn⟩ := lift_crossBox hd e hr (fun x => (he x).1) (e ⟨x, hxb⟩).1
    have hvx : v x = n := by
      have h0 : ((e ⟨x, hxb⟩).2 : ℝ × ℝ) = 0 := by
        rw [(he _).1]
        exact Prod.ext (by simp [hx.2, Canon.turn]) (by simp [hψ.2, Canon.turn])
      have := hn (e ⟨x, hxb⟩).2
      rwa [Prod.mk.eta, e.symm_apply_apply, h0, Prod.fst_zero, Prod.snd_zero, add_zero, sub_zero]
        at this
    have hside {s : ℝ} (hs : |s| < r) : ∃ y ∈ P.sheet φ, v y = n - s := by
      have hq : ((0, s) : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) r := by
        rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, Real.norm_eq_abs]
        exact max_lt hr hs
      set y := e.symm ((e ⟨x, hxb⟩).1, ⟨_, hq⟩)
      have h1 : turn (φ y.1) = 0 := by
        have := (he y).1
        rw [show e y = _ from e.apply_symm_apply _] at this
        exact (congrArg Prod.fst this).symm
      exact ⟨y.1, ⟨y.2.1, eq_one_of_turn_eq_zero (hp.isSheet_left.norm_eq_one _ y.2.1) h1⟩, by
        rw [hn]; simp⟩
    obtain ⟨y, hy, hyv⟩ := hside (s := r / 2) (by rw [abs_of_pos (by linarith)]; linarith)
    obtain ⟨z, hz, hzv⟩ := hside (s := -(r / 2))
      (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
    have h1 := hcast (key hy (i := n - 1) (by push_cast; linarith) (by push_cast; linarith))
    have h2 := hcast (key hz (i := n) (by linarith) (by linarith))
    push_cast at h1
    rw [hvx]
    constructor <;> linarith
  · have hne : (⌊v x⌋ : ℝ) ≠ v x := fun h => hψ ((mem_sheet_right_iff hd hx).2 ⟨_, h.symm⟩)
    have h1 := (Int.floor_le (v x)).lt_of_ne hne
    have h2 := hcast (key hx h1 (Int.lt_floor_add_one _))
    exact ⟨by linarith, by linarith [Int.lt_floor_add_one (v x)]⟩

/-- On both sheets the lift stays within the levels. -/
theorem lift_mem_Ioo (hd : P.IsLiftedPair φ ψ v V) (hp : P.IsTransversePair φ ψ) {a b : ℤ}
    (h : ∃ w₀ > (0 : ℝ), ∀ w ∈ Ioo 0 w₀, ∀ i ∉ Icc a b, P.levelSlice (levelFun w v φ ψ) i = ∅)
    {x : N} (hx : x ∈ P.sheet φ ∪ P.sheet ψ) : v x ∈ Ioo (a : ℝ) (b + 1) := by
  rcases hx with hx | hx
  · exact lift_mem_Ioo_left hd hp h hx
  · obtain ⟨w₀, hw₀, h⟩ := h
    have := lift_mem_Ioo_left (isLiftedPair_symm hd) hp.symm (a := -b - 1) (b := -a - 1)
      ⟨w₀, hw₀, fun w hw i hi => by
        rw [levelFun_symm, levelSlice_neg]
        exact h w hw _ fun h => hi ⟨by linarith [h.2], by linarith [h.1]⟩⟩ hx
    rw [Pi.neg_apply] at this
    push_cast at this
    exact ⟨by linarith [this.2], by linarith [this.1]⟩

/-- If the part of the first rim on one side of a whole number is connected, the crossing there has
at most two ends. -/
theorem ncard_ends_le_two (hd : P.IsLiftedPair φ ψ v V) (hp : P.IsTransversePair φ ψ) {r : ℝ}
    (hr : r ≠ 0) (hK : IsPreconnected {x ∈ P.rim φ | 0 ≤ r * (v x - m)}) :
    {x ∈ P.rim φ ∩ P.rim ψ | v x = m}.ncard ≤ 2 := by
  have hc := isCut_sheet hd hp m hr
  have hφ := hp.isSheet_left
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hφi := fun x => (hφ.contMDiff_im x).mdifferentiableAt hd0
  have hh := fun x => (P.isCompactSide.contMDiff x).mdifferentiableAt (I := 𝓡 3) hd0
  have hH := fun x => (hc.contMDiff x).mdifferentiableAt hd0
  set K : Set N := {x ∈ P.rim φ | 0 ≤ r * (v x - m)}
  have hKS {x} (hx : x ∈ K) : x ∈ P.sheet φ := ⟨hx.1.1.ge, hx.1.2⟩
  have hone : OneManifoldBoundary fun x : K => r * (v x - m) := by
    refine oneManifoldBoundary_pairLevel (C := K) P.isCompactSide.contMDiff hφ.contMDiff_im
      hc.contMDiff hc.isLevelPart.isOpen (ext fun x => ?_)
      (fun x hx => hφ.transverse x hx.1.1 hx.1.2) fun x hx h0 => ?_
    · refine ⟨fun hx => ?_, fun ⟨h1, h2, h3, h4⟩ => ?_⟩
      · obtain ⟨h1, -, h2⟩ := hφ.sheet_eq.subset (hKS hx)
        exact ⟨h1, hx.1.1, h2, hx.2⟩
      · exact ⟨⟨h2, (hφ.sheet_eq.superset ⟨h1, h2.ge, h3⟩).2⟩, h4⟩
    · refine (surjective_mfderiv_triple_iff (hh x) (hφi x) (hH x)).2 fun a b c => ?_
      obtain ⟨z, h1, h2, h3⟩ := (surjective_mfderiv_triple_iff (hφi x) (hH x) (hh x)).1
        (hc.triple x (hKS hx) h0 hx.1.1) b c a
      exact ⟨z, h3, h1, h2⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 ((P.isCompact_edge.inter_right
    (isClosed_eq hφ.contMDiff.continuous continuous_const)).inter_right
      (isClosed_le continuous_const hc.contMDiff.continuous))
  have : PreconnectedSpace K := Subtype.preconnectedSpace hK
  refine le_of_eq_of_le ?_ hone.ncard_le_two
  rw [← ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext x
  refine ⟨fun hx => ⟨⟨x, hx.1.1, by simp [hx.2]⟩, by simp [hx.2], rfl⟩, ?_⟩
  rintro ⟨x, h0, rfl⟩
  have hv : v x = m := sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hr)
  exact ⟨⟨x.2.1, x.2.1.1, ((mem_sheet_right_iff hd (hKS x.2)).2 ⟨m, hv⟩).2⟩, hv⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- The fibres of the band join the ends of the crossing at `m` one by one to the points at which
the end of the sheet crosses the sutures moved to the crossing. -/
theorem IsCountPair.exists_ends (h : IsCountPair P δ o e k l φ₀ ψ₀) (hζ : ζ ∈ Ioo (0 : ℝ) (1 / 4))
    (hη : η ∈ Ioo 0 (ζ * bandStep 1 (1 / 32))) (hT : IsTurnedEdge P δ o k l ζ η φ₀ ψ₀ φ ψ v)
    (hd : P.IsLiftedPair φ ψ v V) (hρ : ρ = -1 ∧ (m : ℝ) = 0 ∨ ρ = 1 ∧ (m : ℝ) = k + l)
    {A : Set N} (hA : A = {x ∈ P.sheet φ | 0 ≤ ρ * (v x - m)}) :
    ∃ p q : N → N, InjOn p (P.rim φ ∩ P.sutures) ∧ InjOn q (P.rim φ ∩ P.sutures) ∧
      {x ∈ P.rim φ ∩ P.rim ψ | v x = m} = p '' (P.rim φ ∩ P.sutures) ∧
      A ∩ {y | P.height y = 0 ∧ (P.sign y = 0 ∨ v y = m ∧ 0 < ρ * P.sign y)} =
        q '' (P.rim φ ∩ P.sutures) ∧
      ∀ y ∈ P.rim φ ∩ P.sutures, ∀ x,
        p y ∈ connectedComponentIn A x ↔ q y ∈ connectedComponentIn A x := by
  subst hA
  have hδ := h.left.isBanded.pos
  have he := h.left.isBanded.chart
  set F := P.rim φ ∩ P.sutures
  have hρρ : ρ * ρ = 1 := by rcases hρ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have hρI {t : ℝ} (ht : t ∈ Icc (-δ) δ) : ρ * t ∈ Icc (-δ) δ := by
    rcases hρ with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · simpa using ht
  choose! a b ha0 hab haδ hbδ hneg hrest hcross using
    fun y hy => h.exists_end hζ hη hT hρ (y := y) hy
  have haI {y} (hy : y ∈ P.sutures) : a y ∈ Icc (-δ) δ := ⟨haδ y hy, (hab y hy).le.trans (hbδ y hy)⟩
  have hedge {y} (hy : y ∈ P.sutures) {t : ℝ} (ht : t ∈ Icc (-δ) δ) :
      e (y, ρ * t) ∈ P.edge ∧ P.sign (e (y, ρ * t)) = ρ * t :=
    ⟨(he.bijOn.mapsTo (mk_mem_prod hy (hρI ht))).1, he.sign y hy _ (hρI ht)⟩
  have hzero {y} (hy : y ∈ P.sutures) : e (y, ρ * 0) = y := by rw [mul_zero, he.zero y hy]
  have hinj {y y'} (hy : y ∈ P.sutures) (hy' : y' ∈ P.sutures) {t t' : ℝ} (ht : t ∈ Icc (-δ) δ)
      (ht' : t' ∈ Icc (-δ) δ) (heq : e (y, ρ * t) = e (y', ρ * t')) : y = y' :=
    congrArg Prod.fst (he.bijOn.injOn (mk_mem_prod hy (hρI ht)) (mk_mem_prod hy' (hρI ht')) heq)
  -- the ends
  have hE (x : N) : x ∈ {x ∈ P.rim φ ∩ P.rim ψ | v x = m} ↔
      x ∈ P.rim φ ∧ v x = m :=
    ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, hx.1.1,
      ((mem_sheet_right_iff hd ⟨hx.1.1.ge, hx.1.2⟩).2 ⟨m, hx.2⟩).2⟩, hx.2⟩⟩
  have hEp {y} (hy : y ∈ F) : e (y, ρ * a y) ∈ P.rim φ ∧ v (e (y, ρ * a y)) = m :=
    ⟨⟨(hedge hy.2 (haI hy.2)).1, (hrest y hy.2 _ ⟨le_rfl, (hab y hy.2).le⟩).trans hy.1.2⟩,
      (hcross y hy.2 _ (haI hy.2)).2.2 rfl⟩
  have hpE {x} (hx : x ∈ P.rim φ) (hv : v x = m) : ∃ y ∈ F, e (y, ρ * a y) = x := by
    obtain ⟨y, hy, t, ht, rfl⟩ := h.exists_fibre_of_lift_eq hζ.1.le hη hT hρ hx.1 hv
    obtain rfl := (hcross y hy t ht).2.1 hv
    exact ⟨y, ⟨⟨hy.1, (hrest y hy _ ⟨le_rfl, (hab y hy).le⟩).symm.trans hx.2⟩, hy⟩, rfl⟩
  refine ⟨fun y => e (y, ρ * a y), fun y => e (y, ρ * max 0 (a y)), fun y hy y' hy' heq =>
    hinj hy.2 hy'.2 (haI hy.2) (haI hy'.2) heq, fun y hy y' hy' heq =>
    hinj hy.2 hy'.2 ⟨by linarith [le_max_left 0 (a y)], max_le hδ.le (haI hy.2).2⟩
      ⟨by linarith [le_max_left 0 (a y')], max_le hδ.le (haI hy'.2).2⟩ heq, ext fun x => ?_,
    ext fun x => ?_, fun y hy x => ?_⟩
  · rw [hE]
    constructor
    · rintro ⟨hx, hv⟩
      exact hpE hx hv
    · rintro ⟨y, hy, rfl⟩
      exact hEp hy
  · constructor
    · rintro ⟨⟨hx, hxv⟩, h0, hs⟩
      have hxr : x ∈ P.rim φ := ⟨h0, hx.2⟩
      by_cases hv : v x = m
      · obtain ⟨y, hy, rfl⟩ := hpE hxr hv
        refine ⟨y, hy, ?_⟩
        have hpos : 0 < a y := by
          rw [(hedge hy.2 (haI hy.2)).2, ← mul_assoc, hρρ, one_mul] at hs
          refine (hs.resolve_left fun h1 => ha0 y hy.2 ?_).2
          rcases mul_eq_zero.1 h1 with h1 | h1
          · rw [h1] at hρρ
            norm_num at hρρ
          · exact h1
        simp only [max_eq_right hpos.le]
      · have hxs : x ∈ P.sutures := ⟨h0, hs.resolve_right fun h => hv h.1⟩
        have h1 := (hcross x hxs 0 ⟨by linarith, hδ.le⟩).1.1 (by
          rw [hzero hxs]
          refine hxv.lt_of_ne fun h => hv ?_
          rcases mul_eq_zero.1 h.symm with h | h
          · rw [h] at hρρ
            norm_num at hρρ
          · linarith)
        exact ⟨x, ⟨hxr, hxs⟩, by simp only [max_eq_left h1.le]; exact hzero hxs⟩
    · rintro ⟨y, hy, rfl⟩
      rcases (ha0 y hy.2).lt_or_gt with h1 | h1
      · simp only [max_eq_left h1.le, hzero hy.2]
        have h2 := (hcross y hy.2 0 ⟨by linarith, hδ.le⟩).1.2 h1
        rw [hzero hy.2] at h2
        exact ⟨⟨⟨hy.2.1.ge, hy.1.2⟩, h2.le⟩, hy.2.1, .inl hy.2.2⟩
      · simp only [max_eq_right h1.le]
        obtain ⟨h2, h3⟩ := hEp hy
        refine ⟨⟨⟨h2.1.ge, h2.2⟩, by rw [h3, sub_self, mul_zero]⟩, h2.1, .inr ⟨h3, ?_⟩⟩
        rwa [(hedge hy.2 (haI hy.2)).2, ← mul_assoc, hρρ, one_mul]
  · rcases (ha0 y hy.2).lt_or_gt with h1 | h1
    · simp only [max_eq_left h1.le]
      have hI {t : ℝ} (ht : t ∈ Icc (a y) 0) : t ∈ Icc (-δ) δ :=
        ⟨(haδ y hy.2).trans ht.1, ht.2.trans hδ.le⟩
      have hsub : (fun t => e (y, ρ * t)) '' Icc (a y) 0 ⊆
          {x ∈ P.sheet φ | 0 ≤ ρ * (v x - m)} := by
        rintro _ ⟨t, ht, rfl⟩
        refine ⟨⟨(hedge hy.2 (hI ht)).1.ge,
          (hrest y hy.2 t ⟨ht.1, ht.2.trans (hneg y hy.2 h1)⟩).trans hy.1.2⟩, ?_⟩
        rcases ht.1.eq_or_lt with h2 | h2
        · rw [(hcross y hy.2 t (hI ht)).2.2 h2.symm, sub_self, mul_zero]
        · exact ((hcross y hy.2 t (hI ht)).1.2 h2).le
      have hconn : IsPreconnected ((fun t => e (y, ρ * t)) '' Icc (a y) 0) :=
        isPreconnected_Icc.image _ (he.continuousOn.comp (by fun_prop)
          fun t ht => mk_mem_prod hy.2 (hρI (hI ht)))
      have hmem {t : ℝ} (ht : t ∈ Icc (a y) 0) {s : ℝ} (hs : s ∈ Icc (a y) 0)
          (hx : e (y, ρ * t) ∈ connectedComponentIn {x ∈ P.sheet φ | 0 ≤ ρ * (v x - m)} x) :
          e (y, ρ * s) ∈ connectedComponentIn {x ∈ P.sheet φ | 0 ≤ ρ * (v x - m)} x := by
        rw [connectedComponentIn_eq hx]
        exact hconn.subset_connectedComponentIn ⟨t, ht, rfl⟩ hsub ⟨s, hs, rfl⟩
      exact ⟨hmem ⟨le_rfl, h1.le⟩ ⟨h1.le, le_rfl⟩, hmem ⟨h1.le, le_rfl⟩ ⟨le_rfl, h1.le⟩⟩
    · simp only [max_eq_right h1.le]

variable [SigmaCompactSpace N]

/-- At each end of the levels the components of the first sheet are annuli off the sutures or discs
that cross them twice, if the sutures are moved to the crossing. -/
theorem IsTightPair.isNeck_end (h : IsTightPair P δ o e k l ζ η φ₀ ψ₀ φ ψ v V)
    (hN : IsOrientableManifold 3 N) (hP : P.IsTaut) (hs : P.sutures.Nonempty)
    (hρ : ρ = -1 ∧ (m : ℝ) = 0 ∨ ρ = 1 ∧ (m : ℝ) = k + l) {A Q : Set N}
    (hA : A = {y ∈ P.sheet φ | 0 ≤ ρ * (v y - m)})
    (hQ : Q = {y | P.height y = 0 ∧ (P.sign y = 0 ∨ v y = m ∧ 0 < ρ * P.sign y)}) {x : N}
    (hx : x ∈ A) :
    (∃ y ∈ connectedComponentIn A x, P.height y = 0 ∨ v y = m) ∧
      (HasEulerChar (connectedComponentIn A x) 0 ∧ Disjoint (connectedComponentIn A x) Q ∨
        HasEulerChar (connectedComponentIn A x) 1 ∧ (connectedComponentIn A x ∩ Q).ncard = 2) := by
  subst hA hQ
  have hd := h.isLiftedPair
  have hp := h.isTransversePair
  have hT := h.isTurnedEdge
  have hρ0 : ρ ≠ 0 := by rcases hρ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  obtain ⟨p, q, hpi, hqi, hE, hQ, hpq⟩ :=
    h.isCountPair.exists_ends h.turn_mem h.shift_mem hT hd hρ rfl
  set F := P.rim φ ∩ P.sutures
  set A := {y ∈ P.sheet φ | 0 ≤ ρ * (v y - m)}
  set Q := {y | P.height y = 0 ∧ (P.sign y = 0 ∨ v y = m ∧ 0 < ρ * P.sign y)}
  set E := {x ∈ P.rim φ ∩ P.rim ψ | v x = m}
  set C := connectedComponentIn A x
  obtain ⟨w₀, hw₀, hlev⟩ := h.exists_levels
  -- the lift stays within the levels
  have hb {x : N} (hx : x ∈ P.sheet φ ∪ P.sheet ψ) : v x ∈ Ioo (-1 : ℝ) (k + l + 1) := by
    have := lift_mem_Ioo hd hp (a := -1) (b := k + l)
      ⟨w₀, hw₀, fun w hw => (hlev w hw).2.2.2.1⟩ hx
    simpa using this
  -- the crossing has no ends or two
  have hle : (E.ncard : ℤ) ≤ 2 * (min 1 F.ncard : ℕ) := by
    rw [hE]
    rcases F.eq_empty_or_nonempty with hF | hF
    · simp [hF]
    · have h1 := (ncard_pos hd.isSheet_left.finite_rim_inter_sutures).2 hF
      have h2 := ncard_ends_le_two hd hp hρ0
        (h.isCountPair.isPreconnected_end h.turn_mem h.shift_mem hT hρ)
      rw [min_eq_left h1, ← hE]
      exact_mod_cast h2
  have hdisc := h.isCountPair.boundsNoDisc_end hN hP hs hd.isSheet_left h.turn_mem h.shift_mem hT hρ
  have hend : HasEulerChar C 0 ∧ Disjoint C E ∨ HasEulerChar C 1 ∧ (C ∩ E).ncard = 2 := by
    rcases hρ with ⟨rfl, hm⟩ | ⟨rfl, hm⟩
    · obtain rfl : m = 0 := by exact_mod_cast hm
      have hA : A = {x ∈ P.sheet φ | v x ≤ (0 : ℤ)} := by simp [A]
      have := hasEulerChar_component_end hN hd hp h.meetsEdge_left h.meetsEdge_right (m := 0)
        (c := (min 1 F.ncard : ℕ)) (fun x hx => by simpa using (hb (.inl hx)).1)
        (fun x hx => by simpa using (hb (.inr hx)).1) (by simpa using hdisc)
        (by simpa using h.boundsNoDisc_below) h.not_disc
        ⟨w₀, hw₀, fun w hw => (hlev w hw).2.2.1 _ (.inl (by norm_num))⟩ hle φ (.inl rfl) x
        (hA ▸ hx)
      rwa [← hA] at this
    · obtain rfl : m = k + l := by exact_mod_cast hm
      have hA : A = {x ∈ P.sheet φ | (-v) x ≤ ((-(k + l) : ℤ) : ℝ)} := by
        simp [A]
      have hE' : E = {x ∈ P.rim ψ ∩ P.rim φ | (-v) x = ((-(k + l) : ℤ) : ℝ)} := by
        ext x
        rw [inter_comm (P.rim ψ)]
        refine and_congr_right fun _ => ?_
        push_cast
        rw [Pi.neg_apply, neg_inj.symm]
      have hlt (χ : N → ℂ) : {x ∈ P.rim χ | (-v) x < ((-(k + l) : ℤ) : ℝ)} =
          {x ∈ P.rim χ | k + l < v x} := by
        simp
      have := hasEulerChar_component_end hN (isLiftedPair_symm hd) hp.symm h.meetsEdge_right
        h.meetsEdge_left (m := -(k + l)) (c := (min 1 F.ncard : ℕ))
        (fun x hx => by
          have := (hb (.inr hx)).2
          push_cast
          rw [Pi.neg_apply]
          linarith)
        (fun x hx => by
          have := (hb (.inl hx)).2
          push_cast
          rw [Pi.neg_apply]
          linarith)
        (hlt ψ ▸ h.boundsNoDisc_above) (by rw [hlt]; simpa using hdisc)
        (fun D h1 h2 h3 => (h.not_disc D h1 h2 (inter_comm _ _ ▸ h3)).symm)
        ⟨w₀, hw₀, fun w hw => by
          rw [levelFun_symm, levelSlice_neg]
          exact (hlev w hw).2.2.1 _ (.inr (by ring))⟩ (hE' ▸ hle) φ (.inr rfl) x (hA ▸ hx)
      rwa [← hA, ← hE'] at this
  have hCA : C ⊆ A := connectedComponentIn_subset _ _
  have hCE : C ∩ E = p '' {y ∈ F | p y ∈ C} := by
    rw [hE, inter_comm, ← image_inter_preimage]
    rfl
  have hCQ : C ∩ Q = q '' {y ∈ F | p y ∈ C} := by
    rw [show C ∩ Q = C ∩ (A ∩ Q) by rw [← inter_assoc, inter_eq_left.2 hCA], hQ, inter_comm,
      ← image_inter_preimage]
    exact congrArg _ (ext fun y => and_congr_right fun hy => (hpq y hy x).symm)
  refine ⟨?_, ?_⟩
  · by_contra! hno
    have hCS : connectedComponentIn (P.sheet φ) x = C :=
      connectedComponentIn_eq_of_isCut hN (isCut_sheet hd hp m hρ0) hx fun y hy =>
        mul_ne_zero hρ0 (sub_ne_zero.2 (hno y hy).2)
    obtain ⟨y, hy, hye⟩ := h.meetsEdge_left x hx.1
    exact (hno y (hCS ▸ hy)).1 hye
  · refine hend.imp (And.imp_right fun h1 => ?_) (And.imp_right fun h1 => ?_)
    · rw [disjoint_iff_inter_eq_empty, hCE, image_eq_empty] at h1
      rw [disjoint_iff_inter_eq_empty, hCQ, h1, image_empty]
    · rw [hCE, (hpi.mono fun y hy => hy.1).ncard_image] at h1
      rw [hCQ, (hqi.mono fun y hy => hy.1).ncard_image, h1]

/-- **The lower end.**  The components of the first sheet where the lift is not positive have Euler
characteristic zero and miss the sutures, or Euler characteristic one and cross them twice, if the
sutures are moved to the crossings at which the lift is zero. -/
theorem IsTightPair.isNeck_below (oN : ManifoldOrientation (𝓡 3) N)
    (h : IsTightPair P δ o e k l ζ η φ₀ ψ₀ φ ψ v V) (hP : P.IsTaut) (hs : P.sutures.Nonempty)
    {x : N} (hx : x ∈ {y ∈ P.sheet φ | v y ≤ 0}) :
    let C := connectedComponentIn {y ∈ P.sheet φ | v y ≤ 0} x
    let Q := {y | P.height y = 0 ∧ (P.sign y = 0 ∨ v y = 0 ∧ P.sign y < 0)}
    (∃ y ∈ C, P.height y = 0 ∨ v y = 0) ∧
      (HasEulerChar C 0 ∧ Disjoint C Q ∨ HasEulerChar C 1 ∧ (C ∩ Q).ncard = 2) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  simpa using h.isNeck_end (isOrientableManifold_of_manifoldOrientation oN) hP hs (ρ := -1) (m := 0)
    (.inl ⟨rfl, Int.cast_zero⟩) (A := {y ∈ P.sheet φ | v y ≤ 0}) (by simp) rfl hx

/-- **The upper end.**  The same where the lift is at least the number of copies. -/
theorem IsTightPair.isNeck_above (oN : ManifoldOrientation (𝓡 3) N)
    (h : IsTightPair P δ o e k l ζ η φ₀ ψ₀ φ ψ v V) (hP : P.IsTaut) (hs : P.sutures.Nonempty)
    {x : N} (hx : x ∈ {y ∈ P.sheet φ | k + l ≤ v y}) :
    let C := connectedComponentIn {y ∈ P.sheet φ | k + l ≤ v y} x
    let Q := {y | P.height y = 0 ∧ (P.sign y = 0 ∨ v y = k + l ∧ 0 < P.sign y)}
    (∃ y ∈ C, P.height y = 0 ∨ v y = k + l) ∧
      (HasEulerChar C 0 ∧ Disjoint C Q ∨ HasEulerChar C 1 ∧ (C ∩ Q).ncard = 2) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  simpa using h.isNeck_end (isOrientableManifold_of_manifoldOrientation oN) hP hs (ρ := 1)
    (m := k + l) (.inr ⟨rfl, by push_cast; rfl⟩) (A := {y ∈ P.sheet φ | k + l ≤ v y}) (by simp) rfl
    hx

end FurtherTheorems.ZeroSurgery

end
