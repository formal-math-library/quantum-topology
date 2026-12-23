import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Based.Signs.Finger.Proofs.LensWindow
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Finger.Proofs.Bigon

/-!
# The bigon of a finger, for based diagrams

The results of
`Canon.Lemmas.FloerApplications.Signs.Finger.Proofs.Bigon`
that concern the diagram, for a `FarFloer.Based.BasedDiagram`, whose circles need not be
`genus + k - 1` in number.
-/

noncomputable section

open Set Function Filter Topology Metric HeegaardFloer FloerAnalysis.Isotopy Manifold3

open FurtherProofs.DInvariant.FloerAnalysis.Surgery (lensSet closedLensSet)

open FarFloer.Signs (IsGraphLens openGraphLens)
open FurtherProofs.DInvariant.FarFloer.Signs (exists_contDiff_eqOn_Ioo
  exists_forall_mem_of_pairwise_disjoint rise_fall_of_pos isLocalDiffeomorphAt_band_comp)

open scoped Manifold ContDiff Real

namespace FurtherProofs.DInvariant.FarFloer.Based

open _root_.FarFloer.Based

open FurtherProofs.DInvariant

open _root_.FloerAnalysis Surgery FurtherProofs.DInvariant.FloerAnalysis.Surgery

variable {D : BasedDiagram} {G : ℝ × ℝ → D.Surface} {q f : ℝ → ℝ} {lo a b hi ρ : ℝ}

/-- **The lens in positive coordinates.**  The lens between the graphs is that of a window in
which the lower circles are the axis. -/
theorem _root_.FurtherProofs.DInvariant.FarFloer.Signs.IsGraphLens.exists_isLensWindow_based (L : IsGraphLens q f lo a b hi ρ) (hG : IsBand G)
    (hlow : ∀ u ∈ Ioo lo hi, ∀ y, |y| < ρ → (G (u, y) ∈ circleSet D.lower ↔ y = q u))
    (hupp : ∀ u ∈ Ioo lo hi, ∀ y, |y| < ρ → (G (u, y) ∈ circleSet D.upper ↔ y = f u)) :
    ∃ (G' : ℝ × ℝ → D.Surface) (lo' hi' ρ' s₁ s₂ : ℝ) (hh : ℝ → ℝ) (i j : Fin D.d),
      IsLensWindow D G' lo' hi' ρ' s₁ s₂ hh i j ∧
      G' '' lensSet s₁ s₂ hh = G '' openGraphLens q f a b ∧
      ({G' (s₁, 0), G' (s₂, 0)} : Set D.Surface) = {G (a, q a), G (b, q b)} := by
  classical
  obtain ⟨Q, ε, hε, hQ, hεl, hεh, hQq⟩ :=
    exists_contDiff_eqOn_Ioo L.contDiffOn L.lo_lt L.lt L.lt_hi
  have hρ : 0 < ρ := by
    have := (L.small a (L.Icc_subset (left_mem_Icc.2 L.lt.le))).1
    linarith [abs_nonneg (q a)]
  have hab := L.lt
  -- the side of the second graph
  obtain ⟨τ, hτ, hτpos⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧
      ∀ u ∈ Ioo a b, 0 < τ * (f u - Q u) := by
    set k : ℝ → ℝ := fun u => f u - Q u
    have hk : ∀ u ∈ Ioo a b, k u ≠ 0 := fun u hu h0 => L.ne u hu (by
      have := hQq (show u ∈ Ioo (a - ε) (b + ε) from ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      simp only [k] at h0
      linarith)
    obtain ⟨m, hm⟩ : (Ioo a b).Nonempty := nonempty_Ioo.2 hab
    have hc : ContinuousOn k (Ioo a b) := (L.contDiff.continuous.sub hQ.continuous).continuousOn
    rcases lt_or_gt_of_ne (hk m hm) with h | h
    · refine ⟨-1, Or.inr rfl, fun u hu => ?_⟩
      have : k u < 0 := by
        by_contra hle
        obtain ⟨t, ht, ht0⟩ := isPreconnected_Ioo.intermediate_value hm hu hc
          ⟨h.le, not_lt.1 hle⟩
        exact hk t ht ht0
      simp only [k] at this
      linarith
    · refine ⟨1, Or.inl rfl, fun u hu => ?_⟩
      have : 0 < k u := by
        by_contra hle
        obtain ⟨t, ht, ht0⟩ := isPreconnected_Ioo.intermediate_value hu hm hc
          ⟨not_lt.1 hle, h.le⟩
        exact hk t ht ht0
      simp only [k] at this
      linarith
  obtain ⟨e, he, hpos⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ (IsPositiveAt G 0 ↔ e = 1) := by
    by_cases hp : IsPositiveAt G 0
    · exact ⟨1, Or.inl rfl, iff_of_true hp rfl⟩
    · exact ⟨-1, Or.inr rfl, iff_of_false hp (by norm_num)⟩
  set σ := τ * e with hσdef
  have hσ : σ = 1 ∨ σ = -1 := by
    rcases hτ with rfl | rfl <;> rcases he with rfl | rfl <;> simp [hσdef]
  have hσσ : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hττ : τ * τ = 1 := by rcases hτ with h | h <;> rw [h] <;> norm_num
  set φ : ℝ × ℝ → ℝ × ℝ := fun p => (σ * p.1, Q (σ * p.1) + τ * p.2) with hφdef
  have hφ : ContDiff ℝ ∞ φ := (contDiff_const.mul contDiff_fst).prodMk
    ((hQ.comp (contDiff_const.mul contDiff_fst)).add (contDiff_const.mul contDiff_snd))
  have hφd : ∀ p : ℝ × ℝ, ∃ φ' : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt φ φ' p ∧
      0 < e * ((φ' (1, 0)).1 * (φ' (0, 1)).2 - (φ' (1, 0)).2 * (φ' (0, 1)).1) := fun p => by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => σ * p.1) (σ • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      hasFDerivAt_fst.const_mul σ
    have h2 := (((hQ.differentiable (by simp)) (σ * p.1)).hasDerivAt.comp_hasFDerivAt p h1).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul τ)
    refine ⟨_, h1.prodMk h2, ?_⟩
    simp
    have : 0 < e * (σ * τ) := by
      rcases hτ with rfl | rfl <;> rcases he with rfl | rfl <;> simp [hσdef]
    linarith
  -- the ends in the new coordinates
  set s₁ := min (σ * a) (σ * b) with hs₁
  set s₂ := max (σ * a) (σ * b) with hs₂
  set hh : ℝ → ℝ := fun s => τ * (f (σ * s) - Q (σ * s)) with hhdef
  have hhs : ContDiff ℝ ∞ hh := contDiff_const.mul
    ((L.contDiff.comp (contDiff_const.mul contDiff_id)).sub
      (hQ.comp (contDiff_const.mul contDiff_id)))
  have hends : (σ * s₁ = a ∧ σ * s₂ = b) ∨ (σ * s₁ = b ∧ σ * s₂ = a) := by
    rcases hσ with h | h
    · left; simp [hs₁, hs₂, h, hab.le]
    · right; simp [hs₁, hs₂, h, hab.le]
  have hlt : s₁ < s₂ := by
    rcases hσ with h | h <;> simp [hs₁, hs₂, h, hab]
  have hmap : ∀ {c s : ℝ}, s ∈ Ioo (s₁ - c) (s₂ + c) → σ * s ∈ Ioo (a - c) (b + c) := by
    intro c s hs
    rcases hσ with h | h <;>
      simp only [hs₁, hs₂, h, one_mul, neg_mul, min_eq_left hab.le, max_eq_right hab.le,
        min_eq_right (neg_le_neg hab.le), max_eq_left (neg_le_neg hab.le)] at hs ⊢
    · exact hs
    · exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hmap₀ : ∀ {s : ℝ}, s ∈ Ioo s₁ s₂ → σ * s ∈ Ioo a b := fun {s} hs => by
    simpa using hmap (c := 0) (s := s) (by simpa using hs)
  have hbox : ∀ p ∈ Ioo (s₁ - ε) (s₂ + ε) ×ˢ Ioo (-(2 * ρ / 3)) (2 * ρ / 3),
      (φ p).1 ∈ Ioo lo hi ∧ |(φ p).2| < ρ ∧ Q (φ p).1 = q (φ p).1 := by
    rintro p ⟨hp₁, hp₂⟩
    have hu := hmap hp₁
    have hu' : σ * p.1 ∈ Ioo lo hi := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    refine ⟨hu', ?_, hQq hu⟩
    have h1 := (L.small _ hu').1
    have h2 : |p.2| < 2 * ρ / 3 := abs_lt.2 hp₂
    have h3 : |τ * p.2| = |p.2| := by rcases hτ with h | h <;> simp [h]
    show |Q (σ * p.1) + τ * p.2| < ρ
    rw [hQq hu]
    linarith [abs_add_le (q (σ * p.1)) (τ * p.2)]
  have hle1 : ∀ p ∈ Ioo (s₁ - ε) (s₂ + ε) ×ˢ Ioo (-(2 * ρ / 3)) (2 * ρ / 3), |(φ p).2| < 1 :=
    fun p hp => (hbox p hp).2.1.trans_le L.height
  have hzero : hh s₁ = 0 ∧ hh s₂ = 0 := by
    have ea : f a - Q a = 0 := by rw [hQq ⟨by linarith, by linarith⟩, L.eq_left, sub_self]
    have eb : f b - Q b = 0 := by rw [hQq ⟨by linarith, by linarith⟩, L.eq_right, sub_self]
    rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [hhdef, h1, h2, ea, eb]
  have hd0 : ∀ u, (u = a ∨ u = b) → deriv f u - deriv Q u ≠ 0 := by
    intro u hu
    have hev : Q =ᶠ[𝓝 u] q := hQq.eventuallyEq_of_mem (Ioo_mem_nhds
      (by rcases hu with rfl | rfl <;> linarith) (by rcases hu with rfl | rfl <;> linarith))
    rw [hev.deriv_eq]
    rcases hu with rfl | rfl
    · exact sub_ne_zero.2 L.deriv_left.symm
    · exact sub_ne_zero.2 L.deriv_right.symm
  have hhd : ∀ s, deriv hh s = τ * ((deriv f (σ * s) - deriv Q (σ * s)) * σ) := fun s => by
    have h1 : HasDerivAt (fun s => σ * s) σ s := by simpa using (hasDerivAt_id s).const_mul σ
    have h2 := (((L.contDiff.differentiable (by simp)) _).hasDerivAt.comp s h1).sub
      (((hQ.differentiable (by simp)) _).hasDerivAt.comp s h1)
    rw [show deriv hh s = _ from (h2.const_mul τ).deriv]
    ring
  have hposh : ∀ s ∈ Ioo s₁ s₂, 0 < hh s := fun s hs => hτpos _ (hmap₀ hs)
  obtain ⟨hrise, hfall⟩ := rise_fall_of_pos hlt (hhs.differentiable (by simp)) hzero.1 hzero.2
    hposh (by
      rw [hhd]
      rcases hends with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;>
        refine mul_ne_zero ?_ (mul_ne_zero (hd0 _ (by simp)) ?_) <;>
        first
        | (rcases hτ with h | h <;> rw [h] <;> norm_num)
        | (rcases hσ with h | h <;> rw [h] <;> norm_num))
    (by
      rw [hhd]
      rcases hends with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] <;>
        refine mul_ne_zero ?_ (mul_ne_zero (hd0 _ (by simp)) ?_) <;>
        first
        | (rcases hτ with h | h <;> rw [h] <;> norm_num)
        | (rcases hσ with h | h <;> rw [h] <;> norm_num))
  have hsmallh : ∀ s ∈ Icc s₁ s₂, |hh s| < 2 * ρ / 3 := fun s hs => by
    have hu := hmap (c := ε) (s := s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨h1, h2⟩ := L.small (σ * s) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    simp only [hhdef, abs_mul, hQq hu]
    rw [show |τ| = 1 by rcases hτ with h | h <;> simp [h], one_mul]
    linarith [abs_sub (f (σ * s)) (q (σ * s))]
  have hlow' : ∀ p ∈ Ioo (s₁ - ε) (s₂ + ε) ×ˢ Ioo (-(2 * ρ / 3)) (2 * ρ / 3),
      G (φ p) ∈ circleSet D.lower ↔ p.2 = 0 := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := hbox p hp
    rw [show φ p = ((φ p).1, (φ p).2) from rfl, hlow _ h1 _ h2, ← h3]
    have hτ0 : τ ≠ 0 := by rcases hτ with h | h <;> rw [h] <;> norm_num
    simp [hφdef, hτ0]
  have hupp' : ∀ p ∈ Ioo (s₁ - ε) (s₂ + ε) ×ˢ Ioo (-(2 * ρ / 3)) (2 * ρ / 3),
      G (φ p) ∈ circleSet D.upper ↔ p.2 = hh p.1 := fun p hp => by
    obtain ⟨h1, h2, -⟩ := hbox p hp
    rw [show φ p = ((φ p).1, (φ p).2) from rfl, hupp _ h1 _ h2]
    simp only [hφdef, hhdef]
    constructor <;> intro h
    · linear_combination τ * h - p.2 * hττ
    · linear_combination τ * h + (f (σ * p.1) - Q (σ * p.1)) * hττ
  have hmemI : ∀ s ∈ Icc s₁ s₂, ∀ y, |y| < 2 * ρ / 3 →
      (s, y) ∈ Ioo (s₁ - ε) (s₂ + ε) ×ˢ Ioo (-(2 * ρ / 3)) (2 * ρ / 3) := fun s hs y hy =>
    ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, abs_lt.1 hy⟩
  obtain ⟨i, hi⟩ := exists_forall_mem_of_pairwise_disjoint
    (C := fun k => range (D.lower k)) (fun k => (D.isClosed_circles k).1)
    (fun k l hkl => D.lower_disjoint hkl) (g := fun s => G (φ (s, 0)))
    (hG.contMDiff.continuous.comp (hφ.continuous.comp (by fun_prop))) hlt.le
    fun s hs => mem_iUnion.1 ((hlow' _ (hmemI s hs 0 (by simp; linarith))).2 rfl)
  obtain ⟨j, hj⟩ := exists_forall_mem_of_pairwise_disjoint
    (C := fun k => range (D.upper k)) (fun k => (D.isClosed_circles k).2)
    (fun k l hkl => D.upper_disjoint hkl) (g := fun s => G (φ (s, hh s)))
    (hG.contMDiff.continuous.comp (hφ.continuous.comp (continuous_id.prodMk hhs.continuous)))
    hlt.le fun s hs => mem_iUnion.1 ((hupp' _ (hmemI s hs _ (hsmallh s hs))).2 rfl)
  refine ⟨G ∘ φ, s₁ - ε, s₂ + ε, 2 * ρ / 3, s₁, s₂, hh, i, j,
    { loc := fun p hp => by
        obtain ⟨φ', hd, hdet⟩ := hφd p
        exact (isLocalDiffeomorphAt_band_comp hG he hpos hφ hd (hle1 p hp) hdet).1
      inj := fun p hp p' hp' h => by
        have hu := (hbox p hp).1
        have hu' := (hbox p' hp').1
        have hk := hG.eq_of_abs_lt (hle1 p hp) (hle1 p' hp') h (by
          rw [abs_lt]
          constructor <;> linarith [hu.1, hu.2, hu'.1, hu'.2, L.width])
        have e1 : σ * p.1 = σ * p'.1 := congrArg Prod.fst hk
        have e2 : Q (σ * p.1) + τ * p.2 = Q (σ * p'.1) + τ * p'.2 := congrArg Prod.snd hk
        rw [e1, add_right_inj] at e2
        refine Prod.ext ?_ ?_
        · linear_combination σ * e1 + (p'.1 - p.1) * hσσ
        · linear_combination τ * e2 + (p'.2 - p.2) * hττ
      pos := fun p hp => by
        obtain ⟨φ', hd, hdet⟩ := hφd p
        exact (isLocalDiffeomorphAt_band_comp hG he hpos hφ hd (hle1 p hp) hdet).2
      lo_lt := by linarith
      lt := hlt
      lt_hi := by linarith
      smooth := hhs
      zero_left := hzero.1
      zero_right := hzero.2
      rise := hrise
      fall := hfall
      sign := hposh
      small := fun s hs => (le_abs_self _).trans_lt (hsmallh s hs)
      lower := hlow'
      upper := hupp'
      axis := hi
      graph := hj }, ?_, ?_⟩
  · -- the lens
    rw [image_comp]
    congr 1
    ext p
    constructor
    · rintro ⟨⟨s, y⟩, ⟨hs, hy0, hy1⟩, rfl⟩
      have hu := hmap₀ hs
      refine ⟨hu, ?_⟩
      have hQu := hQq (show σ * s ∈ Ioo (a - ε) (b + ε) from
        ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      simp only [hhdef] at hy1
      show Q (σ * s) + τ * y ∈ _
      simp only [hφdef]
      rw [← hQu]
      rcases hτ with h | h <;> subst h
      · rw [min_eq_left (by linarith [hτpos _ hu]), max_eq_right (by linarith [hτpos _ hu])]
        exact ⟨by linarith, by linarith⟩
      · rw [min_eq_right (by linarith [hτpos _ hu]), max_eq_left (by linarith [hτpos _ hu])]
        exact ⟨by linarith, by linarith⟩
    · rintro ⟨hu, hy⟩
      have hQu := hQq (show p.1 ∈ Ioo (a - ε) (b + ε) from
        ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      have hσp : σ * (σ * p.1) = p.1 := by rw [← mul_assoc, hσσ, one_mul]
      have hs : σ * p.1 ∈ Ioo s₁ s₂ := by
        rcases hσ with h | h
        · simpa [hs₁, hs₂, h, min_eq_left hab.le, max_eq_right hab.le] using hu
        · simp only [hs₁, hs₂, h, neg_mul, one_mul, min_eq_right (neg_le_neg hab.le),
            max_eq_left (neg_le_neg hab.le)]
          exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
      rw [← hQu] at hy
      refine ⟨(σ * p.1, τ * (p.2 - Q p.1)), ⟨hs, ?_, ?_⟩, ?_⟩
      · rcases hτ with h | h <;> subst h
        · rw [min_eq_left (by linarith [hτpos _ hu]), max_eq_right (by linarith [hτpos _ hu])] at hy
          linarith [hy.1]
        · rw [min_eq_right (by linarith [hτpos _ hu]), max_eq_left (by linarith [hτpos _ hu])] at hy
          linarith [hy.2]
      · simp only [hhdef, hσp]
        rcases hτ with h | h <;> subst h
        · rw [min_eq_left (by linarith [hτpos _ hu]), max_eq_right (by linarith [hτpos _ hu])] at hy
          linarith [hy.2]
        · rw [min_eq_right (by linarith [hτpos _ hu]), max_eq_left (by linarith [hτpos _ hu])] at hy
          linarith [hy.1]
      · simp only [hφdef, hσp]
        refine Prod.ext rfl ?_
        show Q p.1 + τ * (τ * (p.2 - Q p.1)) = p.2
        rw [← mul_assoc, hττ]
        ring
  · -- the corners
    have hφ0 : ∀ s, φ (s, 0) = (σ * s, Q (σ * s)) := fun s => by simp [hφdef]
    have hQa := hQq (show a ∈ Ioo (a - ε) (b + ε) from ⟨by linarith, by linarith⟩)
    have hQb := hQq (show b ∈ Ioo (a - ε) (b + ε) from ⟨by linarith, by linarith⟩)
    rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [comp_apply, hφ0, h1, h2, hQa, hQb]
    exact pair_comm _ _

/-- **The bigon of a finger.**  One of the two crossings starts a bigon to the other: between any
generators that differ only there the lens is a polygon domain of index one.  It is a region with
no flat domain below. -/
theorem _root_.FurtherProofs.DInvariant.FarFloer.Signs.IsGraphLens.exists_bigon_based (L : IsGraphLens q f lo a b hi ρ) (hG : IsBand G)
    (hlow : ∀ u ∈ Ioo lo hi, ∀ y, |y| < ρ → (G (u, y) ∈ circleSet D.lower ↔ y = q u))
    (hupp : ∀ u ∈ Ioo lo hi, ∀ y, |y| < ρ → (G (u, y) ∈ circleSet D.upper ↔ y = f u)) :
    ∃ p p' : D.Surface, p ≠ p' ∧ ({p, p'} : Set D.Surface) = {G (a, q a), G (b, q b)} ∧
      G '' openGraphLens q f a b ∈ regions (range ∘ D.lower) (range ∘ D.upper) ∧
      FarFloer.Based.Cells.HasNoFlatDomainsBelow D ((G '' openGraphLens q f a b).indicator 1) ∧
      ∀ (x y : D.Generator) (R : Multiset D.Surface),
        SymmetricProductSpace.points x.1 = p ::ₘ R → SymmetricProductSpace.points y.1 = p' ::ₘ R →
        (∃ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
          IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ
              ((G '' openGraphLens q f a b).indicator 1) ∧
            IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1) ∧
          IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1
            ((G '' openGraphLens q f a b).indicator 1) := by
  obtain ⟨G', lo', hi', ρ', s₁, s₂, hh, i, j, W, him, hcor⟩ :=
    L.exists_isLensWindow_based hG hlow hupp
  exact ⟨G' (s₁, 0), G' (s₂, 0), W.corner_ne, hcor, him ▸ W.mem_regions.1,
    him ▸ W.hasNoFlatDomainsBelow, fun x y R hx hy => him ▸ W.exists_class hx hy⟩

end FurtherProofs.DInvariant.FarFloer.Based

end
