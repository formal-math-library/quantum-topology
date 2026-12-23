/-
Lemmas only: thin bands at a tangency whose fixed points tell the generators apart.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.CoreCrossing
import Canon.Lemmas.FloerApplications.Signs.Finger.PushedRegions
import Canon.Lemmas.FloerApplications.Signs.Slide.Windows
import Canon.Lemmas.FloerTheory.HFInvariance.Finger.Proofs.ThinBands
import Canon.Lemmas.FloerAnalysis.CLS.DomainJump
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.HS.TranslateGenerators
import Canon.Lemmas.FloerAnalysis.HS.TranslateSigns

/-!
# Fixed points beside a finger tell the generators apart

At each crossing of the circles with the cores of bands at a tangency, the tangency aside, take
four points in the quarters, and thin the bands off windows through them.  A class of discs
between generators of a small finger whose domain vanishes at these finitely many points has no
jump at the ends of the windows, so its two ends have the same crossing in each window.  So they
are equal when both avoid one of the two crossings born at the tangency.  This replaces
admissibility of the diagram where only the loops of one `Spinᶜ` structure are controlled
(Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Section 7.3).

## Main results

* `FloerTheory.Finger.exists_thin_bands_separating`: the bands and the points.
-/

open Set Function Filter Topology Metric Complex HeegaardFloer HeegaardFloer.CurveFamily
open Manifold3 FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy FloerAnalysis.CornerChart
open FarFloer.Signs (IsTangencyAt bandGraph)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.Finger

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {d : ℕ} {K : Set S} {G : Fin d → ℝ × ℝ → S} {a b : Fin d → Circle → S} {A : ℝ} {i₀ : Fin d}
  {u₀ ρ : ℝ} {q : ℝ → ℝ}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- Two members of a pair that avoid the same member are equal. -/
private theorem eq_of_mem_pair {x x' u v z : S} (hu : u ∈ ({x, x'} : Set S))
    (hv : v ∈ ({x, x'} : Set S)) (hz : z ∈ ({x, x'} : Set S)) (h₁ : u ≠ z) (h₂ : v ≠ z) :
    u = v := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hz with rfl | rfl <;> simp_all

omit [RiemannSurface S] in
/-- Let the crossings of `a` with `Y` be a point near the centre of each straightening or in a set
apart from them.  An end near a centre and one with the same count in its window are equal. -/
private theorem apply_eq_of_windowCount {Y : Fin d → Circle → S} {X M : Set S} {N : S → Set S}
    {ci : S → Fin d} {θ r : S → ℝ} {Ψ : S → OpenPartialHomeomorph S ℂ} {B : Set S} {T : S → S}
    {n : ℕ∞} (ha : IsCurveFamily a) (hNd : X.PairwiseDisjoint N) (hr : ∀ p ∈ X, 0 < r p)
    (hr1 : ∀ p ∈ X, r p < 1) (hΨ : ∀ p ∈ X, IsStraightening n p (Ψ p))
    (hΨN : ∀ p ∈ X, (Ψ p).source ⊆ N p)
    (hΨa : ∀ p ∈ X, ∀ x : ℝ, |x| < 1 → (Ψ p).symm x = a (ci p) (Circle.exp (θ p + r p * x)))
    (hax : ∀ p ∈ X, ∀ x ∈ (Ψ p).source,
      (x ∈ circleSet a ↔ (Ψ p x).im = 0) ∧ (x ∈ B ↔ (Ψ p x).re = 0))
    (hT : ∀ p ∈ X, T p ∈ (Ψ p).symm '' ball 0 (1 / 4))
    (hset : circleSet a ∩ circleSet Y ⊆ T '' X ∪ M) (hM : ∀ p ∈ X, Disjoint M (N p))
    (j : Fin d) (u v : ℝ) (hvY : a j (Circle.exp v) ∈ circleSet Y)
    (heq : ∀ p ∈ X, ci p = j → windowCount (θ p - r p / 2) (θ p + r p / 2) u =
      windowCount (θ p - r p / 2) (θ p + r p / 2) v)
    (hu : a j (Circle.exp u) ∈ T '' X) : a j (Circle.exp v) = a j (Circle.exp u) := by
  have hsrc : ∀ p ∈ X, ∀ ζ ∈ ball (0 : ℂ) 1, (Ψ p).symm ζ ∈ (Ψ p).source := fun p hp ζ hζ =>
    (Ψ p).map_target ((hΨ p hp).target_eq ▸ hζ)
  have hquarter : ball (0 : ℂ) (1 / 4) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  obtain ⟨p, hp, hTu⟩ := hu
  obtain ⟨ζ, hζ, hζu⟩ : a j (Circle.exp u) ∈ (Ψ p).symm '' ball 0 (1 / 4) := hTu ▸ hT p hp
  have him := (hax p hp _ (hsrc p hp ζ (hquarter hζ))).1.1
    (hζu ▸ mem_iUnion.2 ⟨j, mem_range_self _⟩)
  rw [(Ψ p).right_inv ((hΨ p hp).target_eq ▸ hquarter hζ)] at him
  obtain ⟨c₁, c₂⟩ := abs_lt.1 ((abs_re_le_norm ζ).trans_lt (mem_ball_zero_iff.1 hζ))
  have hu' : a (ci p) (Circle.exp (θ p + r p * ζ.re)) = a j (Circle.exp u) := by
    rw [← hΨa p hp _ (abs_lt.2 ⟨by linarith, by linarith⟩), ← hζu,
      show (ζ.re : ℂ) = ζ from Complex.ext rfl (by simp [him])]
  obtain rfl : ci p = j := by
    by_contra hne
    exact disjoint_left.1 (ha.disjoint hne) ⟨_, rfl⟩ ⟨_, hu'.symm⟩
  have hone : windowCount (θ p - r p / 2) (θ p + r p / 2) v = 1 := by
    rw [← heq p hp rfl, ← windowCount_eq_of_exp_eq (ha.injective _ hu')]
    exact windowCount_eq_one (by linarith [hr1 p hp, Real.two_le_pi])
      ⟨by nlinarith [hr p hp], by nlinarith [hr p hp]⟩
  obtain ⟨x, hx, hxv⟩ : ∃ x ∈ Icc (θ p - r p / 2) (θ p + r p / 2),
      Circle.exp x = Circle.exp v := by
    by_contra hnone
    push Not at hnone
    have := (windowCount_eq_zero_of_forall (by linarith [hr p hp]) hnone).1
    omega
  have hx' : |(x - θ p) / r p| < 1 := by
    rw [abs_lt, lt_div_iff₀ (hr p hp), div_lt_iff₀ (hr p hp)]
    constructor <;> linarith [hx.1, hx.2, hr p hp]
  have hvN : a (ci p) (Circle.exp v) ∈ N p := by
    have h := hΨa p hp _ hx'
    rw [mul_div_cancel₀ _ (hr p hp).ne', add_sub_cancel, hxv] at h
    exact h ▸ hΨN p hp (hsrc p hp _ (by rwa [mem_ball_zero_iff, norm_real]))
  rcases hset ⟨mem_iUnion.2 ⟨_, mem_range_self _⟩, hvY⟩ with ⟨p', hp', hv⟩ | hv
  · obtain ⟨η, hη, hηv⟩ := hT p' hp'
    obtain rfl := hNd.eq hp hp' (not_disjoint_iff.2
      ⟨_, hvN, hv ▸ hηv ▸ hΨN p' hp' (hsrc p' hp' η (hquarter hη))⟩)
    exact hv.symm.trans hTu
  · exact absurd hvN (disjoint_left.1 (hM p hp) hv)

/-- **Thin bands with points that tell generators apart.**  For small positive `k` and `Y` the
graphs of `k` in the thinned bands, two generators of `(a, Y)` that avoid one of the two new
crossings are equal when some class from one to the other has a domain that vanishes at `P`. -/
theorem exists_thin_bands_separating (hG : IsBandFamily K G)
    (W : IsTangencyAt G (fun _ u => A * Real.sin u) (fun j => a j ∘ Circle.exp) i₀ u₀ q ρ)
    (ha : IsCurveFamily a)
    (hsm : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hb : IsCurveFamily b) (hGb : ∀ i u, b i (Circle.exp u) = G i (u, 0)) :
    ∃ τ ∈ Ioc (0 : ℝ) 1, ∃ (G' : Fin d → ℝ × ℝ → S) (q' : ℝ → ℝ) (P : Set S),
      P.Finite ∧ P ⊆ univ \ (circleSet a ∪ circleSet b) ∧ IsBandFamily (K ∪ P) G' ∧
      IsTangencyAt G' (fun _ u => A * Real.sin u) (fun j => a j ∘ Circle.exp) i₀ u₀ q' ρ ∧
      (∀ i u y, G' i (u, y) = G i (u, τ * y)) ∧
      (∀ v : ℝ × ℝ, bandCurve G' v = bandCurve G (τ • v)) ∧
      ∀ᶠ k in 𝓝[>] (0 : ℝ), ∀ Y : Fin d → Circle → S, IsCurveFamily Y →
        (∀ i, range (Y i) = range (bandGraph G' (fun _ u => A * Real.sin u) k i)) →
        ∀ ua ∈ Ioo (u₀ - ρ) u₀, ∀ ub ∈ Ioo u₀ (u₀ + ρ),
        q' ua = k * (A * Real.sin ua) → q' ub = k * (A * Real.sin ub) →
        (∀ u ∈ Ioo ua ub, q' u ≠ k * (A * Real.sin u)) →
        ∀ y y' : SymmetricProductSpace S d, y ∈ torus (range ∘ a) ∩ torus (range ∘ Y) →
          y' ∈ torus (range ∘ a) ∩ torus (range ∘ Y) →
          ∀ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ Y)) y y') (g : S → ℤ),
          IsDomain (range ∘ a) (range ∘ Y) φ g → (∀ v ∈ P, g v = 0) →
          ∀ z ∈ ({G' i₀ (ua, q' ua), G' i₀ (ub, q' ub)} : Set S),
            z ∉ SymmetricProductSpace.points y → z ∉ SymmetricProductSpace.points y' →
            y = y' := by
  classical
  have : Nonempty (Fin d) := ⟨i₀⟩
  have : Nonempty S := ⟨G i₀ (u₀, 0)⟩
  set B := circleSet b with hB
  set p₀ := G i₀ (u₀, 0)
  have hclosed : ∀ {e : Fin d → Circle → S}, IsCurveFamily e → IsClosed (circleSet e) :=
    fun he => isClosed_iUnion_of_finite fun k => (isCompact_range (he.continuous k)).isClosed
  have hα := FarFloer.Signs.isCircleSystem_curve ha hsm
  have hp₀A : p₀ ∈ circleSet a := by
    have hρ := W.radius_pos
    obtain ⟨j, σ, hσ⟩ := (W.square u₀ 0 (by simp [hρ.le]) (by simp [hρ.le])).2
      W.apply_eq_zero.symm
    exact mem_iUnion.2 ⟨j, _, hσ⟩
  -- the crossings with the cores and their windows
  have hfin : (circleSet a ∩ B).Finite := by
    have := (W.exists_crossings hG hα (U := fun _ => univ) fun _ => univ_mem).1
    rwa [FarFloer.Signs.iUnion_range_comp_exp, FarFloer.Signs.iUnion_range_core hGb] at this
  set X := (circleSet a ∩ B) \ {p₀}
  have hXfin : X.Finite := hfin.subset sdiff_subset
  obtain ⟨N, hN, hNd⟩ := (hfin.insert p₀).t2_separation
  have hstr : ∀ p ∈ X, ∃ (j : Fin d) (θ r : ℝ) (Ψ : OpenPartialHomeomorph S ℂ), 0 < r ∧ r < 1 ∧
      IsStraightening 2 p Ψ ∧ Ψ.source ⊆ N p ∧
      (∀ x : ℝ, |x| < 1 → Ψ.symm x = a j (Circle.exp (θ + r * x))) ∧
      ∀ x ∈ Ψ.source, (x ∈ circleSet a ↔ (Ψ x).im = 0) ∧ (x ∈ B ↔ (Ψ x).re = 0) := by
    rintro p ⟨⟨hpa, hpb⟩, hp⟩
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 hpa
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hpb
    obtain ⟨v, rfl⟩ := Circle.exp_surjective t
    rw [hGb] at hs hp ⊢
    obtain ⟨r, σ, Ψ, hr, hr1, -, hΨ, hΨN, hΨa, -, hax⟩ := FarFloer.Signs.exists_straightening_core
      ha hsm hb hG.isBand hGb hs (W.transverse i j θ v hs hp) ((hN _).2.mem_nhds (hN _).1)
    exact ⟨j, θ, r, Ψ, hr, hr1, hΨ, hΨN, hΨa, hax⟩
  have : Nonempty (OpenPartialHomeomorph S ℂ) := ⟨chartAt ℂ p₀⟩
  choose! ci θ r Ψ hr hr1 hΨ hΨN hΨa hax using hstr
  obtain ⟨L, hLc, hLB, -, hmid, -, hends, hpass⟩ :=
    FarFloer.Signs.exists_windows_of_straightenings (n := 2) (by simp) ha (hclosed hb) hXfin
      (hNd.subset fun p hp => Or.inr hp.1) (fun p hp => ⟨hr p hp, hr1 p hp⟩) hΨ hΨN hΨa hax
  set mid : S → ZMod 4 → S := fun p j => (Ψ p).symm ((1 + I) / 2 * I ^ j.val)
  set P := ⋃ p ∈ X, range (mid p)
  have hPL : P ⊆ L := iUnion₂_subset fun p hp => range_subset_iff.2 (hmid p hp)
  obtain ⟨τ, hτ, G', q', hG', W', hscale, hwave⟩ := exists_thin_bands hG W hLc.isClosed
    fun i u hu => disjoint_left.1 hLB hu (mem_iUnion.2 ⟨i, _, hGb i u⟩)
  have hGb' : ∀ i u, b i (Circle.exp u) = G' i (u, 0) := fun i u => by
    rw [hscale, mul_zero, hGb]
  have hp₀' : G' i₀ (u₀, 0) = p₀ := by rw [hscale, mul_zero]
  refine ⟨τ, hτ, G', q', P, hXfin.biUnion fun p _ => finite_range _, ?_,
    ⟨hG'.isBand, hG'.eq_of_apply_eq, fun i p hp h => hG'.notMem i p hp (h.imp id (@hPL _))⟩,
    W', hscale, hwave, ?_⟩
  · refine iUnion₂_subset fun p hp => range_subset_iff.2 fun j => ?_
    obtain ⟨x₁, hx₁, y₁, hy₁, he⟩ := middle_re_im j
    have hzt : (1 + I) / 2 * I ^ j.val ∈ (Ψ p).target := by
      rw [(hΨ p hp).target_eq, mem_ball_zero_iff]
      exact ((mem_sector_iff j _).1 (middle_mem_sector j)).1
    obtain ⟨h₁, h₂⟩ := hax p hp _ ((Ψ p).map_target hzt)
    rw [(Ψ p).right_inv hzt] at h₁ h₂
    refine ⟨mem_univ _, fun hm => hm.elim (fun hm => ?_) fun hm => ?_⟩
    · have := h₁.1 hm
      rw [he] at this
      rcases hy₁ with rfl | rfl <;> simp at this
    · have := h₂.1 hm
      rw [he] at this
      rcases hx₁ with rfl | rfl <;> simp at this
  -- the crossings of a small finger
  set U : S → Set S := fun x =>
    if x = p₀ then N p₀ else if x ∈ X then (Ψ x).symm '' ball 0 (1 / 4) else univ
  have hU : ∀ x, U x ∈ 𝓝 x := fun x => by
    simp only [U]
    split_ifs with h₁ h₂
    · exact h₁ ▸ (hN p₀).2.mem_nhds (hN p₀).1
    · refine ((Ψ x).isOpen_image_symm_of_subset_target isOpen_ball ?_).mem_nhds ⟨0, by simp, ?_⟩
      · rw [(hΨ x h₂).target_eq]
        exact ball_subset_ball (by norm_num)
      · rw [← (hΨ x h₂).map_self, (Ψ x).left_inv (hΨ x h₂).mem_source]
    · exact univ_mem
  have hcr := (W'.exists_crossings hG' hα hU).2
  simp only [FarFloer.Signs.iUnion_range_core hGb', hp₀',
    fun j => Circle.exp_surjective.range_comp (a j)] at hcr
  have hsmall : ∀ᶠ k in 𝓝 (0 : ℝ), |k * A| < 1 :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_lt_const one_pos
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hcr, nhdsWithin_le_nhds hsmall]
    with k (hk : (0 : ℝ) < k) hc hkA Y hY hYe ua hua ub hub hqa hqb hno y y' hy hy' φ g hg hgP
      z hz hzy hzy'
  obtain ⟨-, -, T, -, hT, -, hTp⟩ := hc hk.ne'
  obtain ⟨ua', hua', ub', hub', hqa', hqb', hno', -, hset, -, hnew⟩ := hTp hk
  -- the two new crossings are those at `ua` and `ub`
  obtain rfl : ua' = ua := le_antisymm
    (not_lt.1 fun h => hno ua' ⟨h, hua'.2.trans hub.1⟩ hqa')
    (not_lt.1 fun h => hno' ua ⟨h, hua.2.trans hub'.1⟩ hqa)
  obtain rfl : ub' = ub := le_antisymm
    (not_lt.1 fun h => hno' ub ⟨hua'.2.trans hub.1, h⟩ hqb)
    (not_lt.1 fun h => hno ub' ⟨hua.2.trans hub'.1, h⟩ hqb')
  set pair : Set S := {G' i₀ (ua', q' ua'), G' i₀ (ub', q' ub')}
  rw [show (⋃ i, range (bandGraph G' (fun _ u => A * Real.sin u) k i)) = circleSet Y from
    iUnion_congr fun i => (hYe i).symm] at hset
  have hYL : Disjoint L (circleSet Y) := disjoint_left.2 fun x hxL hxY => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hxY
    rw [hYe] at hi
    obtain ⟨u, rfl⟩ := hi
    refine hG'.notMem i (u, _) ?_ (Or.inr hxL)
    rw [← mul_assoc, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one u)).trans_lt hkA
  obtain ⟨s, t, -, -, hs, ht, -, -, hjump, -⟩ := exists_boundary_jumps ha hY hg
  have hj : ∀ {j θ'}, a j (Circle.exp θ') ∈ L → HasJump g (a j) θ' (crossCount θ' (s j) (t j)) :=
    fun {j θ'} hL => hjump j θ' fun i h =>
      disjoint_left.1 hYL hL (mem_iUnion.2 ⟨i, h⟩)
  have hconst : ∀ u ∈ (univ \ (circleSet a ∪ B)) \ circleSet Y,
      ∀ v ∈ connectedComponentIn ((univ \ (circleSet a ∪ B)) \ circleSet Y) u, g v = g u := by
    have hsub : (univ \ (circleSet a ∪ B)) \ circleSet Y ⊆ offCurves (range ∘ a) (range ∘ Y) :=
      fun u hu h => h.elim (fun h => hu.1.2 (Or.inl h)) hu.2
    exact fun u hu v hv => hg.eq_of_mem_connectedComponentIn
      (fun i => (isCompact_range (ha.continuous i)).isClosed)
      (fun i => (isCompact_range (hY.continuous i)).isClosed) (hsub hu)
      (connectedComponentIn_mono _ hsub hv)
  -- the ends of a class without values at the points agree in each window
  have hwc : ∀ p ∈ X, windowCount (θ p - r p / 2) (θ p + r p / 2) (s (ci p)) =
      windowCount (θ p - r p / 2) (θ p + r p / 2) (t (ci p)) := fun p hp => by
    obtain ⟨h₁, h₂⟩ := hpass _ (hclosed hY) hYL.symm g hconst p hp _ _
      (hj (hends p hp).2) (hj (hends p hp).1)
    have hz0 : ∀ j, g (mid p j) = 0 := fun j => hgP _ (mem_iUnion₂.2 ⟨p, hp, j, rfl⟩)
    simp only [mid] at hz0
    rw [hz0, hz0, sub_self] at h₁ h₂
    rw [← sub_eq_zero, ← crossCount_sub_crossCount, ← h₁, ← h₂, sub_self]
  have hUp : ∀ p ∈ X, U p = (Ψ p).symm '' ball 0 (1 / 4) := fun p hp => by
    simp only [U, if_neg (show p ≠ p₀ from hp.2), if_pos hp]
  have key := apply_eq_of_windowCount ha (hNd.subset fun p hp => Or.inr hp.1) hr hr1 hΨ hΨN hΨa hax
    (fun p hp => hUp p hp ▸ (hT p hp).1) hset.subset fun p hp => disjoint_left.2 fun x hx hxN =>
      hp.2 (hNd.eq (Or.inr hp.1) (mem_insert _ _)
        (not_disjoint_iff.2 ⟨x, hxN, by simpa [U] using (hnew x hx).1⟩))
  -- the generators, circle by circle
  have hpts : ∀ {w : SymmetricProductSpace S d} {e : Fin d → ℝ},
      SymmetricProductSpace.mk (fun j => a j (Circle.exp (e j))) = w →
      ∀ j, a j (Circle.exp (e j)) ∈ SymmetricProductSpace.points w := fun {w e} he j => by
    rw [← he, SymmetricProductSpace.points_mk]
    exact Multiset.mem_coe.2 (List.mem_ofFn.2 ⟨j, rfl⟩)
  rw [← hs, ← ht]
  refine congrArg _ (funext fun j => ?_)
  have hsY : a j (Circle.exp (s j)) ∈ circleSet Y :=
    FloerAnalysis.HS.mem_iUnion_of_mk_mem (p := fun j => a j (Circle.exp (s j))) (hs.symm ▸ hy.2) j
  have htY : a j (Circle.exp (t j)) ∈ circleSet Y :=
    FloerAnalysis.HS.mem_iUnion_of_mk_mem (p := fun j => a j (Circle.exp (t j))) (ht.symm ▸ hy'.2) j
  rcases hset.subset ⟨mem_iUnion.2 ⟨j, mem_range_self _⟩, hsY⟩ with hu | hu
  · exact (key j (s j) (t j) htY (fun p hp e => e ▸ hwc p hp) hu).symm
  rcases hset.subset ⟨mem_iUnion.2 ⟨j, mem_range_self _⟩, htY⟩ with hv | hv
  · exact key j (t j) (s j) hsY (fun p hp e => (e ▸ hwc p hp).symm) hv
  have h₁ : a j (Circle.exp (s j)) ≠ z := fun e => hzy (e ▸ hpts hs j)
  have h₂ : a j (Circle.exp (t j)) ≠ z := fun e => hzy' (e ▸ hpts ht j)
  exact eq_of_mem_pair hu hv hz h₁ h₂

end FloerTheory.Finger

end
