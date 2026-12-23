/-
The Killing–Hopf theorem for hyperbolic 3-manifolds.
-/
import Canon.Lemmas.Hyperbolic.AffineMatrix
import Canon.Lemmas.Hyperbolic.BallGeometry
import Canon.Lemmas.Hyperbolic.IsometryExtension
import Canon.Lemmas.Hyperbolic.ConeModel
import Canon.Hyperbolic.Manifold

/-!
# Complete spaces locally isometric to hyperbolic 3-space

Let `Y` be a complete connected metric space in which every point is the centre of a ball that is
isometric to a ball of hyperbolic 3-space `H³` (`Hyperbolic.ConeModel.HasSmoothChart`).  This file
proves the Killing–Hopf theorem for such spaces: `Y` is the orbit space of `H³` by a group of
isometries that acts freely and properly discontinuously, and the projection `H³ → Y` is a local
isometry (`Hyperbolic.KillingHopf.exists_completeStructure_of_hasSmoothChart`).

The projection is the developing map, which is built by continuation along the balls about a base
point:

* `LocIsoOn.eqOn`: two local isometries on a connected set that agree near a point agree;
* `exists_isoOnBall_of_chart`: a local isometry near a point of the domain of a chart extends to
  the inverse of the chart, up to an isometry of `H³`;
* `exists_isoOnBall_of_dist_eq`: a local isometry on a ball extends across every point of the
  bounding sphere, where it has a limit along the radius because `Y` is complete;
* `exists_locIsoOn_extension`: a local isometry on a ball extends to a ball of larger radius,
  because the sphere is compact;
* `exists_locIsoOn_univ`: the inverse of a chart extends to a local isometry on all of `H³`.

The local isometry is then surjective (`surjective_of_locIsoOn_univ`), its deck transformations
(`deckGroup`) act freely (`eq_one_of_mem_deckGroup`), transitively on the fibres
(`exists_mem_deckGroup_apply_eq`) and properly discontinuously (`finite_deckGroup_closedBall`).
-/

open Metric Set Filter Topology

noncomputable section

namespace Hyperbolic

namespace KillingHopf

variable {Y : Type*} [MetricSpace Y]

/-- The map `φ` from hyperbolic space preserves the distances between the points of the ball of
radius `r` about `p` and maps this ball onto the ball of radius `r` about `φ p`. -/
def IsoOnBall (φ : UpperHalfSpace → Y) (p : UpperHalfSpace) (r : ℝ) : Prop :=
  (∀ a ∈ ball p r, ∀ b ∈ ball p r, dist (φ a) (φ b) = dist a b) ∧ φ '' ball p r = ball (φ p) r

/-- The map `φ` is a local isometry at the points of `U`. -/
def LocIsoOn (φ : UpperHalfSpace → Y) (U : Set UpperHalfSpace) : Prop :=
  ∀ p ∈ U, ∃ r : ℝ, 0 < r ∧ IsoOnBall φ p r

/-- A ball inside a ball that is mapped isometrically onto a ball is mapped isometrically onto a
ball. -/
theorem IsoOnBall.mono {φ : UpperHalfSpace → Y} {p p' : UpperHalfSpace} {r r' : ℝ}
    (h : IsoOnBall φ p r) (hr' : 0 < r') (hle : dist p' p + r' ≤ r) : IsoOnBall φ p' r' := by
  have hsub : ball p' r' ⊆ ball p r := fun a ha => by
    have := dist_triangle a p' p
    rw [mem_ball] at ha ⊢
    linarith
  have hp' : p' ∈ ball p' r' := mem_ball_self hr'
  refine ⟨fun a ha b hb => h.1 a (hsub ha) b (hsub hb), ?_⟩
  ext y
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [mem_ball, h.1 a (hsub ha) p' (hsub hp')]
    exact ha
  · intro hy
    have hy' : y ∈ ball (φ p) r := by
      have h1 := dist_triangle y (φ p') (φ p)
      have h2 : p ∈ ball p r :=
        mem_ball_self (lt_of_lt_of_le (by linarith [dist_nonneg (x := p') (y := p)]) hle)
      rw [h.1 p' (hsub hp') p h2] at h1
      rw [mem_ball] at hy ⊢
      linarith
    rw [← h.2] at hy'
    obtain ⟨a, ha, rfl⟩ := hy'
    refine ⟨a, ?_, rfl⟩
    rw [mem_ball] at hy ⊢
    rwa [h.1 a ha p' (hsub hp')] at hy

/-- A map that agrees on a ball with a map that maps this ball isometrically onto a ball does
so too. -/
theorem IsoOnBall.congr {φ φ' : UpperHalfSpace → Y} {p : UpperHalfSpace} {r : ℝ}
    (h : IsoOnBall φ p r) (hr : 0 < r) (he : ∀ x ∈ ball p r, φ' x = φ x) : IsoOnBall φ' p r := by
  refine ⟨fun a ha b hb => by rw [he a ha, he b hb, h.1 a ha b hb], ?_⟩
  rw [he p (mem_ball_self hr), ← h.2]
  exact image_congr he

/-- A local isometry at the points of a set is one at the points of every subset. -/
theorem LocIsoOn.mono {φ : UpperHalfSpace → Y} {U V : Set UpperHalfSpace} (h : LocIsoOn φ U)
    (hVU : V ⊆ U) : LocIsoOn φ V := fun p hp => h p (hVU hp)

/-- A map that agrees near each point of an open set with a local isometry is a local isometry
there. -/
theorem LocIsoOn.congr {φ φ' : UpperHalfSpace → Y} {U : Set UpperHalfSpace} (h : LocIsoOn φ U)
    (hU : IsOpen U) (he : ∀ x ∈ U, φ' x = φ x) : LocIsoOn φ' U := by
  intro p hp
  obtain ⟨r, hr, hiso⟩ := h p hp
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hU p hp
  have hm : 0 < min r δ := lt_min hr hδ
  refine ⟨min r δ, hm, ?_⟩
  refine (hiso.mono hm (by rw [dist_self, zero_add]; exact min_le_left _ _)).congr hm
    fun x hx => he x (hsub (ball_subset_ball (min_le_right _ _) hx))

/-- The points of a ball that is mapped isometrically onto a ball are points of local isometry. -/
theorem IsoOnBall.locIsoOn {φ : UpperHalfSpace → Y} {p : UpperHalfSpace} {r : ℝ}
    (h : IsoOnBall φ p r) : LocIsoOn φ (ball p r) := fun q hq =>
  ⟨r - dist q p, sub_pos.2 hq, h.mono (sub_pos.2 hq) (by linarith)⟩

/-- Unique continuation: two local isometries on a connected set that agree near one of its
points agree on the set. -/
theorem LocIsoOn.eqOn {φ φ' : UpperHalfSpace → Y} {U : Set UpperHalfSpace}
    (hU : IsPreconnected U) (hφ : LocIsoOn φ U) (hφ' : LocIsoOn φ' U) {p₁ : UpperHalfSpace}
    (hp₁ : p₁ ∈ U) (h : ∀ᶠ x in 𝓝 p₁, φ x = φ' x) : EqOn φ φ' U := by
  have hsub : U ⊆ {p | ∀ᶠ x in 𝓝 p, φ x = φ' x} := by
    refine hU.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds ⟨p₁, hp₁, h⟩ ?_
    rintro p ⟨hpc, hpU⟩
    obtain ⟨r, hr, hiso⟩ := hφ p hpU
    obtain ⟨r', hr', hiso'⟩ := hφ' p hpU
    set δ := min r r' with hδdef
    have hδ : 0 < δ := lt_min hr hr'
    have h1 : IsoOnBall φ p δ := hiso.mono hδ (by rw [dist_self, zero_add]; exact min_le_left _ _)
    have h2 : IsoOnBall φ' p δ :=
      hiso'.mono hδ (by rw [dist_self, zero_add]; exact min_le_right _ _)
    have hpδ : p ∈ ball p δ := mem_ball_self hδ
    -- the two maps agree at `p`
    have hpp : φ p = φ' p := by
      refine eq_of_forall_dist_le fun η hη => ?_
      obtain ⟨p', hp'E, hp'⟩ :=
        Metric.mem_closure_iff.1 hpc (min δ (η / 2)) (lt_min hδ (by positivity))
      have hp'δ : p' ∈ ball p δ := by
        rw [mem_ball, dist_comm]
        exact lt_of_lt_of_le hp' (min_le_left _ _)
      have e : φ p' = φ' p' := hp'E.self_of_nhds
      calc dist (φ p) (φ' p) ≤ dist (φ p) (φ p') + dist (φ p') (φ' p) := dist_triangle _ _ _
        _ = dist p p' + dist p' p := by rw [h1.1 p hpδ p' hp'δ, e, h2.1 p' hp'δ p hpδ]
        _ ≤ η := by
          have := lt_of_lt_of_le hp' (min_le_right _ _)
          rw [dist_comm p' p]
          linarith
    -- an open set in the ball on which the two maps agree
    obtain ⟨p', hp'E, hp'⟩ := Metric.mem_closure_iff.1 hpc δ hδ
    obtain ⟨V, hV, hVo, hp'V⟩ := _root_.eventually_nhds_iff.1 hp'E
    have hp'δ : p' ∈ ball p δ := by rwa [mem_ball, dist_comm]
    have hWo : IsOpen (V ∩ ball p δ) := hVo.inter isOpen_ball
    have hWne : (V ∩ ball p δ).Nonempty := ⟨p', hp'V, hp'δ⟩
    refine _root_.eventually_nhds_iff.2 ⟨ball p δ, fun x hx => ?_, isOpen_ball, hpδ⟩
    have hx' : φ' x ∈ φ '' ball p δ := by
      rw [h1.2, hpp, ← h2.2]
      exact mem_image_of_mem _ hx
    obtain ⟨x'', hx'', hxeq⟩ := hx'
    have : x'' = x := eq_of_forall_dist_eq hWo hWne fun u hu => by
      rw [← h1.1 x'' hx'' u hu.2, hxeq, hV u hu.1, h2.1 x hx u hu.2]
    rw [← hxeq, this]
  exact fun x hx => (hsub hx).self_of_nhds

/-- A local isometry is continuous at the points of local isometry. -/
theorem IsoOnBall.continuousAt {φ : UpperHalfSpace → Y} {p : UpperHalfSpace} {r : ℝ}
    (h : IsoOnBall φ p r) (hr : 0 < r) : ContinuousAt φ p := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min r ε, lt_min hr hε, fun x hx => ?_⟩
  rw [h.1 x (lt_of_lt_of_le hx (min_le_left _ _)) p (mem_ball_self hr)]
  exact lt_of_lt_of_le hx (min_le_right _ _)

/-- Transfer of a chart: let `φ` map a ball about `p` isometrically into the domain of a chart
`f` of `Y`, a ball of radius `ε` about `y`.  Then the inverse of the chart, after an isometry of
hyperbolic space, is a map `φ'` that agrees with `φ` near `p` and maps the ball of radius `ε`
about a point `c` isometrically onto the domain of the chart. -/
theorem exists_isoOnBall_of_chart {φ : UpperHalfSpace → Y} {p : UpperHalfSpace} {δ : ℝ}
    (hδ : 0 < δ) (hφ : IsoOnBall φ p δ) {y : Y} {ε : ℝ} {f : Y → UpperHalfSpace}
    (hf : ∀ a ∈ ball y ε, ∀ b ∈ ball y ε, dist (f a) (f b) = dist a b)
    (hfim : f '' ball y ε = ball (f y) ε) (hy : φ p ∈ ball y ε) :
    ∃ (c : UpperHalfSpace) (φ' : UpperHalfSpace → Y), IsoOnBall φ' c ε ∧ φ' c = y ∧
      dist c p = dist y (φ p) ∧ ∀ᶠ x in 𝓝 p, φ' x = φ x := by
  classical
  have hε : 0 < ε := lt_of_le_of_lt dist_nonneg hy
  have hyy : y ∈ ball y ε := mem_ball_self hε
  set δ' := min δ (ε - dist (φ p) y) with hδ'def
  have hδ' : 0 < δ' := lt_min hδ (sub_pos.2 hy)
  have hsub : ball p δ' ⊆ ball p δ := ball_subset_ball (min_le_left _ _)
  have hpδ : p ∈ ball p δ := mem_ball_self hδ
  have hmem : ∀ x ∈ ball p δ', φ x ∈ ball y ε := fun x hx => by
    have h1 := dist_triangle (φ x) (φ p) y
    rw [hφ.1 x (hsub hx) p hpδ] at h1
    have h2 : dist x p < ε - dist (φ p) y := lt_of_lt_of_le hx (min_le_right _ _)
    rw [mem_ball]
    linarith
  obtain ⟨g, hg'⟩ := UpperHalfSpace.exists_isometryEquiv_eqOn isOpen_ball
    ⟨p, mem_ball_self hδ'⟩ (φ := fun x => f (φ x)) fun a ha b hb => by
      show dist (f (φ a)) (f (φ b)) = dist a b
      rw [hf _ (hmem a ha) _ (hmem b hb), hφ.1 a (hsub ha) b (hsub hb)]
  have hg : ∀ a ∈ ball p δ', g a = f (φ a) := fun a ha => (hg' a ha).symm
  -- the inverse of the chart
  have hinv : ∀ b ∈ ball (f y) ε, ∃ a ∈ ball y ε, f a = b := fun b hb => by
    rw [← hfim] at hb
    exact hb
  obtain ⟨finv, hfinv⟩ : ∃ finv : UpperHalfSpace → Y, ∀ b ∈ ball (f y) ε,
      finv b ∈ ball y ε ∧ f (finv b) = b :=
    ⟨fun b => if hb : b ∈ ball (f y) ε then (hinv b hb).choose else y, fun b hb => by
      simp only [dif_pos hb]
      exact (hinv b hb).choose_spec⟩
  have hfmem : ∀ a ∈ ball y ε, f a ∈ ball (f y) ε := fun a ha => by
    rw [← hfim]
    exact mem_image_of_mem f ha
  have hfinvf : ∀ a ∈ ball y ε, finv (f a) = a := fun a ha => by
    obtain ⟨h1, h2⟩ := hfinv (f a) (hfmem a ha)
    have h3 := hf _ h1 _ ha
    rw [h2, dist_self] at h3
    exact dist_eq_zero.1 h3.symm
  have hgmem : ∀ a ∈ ball (g⁻¹ (f y)) ε, g a ∈ ball (f y) ε := fun a ha => by
    rw [mem_ball] at ha ⊢
    rwa [← g.dist_eq, IsometryEquiv.apply_inv_self] at ha
  have hc : finv (g (g⁻¹ (f y))) = y := by
    rw [IsometryEquiv.apply_inv_self]
    exact hfinvf y hyy
  have hpδ' : p ∈ ball p δ' := mem_ball_self hδ'
  refine ⟨g⁻¹ (f y), fun x => finv (g x), ⟨fun a ha b hb => ?_, ?_⟩, hc, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hfinv _ (hgmem a ha)
    obtain ⟨h3, h4⟩ := hfinv _ (hgmem b hb)
    rw [← hf _ h1 _ h3, h2, h4, g.dist_eq]
  · show (fun x => finv (g x)) '' ball (g⁻¹ (f y)) ε = ball (finv (g (g⁻¹ (f y)))) ε
    rw [hc]
    ext b
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (hfinv _ (hgmem a ha)).1
    · intro hb
      refine ⟨g⁻¹ (f b), ?_, ?_⟩
      · rw [mem_ball, IsometryEquiv.dist_eq]
        exact hfmem b hb
      · show finv (g (g⁻¹ (f b))) = b
        rw [IsometryEquiv.apply_inv_self]
        exact hfinvf b hb
  · rw [← g.dist_eq, IsometryEquiv.apply_inv_self, hg p hpδ', hf _ hyy _ (hmem p hpδ')]
  · refine _root_.eventually_nhds_iff.2 ⟨ball p δ', fun x hx => ?_, isOpen_ball, hpδ'⟩
    show finv (g x) = φ x
    rw [hg x hx]
    exact hfinvf _ (hmem x hx)

/-- The points of a geodesic from the centre of a ball lie in the ball up to its radius. -/
theorem geodesic_mem_ball {p₀ : UpperHalfSpace} {R : ℝ} {γ : ℝ → UpperHalfSpace}
    (hγ : Isometry γ) (hγ0 : γ 0 = p₀) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < R) : γ t ∈ ball p₀ R := by
  rw [mem_ball, ← hγ0, hγ.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg ht0]
  exact ht

/-- A local isometry on a ball does not increase the distances along a geodesic from the centre of
the ball. -/
theorem dist_le_of_locIsoOn_geodesic {φ : UpperHalfSpace → Y} {p₀ : UpperHalfSpace} {R : ℝ}
    (hφ : LocIsoOn φ (ball p₀ R)) {γ : ℝ → UpperHalfSpace} (hγ : Isometry γ) (hγ0 : γ 0 = p₀)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < R) :
    dist (φ (γ s)) (φ (γ t)) ≤ t - s := by
  have hsub : Icc s t ⊆ {τ | dist (φ (γ s)) (φ (γ τ)) ≤ τ - s} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ (by simp) ?_
    · have hcont : ContinuousOn (fun τ => dist (φ (γ s)) (φ (γ τ))) (Icc s t) := by
        intro τ hτ
        obtain ⟨r, hr, hiso⟩ := hφ (γ τ)
          (geodesic_mem_ball hγ hγ0 (hs.trans hτ.1) (lt_of_le_of_lt hτ.2 ht))
        have h1 : ContinuousAt (fun τ => φ (γ τ)) τ :=
          ContinuousAt.comp (g := φ) (hiso.continuousAt hr) hγ.continuous.continuousAt
        have h2 : ContinuousAt (fun τ => dist (φ (γ s)) (φ (γ τ))) τ :=
          Filter.Tendsto.dist tendsto_const_nhds h1
        exact h2.continuousWithinAt
      have hg : ContinuousOn (fun τ : ℝ => τ - s) (Icc s t) :=
        (continuous_id.sub continuous_const).continuousOn
      have hcl := isClosed_Icc.isClosed_le hcont hg
      convert hcl using 1
      ext τ
      simp only [mem_inter_iff, Set.mem_ofPred_eq]
      tauto
    · rintro τ ⟨hτS, hτ⟩
      obtain ⟨r, hr, hiso⟩ := hφ (γ τ)
        (geodesic_mem_ball hγ hγ0 (hs.trans hτ.1) (lt_trans hτ.2 ht))
      refine mem_of_superset (Ioo_mem_nhdsGT (lt_add_of_pos_right τ hr)) fun τ' hτ' => ?_
      have h1 : γ τ' ∈ ball (γ τ) r := by
        rw [mem_ball, hγ.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.2 hτ'.1)]
        linarith [hτ'.2]
      have h2 := hiso.1 _ (mem_ball_self hr) _ h1
      rw [hγ.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hτ'.1)] at h2
      have h3 := dist_triangle (φ (γ s)) (φ (γ τ)) (φ (γ τ'))
      have h4 : dist (φ (γ s)) (φ (γ τ)) ≤ τ - s := hτS
      show dist (φ (γ s)) (φ (γ τ')) ≤ τ' - s
      linarith
  exact hsub ⟨hst, le_rfl⟩

/-- In a complete space, a local isometry on a ball has a limit along every geodesic from the
centre of the ball. -/
theorem exists_forall_dist_le_of_locIsoOn_geodesic [CompleteSpace Y] {φ : UpperHalfSpace → Y}
    {p₀ : UpperHalfSpace} {R : ℝ} (hR : 0 < R) (hφ : LocIsoOn φ (ball p₀ R))
    {γ : ℝ → UpperHalfSpace} (hγ : Isometry γ) (hγ0 : γ 0 = p₀) :
    ∃ y : Y, ∀ t : ℝ, 0 ≤ t → t < R → dist (φ (γ t)) y ≤ R - t := by
  set τ : ℕ → ℝ := fun n => R - R / (n + 1) with hτdef
  have hpos : ∀ n : ℕ, 0 < R / ((n : ℝ) + 1) := fun n => by positivity
  have hτ0 : ∀ n, 0 ≤ τ n := fun n => by
    have : R / ((n : ℝ) + 1) ≤ R := div_le_self hR.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    simp only [hτdef]
    linarith
  have hτR : ∀ n, τ n < R := fun n => by
    have := hpos n
    simp only [hτdef]
    linarith
  have hmono : ∀ n m : ℕ, n ≤ m → τ n ≤ τ m := fun n m hnm => by
    have : R / ((m : ℝ) + 1) ≤ R / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_left hR.le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)
    simp only [hτdef]
    linarith
  have hlim0 : Tendsto (fun n : ℕ => R / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul R
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [mul_one_div]
  have hτlim : Tendsto τ atTop (𝓝 R) := by
    have := hlim0.const_sub R
    rwa [sub_zero] at this
  have hcauchy : CauchySeq fun n => φ (γ (τ n)) := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => R / ((N : ℝ) + 1)) (fun n m N hn hm => ?_) hlim0
    have key : ∀ a b : ℕ, N ≤ a → a ≤ b → dist (φ (γ (τ a))) (φ (γ (τ b))) ≤ R / ((N : ℝ) + 1) := by
      intro a b hNa hab
      have h1 := dist_le_of_locIsoOn_geodesic hφ hγ hγ0 (hτ0 a) (hmono a b hab) (hτR b)
      have h2 := hmono N a hNa
      have h3 := hτR b
      simp only [hτdef] at h1 h2 h3 ⊢
      linarith
    rcases le_total n m with h | h
    · exact key n m hn h
    · rw [dist_comm]
      exact key m n hm h
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨y, fun t ht0 ht => ?_⟩
  refine le_of_tendsto (tendsto_const_nhds.dist hy) ?_
  filter_upwards [hτlim.eventually (lt_mem_nhds ht)] with n hn
  have h1 := dist_le_of_locIsoOn_geodesic hφ hγ hγ0 ht0 hn.le (hτR n)
  have h2 := hτR n
  linarith

/-- Extension across a boundary point: a local isometry `φ` on a ball of hyperbolic space into a
complete space with charts agrees near each point of the bounding sphere, inside the ball, with a
map that maps a ball about that point isometrically onto a ball. -/
theorem exists_isoOnBall_of_dist_eq [CompleteSpace Y]
    (hY : ∀ y : Y, ConeModel.HasSmoothChart Y y) {φ : UpperHalfSpace → Y} {p₀ : UpperHalfSpace}
    {R : ℝ} (hR : 0 < R) (hφ : LocIsoOn φ (ball p₀ R)) {q : UpperHalfSpace}
    (hq : dist p₀ q = R) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ φ' : UpperHalfSpace → Y, IsoOnBall φ' q ρ ∧
      ∀ x ∈ ball q ρ ∩ ball p₀ R, φ' x = φ x := by
  obtain ⟨γ, hγ, hγ0, hγq⟩ := UpperHalfSpace.exists_isometry_geodesic p₀ q
  rw [hq] at hγq
  obtain ⟨y, hy⟩ := exists_forall_dist_le_of_locIsoOn_geodesic hR hφ hγ hγ0
  obtain ⟨ε, hε, f, hf, hfim⟩ := hY y
  set t := max 0 (R - ε / 8) with htdef
  have ht0 : 0 ≤ t := le_max_left _ _
  have htR : t < R := max_lt hR (by linarith)
  have hRt : R - t ≤ ε / 8 := by
    have := le_max_right 0 (R - ε / 8)
    linarith
  have hmem : γ t ∈ ball p₀ R := geodesic_mem_ball hγ hγ0 ht0 htR
  obtain ⟨δ, hδ, hiso⟩ := hφ (γ t) hmem
  have hyt := hy t ht0 htR
  have hyt' : φ (γ t) ∈ ball y ε := by
    rw [mem_ball]
    linarith
  obtain ⟨c, φ', hφ', -, hdc, hev⟩ := exists_isoOnBall_of_chart hδ hiso hf hfim hyt'
  have hqt : dist q (γ t) = R - t := by
    rw [← hγq, hγ.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.2 htR)]
  have hcq : dist q c ≤ ε / 4 := by
    have h1 := dist_triangle q (γ t) c
    rw [dist_comm (γ t) c, hdc, dist_comm y, hqt] at h1
    linarith
  have hct : γ t ∈ ball c ε := by
    rw [mem_ball, dist_comm, hdc, dist_comm]
    linarith
  refine ⟨ε / 2, by positivity, φ', hφ'.mono (by positivity) (by linarith), ?_⟩
  have hW : IsPreconnected (ball c ε ∩ ball p₀ R) :=
    UpperHalfSpace.isPreconnected_ball_inter_ball c p₀ ε R
  have heq := LocIsoOn.eqOn hW (hφ'.locIsoOn.mono inter_subset_left) (hφ.mono inter_subset_right)
    (p₁ := γ t) ⟨hct, hmem⟩ hev
  rintro x ⟨hxq, hxR⟩
  refine heq ⟨?_, hxR⟩
  have h1 := dist_triangle x q c
  rw [mem_ball] at hxq ⊢
  linarith

/-- Every ball about a point of a sphere of positive radius meets the open ball that the sphere
bounds. -/
theorem exists_mem_ball_inter_ball {p₀ q : UpperHalfSpace} {R ρ : ℝ} (hR : 0 < R)
    (hq : dist p₀ q = R) (hρ : 0 < ρ) : (ball q ρ ∩ ball p₀ R).Nonempty := by
  obtain ⟨γ, hγ, hγ0, hγq⟩ := UpperHalfSpace.exists_isometry_geodesic p₀ q
  rw [hq] at hγq
  have ht0 : 0 ≤ max 0 (R - ρ / 2) := le_max_left _ _
  have htR : max 0 (R - ρ / 2) < R := max_lt hR (by linarith)
  refine ⟨γ (max 0 (R - ρ / 2)), ?_, geodesic_mem_ball hγ hγ0 ht0 htR⟩
  rw [mem_ball, ← hγq, hγ.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 htR)]
  have := le_max_right 0 (R - ρ / 2)
  linarith

/-- Extension to a larger ball: a local isometry on a ball of hyperbolic space into a complete
space with charts agrees on this ball with a local isometry on a ball of larger radius. -/
theorem exists_locIsoOn_extension [CompleteSpace Y]
    (hY : ∀ y : Y, ConeModel.HasSmoothChart Y y) {φ : UpperHalfSpace → Y} {p₀ : UpperHalfSpace}
    {R : ℝ} (hR : 0 < R) (hφ : LocIsoOn φ (ball p₀ R)) :
    ∃ η : ℝ, 0 < η ∧ ∃ φ' : UpperHalfSpace → Y, LocIsoOn φ' (ball p₀ (R + η)) ∧
      ∀ x ∈ ball p₀ R, φ' x = φ x := by
  classical
  have : Nonempty Y := ⟨φ p₀⟩
  choose! ρ hρ Φ hΦ hΦeq using fun (q : UpperHalfSpace) (hq : dist p₀ q = R) =>
    exists_isoOnBall_of_dist_eq hY hR hφ hq
  -- two of the local extensions agree where both are used
  have agree : ∀ q q' : UpperHalfSpace, dist p₀ q = R → dist p₀ q' = R → ρ q' ≤ ρ q →
      ∀ x ∈ ball q (ρ q / 4) ∩ ball q' (ρ q' / 4), Φ q x = Φ q' x := by
    intro q q' hq hq' hle x ⟨hxq, hxq'⟩
    have h1 := hρ q hq
    have h2 := hρ q' hq'
    rw [mem_ball] at hxq hxq'
    have hWq : ball q' (ρ q' / 4) ⊆ ball q (ρ q) := fun w hw => by
      have e1 := dist_triangle w q' q
      have e2 := dist_triangle q' x q
      rw [mem_ball] at hw ⊢
      rw [dist_comm q' x] at e2
      linarith
    have hWq' : ball q' (ρ q' / 4) ⊆ ball q' (ρ q') := ball_subset_ball (by linarith)
    obtain ⟨p₁, hp₁, hp₁R⟩ := exists_mem_ball_inter_ball hR hq' (show 0 < ρ q' / 4 by positivity)
    have hev : ∀ᶠ w in 𝓝 p₁, Φ q w = Φ q' w := by
      refine _root_.eventually_nhds_iff.2 ⟨ball q' (ρ q' / 4) ∩ ball p₀ R, fun w hw => ?_,
        isOpen_ball.inter isOpen_ball, hp₁, hp₁R⟩
      rw [hΦeq q hq w ⟨hWq hw.1, hw.2⟩, hΦeq q' hq' w ⟨hWq' hw.1, hw.2⟩]
    exact LocIsoOn.eqOn (UpperHalfSpace.isPreconnected_ball q' (ρ q' / 4))
      ((hΦ q hq).locIsoOn.mono hWq) ((hΦ q' hq').locIsoOn.mono hWq') hp₁ hev hxq'
  have agree' : ∀ q q' : UpperHalfSpace, dist p₀ q = R → dist p₀ q' = R →
      ∀ x ∈ ball q (ρ q / 4) ∩ ball q' (ρ q' / 4), Φ q x = Φ q' x := by
    intro q q' hq hq' x hx
    rcases le_total (ρ q') (ρ q) with h | h
    · exact agree q q' hq hq' h x hx
    · exact (agree q' q hq' hq h x ⟨hx.2, hx.1⟩).symm
  -- the glued map
  set φ' : UpperHalfSpace → Y := fun x =>
    if x ∈ ball p₀ R then φ x
    else if h : ∃ q, dist p₀ q = R ∧ x ∈ ball q (ρ q / 4) then Φ h.choose x else φ x with hφ'def
  have hφ'φ : ∀ x ∈ ball p₀ R, φ' x = φ x := fun x hx => by
    simp only [hφ'def, if_pos hx]
  have hφ'Φ : ∀ q : UpperHalfSpace, dist p₀ q = R → ∀ x ∈ ball q (ρ q / 4), φ' x = Φ q x := by
    intro q hq x hx
    by_cases hxR : x ∈ ball p₀ R
    · rw [hφ'φ x hxR, hΦeq q hq x ⟨ball_subset_ball (by linarith [hρ q hq]) hx, hxR⟩]
    · have h : ∃ q, dist p₀ q = R ∧ x ∈ ball q (ρ q / 4) := ⟨q, hq, hx⟩
      simp only [hφ'def, if_neg hxR, dif_pos h]
      exact agree' _ _ h.choose_spec.1 hq x ⟨h.choose_spec.2, hx⟩
  set U' : Set UpperHalfSpace := ball p₀ R ∪ ⋃ q ∈ {q | dist p₀ q = R}, ball q (ρ q / 4)
    with hU'def
  have hU'o : IsOpen U' := isOpen_ball.union (isOpen_biUnion fun q _ => isOpen_ball)
  have hloc : LocIsoOn φ' U' := by
    rintro x (hx | hx)
    · exact (hφ.congr isOpen_ball hφ'φ) x hx
    · obtain ⟨q, hq, hx⟩ := mem_iUnion₂.1 hx
      have h1 : LocIsoOn (Φ q) (ball q (ρ q / 4)) :=
        (hΦ q hq).locIsoOn.mono (ball_subset_ball (by linarith [hρ q hq]))
      exact (h1.congr isOpen_ball (hφ'Φ q hq)) x hx
  -- a ball of larger radius lies in the domain
  have hsph : ∀ x, dist p₀ x ≤ R → x ∈ U' := fun x hx => by
    rcases hx.lt_or_eq with h | h
    · exact Or.inl (by rwa [mem_ball, dist_comm])
    · exact Or.inr (mem_iUnion₂.2 ⟨x, h, mem_ball_self (by linarith [hρ x h])⟩)
  obtain ⟨η, hη, hsub⟩ : ∃ η : ℝ, 0 < η ∧ ball p₀ (R + η) ⊆ U' := by
    have hK : IsCompact (closedBall p₀ (R + 1) \ U') :=
      (isCompact_closedBall p₀ (R + 1)).diff hU'o
    rcases (closedBall p₀ (R + 1) \ U').eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun x hx => ?_⟩
      by_contra hxU
      have : x ∈ closedBall p₀ (R + 1) \ U' := ⟨ball_subset_closedBall hx, hxU⟩
      rw [he] at this
      exact this
    · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne
        (continuous_const.dist continuous_id).continuousOn
      have hm : R < dist p₀ x₀ := by
        by_contra hle
        exact hx₀.2 (hsph x₀ (not_lt.1 hle))
      refine ⟨min (dist p₀ x₀ - R) 1, lt_min (sub_pos.2 hm) one_pos, fun x hx => ?_⟩
      by_contra hxU
      rw [mem_ball, dist_comm] at hx
      have h1 : x ∈ closedBall p₀ (R + 1) \ U' := by
        refine ⟨?_, hxU⟩
        rw [mem_closedBall, dist_comm]
        have := min_le_right (dist p₀ x₀ - R) 1
        linarith
      have h2 : dist p₀ x₀ ≤ dist p₀ x := hmin h1
      have := min_le_left (dist p₀ x₀ - R) 1
      linarith
  exact ⟨η, hη, φ', hloc.mono hsub, hφ'φ⟩

/-- Two local isometries on balls about `p₀` that agree near `p₀` agree on the smaller ball. -/
theorem eqOn_ball_of_locIsoOn {φ φ' : UpperHalfSpace → Y} {p₀ : UpperHalfSpace} {R R' ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hR : ε₀ ≤ R) (hRR' : R ≤ R') (hφ : LocIsoOn φ (ball p₀ R))
    (hφ' : LocIsoOn φ' (ball p₀ R')) (h : ∀ x ∈ ball p₀ ε₀, φ x = φ' x) :
    EqOn φ φ' (ball p₀ R) :=
  LocIsoOn.eqOn (UpperHalfSpace.isPreconnected_ball p₀ R) hφ (hφ'.mono (ball_subset_ball hRR'))
    (mem_ball_self (lt_of_lt_of_le hε₀ hR))
    (_root_.eventually_nhds_iff.2 ⟨ball p₀ ε₀, h, isOpen_ball, mem_ball_self hε₀⟩)

/-- Glueing: local isometries on balls about `p₀` that agree with `φ₀` near `p₀` are the
restrictions of one local isometry on the union of the balls. -/
theorem exists_locIsoOn_iUnion {φ₀ : UpperHalfSpace → Y} {p₀ : UpperHalfSpace} {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (I : Set ℝ) (hI : I.Nonempty)
    (h : ∀ R ∈ I, ε₀ ≤ R ∧ ∃ φ : UpperHalfSpace → Y, LocIsoOn φ (ball p₀ R) ∧
      ∀ x ∈ ball p₀ ε₀, φ x = φ₀ x) :
    ∃ φ : UpperHalfSpace → Y, LocIsoOn φ (⋃ R ∈ I, ball p₀ R) ∧
      ∀ x ∈ ball p₀ ε₀, φ x = φ₀ x := by
  classical
  have : Nonempty Y := ⟨φ₀ p₀⟩
  choose! Φ hΦ using fun R (hR : R ∈ I) => (h R hR).2
  have hle : ∀ R ∈ I, ε₀ ≤ R := fun R hR => (h R hR).1
  have agree : ∀ R ∈ I, ∀ R' ∈ I, ∀ x ∈ ball p₀ R ∩ ball p₀ R', Φ R x = Φ R' x := by
    have key : ∀ R ∈ I, ∀ R' ∈ I, R ≤ R' → ∀ x ∈ ball p₀ R, Φ R x = Φ R' x :=
      fun R hR R' hR' hRR' => eqOn_ball_of_locIsoOn hε₀ (hle R hR) hRR' (hΦ R hR).1 (hΦ R' hR').1
        fun x hx => by rw [(hΦ R hR).2 x hx, (hΦ R' hR').2 x hx]
    intro R hR R' hR' x hx
    rcases le_total R R' with h1 | h1
    · exact key R hR R' hR' h1 x hx.1
    · exact (key R' hR' R hR h1 x hx.2).symm
  set φ : UpperHalfSpace → Y := fun x =>
    if hx : ∃ R ∈ I, x ∈ ball p₀ R then Φ hx.choose x else φ₀ x with hφdef
  have hφΦ : ∀ R ∈ I, ∀ x ∈ ball p₀ R, φ x = Φ R x := by
    intro R hR x hx
    have hx' : ∃ R ∈ I, x ∈ ball p₀ R := ⟨R, hR, hx⟩
    simp only [hφdef, dif_pos hx']
    exact agree _ hx'.choose_spec.1 R hR x ⟨hx'.choose_spec.2, hx⟩
  refine ⟨φ, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨R, hR, hxR⟩ := mem_iUnion₂.1 hx
    exact ((hΦ R hR).1.congr isOpen_ball (hφΦ R hR)) x hxR
  · obtain ⟨R, hR⟩ := hI
    rw [hφΦ R hR x (ball_subset_ball (hle R hR) hx), (hΦ R hR).2 x hx]

/-- The developing map: in a complete space with charts, a map that maps a ball of hyperbolic
space isometrically onto a ball agrees on this ball with a local isometry defined on all of
hyperbolic space. -/
theorem exists_locIsoOn_univ [CompleteSpace Y] (hY : ∀ y : Y, ConeModel.HasSmoothChart Y y)
    {φ₀ : UpperHalfSpace → Y} {p₀ : UpperHalfSpace} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (h₀ : IsoOnBall φ₀ p₀ ε₀) :
    ∃ φ : UpperHalfSpace → Y, LocIsoOn φ univ ∧ ∀ x ∈ ball p₀ ε₀, φ x = φ₀ x := by
  have hall : ∀ R : ℝ, ε₀ ≤ R → ∃ φ : UpperHalfSpace → Y, LocIsoOn φ (ball p₀ R) ∧
      ∀ x ∈ ball p₀ ε₀, φ x = φ₀ x := by
    by_contra hcon
    obtain ⟨R₁, hnot⟩ := not_forall.1 hcon
    obtain ⟨hR₁, hnot⟩ := Classical.not_imp.1 hnot
    set S : Set ℝ := {R | ε₀ ≤ R ∧ ∃ φ : UpperHalfSpace → Y, LocIsoOn φ (ball p₀ R) ∧
      ∀ x ∈ ball p₀ ε₀, φ x = φ₀ x} with hSdef
    have hε₀S : ε₀ ∈ S := ⟨le_rfl, φ₀, h₀.locIsoOn, fun _ _ => rfl⟩
    have hbdd : BddAbove S := by
      refine ⟨R₁, fun R hR => ?_⟩
      by_contra hlt
      obtain ⟨φ, hφ, hφ₀⟩ := hR.2
      exact hnot ⟨φ, hφ.mono (ball_subset_ball (not_le.1 hlt).le), hφ₀⟩
    obtain ⟨φ, hφ, hφ₀⟩ := exists_locIsoOn_iUnion hε₀ S ⟨ε₀, hε₀S⟩ fun R hR => hR
    have hsup : ε₀ ≤ sSup S := le_csSup hbdd hε₀S
    have hφ' : LocIsoOn φ (ball p₀ (sSup S)) := by
      refine hφ.mono fun x hx => ?_
      rw [mem_ball] at hx
      obtain ⟨R, hR, hxR⟩ := exists_lt_of_lt_csSup ⟨ε₀, hε₀S⟩ hx
      exact mem_iUnion₂.2 ⟨R, hR, hxR⟩
    obtain ⟨η, hη, φ', hφ'', hφ'eq⟩ := exists_locIsoOn_extension hY (lt_of_lt_of_le hε₀ hsup) hφ'
    have hmem : sSup S + η ∈ S := ⟨by linarith, φ', hφ'', fun x hx => by
      rw [hφ'eq x (ball_subset_ball hsup hx), hφ₀ x hx]⟩
    have := le_csSup hbdd hmem
    linarith
  obtain ⟨φ, hφ, hφ₀⟩ := exists_locIsoOn_iUnion hε₀ (Ici ε₀) ⟨ε₀, self_mem_Ici⟩
    fun R hR => ⟨hR, hall R hR⟩
  refine ⟨φ, hφ.mono fun x _ => ?_, hφ₀⟩
  refine mem_iUnion₂.2 ⟨max ε₀ (dist x p₀ + 1), mem_Ici.2 (le_max_left _ _), ?_⟩
  rw [mem_ball]
  exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)

/-! ### The covering -/

/-- The inverse of a chart: a point with a chart is the image of the centre of a ball of
hyperbolic space that is mapped isometrically onto a ball about the point. -/
theorem exists_isoOnBall_of_hasSmoothChart {y : Y} (h : ConeModel.HasSmoothChart Y y) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ (p : UpperHalfSpace) (φ : UpperHalfSpace → Y), IsoOnBall φ p ε ∧
      φ p = y := by
  classical
  obtain ⟨ε, hε, f, hf, hfim⟩ := h
  have hyy : y ∈ ball y ε := mem_ball_self hε
  have hinv : ∀ b ∈ ball (f y) ε, ∃ a ∈ ball y ε, f a = b := fun b hb => by
    rw [← hfim] at hb
    exact hb
  obtain ⟨finv, hfinv⟩ : ∃ finv : UpperHalfSpace → Y, ∀ b ∈ ball (f y) ε,
      finv b ∈ ball y ε ∧ f (finv b) = b :=
    ⟨fun b => if hb : b ∈ ball (f y) ε then (hinv b hb).choose else y, fun b hb => by
      simp only [dif_pos hb]
      exact (hinv b hb).choose_spec⟩
  have hfmem : ∀ a ∈ ball y ε, f a ∈ ball (f y) ε := fun a ha => by
    rw [← hfim]
    exact mem_image_of_mem f ha
  have hfinvf : ∀ a ∈ ball y ε, finv (f a) = a := fun a ha => by
    obtain ⟨h1, h2⟩ := hfinv (f a) (hfmem a ha)
    have h3 := hf _ h1 _ ha
    rw [h2, dist_self] at h3
    exact dist_eq_zero.1 h3.symm
  refine ⟨ε, hε, f y, finv, ⟨fun a ha b hb => ?_, ?_⟩, hfinvf y hyy⟩
  · obtain ⟨h1, h2⟩ := hfinv a ha
    obtain ⟨h3, h4⟩ := hfinv b hb
    rw [← hf _ h1 _ h3, h2, h4]
  · rw [hfinvf y hyy]
    ext b
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (hfinv a ha).1
    · intro hb
      exact ⟨f b, hfmem b hb, hfinvf b hb⟩

/-- Lifting of charts: a local isometry `φ` from hyperbolic space maps a ball about a point `c`
isometrically onto the domain of every chart that meets its image, a ball of radius `ε` about
`y`; the point `c` lies as far from a given point `p` over the domain as `y` from `φ p`. -/
theorem exists_isoOnBall_of_locIsoOn_univ {φ : UpperHalfSpace → Y} (hφ : LocIsoOn φ univ) {y : Y}
    {ε : ℝ} {f : Y → UpperHalfSpace}
    (hf : ∀ a ∈ ball y ε, ∀ b ∈ ball y ε, dist (f a) (f b) = dist a b)
    (hfim : f '' ball y ε = ball (f y) ε) {p : UpperHalfSpace} (hp : φ p ∈ ball y ε) :
    ∃ c : UpperHalfSpace, IsoOnBall φ c ε ∧ φ c = y ∧ dist c p = dist y (φ p) := by
  have hε : 0 < ε := lt_of_le_of_lt dist_nonneg hp
  obtain ⟨δ, hδ, hiso⟩ := hφ p (mem_univ p)
  obtain ⟨c, φ', hφ', hφ'c, hdc, hev⟩ := exists_isoOnBall_of_chart hδ hiso hf hfim hp
  have hpc : p ∈ ball c ε := by
    rw [mem_ball, dist_comm, hdc, dist_comm]
    exact hp
  have heq := LocIsoOn.eqOn (UpperHalfSpace.isPreconnected_ball c ε) hφ'.locIsoOn
    (hφ.mono (subset_univ _)) hpc hev
  exact ⟨c, hφ'.congr hε fun x hx => (heq hx).symm, by rw [← heq (mem_ball_self hε), hφ'c], hdc⟩

/-- A local isometry from hyperbolic space to a connected space with charts is surjective. -/
theorem surjective_of_locIsoOn_univ [PreconnectedSpace Y]
    (hY : ∀ y : Y, ConeModel.HasSmoothChart Y y) {φ : UpperHalfSpace → Y}
    (hφ : LocIsoOn φ univ) : Function.Surjective φ := by
  have hopen : IsOpen (range φ) := by
    refine Metric.isOpen_iff.2 ?_
    rintro _ ⟨p, rfl⟩
    obtain ⟨r, hr, hiso⟩ := hφ p (mem_univ p)
    refine ⟨r, hr, ?_⟩
    rw [← hiso.2]
    exact image_subset_range _ _
  have hclosed : IsClosed (range φ) := by
    refine isClosed_of_closure_subset fun y hy => ?_
    obtain ⟨ε, hε, f, hf, hfim⟩ := hY y
    obtain ⟨p, hp⟩ := Metric.mem_closure_range_iff.1 hy ε hε
    obtain ⟨c, -, hc, -⟩ := exists_isoOnBall_of_locIsoOn_univ hφ hf hfim
      (p := p) (by rwa [mem_ball, dist_comm])
    exact ⟨c, hc⟩
  have hne : (range φ).Nonempty := ⟨φ (UpperHalfSpace.mk 0 1 one_pos), mem_range_self _⟩
  have := IsClopen.eq_univ ⟨hclosed, hopen⟩ hne
  exact range_eq_univ.1 this

/-- A local isometry from hyperbolic space is continuous. -/
theorem LocIsoOn.continuous {φ : UpperHalfSpace → Y} (hφ : LocIsoOn φ univ) : Continuous φ :=
  continuous_iff_continuousAt.2 fun p => by
    obtain ⟨r, hr, hiso⟩ := hφ p (mem_univ p)
    exact hiso.continuousAt hr

/-- A local isometry from hyperbolic space is an open map. -/
theorem LocIsoOn.isOpenMap {φ : UpperHalfSpace → Y} (hφ : LocIsoOn φ univ) : IsOpenMap φ := by
  intro V hV
  refine Metric.isOpen_iff.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨r, hr, hiso⟩ := hφ p (mem_univ p)
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hV p hp
  have hm : 0 < min r δ := lt_min hr hδ
  have h1 := hiso.mono hm (by rw [dist_self, zero_add]; exact min_le_left _ _)
  refine ⟨min r δ, hm, ?_⟩
  rw [← h1.2]
  exact image_mono ((ball_subset_ball (min_le_right _ _)).trans hsub)

/-- A local isometry from hyperbolic space followed by an isometry of hyperbolic space is a local
isometry. -/
theorem LocIsoOn.comp_isometryEquiv {φ : UpperHalfSpace → Y} (hφ : LocIsoOn φ univ)
    (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) : LocIsoOn (fun x => φ (g x)) univ := by
  intro p _
  obtain ⟨r, hr, hiso⟩ := hφ (g p) (mem_univ _)
  have hmem : ∀ a ∈ ball p r, g a ∈ ball (g p) r := fun a ha => by
    rw [mem_ball, g.dist_eq]
    exact ha
  refine ⟨r, hr, fun a ha b hb => ?_, ?_⟩
  · show dist (φ (g a)) (φ (g b)) = dist a b
    rw [hiso.1 _ (hmem a ha) _ (hmem b hb), g.dist_eq]
  · show (fun x => φ (g x)) '' ball p r = ball (φ (g p)) r
    rw [← hiso.2, ← g.image_ball, image_image]

/-- The deck transformations of a map from hyperbolic space: the isometries of hyperbolic space
that commute with it. -/
def deckGroup (φ : UpperHalfSpace → Y) : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace) where
  carrier := {g | ∀ x, φ (g x) = φ x}
  mul_mem' := fun {a b} ha hb x => by
    show φ (a (b x)) = φ x
    rw [ha, hb]
  one_mem' := fun _ => rfl
  inv_mem' := fun {a} ha x => by
    show φ (a⁻¹ x) = φ x
    rw [← ha (a⁻¹ x), IsometryEquiv.apply_inv_self]

/-- The deck transformations of a local isometry act freely. -/
theorem eq_one_of_mem_deckGroup {φ : UpperHalfSpace → Y} (hφ : LocIsoOn φ univ)
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ deckGroup φ) {p : UpperHalfSpace}
    (hp : g p = p) : g = 1 := by
  obtain ⟨r, hr, hiso⟩ := hφ p (mem_univ p)
  refine eq_one_of_forall_mem_apply_eq_self isOpen_ball ⟨p, mem_ball_self hr⟩ fun x hx => ?_
  have hgx : g x ∈ ball p r := by
    rw [mem_ball, ← hp, g.dist_eq]
    exact hx
  have h1 := hiso.1 _ hgx _ hx
  rw [hg x, dist_self] at h1
  exact dist_eq_zero.1 h1.symm

/-- The deck transformations of a local isometry act transitively on its fibres. -/
theorem exists_mem_deckGroup_apply_eq {φ : UpperHalfSpace → Y} (hφ : LocIsoOn φ univ)
    {p p' : UpperHalfSpace} (h : φ p = φ p') : ∃ g ∈ deckGroup φ, g p = p' := by
  obtain ⟨r, hr, hiso⟩ := hφ p (mem_univ p)
  obtain ⟨r', hr', hiso'⟩ := hφ p' (mem_univ p')
  set δ := min r r' with hδdef
  have hδ : 0 < δ := lt_min hr hr'
  have h1 : IsoOnBall φ p δ := hiso.mono hδ (by rw [dist_self, zero_add]; exact min_le_left _ _)
  have h2 : IsoOnBall φ p' δ :=
    hiso'.mono hδ (by rw [dist_self, zero_add]; exact min_le_right _ _)
  have hex : ∀ x ∈ ball p δ, ∃ x' ∈ ball p' δ, φ x' = φ x := fun x hx => by
    have : φ x ∈ φ '' ball p' δ := by
      rw [h2.2, ← h, ← h1.2]
      exact mem_image_of_mem _ hx
    exact this
  choose! ψ hψ using hex
  obtain ⟨g, hg'⟩ := UpperHalfSpace.exists_isometryEquiv_eqOn isOpen_ball
    ⟨p, mem_ball_self hδ⟩ (φ := ψ) fun a ha b hb => by
      rw [← h2.1 _ (hψ a ha).1 _ (hψ b hb).1, (hψ a ha).2, (hψ b hb).2, h1.1 a ha b hb]
  have hg : ∀ a ∈ ball p δ, g a = ψ a := fun a ha => (hg' a ha).symm
  have hpδ : p ∈ ball p δ := mem_ball_self hδ
  have hgp : g p = p' := by
    rw [hg p hpδ]
    have h3 := h2.1 _ (hψ p hpδ).1 _ (mem_ball_self hδ)
    rw [(hψ p hpδ).2, h, dist_self] at h3
    exact dist_eq_zero.1 h3.symm
  refine ⟨g, fun x => ?_, hgp⟩
  have hev : ∀ᶠ x in 𝓝 p, φ (g x) = φ x :=
    _root_.eventually_nhds_iff.2 ⟨ball p δ, fun x hx => by rw [hg x hx, (hψ x hx).2],
      isOpen_ball, hpδ⟩
  exact LocIsoOn.eqOn isPreconnected_univ (hφ.comp_isometryEquiv g) hφ (mem_univ p) hev
    (mem_univ x)

/-- The fibres of a local isometry from hyperbolic space to a space with charts meet every closed
ball in a finite set. -/
theorem finite_fibre_inter_closedBall (hY : ∀ y : Y, ConeModel.HasSmoothChart Y y)
    {φ : UpperHalfSpace → Y} (hφ : LocIsoOn φ univ) (y : Y) (c : UpperHalfSpace) (r : ℝ) :
    ({x | φ x = y} ∩ closedBall c r).Finite := by
  obtain ⟨ε, hε, f, hf, hfim⟩ := hY y
  -- the points of the fibre are the centres of balls of radius `ε` on which `φ` is injective
  have hsep : ∀ x x' : UpperHalfSpace, φ x = y → φ x' = y → dist x x' < ε → x = x' := by
    intro x x' hx hx' hd
    obtain ⟨c', hc', -, hdc⟩ := exists_isoOnBall_of_locIsoOn_univ hφ hf hfim
      (p := x) (by rw [hx]; exact mem_ball_self hε)
    rw [hx, dist_self] at hdc
    rw [dist_eq_zero.1 hdc] at hc'
    have h1 := hc'.1 x (mem_ball_self hε) x' (by rwa [mem_ball, dist_comm])
    rw [hx, hx', dist_self] at h1
    exact dist_eq_zero.1 h1.symm
  obtain ⟨t, -, htfin, htcover⟩ := finite_cover_balls_of_compact (isCompact_closedBall c r)
    (show 0 < ε / 2 by positivity)
  refine (htfin.biUnion fun z _ => Set.Subsingleton.finite
    (s := {x | φ x = y} ∩ ball z (ε / 2)) ?_).subset ?_
  · rintro x ⟨hx, hxz⟩ x' ⟨hx', hx'z⟩
    refine hsep x x' hx hx' ?_
    have := dist_triangle x z x'
    rw [mem_ball] at hxz hx'z
    rw [dist_comm z x'] at this
    linarith
  · rintro x ⟨hx, hxc⟩
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (htcover hxc)
    exact mem_iUnion₂.2 ⟨z, hz, hx, hxz⟩

/-- The deck transformations of a local isometry from hyperbolic space to a space with charts act
properly discontinuously. -/
theorem finite_deckGroup_closedBall (hY : ∀ y : Y, ConeModel.HasSmoothChart Y y)
    {φ : UpperHalfSpace → Y} (hφ : LocIsoOn φ univ) (c : UpperHalfSpace) (r : ℝ) :
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ deckGroup φ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite := by
  refine Set.Finite.of_finite_image (f := fun g : UpperHalfSpace ≃ᵢ UpperHalfSpace => g c)
    ((finite_fibre_inter_closedBall hY hφ (φ c) c (2 * r)).subset ?_) ?_
  · rintro _ ⟨g, ⟨hg, ⟨_, ⟨x, hx, rfl⟩, hgx⟩⟩, rfl⟩
    refine ⟨hg c, ?_⟩
    have h1 := dist_triangle (g c) (g x) c
    rw [g.dist_eq, dist_comm c x] at h1
    rw [mem_closedBall] at hx hgx ⊢
    linarith
  · rintro g ⟨hg, -⟩ g' ⟨hg', -⟩ (h : g c = g' c)
    have h1 : g⁻¹ * g' = 1 := eq_one_of_mem_deckGroup hφ
      ((deckGroup φ).mul_mem ((deckGroup φ).inv_mem hg) hg') (p := c) (by
        rw [IsometryEquiv.mul_apply, ← h, IsometryEquiv.inv_apply_self])
    exact (inv_mul_eq_one.1 h1)

/-- **Killing–Hopf theorem** for hyperbolic 3-manifolds: a complete connected metric space in
which every point is the centre of a ball isometric to a ball of hyperbolic 3-space is the orbit
space of hyperbolic 3-space by a group of isometries that acts freely and properly
discontinuously, and the projection from hyperbolic space is a local isometry. -/
theorem exists_completeStructure_of_hasSmoothChart (Y : Type*) [MetricSpace Y] [CompleteSpace Y]
    [ConnectedSpace Y] (hY : ∀ y : Y, ConeModel.HasSmoothChart Y y) :
    ∃ S : CompleteStructure Y, ∀ p : UpperHalfSpace, ∃ r : ℝ, 0 < r ∧
      (∀ a ∈ ball p r, ∀ b ∈ ball p r, dist (S.proj a) (S.proj b) = dist a b) ∧
      S.proj '' ball p r = ball (S.proj p) r := by
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  obtain ⟨ε₀, hε₀, p₀, φ₀, h₀, -⟩ := exists_isoOnBall_of_hasSmoothChart (hY y₀)
  obtain ⟨φ, hφ, -⟩ := exists_locIsoOn_univ hY hε₀ h₀
  have hsurj := surjective_of_locIsoOn_univ hY hφ
  -- the map induced on the orbit space
  let φ' : MulAction.orbitRel.Quotient (deckGroup φ) UpperHalfSpace → Y :=
    Quotient.lift φ (by
      rintro a b ⟨g, rfl⟩
      exact g.2 b)
  have hφ'mk : ∀ p : UpperHalfSpace, φ' (Quotient.mk _ p) = φ p := fun p => rfl
  have hbij : Function.Bijective φ' := by
    constructor
    · intro a b hab
      induction a using Quotient.inductionOn with | _ a => ?_
      induction b using Quotient.inductionOn with | _ b => ?_
      obtain ⟨g, hg, hgb⟩ := exists_mem_deckGroup_apply_eq hφ (show φ b = φ a from hab.symm)
      exact Quotient.sound ⟨⟨g, hg⟩, hgb⟩
    · intro y
      obtain ⟨p, rfl⟩ := hsurj y
      exact ⟨Quotient.mk _ p, rfl⟩
  have hcont : Continuous φ' := hφ.continuous.quotient_lift _
  have hopen : IsOpenMap φ' := by
    intro V hV
    have : φ' '' V = φ '' (Quotient.mk _ ⁻¹' V) := by
      ext y
      constructor
      · rintro ⟨a, ha, rfl⟩
        induction a using Quotient.inductionOn with | _ a => ?_
        exact ⟨a, ha, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨Quotient.mk _ a, ha, rfl⟩
    rw [this]
    exact hφ.isOpenMap _ (hV.preimage continuous_quotient_mk')
  refine ⟨{ Γ := deckGroup φ
            free := fun g hg p hp => eq_one_of_mem_deckGroup hφ hg hp
            properlyDiscontinuous := finite_deckGroup_closedBall hY hφ
            homeomorph := ((Equiv.ofBijective φ' hbij).toHomeomorphOfContinuousOpen
              hcont hopen).symm }, fun p => ?_⟩
  exact hφ p (mem_univ p)

end KillingHopf

end Hyperbolic
