/-
Bifolds as orbifolds: the charts of a bifold atlas are the charts of an orbifold.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldPositive
import Canon.Lemmas.Geometry.Orbifold.MatchedPoints
import Canon.Lemmas.Manifold.GluedManifold

/-!
# Bifolds are orbifolds

A bifold is an orbifold of a particular kind: near each of its points it is the quotient of
Euclidean space by a group of even sign changes of at most four axes.  A bifold atlas of a pair
`(M, S)` is an atlas of an orbifold on `M` with singular set `S`, and every orbifold of this kind
has one.

## Main definitions

* `InstantonWeb.IsSignChart`: the charts with a group of even sign changes.
* `InstantonWeb.BifoldAtlas.IsAtlasOf`: the charts of a bifold atlas are charts of an orbifold.

## Main results

* `InstantonWeb.BifoldAtlas.exists_isAtlasOf`: a bifold atlas is an atlas of an orbifold.
* `InstantonWeb.exists_bifoldAtlas_iff`: which orbifolds have a bifold atlas.
-/

open scoped Manifold ContDiff Topology
open Set TopologicalSpace Filter GaugeAnalysis

noncomputable section

namespace InstantonWeb

variable {n : ℕ}

private theorem signAct_signAct (s t : Fin n → ℤˣ) (x : Coord n) :
    signAct s (signAct t x) = signAct (s * t) x := PiLp.ext fun k => by
  show ((s k : ℤ) : ℝ) * (((t k : ℤ) : ℝ) * x k) = (((s k * t k : ℤˣ) : ℤ) : ℝ) * x k
  push_cast
  ring

private theorem signAct_self (s : Fin n → ℤˣ) (x : Coord n) : signAct s (signAct s x) = x := by
  rw [signAct_signAct]
  refine PiLp.ext fun k => ?_
  show (((s k * s k : ℤˣ) : ℤ) : ℝ) * x k = x k
  rw [Int.units_mul_self]
  simp

private theorem one_mem_signGroup (T : Finset (Fin n)) : (1 : Fin n → ℤˣ) ∈ signGroup T :=
  ⟨fun _ _ => rfl, by simp⟩

private theorem signAct_one (x : Coord n) : signAct 1 x = x := PiLp.ext fun k => by
  show (((1 : ℤˣ) : ℤ) : ℝ) * x k = x k
  simp

private theorem mul_mem_signGroup {T : Finset (Fin n)} {s t : Fin n → ℤˣ} (hs : s ∈ signGroup T)
    (ht : t ∈ signGroup T) : s * t ∈ signGroup T :=
  ⟨fun k hk => by rw [Pi.mul_apply, hs.1 k hk, ht.1 k hk, one_mul], by
    simp [Finset.prod_mul_distrib, hs.2, ht.2]⟩

/-- A nonempty open set has a point at which no coordinate takes one of finitely many values. -/
theorem exists_forall_notMem {W : Set (Coord n)} (hW : IsOpen W) (hne : W.Nonempty)
    {F : Fin n → Set ℝ} (hF : ∀ k, (F k).Finite) : ∃ y ∈ W, ∀ k, y k ∉ F k := by
  obtain ⟨x, hx⟩ := hne
  let v : Coord n := WithLp.toLp 2 fun _ => (1 : ℝ)
  have hc : Continuous fun t : ℝ => x + t • v := by fun_prop
  have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), x + t • v ∈ W :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (hc.continuousAt.preimage_mem_nhds (hW.mem_nhds (by simpa using hx)))
  have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ k, x k + t ∉ F k := by
    refine eventually_all.2 fun k => ?_
    have h3 : ((fun t : ℝ => x k + t) ⁻¹' F k).Finite :=
      (hF k).preimage (add_right_injective (x k)).injOn
    have h4 := (h3.subset (sdiff_subset (t := {0}))).isClosed.isOpen_compl.mem_nhds
      (show (0 : ℝ) ∈ ((fun t : ℝ => x k + t) ⁻¹' F k \ {0})ᶜ from fun h => h.2 rfl)
    filter_upwards [nhdsWithin_le_nhds h4, self_mem_nhdsWithin] with t ht h0 h
    exact ht ⟨h, h0⟩
  obtain ⟨t, ht, h3⟩ := (h1.and h2).exists
  exact ⟨_, ht, fun k => by simpa [v] using h3 k⟩

/-- A smooth map of a connected open set which is a sign change at each point, with the derivative
of a sign change, is one sign change. -/
theorem exists_eqOn_signAct {G : Set (Fin n → ℤˣ)} {W : Set (Coord n)} (hW : IsOpen W)
    (hc : IsPreconnected W) (hne : W.Nonempty) {θ : Coord n → Coord n} (hθ : ContDiffOn ℝ ∞ θ W)
    (h1 : ∀ x ∈ W, ∃ s, fderiv ℝ θ x = BifoldCone.signMap s)
    (h2 : ∀ x ∈ W, ∃ s ∈ G, θ x = signAct s x) : ∃ s ∈ G, ∀ x ∈ W, θ x = signAct s x := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨s, hs⟩ := h1 x₀ hx₀
  have hd : DifferentiableOn ℝ θ W := hθ.differentiableOn (by simp)
  have h3 : ∀ x ∈ W, fderiv ℝ θ x = BifoldCone.signMap s := fun x hx => by
    rw [← hs]
    exact hc.constant_of_mapsTo
      (finite_range (BifoldCone.signMap : (Fin n → ℤˣ) → _)).isDiscrete
      (hθ.continuousOn_fderiv_of_isOpen hW (by simp))
      (fun y hy => let ⟨t, ht⟩ := h1 y hy; ⟨t, ht.symm⟩) hx hx₀
  obtain ⟨a, ha⟩ := hW.exists_eq_add_of_fderiv_eq hc hd
    (BifoldCone.signMap s).differentiable.differentiableOn fun x hx => by
      rw [h3 x hx, ContinuousLinearMap.fderiv]
  obtain ⟨y, hy, h4⟩ := exists_forall_notMem hW ⟨x₀, hx₀⟩
    (F := fun k => {0, a k / 2, -(a k / 2)}) fun k => by simp
  obtain ⟨t, ht, hty⟩ := h2 y hy
  have h5 : ∀ k, t k = s k ∧ a k = 0 := fun k => by
    have h6 : ((t k : ℤ) : ℝ) * y k = ((s k : ℤ) : ℝ) * y k + a k := by
      have h7 : θ y = BifoldCone.signMap s y + a := ha hy
      rw [BifoldCone.coe_signMap, hty] at h7
      exact congrArg (fun v : Coord n => v k) h7
    have h8 := h4 k
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at h8
    rcases Int.units_eq_one_or (t k) with h | h <;>
      rcases Int.units_eq_one_or (s k) with h' | h' <;>
      rw [h, h'] at h6 ⊢ <;> push_cast at h6
    · exact ⟨rfl, by linarith⟩
    · exact absurd (by linarith) h8.2.1
    · exact absurd (by linarith) h8.2.2
    · exact ⟨rfl, by linarith⟩
  obtain rfl : t = s := funext fun k => (h5 k).1
  refine ⟨t, ht, fun x hx => ?_⟩
  have h6 : θ x = BifoldCone.signMap t x + a := ha hx
  rw [h6, BifoldCone.coe_signMap, show a = 0 from PiLp.ext fun k => (h5 k).2, add_zero]

/-- The groupoid of the smooth changes of coordinates of Euclidean space. -/
private theorem mem_contDiffGroupoid_iff (φ : OpenPartialHomeomorph (Coord n) (Coord n)) :
    φ ∈ contDiffGroupoid ∞ 𝓘(ℝ, Coord n) ↔
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target := by
  simp [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]

/-- The local group of the chart `c` consists of the even sign changes of the axes in `T`. -/
def IsSignChart (T : Finset (Fin n)) (c : OrbifoldChart (contDiffGroupoid ∞ 𝓘(ℝ, Coord n)) M) :
    Prop :=
  (∀ g ∈ c.group, ∃ s ∈ signGroup T, ∀ x, (g x : Coord n) = signAct s x) ∧
    ∀ s ∈ signGroup T, ∃ g ∈ c.group, ∀ x, (g x : Coord n) = signAct s x

/-- The sign change `s` as a change of coordinates of an open set that it preserves. -/
def signChange (s : Fin n → ℤˣ) (U : Opens (Coord n)) (hs : MapsTo (signAct s) U U) :
    OpenPartialHomeomorph (Coord n) (Coord n) where
  toFun := signAct s
  invFun := signAct s
  source := U
  target := U
  map_source' := hs
  map_target' := hs
  left_inv' x _ := signAct_self s x
  right_inv' x _ := signAct_self s x
  open_source := U.isOpen
  open_target := U.isOpen
  continuousOn_toFun := (continuous_signAct s).continuousOn
  continuousOn_invFun := (continuous_signAct s).continuousOn

/-- The sign change `s` as a homeomorphism of an open set that it preserves. -/
def signHomeo (s : Fin n → ℤˣ) (U : Opens (Coord n)) (hs : MapsTo (signAct s) U U) : U ≃ₜ U where
  toFun z := ⟨signAct s z, hs z.2⟩
  invFun z := ⟨signAct s z, hs z.2⟩
  left_inv z := Subtype.ext (signAct_self s z)
  right_inv z := Subtype.ext (signAct_self s z)
  continuous_toFun := ((continuous_signAct s).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_signAct s).comp continuous_subtype_val).subtype_mk _

/-- A map of an open set whose fibres are the orbits of the even sign changes of some axes, as a
chart. -/
def signChart (U : Opens (Coord n)) (T : Finset (Fin n)) (p : Coord n → M)
    (hs : ∀ s ∈ signGroup T, MapsTo (signAct s) U U) (hc : ContinuousOn p U)
    (ho : ∀ V : Set (Coord n), IsOpen V → V ⊆ U → IsOpen (p '' V))
    (hp : ∀ x ∈ U, ∀ y ∈ U, p x = p y ↔ ∃ s ∈ signGroup T, y = signAct s x) :
    OrbifoldChart (contDiffGroupoid ∞ 𝓘(ℝ, Coord n)) M where
  source := U
  group :=
    { carrier := {g | ∃ s ∈ signGroup T, ∀ x, (g x : Coord n) = signAct s x}
      mul_mem' := by
        rintro g h ⟨s, hs, hg⟩ ⟨t, ht, hh⟩
        exact ⟨s * t, mul_mem_signGroup hs ht, fun x => by
          rw [Homeomorph.mul_apply, hg, hh, signAct_signAct]⟩
      one_mem' := ⟨1, one_mem_signGroup T, fun x => (signAct_one _).symm⟩
      inv_mem' := by
        rintro g ⟨s, hs, hg⟩
        refine ⟨s, hs, fun x => ?_⟩
        have h := hg (g⁻¹ x)
        rw [show g (g⁻¹ x) = x from g.apply_symm_apply x] at h
        rw [h, signAct_self] }
  finite_group := by
    refine Finite.of_injective (β := Fin n → ℤˣ) (fun g => g.2.choose) fun g h e => ?_
    refine Subtype.ext (Homeomorph.ext fun x => Subtype.ext ?_)
    rw [g.2.choose_spec.2 x, h.2.choose_spec.2 x]
    exact congrArg (fun s => signAct s (x : Coord n)) e
  group_mem := by
    rintro g ⟨s, hsT, hg⟩
    exact ⟨signChange s U (hs s hsT), (mem_contDiffGroupoid_iff _).2
      ⟨(contDiff_signAct s).contDiffOn, (contDiff_signAct s).contDiffOn⟩, rfl, fun x => (hg x).symm⟩
  interior_fixedPoints := by
    rintro g ⟨s, hsT, hg⟩ hne
    refine eq_empty_of_forall_notMem fun x hx => hne ?_
    have h1 : IsOpen (Subtype.val '' interior {x : U | g x = x}) :=
      U.isOpen.isOpenMap_subtype_val _ isOpen_interior
    obtain ⟨_, ⟨y, hy, rfl⟩, h2⟩ := closure_nonempty_iff.1
      ⟨_, mem_closure_isFree (T := T) h1 (mem_image_of_mem _ hx)⟩
    have h3 : y ∈ {x : U | g x = x} := interior_subset hy
    obtain rfl := h2 s hsT ((hg y).symm.trans (congrArg Subtype.val h3))
    exact Homeomorph.ext fun z => Subtype.ext ((hg z).trans (signAct_one _))
  proj x := p x
  continuous_proj := continuousOn_iff_continuous_domRestrict.1 hc
  isOpenMap_proj V hV := by
    have h := ho _ (U.isOpen.isOpenMap_subtype_val V hV) (by rintro _ ⟨x, -, rfl⟩; exact x.2)
    rwa [image_image] at h
  proj_eq_proj_iff x y := by
    rw [hp x x.2 y y.2]
    constructor
    · rintro ⟨s, hsT, h⟩
      exact ⟨signHomeo s U (hs s hsT), ⟨s, hsT, fun _ => rfl⟩, Subtype.ext h.symm⟩
    · rintro ⟨g, ⟨s, hsT, hg⟩, rfl⟩
      exact ⟨s, hsT, hg x⟩

/-- The group of such a chart. -/
theorem isSignChart_signChart {U : Opens (Coord n)} {T : Finset (Fin n)} {p : Coord n → M}
    {hs : ∀ s ∈ signGroup T, MapsTo (signAct s) U U} {hc : ContinuousOn p U}
    {ho : ∀ V : Set (Coord n), IsOpen V → V ⊆ U → IsOpen (p '' V)}
    {hp : ∀ x ∈ U, ∀ y ∈ U, p x = p y ↔ ∃ s ∈ signGroup T, y = signAct s x} :
    IsSignChart T (signChart U T p hs hc ho hp) :=
  ⟨fun _ hg => hg, fun s hsT => ⟨signHomeo s U (hs s hsT), ⟨s, hsT, fun _ => rfl⟩, fun _ => rfl⟩⟩

variable [ChartedSpace H M] {S : Set M}

/-- Points of charts of a bifold over one point are matched by a smooth change of coordinates. -/
theorem BifoldAtlas.exists_mem_contDiffGroupoid (A : BifoldAtlas n I M S) {i j : A.Index}
    {x y : Coord n} (hx : x ∈ A.domain i) (hy : y ∈ A.domain j) (e : A.chart i x = A.chart j y) :
    ∃ φ ∈ contDiffGroupoid ∞ 𝓘(ℝ, Coord n), x ∈ φ.source ∧ φ x = y ∧
      ∀ r ∈ φ.source, r ∈ A.domain i ∧ φ r ∈ A.domain j ∧ A.chart j (φ r) = A.chart i r := by
  obtain ⟨U, ψ, hU, hxU, hUd, hxy, hm, hψ, ho⟩ := A.exists_lift i j x hx y hy e
  have hc {x : Coord n} (hx : x ∈ U) : ContDiffAt ℝ ∞ ψ x := hψ.contDiffAt (hU.mem_nhds hx)
  have hd {x : Coord n} (hx : x ∈ U) : ∃ L : Coord n ≃L[ℝ] Coord n,
      HasFDerivAt ψ (L : Coord n →L[ℝ] Coord n) x :=
    ⟨(fderiv ℝ ψ x).toContinuousLinearEquivOfDetNeZero
      (det_fderiv_lift_ne_zero ⟨hU, hUd, hm, hψ, ho⟩ hx),
      ((hc hx).differentiableAt (by simp)).hasFDerivAt⟩
  obtain ⟨L, hL⟩ := hd hxU
  let θ := ((hc hxU).toOpenPartialHomeomorph ψ hL (by simp)).restrOpen U hU
  have hθ {v : Coord n} (hv : v ∈ θ.target) : ContDiffAt ℝ ∞ θ.symm v :=
    have h := (θ.map_target hv).2
    θ.contDiffAt_symm hv (hd h).choose_spec (hc h)
  exact ⟨θ, (mem_contDiffGroupoid_iff θ).2 ⟨fun v hv => (hc hv.2).contDiffWithinAt,
    fun v hv => (hθ hv).contDiffWithinAt⟩,
    ⟨(hc hxU).mem_toOpenPartialHomeomorph_source hL (by simp), hxU⟩, hxy,
    fun r hr => ⟨hUd hr.2, hm hr.2, ho r hr.2⟩⟩

private theorem dist_signAct (s : Fin n → ℤˣ) (x y : Coord n) :
    dist (signAct s x) (signAct s y) = dist x y := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => congrArg (· ^ 2) ?_)
  rw [Real.dist_eq, Real.dist_eq]
  show |((s k : ℤ) : ℝ) * x k - ((s k : ℤ) : ℝ) * y k| = |x k - y k|
  rw [← mul_sub, abs_mul]
  rcases Int.units_eq_one_or (s k) with h | h <;> simp [h]

private theorem mem_signGroup_filter {T : Finset (Fin n)} {u : Coord n} {s : Fin n → ℤˣ} :
    s ∈ signGroup (T.filter fun k => u k = 0) ↔ s ∈ signGroup T ∧ signAct s u = u := by
  constructor
  · refine fun h => ⟨⟨fun k hk => h.1 k fun h' => hk (Finset.mem_filter.1 h').1, h.2⟩,
      PiLp.ext fun k => ?_⟩
    show ((s k : ℤ) : ℝ) * u k = u k
    by_cases hk : u k = 0
    · rw [hk, mul_zero]
    · rw [h.1 k fun h' => hk (Finset.mem_filter.1 h').2]
      simp
  · refine fun h => ⟨fun k hk => ?_, h.1.2⟩
    by_cases hkT : k ∈ T
    · have h1 : u k ≠ 0 := fun h' => hk (Finset.mem_filter.2 ⟨hkT, h'⟩)
      have h2 : ((s k : ℤ) : ℝ) * u k = u k := congrArg (fun v : Coord n => v k) h.2
      rcases Int.units_eq_one_or (s k) with h3 | h3
      · exact h3
      · rw [h3] at h2
        push_cast at h2
        exact absurd (by linarith) h1
    · exact h.1.1 k hkT

/-- A small ball about a point in a set, which the sign changes that move the point take off
itself. -/
private theorem exists_ball {N : Set (Coord n)} {u : Coord n} (hN : N ∈ 𝓝 u) :
    ∃ r > 0, Metric.ball u r ⊆ N ∧
      ∀ s : Fin n → ℤˣ, signAct s u ≠ u → 2 * r ≤ dist (signAct s u) u := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 hN
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ s : Fin n → ℤˣ,
      signAct s u ≠ u → 2 * r ≤ dist (signAct s u) u := by
    refine eventually_all.2 fun s => ?_
    by_cases hs : signAct s u = u
    · exact .of_forall fun r h => absurd hs h
    · have h2 : Tendsto (fun r : ℝ => 2 * r) (𝓝[>] 0) (𝓝 0) :=
        ((continuous_const_mul (2 : ℝ)).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds
      filter_upwards [h2.eventually (gt_mem_nhds (dist_pos.2 hs))] with r hr _
      exact hr.le
  obtain ⟨r, hr, h2, h3⟩ := (h1.and (Ioc_mem_nhdsGT hε)).exists
  exact ⟨r, h2, (Metric.ball_subset_ball h3).trans h, hr⟩

/-- The chart `c` is a part of a chart of the bifold atlas, with a group of even sign changes. -/
def BifoldAtlas.IsOrbifoldPart (A : BifoldAtlas n I M S)
    (c : OrbifoldChart (contDiffGroupoid ∞ 𝓘(ℝ, Coord n)) M) : Prop :=
  ∃ i, (∀ x : c.source, (x : Coord n) ∈ A.domain i ∧ c.proj x = A.chart i x) ∧ ∃ T, IsSignChart T c

/-- Two such charts have a third one in common about each point that both cover. -/
theorem BifoldAtlas.compatible_of_isOrbifoldPart {A : BifoldAtlas n I M S}
    {c d : OrbifoldChart (contDiffGroupoid ∞ 𝓘(ℝ, Coord n)) M}
    (hc : A.IsOrbifoldPart c) (hd : A.IsOrbifoldPart d) :
    c.Compatible {e | A.IsOrbifoldPart e} d := by
  obtain ⟨i, hi, T, hT⟩ := hc
  obtain ⟨j, hj, T', hT'⟩ := hd
  rintro _ ⟨⟨u, rfl⟩, v, hv⟩
  obtain ⟨φ, hφ, hu, huv, h⟩ := A.exists_mem_contDiffGroupoid (hi u).1 (hj v).1
    ((hi u).2.symm.trans (hv.symm.trans (hj v).2))
  have hN : IsOpen (φ.source ∩ φ ⁻¹' d.source ∩ c.source) :=
    (φ.isOpen_inter_preimage d.source.isOpen).inter c.source.isOpen
  obtain ⟨r, hr, hrN, hrs⟩ := exists_ball (hN.mem_nhds (x := (u : Coord n))
    ⟨⟨hu, by rw [mem_preimage, huv]; exact v.2⟩, u.2⟩)
  let W : Opens (Coord n) := ⟨Metric.ball u r, Metric.isOpen_ball⟩
  have hWc {x : Coord n} (hx : x ∈ W) : x ∈ c.source := (hrN hx).2
  have hWd {x : Coord n} (hx : x ∈ W) : φ x ∈ d.source := (hrN hx).1.2
  have hWφ {x : Coord n} (hx : x ∈ W) : x ∈ φ.source := (hrN hx).1.1
  have hWi {x : Coord n} (hx : x ∈ W) : x ∈ A.domain i := (h x (hWφ hx)).1
  let e := signChart W (T.filter fun k => (u : Coord n) k = 0) (A.chart i)
    (fun s hs x hx => by
      have h1 := dist_signAct s x u
      rw [(mem_signGroup_filter.1 hs).2] at h1
      exact Metric.mem_ball.2 (h1.trans_lt (Metric.mem_ball.1 hx)))
    ((A.continuousOn_chart i).mono fun x hx => hWi hx)
    (fun V hV hVW => A.isOpen_image i V hV fun x hx => hWi (hVW hx))
    fun x hx y hy => by
      have h1 := c.proj_eq_proj_iff ⟨x, hWc hx⟩ ⟨y, hWc hy⟩
      rw [(hi _).2, (hi _).2] at h1
      rw [h1]
      constructor
      · rintro ⟨g, hg, hgx⟩
        obtain ⟨s, hs, hsg⟩ := hT.1 g hg
        have h2 : y = signAct s x := (congrArg Subtype.val hgx).symm.trans (hsg _)
        refine ⟨s, mem_signGroup_filter.2 ⟨hs, by_contra fun h3 => ?_⟩, h2⟩
        have h4 := dist_triangle (signAct s u) (signAct s x) u
        rw [dist_signAct, ← h2, dist_comm (u : Coord n) x] at h4
        linarith [hrs s h3, Metric.mem_ball.1 hx, Metric.mem_ball.1 hy]
      · rintro ⟨s, hs, hsx⟩
        obtain ⟨g, hg, hgs⟩ := hT.2 s (mem_signGroup_filter.1 hs).1
        exact ⟨g, hg, Subtype.ext ((hgs _).trans hsx.symm)⟩
  have huW : (u : Coord n) ∈ W := Metric.mem_ball_self hr
  refine ⟨e, ⟨i, fun x => ⟨hWi x.2, rfl⟩, _, isSignChart_signChart⟩,
    ⟨⟨u, huW⟩, (hi u).2.symm⟩, ?_, ?_⟩
  · refine OrbifoldChart.nonempty_hom (fun x => ⟨x, hWc x.2⟩)
      ⟨.ofSet W W.isOpen, (mem_contDiffGroupoid_iff _).2 ⟨contDiffOn_id, contDiffOn_id⟩, rfl,
        fun x => rfl⟩ (fun x => (hi _).2) ?_
    rintro g ⟨s, hs, hg⟩
    obtain ⟨k, hk, hks⟩ := hT.2 s (mem_signGroup_filter.1 hs).1
    exact ⟨k, hk, fun x => Subtype.ext ((hg x).trans (hks ⟨x, hWc x.2⟩).symm)⟩
  · refine OrbifoldChart.nonempty_hom (fun x => ⟨φ x, hWd x.2⟩)
      ⟨φ.restr W, closedUnderRestriction' hφ W.isOpen,
        (φ.restr_source' W W.isOpen).trans (inter_eq_right.2 fun x hx => hWφ hx), fun x => rfl⟩
      (fun x => (hj _).2.trans (h x (hWφ x.2)).2.2) ?_
    intro g hg
    obtain ⟨s, -, hgs⟩ := isSignChart_signChart.1 g hg
    have hsW {x : Coord n} (hx : x ∈ W) : signAct s x ∈ W := hgs ⟨x, hx⟩ ▸ (g ⟨x, hx⟩).2
    have hsi {x : Coord n} (hx : x ∈ W) : A.chart i (signAct s x) = A.chart i x := by
      have h1 := (e.proj_eq_proj_iff ⟨x, hx⟩ (g ⟨x, hx⟩)).2 ⟨g, hg, rfl⟩
      exact (congrArg (A.chart i) (hgs ⟨x, hx⟩)).symm.trans h1.symm
    have hsj {x : Coord n} (hx : x ∈ W) : A.chart j (φ (signAct s x)) = A.chart j (φ x) :=
      (h _ (hWφ (hsW hx))).2.2.trans ((hsi hx).trans (h _ (hWφ hx)).2.2.symm)
    have hleft {x : Coord n} (hx : x ∈ W) : φ.symm (φ x) = x := φ.left_inv (hWφ hx)
    obtain ⟨h1, h2⟩ := (mem_contDiffGroupoid_iff φ).1 hφ
    have hW' : IsOpen (φ '' W) := φ.isOpen_image_of_subset_source W.isOpen fun x hx => hWφ hx
    have hθ : ContDiffOn ℝ ∞ (φ ∘ signAct s ∘ φ.symm) (φ '' W) := by
      refine h1.comp ((contDiff_signAct s).comp_contDiffOn (h2.mono ?_)) ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact φ.map_source (hWφ hx)
      · rintro _ ⟨x, hx, rfl⟩
        rw [Function.comp_apply, hleft hx]
        exact hWφ (hsW hx)
    obtain ⟨t, ht, h3⟩ := exists_eqOn_signAct (G := signGroup T') hW'
      ((convex_ball _ _).isPreconnected.image φ (φ.continuousOn.mono fun x hx => hWφ hx))
      ⟨_, mem_image_of_mem φ huW⟩ hθ (fun x hx => by
        refine exists_fderiv_eq_signMap (A := A) (i := j) hW' ?_ hθ ?_ ?_ hx
        · rintro _ ⟨x, hx, rfl⟩
          exact (h x (hWφ hx)).2.1
        · rintro _ ⟨x, hx, rfl⟩
          rw [Function.comp_apply, Function.comp_apply, hleft hx]
          exact (h _ (hWφ (hsW hx))).2.1
        · rintro _ ⟨x, hx, rfl⟩
          rw [Function.comp_apply, Function.comp_apply, hleft hx, hsj hx]) (by
        rintro _ ⟨x, hx, rfl⟩
        rw [Function.comp_apply, Function.comp_apply, hleft hx]
        obtain ⟨k, hk, hkx⟩ := (d.proj_eq_proj_iff ⟨φ x, hWd hx⟩ ⟨_, hWd (hsW hx)⟩).1
          ((hj _).2.trans ((hsj hx).symm.trans (hj ⟨_, hWd (hsW hx)⟩).2.symm))
        obtain ⟨t, ht, hkt⟩ := hT'.1 k hk
        exact ⟨t, ht, (congrArg Subtype.val hkx).symm.trans (hkt _)⟩)
    obtain ⟨k, hk, hkt⟩ := hT'.2 t ht
    refine ⟨k, hk, fun x => Subtype.ext ?_⟩
    rw [hkt, ← h3 _ (mem_image_of_mem φ x.2), Function.comp_apply, Function.comp_apply, hleft x.2]
    exact congrArg φ (hgs x)

/-- The charts of the bifold atlas `A` are charts of the orbifold `O`. -/
def BifoldAtlas.IsAtlasOf (A : BifoldAtlas n I M S)
    (O : OrbifoldAtlas (contDiffGroupoid ∞ 𝓘(ℝ, Coord n)) M) : Prop :=
  ∀ i, ∃ c, O.IsChart c ∧ (c.source : Set (Coord n)) = A.domain i ∧
    (∀ x, c.proj x = A.chart i x) ∧ IsSignChart (A.axes i) c

/-- **A bifold atlas is the atlas of an orbifold.** -/
theorem BifoldAtlas.exists_isAtlasOf [T2Space M] (A : BifoldAtlas n I M S) :
    ∃ O : OrbifoldAtlas (contDiffGroupoid ∞ 𝓘(ℝ, Coord n)) M, A.IsAtlasOf O := by
  let c (i : A.Index) := signChart ⟨A.domain i, A.isOpen_domain i⟩ (A.axes i) (A.chart i)
    (A.stable_domain i) (A.continuousOn_chart i) (A.isOpen_image i) (A.chart_eq_iff i)
  have hc (i : A.Index) : A.IsOrbifoldPart (c i) :=
    ⟨i, fun x => ⟨x.2, rfl⟩, _, isSignChart_signChart⟩
  exact ⟨{
    atlas := {e | A.IsOrbifoldPart e}
    t2Space := inferInstance
    covers := fun p =>
      let ⟨i, x, hx, h⟩ := A.exists_chart p
      ⟨c i, hc i, ⟨x, hx⟩, h⟩
    compatible := fun c hc d hd => BifoldAtlas.compatible_of_isOrbifoldPart hc hd }, fun i =>
    ⟨c i, ComplementaryLemmas.FreeChart.isChart_of_mem (hc i), rfl, fun x => rfl, isSignChart_signChart⟩⟩

private theorem contMDiffAt_and_bijective_iff {U : Opens (Coord n)} {f : Coord n → M} {p : U → M}
    (h : ∀ y : U, p y = f y) (x : U) :
    (ContMDiffAt 𝓘(ℝ, Coord n) I ∞ p x ∧
      Function.Bijective (mfderiv 𝓘(ℝ, Coord n) I p x)) ↔
    ContMDiffAt 𝓘(ℝ, Coord n) I ∞ f x ∧ Function.Bijective (mfderiv 𝓘(ℝ, Coord n) I f x) := by
  obtain rfl : p = f ∘ Subtype.val := funext h
  refine (and_congr_left' contMDiffAt_subtype_iff).trans (and_congr_right fun hf => ?_)
  have hv := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, Coord n)) (n := ∞) U x
  rw [mfderiv_comp x (hf.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp)),
    ← hv.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact (hv.mfderivToContinuousLinearEquiv (by simp)).bijective.of_comp_iff _

/-- The isotropy groups of a chart with a group of even sign changes. -/
theorem IsSignChart.isotropy_eq_bot_iff {T : Finset (Fin n)}
    {c : OrbifoldChart (contDiffGroupoid ∞ 𝓘(ℝ, Coord n)) M} (hT : IsSignChart T c)
    (x : c.source) : c.isotropy x = ⊥ ↔ IsFree T x := by
  rw [ComplementaryLemmas.FreeChart.isotropy_eq_bot_iff]
  constructor
  · intro h s hs hsx
    obtain ⟨g, hg, hgs⟩ := hT.2 s hs
    obtain rfl := h g hg (Subtype.ext ((hgs x).trans hsx))
    obtain ⟨y, hy, hyk⟩ := exists_forall_notMem c.source.isOpen ⟨_, x.2⟩ (F := fun _ => {0})
      fun _ => finite_singleton 0
    exact (isFree_of_forall_ne_zero hyk : IsFree T y) s hs (hgs ⟨y, hy⟩).symm
  · intro h g hg hgx
    obtain ⟨s, hs, hgs⟩ := hT.1 g hg
    obtain rfl := h s hs ((hgs x).symm.trans (congrArg Subtype.val hgx))
    exact Homeomorph.ext fun y => Subtype.ext ((hgs y).trans (signAct_one _))

/-- **Which orbifolds have a bifold atlas.**  An orbifold has an atlas of a bifold with the singular
set `S` exactly when each of its points lies in a chart with a group of even sign changes of at most
four axes, `S` is the set of its singular points, and off `S` its charts are smooth. -/
theorem exists_bifoldAtlas_iff {M : Type} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
    (O : OrbifoldAtlas (contDiffGroupoid ∞ 𝓘(ℝ, Coord n)) M) :
    (∃ A : BifoldAtlas n I M S, A.IsAtlasOf O) ↔
      (∀ p, ∃ c, O.IsChart c ∧ p ∈ range c.proj ∧
        ∃ T : Finset (Fin n), T.card ≤ 4 ∧ IsSignChart T c) ∧
      O.singularLocus = S ∧
      ∀ p ∉ S, ∃ c, O.IsChart c ∧ ∃ x, c.proj x = p ∧
        ContMDiffAt 𝓘(ℝ, Coord n) I ∞ c.proj x ∧
          Function.Bijective (mfderiv 𝓘(ℝ, Coord n) I c.proj x) := by
  constructor
  · rintro ⟨A, h⟩
    have h1 (p : M) : ∃ i c, O.IsChart c ∧ (∀ x, c.proj x = A.chart i x) ∧
        IsSignChart (A.axes i) c ∧ ∃ x : c.source, (x : Coord n) ∈ A.domain i ∧ c.proj x = p := by
      obtain ⟨i, x, hx, hp⟩ := A.exists_chart p
      obtain ⟨c, hc, hs, hc1, hc2⟩ := h i
      exact ⟨i, c, hc, hc1, hc2, ⟨x, hs.symm.subset hx⟩, hx, (hc1 _).trans hp⟩
    have h2 : O.singularLocus = S := by
      ext p
      obtain ⟨i, c, hc, hc1, hc2, x, hx, rfl⟩ := h1 p
      rw [hc.proj_mem_singularLocus_iff, Ne, hc2.isotropy_eq_bot_iff, hc1, A.chart_mem_iff i x hx]
    refine ⟨fun p => ?_, h2, fun p hp => ?_⟩
    · obtain ⟨i, c, hc, -, hc2, x, -, hxp⟩ := h1 p
      exact ⟨c, hc, ⟨x, hxp⟩, _, A.card_axes i, hc2⟩
    · obtain ⟨i, c, hc, hc1, -, x, hx, rfl⟩ := h1 p
      rw [hc1, A.chart_mem_iff i x hx, not_not] at hp
      exact ⟨c, hc, x, rfl, (contMDiffAt_and_bijective_iff hc1 x).2
        ⟨A.contMDiffAt_chart i x hx hp, A.bijective_mfderiv i x hx hp⟩⟩
  · rintro ⟨h1, rfl, h3⟩
    choose c hc hp T hT hcT using h1
    have hf (d : OrbifoldChart (contDiffGroupoid ∞ 𝓘(ℝ, Coord n)) M) (p : M) :
        ∃ f : Coord n → M, ∀ x : d.source, d.proj x = f x := by
      classical
      exact ⟨fun x => if h : x ∈ d.source then d.proj ⟨x, h⟩ else p, fun x => by simp⟩
    choose f hf' using fun p => hf (c p) p
    have hS (p : M) (x : (c p).source) :
        f p x ∈ O.singularLocus ↔ ¬ IsFree (T p) (x : Coord n) := by
      rw [← hf', (hc p).proj_mem_singularLocus_iff, Ne, (hcT p).isotropy_eq_bot_iff]
    have hsm (p : M) (x : (c p).source) (hx : IsFree (T p) (x : Coord n)) :
        ContMDiffAt 𝓘(ℝ, Coord n) I ∞ (f p) x ∧
          Function.Bijective (mfderiv 𝓘(ℝ, Coord n) I (f p) x) := by
      obtain ⟨d, hd, y, hy, h⟩ := h3 (f p x) fun h => (hS p x).1 h hx
      obtain ⟨k, hk⟩ := hf d p
      obtain ⟨φ, hφ, hxφ, hxy, h4⟩ := (hc p).isMatched hd ((hf' p x).trans hy.symm)
      have h5 : f p =ᶠ[𝓝 (x : Coord n)] k ∘ φ := by
        filter_upwards [φ.open_source.mem_nhds hxφ] with r hr
        obtain ⟨h6, h7, h8⟩ := h4 r hr
        rw [Function.comp_apply, ← hf' p ⟨r, h6⟩, ← hk ⟨φ r, h7⟩, h8]
      rw [contMDiffAt_and_bijective_iff hk, ← hxy] at h
      have h6 := (mem_contDiffGroupoid_iff φ).1 hφ
      have h7 : φ.MDifferentiable 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) :=
        ⟨h6.1.contMDiffOn.mdifferentiableOn (by simp), h6.2.contMDiffOn.mdifferentiableOn (by simp)⟩
      refine ⟨(h.1.comp (x : Coord n) (h6.1.contDiffAt
        (φ.open_source.mem_nhds hxφ)).contMDiffAt).congr_of_eventuallyEq h5, ?_⟩
      rw [h5.mfderiv_eq, mfderiv_comp (x : Coord n) (h.1.mdifferentiableAt (by simp))
        (h7.mdifferentiableAt hxφ)]
      exact h.2.comp (h7.mfderiv_bijective hxφ)
    refine ⟨{
      Index := M
      axes := T
      card_axes := hT
      domain := fun p => (c p).source
      isOpen_domain := fun p => (c p).source.isOpen
      stable_domain := fun p s hs x hx => by
        obtain ⟨g, -, hg⟩ := (hcT p).2 s hs
        exact hg ⟨x, hx⟩ ▸ (g ⟨x, hx⟩).2
      chart := f
      continuousOn_chart := fun p => continuousOn_iff_continuous_domRestrict.2
        ((c p).continuous_proj.congr (hf' p))
      isOpen_image := fun p U hU hUd => by
        have h := (c p).isOpenMap_proj _ (hU.preimage continuous_subtype_val)
        have h4 : (c p).proj '' (Subtype.val ⁻¹' U) = f p '' U := by
          ext q
          constructor
          · rintro ⟨x, hx, rfl⟩
            exact ⟨x, hx, (hf' p x).symm⟩
          · rintro ⟨x, hx, rfl⟩
            exact ⟨⟨x, hUd hx⟩, hx, hf' p _⟩
        rwa [h4] at h
      chart_eq_iff := fun p x hx y hy => by
        rw [← hf' p ⟨x, hx⟩, ← hf' p ⟨y, hy⟩, (c p).proj_eq_proj_iff]
        constructor
        · rintro ⟨g, hg, h⟩
          obtain ⟨s, hs, hgs⟩ := (hcT p).1 g hg
          exact ⟨s, hs, (congrArg Subtype.val h).symm.trans (hgs _)⟩
        · rintro ⟨s, hs, h⟩
          obtain ⟨g, hg, hgs⟩ := (hcT p).2 s hs
          exact ⟨g, hg, Subtype.ext ((hgs _).trans h.symm)⟩
      chart_mem_iff := fun p x hx => hS p ⟨x, hx⟩
      exists_chart := fun p =>
        let ⟨x, hx⟩ := hp p
        ⟨p, x, x.2, (hf' p x).symm.trans hx⟩
      contMDiffAt_chart := fun p x hx h => (hsm p ⟨x, hx⟩ h).1
      bijective_mfderiv := fun p x hx h => (hsm p ⟨x, hx⟩ h).2
      exists_lift := fun p q x hx y hy h => by
        obtain ⟨φ, hφ, hxφ, hxy, h4⟩ := (hc p).isMatched (hc q) (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
          ((hf' p _).trans (h.trans (hf' q ⟨y, hy⟩).symm))
        refine ⟨φ.source, φ, φ.open_source, hxφ, fun r hr => (h4 r hr).1, hxy,
          fun r hr => (h4 r hr).2.1, ((mem_contDiffGroupoid_iff φ).1 hφ).1, fun r hr => ?_⟩
        obtain ⟨h5, h6, h7⟩ := h4 r hr
        exact (hf' q ⟨_, h6⟩).symm.trans (h7.trans (hf' p _)) }, fun p =>
      ⟨c p, hc p, rfl, hf' p, hcT p⟩⟩

end InstantonWeb
