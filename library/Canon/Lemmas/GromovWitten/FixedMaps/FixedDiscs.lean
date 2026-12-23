/-
The components with boundary of the stable maps that the circle fixes.
-/
import Canon.Lemmas.BareCurves.HitNumber
import Canon.Lemmas.BareCurves.ZeroTurns
import Canon.Lemmas.EmbeddedContact.Ends.WindingFamilies
import Canon.Lemmas.GromovWitten.FixedMaps.DiscCoordinate
import Canon.Lemmas.GromovWitten.FixedMaps.InvariantDisc

/-!
# The discs of a fixed stable map

A stable map to the resolved conifold with its boundary on the brane of a torus knot, with positive
windings, takes the components with boundary to the fibre `s = 0` if the circle fixes it.  There the
coordinate `y` has modulus one on the boundary, and it can be rotated.  So the components are discs,
and the map is the standard disc or a covering of it.

## Main results

* `GromovWitten.FixedMaps.BorderedMap.base_eq_zero`
* `GromovWitten.FixedMaps.BorderedMap.exists_disc`
-/

open BorderedRiemannSurface EuclideanHalfSpace Filter Function Metric OnePoint Set SignedZeros
open SkeinCount SkeinsOnBranes Topology GromovWitten.TorusKnotBrane
open Canon.Models.RiemannSphereOnePoint
open EmbeddedContact.Ends (HasWinding)
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

namespace GromovWitten.FixedMaps

/-- Two functions with the same power differ by a constant factor. -/
theorem exists_eq_mul_of_pow_eq {X : Type*} [TopologicalSpace X] {V : Set X} (hV : IsPreconnected V)
    {k : ℕ} (hk : k ≠ 0) {f g : X → ℂ} (hf : ContinuousOn f V) (hg : ContinuousOn g V)
    (h0 : ∀ x ∈ V, g x ≠ 0) (h : ∀ x ∈ V, f x ^ k = g x ^ k) :
    ∃ ζ : ℂ, ζ ^ k = 1 ∧ ∀ x ∈ V, f x = ζ * g x := by
  obtain rfl | ⟨x, hx⟩ := V.eq_empty_or_nonempty
  · exact ⟨1, one_pow k, fun x hx => hx.elim⟩
  have h1 : {z : ℂ | z ^ k = 1}.Finite := by
    refine (Polynomial.nthRootsFinset k (1 : ℂ)).finite_toSet.subset fun z hz => ?_
    rwa [Finset.mem_coe, Polynomial.mem_nthRootsFinset hk.bot_lt]
  have h2 (x) (hx : x ∈ V) : (f x / g x) ^ k = 1 := by
    rw [div_pow, h x hx, div_self (pow_ne_zero k (h0 x hx))]
  refine ⟨f x / g x, h2 x hx, fun y hy => ?_⟩
  have h3 : f x / g x = f y / g y := hV.constant_of_mapsTo h1.isDiscrete (hf.div hg h0) h2 hx hy
  rw [h3, div_mul_cancel₀ _ (h0 y hy)]

/-- A loop in the circle without double points runs once through the circle if a power of it winds
in the positive direction. -/
theorem eq_and_exists_of_hasWinding_pow {a : ℝ → ℂ} (ha : Continuous a) (hp : Periodic a 1)
    (h1 : ∀ t, ‖a t‖ = 1) (hi : ∀ t ∈ Ioo (0 : ℝ) 1, a t ≠ a 0) {k : ℕ} (hk : 0 < k) {N : ℤ}
    (hN : 0 < N) (h : HasWinding (fun t => a t ^ k) 1 N) :
    N = k ∧ ∀ z : ℂ, ‖z‖ = 1 → ∃ t, a t = z := by
  obtain ⟨-, φ, hφ, h2, h3⟩ := h
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hk'' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  obtain ⟨ζ, hζ, h4⟩ := exists_eq_mul_of_pow_eq isPreconnected_univ hk.ne' ha.continuousOn
    (g := fun t => Complex.exp (φ t / k * (2 * Real.pi * Complex.I))) (by fun_prop)
    (fun t _ => Complex.exp_ne_zero _) fun t _ => by
      refine (h2 t).trans ?_
      rw [norm_pow, h1, one_pow, Complex.ofReal_one, one_mul, ← Complex.exp_nat_mul]
      congr 1
      field_simp
  have hζ0 : ζ ≠ 0 := fun h => by simp [h, hk.ne'] at hζ
  have h5 {r : ℝ} {t : ℝ} : a t = ζ * Complex.exp (r * (2 * Real.pi * Complex.I)) ↔
      ∃ n : ℤ, φ t / k = r + n := by
    rw [h4 t trivial, mul_right_inj' hζ0, Complex.exp_eq_exp_iff_exists_int]
    refine exists_congr fun n => ?_
    rw [← add_mul, mul_left_inj' Complex.two_pi_I_ne_zero]
    exact_mod_cast Iff.rfl
  have h6 {s t : ℝ} : a t = a s ↔ ∃ n : ℤ, φ t / k = φ s / k + n := by
    rw [← h5, h4 s trivial]
    push_cast
    rfl
  obtain ⟨w, hw⟩ := h6.1 (by simpa using hp 0 : a 1 = a 0)
  have h7 : N = k * w := by
    have h8 : (N : ℝ) = k * w := by
      rw [← h3]
      field_simp at hw
      linarith
    exact_mod_cast h8
  have h8 : 0 < w := by
    by_contra! h
    have : (0 : ℤ) < k := by exact_mod_cast hk
    nlinarith
  have hc : ContinuousOn (fun t => φ t / k) (Icc 0 1) := by fun_prop
  obtain rfl : w = 1 := by
    by_contra hne
    have h9 : (2 : ℝ) ≤ w := by exact_mod_cast (show 2 ≤ w by omega)
    obtain ⟨t, ht, h10⟩ := intermediate_value_Ioo zero_le_one hc
      (show φ 0 / k + 1 ∈ Ioo (φ 0 / k) (φ 1 / k) from ⟨by linarith, by linarith⟩)
    exact hi t ht (h6.2 ⟨1, by exact_mod_cast h10⟩)
  refine ⟨by simpa using h7, fun z hz => ?_⟩
  have h9 : ‖ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk.ne').1 (by
    rw [← norm_pow, hζ, norm_one])
  set r := Complex.arg (z / ζ) / (2 * Real.pi)
  have h10 : z = ζ * Complex.exp (r * (2 * Real.pi * Complex.I)) := by
    have h11 := Complex.norm_mul_exp_arg_mul_I (z / ζ)
    rw [norm_div, hz, h9, div_one, Complex.ofReal_one, one_mul] at h11
    have h12 : (r * (2 * Real.pi * Complex.I) : ℂ) = Complex.arg (z / ζ) * Complex.I := by
      simp only [r]
      push_cast
      field_simp
    rw [h12, h11, mul_div_cancel₀ _ hζ0]
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one hc
    (show φ 0 / k + Int.fract (r - φ 0 / k) ∈ Icc (φ 0 / k) (φ 1 / k) from
      ⟨by linarith [Int.fract_nonneg (r - φ 0 / k)], by
        rw [hw]
        have := Int.fract_lt_one (r - φ 0 / k)
        push_cast
        linarith⟩)
  refine ⟨t, h10 ▸ h5.2 ⟨-⌊r - φ 0 / k⌋, ?_⟩⟩
  refine ht.trans ?_
  rw [Int.fract]
  push_cast
  ring

/-- If `P` and `Q` are coprime, a `P`-th root of unity is the `Q μ`-th power of a root of unity of
order `P μ`. -/
theorem exists_pow_eq_of_coprime {P Q μ : ℕ} (hPQ : P.Coprime Q) (hP : P ≠ 0) (hμ : 0 < μ) {ζ : ℂ}
    (hζ : ζ ^ P = 1) : ∃ η : ℂ, η ^ (P * μ) = 1 ∧ η ^ (Q * μ) = ζ := by
  have hζ0 : ζ ≠ 0 := fun h => by simp [h, hP] at hζ
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq (ζ ^ (P.gcdB Q)) hμ
  have h1 := Nat.gcd_eq_gcd_ab P Q
  rw [hPQ] at h1
  refine ⟨η, ?_, ?_⟩
  · rw [mul_comm, pow_mul, hη, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ,
      one_zpow]
  · rw [mul_comm, pow_mul, hη, ← zpow_natCast, ← zpow_mul]
    have h2 : P.gcdB Q * Q = 1 - P * P.gcdA Q := by
      push_cast at h1
      linarith
    rw [h2, zpow_sub₀ hζ0, zpow_mul, zpow_natCast, hζ, one_zpow, zpow_one, div_one]

/-- A function that winds in the positive direction on all boundary circles has a zero in every
component with a boundary. -/
theorem exists_eq_zero_of_hasWinding {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S] {h : ℕ}
    {γ : Fin h → ℝ → S} (hγ : IsBoundaryLoops γ) {f : S → ℂ} (hf : Continuous f) {w : Fin h → ℤ}
    (hw : ∀ j, HasWinding (fun t => f (γ j t)) 1 (w j)) (hpos : ∀ j, 0 < w j) (j : Fin h) :
    ∃ p ∈ connectedComponent (γ j 0), f p = 0 := by
  classical
  by_contra! hne
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  set K := connectedComponent (γ j 0)
  have hK : IsClopen K := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  let f' : S → ℂ := K.piecewise f 1
  have hf' : Continuous f' := hf.piecewise (by simp [hK.frontier_eq]) continuous_const
  have hloop (k : Fin h) (t : ℝ) : γ k t ∈ K ↔ γ k 0 ∈ K := by
    have h1 : γ k t ∈ connectedComponent (γ k 0) :=
      (isPreconnected_range (hγ.1 k).1.continuous).subset_connectedComponent ⟨0, rfl⟩ ⟨t, rfl⟩
    rw [← connectedComponent_eq_iff_mem, ← connectedComponent_eq_iff_mem,
      connectedComponent_eq_iff_mem.2 h1]
  have h0 (p) : f' p ≠ 0 := by
    by_cases hp : p ∈ K
    · simpa [f', hp] using hne p hp
    · simp [f', hp]
  obtain ⟨κ, hκ⟩ := BareCurves.exists_isInsideAtlas (BorderedRiemannSurface.orientation S)
  have h1 := BareCurves.hasZeroNumber_eq_sum hγ hκ hf'
    (w := fun k => if γ k 0 ∈ K then w k else 0) fun k => by
      by_cases hk : γ k 0 ∈ K
      · rw [if_pos hk]
        convert hw k using 2 with t
        exact piecewise_eq_of_mem _ _ _ ((hloop k t).2 hk)
      · rw [if_neg hk]
        have h2 (t) : f' (γ k t) = 1 := piecewise_eq_of_notMem _ _ _ fun h => hk ((hloop k t).1 h)
        exact ⟨fun t => h0 _, 0, continuous_const, fun t => by simp [h2], by simp⟩
  have h2 : HasZeroNumber κ univ (fun p => !₂[(f' p).re, (f' p).im]) 0 := by
    refine ⟨∅, 1, isCompact_empty, empty_subset _, fun x _ hx => (h0 x ?_).elim, one_pos,
      fun g _ _ _ => by simp [count]⟩
    exact Complex.orthonormalBasisOneI.repr.map_eq_zero_iff.1 hx
  have h3 := hκ.isOrientedAtlas.hasZeroNumber_unique isOpen_univ
    (Complex.orthonormalBasisOneI.repr.continuous.comp
      (hf'.comp continuous_subtype_val)).continuousOn h1 h2
  have h4 := Finset.single_le_sum (f := fun k => if γ k 0 ∈ K then w k else 0) (s := Finset.univ)
    (fun k _ => by split_ifs; exacts [(hpos k).le, le_rfl]) (Finset.mem_univ j)
  rw [h3, if_pos mem_connectedComponent] at h4
  exact (hpos j).not_ge h4

namespace BorderedMap

variable {P Q : ℕ} {ε : ℝ} {g n d h : ℕ} {μ : Fin h → ℕ} {u : BorderedMap P Q ε g n d μ}

/-- The coordinates of the map on the components with boundary. -/
theorem isHolomorphicMap_coord (i : Fin 4) :
    IsHolomorphicMap ℂ fun p => u.coord (.inr p) i :=
  u.coord_bordered.comp (g := fun v : Fin 4 → ℂ => v i)
    (differentiable_apply i).mdifferentiable

/-- The coordinate `y` winds `P μ` times round `0` on a boundary circle. -/
theorem hasWinding_coord (u : BorderedMap P Q ε g n d μ) (j : Fin h) :
    HasWinding (fun t => u.coord (.inr (u.curve.loop j t)) 1) 1 ((P * μ j : ℕ) : ℤ) := by
  obtain ⟨H, hH, hL, h0, h1⟩ := u.boundary j
  have h2 : HasWinding (fun t => H 1 t 1) 1 ((P * μ j : ℕ) : ℤ) := by
    have h3 (t : ℝ) : H 1 t 1 = Complex.exp (2 * Real.pi * ((P * μ j : ℕ) * t) * Complex.I) := by
      rw [h1]
      simp only [discMap, Matrix.cons_val_one, Matrix.cons_val_zero, Circle.coe_exp,
        ← Complex.exp_nat_mul]
      push_cast
      ring_nf
    refine ⟨fun t => (hL 1 t).1.1, fun t => (P * μ j : ℕ) * t, by fun_prop, fun t => ?_, by simp⟩
    have h4 := Complex.norm_exp_ofReal_mul_I (2 * Real.pi * ((P * μ j : ℕ) * t))
    push_cast at h3 h4 ⊢
    rw [h3, h4, Complex.ofReal_one, one_mul]
  have h3 := HasWinding.of_isPreconnected (S := univ) isPreconnected_univ
    (F := fun q => H q.1 q.2 1) ((continuous_apply 1).comp hH).continuousOn
    (fun s _ t => (hL s t).1.1) one_pos (fun s _ t => congrFun (hL s t).2 1) (mem_univ 1)
    (mem_univ 0) h2
  convert h3 using 2 with t
  obtain ⟨ζ, -, h4⟩ := h0 t
  simp [h4]

/-- On the boundary `y` is not zero. -/
theorem coord_loop_ne_zero (u : BorderedMap P Q ε g n d μ) (j : Fin h) (t : ℝ) :
    u.coord (.inr (u.curve.loop j t)) 1 ≠ 0 :=
  (u.hasWinding_coord j).1 t

/-- An automorphism that preserves a boundary circle preserves its component. -/
theorem apply_mem_connectedComponent_loop {e : u.curve.bordered → u.curve.bordered}
    (he : Continuous e) {j : Fin h} (h : e '' range (u.curve.loop j) = range (u.curve.loop j))
    {p : u.curve.bordered} (hp : p ∈ connectedComponent (u.curve.loop j 0)) :
    e p ∈ connectedComponent (u.curve.loop j 0) := by
  have h1 : IsPreconnected (range (u.curve.loop j)) :=
    isPreconnected_range (u.curve.isBoundaryLoops.1 j).1.continuous
  have h2 : e (u.curve.loop j 0) ∈ connectedComponent (u.curve.loop j 0) :=
    h1.subset_connectedComponent ⟨0, rfl⟩ (h ▸ ⟨_, ⟨0, rfl⟩, rfl⟩)
  rw [connectedComponent_eq h2]
  exact he.image_connectedComponent_subset _ ⟨p, hp, rfl⟩

/-- **A fixed stable map takes the components with boundary to the fibre `s = 0`.** -/
theorem base_eq_zero (hP : 0 < P) (hQ : 0 < Q) (hμ : ∀ j, 0 < μ j)
    (hu : u.toModuli ∈ fixedLocus P Q ε g n d μ) (p : u.curve.bordered) :
    u.base (.inr p) = (0 : ℂ) := by
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) u.curve.bordered
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.curve.bordered
  have hh := u.isHolomorphicMap_coord
  obtain ⟨j, hj⟩ := u.curve.exists_loop p
  set b := u.curve.loop j 0
  set K := connectedComponent b
  have hpK : p ∈ K := (connectedComponent_eq hj).subset mem_connectedComponent
  have hb : u.coord (.inr b) 1 ≠ 0 := u.coord_loop_ne_zero j 0
  -- a zero of `y`
  obtain ⟨p₀, hp₀, hy₀⟩ := exists_eq_zero_of_hasWinding u.curve.isBoundaryLoops (hh 1).1
    u.hasWinding_coord (fun j => by exact_mod_cast Nat.mul_pos hP (hμ j)) j
  -- the orbit of an interior point
  have hbn : ∀ᶠ r in 𝓝 b, u.coord (.inr r) 1 ≠ 0 :=
    (hh 1).1.continuousAt.eventually (isOpen_ne.mem_nhds hb)
  obtain ⟨p₁, hp₁i, hp₁, hp₁K⟩ : ∃ p₁ ∈ (𝓡∂ 2).interior u.curve.bordered,
      u.coord (.inr p₁) 1 ≠ 0 ∧ p₁ ∈ K :=
    ((frequently_mem_interior b).and_eventually (Eventually.filter_mono nhdsWithin_le_nhds
      (hbn.and (isOpen_connectedComponent.mem_nhds mem_connectedComponent)))).exists
  choose e e' he using toModuli_mem_fixedLocus.1 hu
  let c (t : ℝ) : Circle := Circle.exp (t / P)
  have hy (t : ℝ) : u.coord (.inr (e' (c t) p₁)) 1 = Complex.exp (t * Complex.I) *
      u.coord (.inr p₁) 1 := by
    have h1 := congrFun ((he (c t)).2.2.2.2 (.inr p₁)).1 1
    refine h1.trans ?_
    show ((c t ^ (P : ℤ) : Circle) : ℂ) * _ = _
    have hP' : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
    rw [Circle.coe_zpow, zpow_natCast, Circle.coe_exp, ← Complex.exp_nat_mul]
    push_cast
    field_simp
  have h1 : ∀ q ∈ K, u.coord (.inr q) 1 ^ Q * u.coord (.inr q) 2 ^ P =
      u.coord (.inr p₁) 1 ^ Q * u.coord (.inr p₁) 2 ^ P := by
    refine IsHolomorphicMap.eq_of_not_countable (A := (fun t => e' (c t) p₁) '' Ioo (0 : ℝ) 1)
      (u.coord_bordered.comp (g := fun v : Fin 4 → ℂ => v 1 ^ Q * v 2 ^ P)
        (Differentiable.mdifferentiable (by fun_prop))) (fun hA => ?_) ?_ ?_ ?_
    · have h2 : InjOn (fun t => e' (c t) p₁) (Ioo (0 : ℝ) 1) := fun s hs t ht hst => by
        have h3 := congrArg (fun r => u.coord (.inr r) 1) hst
        beta_reduce at h3
        rw [hy, hy] at h3
        have h4 (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
            -Real.pi < (r * Complex.I : ℂ).im ∧ (r * Complex.I : ℂ).im ≤ Real.pi := by
          have := Real.pi_gt_three
          simp only [Complex.im_ofReal_mul, Complex.I_im, mul_one]
          constructor <;> linarith [hr.1, hr.2]
        have h5 := Complex.exp_inj_of_neg_pi_lt_of_le_pi (h4 s hs).1 (h4 s hs).2 (h4 t ht).1
          (h4 t ht).2 (mul_right_cancel₀ hp₁ h3)
        exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h5
      have h3 := countable_of_injective_of_countable_image h2 hA
      exact absurd h3.le_aleph0 (by
        rw [Cardinal.mk_Ioo_real one_pos, not_le]
        exact Cardinal.aleph0_lt_continuum)
    · rintro _ ⟨t, -, rfl⟩
      exact (apply_mem_interior_iff (e' (c t)) p₁).2 hp₁i
    · rintro _ ⟨t, -, rfl⟩
      exact apply_mem_connectedComponent_loop (e' (c t)).continuous ((he (c t)).2.2.2.1 j) hp₁K
    · rintro _ ⟨t, -, rfl⟩
      have h1 (i) : u.coord (.inr (e' (c t) p₁)) i = _ :=
        congrFun ((he (c t)).2.2.2.2 (.inr p₁)).1 i
      have h2 : ((c t ^ (P : ℤ) : Circle) : ℂ) ^ Q * ((c t ^ (-Q : ℤ) : Circle) : ℂ) ^ P = 1 := by
        have h3 : (c t ^ (P : ℤ)) ^ Q * (c t ^ (-Q : ℤ)) ^ P = 1 := by
          rw [zpow_neg, zpow_natCast, zpow_natCast, inv_pow, ← pow_mul, ← pow_mul, mul_comm Q,
            mul_inv_cancel]
        exact_mod_cast congrArg ((↑) : Circle → ℂ) h3
      show u.coord (.inr (e' (c t) p₁)) 1 ^ Q * u.coord (.inr (e' (c t) p₁)) 2 ^ P = _
      rw [h1, h1]
      show (((c t ^ (P : ℤ) : Circle) : ℂ) * _) ^ Q * (((c t ^ (-Q : ℤ) : Circle) : ℂ) * _) ^ P = _
      rw [mul_pow, mul_pow, mul_mul_mul_comm, h2, one_mul]
  have h2 : ∀ q ∈ K, u.coord (.inr q) 2 = 0 := by
    refine (hh 2).eq_of_eventually_eq ?_
    filter_upwards [hbn, isOpen_connectedComponent.mem_nhds mem_connectedComponent] with r hr hrK
    have h3 := (h1 r hrK).trans (h1 p₀ hp₀).symm
    rw [hy₀, zero_pow hQ.ne', zero_mul] at h3
    exact pow_eq_zero_iff hP.ne' |>.1 ((mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ hr))
  have h3 : ∀ q ∈ K, u.coord (.inr q) 1 ≠ 0 → u.base (.inr q) = (0 : ℂ) := fun q hq hq0 => by
    obtain ⟨h4, h5⟩ := u.mem_conifold (.inr q)
    induction h6 : u.base (.inr q) using OnePoint.rec with
    | infty => exact (hq0 (h4 h6).2).elim
    | coe ζ =>
      have h7 := (h5 ζ h6).1
      rw [h2 q hq, eq_comm] at h7
      rw [(mul_eq_zero.1 h7).resolve_left hq0]
  -- the zeros of `y` are isolated
  by_contra hne
  have h4 : ∀ᶠ r in 𝓝 p, u.coord (.inr r) 1 = 0 := by
    filter_upwards [u.base_bordered.1.continuousAt.eventually (isOpen_ne.mem_nhds hne),
      isOpen_connectedComponent.mem_nhds hpK] with r hr hrK
    exact by_contra fun h => hr (h3 r hrK h)
  exact hb ((hh 1).eq_of_eventually_eq h4 b hj)

/-- The coordinates `x` and `y` of a fixed map on the boundary. -/
theorem exists_coord_eq_exp (hP : 0 < P) (hQ : 0 < Q) (hμ : ∀ j, 0 < μ j)
    (hu : u.toModuli ∈ fixedLocus P Q ε g n d μ) {p : u.curve.bordered}
    (hp : p ∈ (𝓡∂ 2).boundary u.curve.bordered) :
    ∃ θ : ℝ, u.coord (.inr p) 0 = Complex.exp (Q * θ * Complex.I) ∧
      u.coord (.inr p) 1 = Complex.exp (P * θ * Complex.I) := by
  obtain ⟨⟨j, t⟩, ⟨-, rfl⟩, -⟩ := u.curve.isBoundaryLoops.2 p hp
  obtain ⟨H, -, hL, h0, -⟩ := u.boundary j
  obtain ⟨ζ, h1, h2⟩ := h0 t
  obtain rfl : ζ = 0 := OnePoint.coe_injective (h1.symm.trans (base_eq_zero hP hQ hμ hu _))
  exact (mem_brane_zero_iff hQ).1 (h2 ▸ (hL 0 t).1)

/-- **A component with boundary of a fixed stable map is the standard disc or a covering of it**: in
a coordinate `t` the map is `(t ^ (Q μ), t ^ (P μ), 0, 0)`. -/
theorem exists_disc (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q) (hμ : ∀ j, 0 < μ j)
    (hu : u.toModuli ∈ fixedLocus P Q ε g n d μ) (j : Fin h) :
    ∃ a : u.curve.bordered → ℂ, IsHolomorphicMap ℂ a ∧
      BijOn a (connectedComponent (u.curve.loop j 0)) (closedBall 0 1) ∧
        ∀ s ∈ connectedComponent (u.curve.loop j 0),
          (‖a s‖ = 1 ↔ s ∈ range (u.curve.loop j)) ∧
            u.coord (.inr s) = ![a s ^ (Q * μ j), a s ^ (P * μ j), 0, 0] := by
  have hγ := u.curve.isBoundaryLoops
  have hloop (t) : u.curve.loop j t ∈ (𝓡∂ 2).boundary u.curve.bordered := ((hγ.1 j).2 t).2.1
  have hnorm (k : ℕ) (θ : ℝ) : ‖Complex.exp (k * θ * Complex.I)‖ = 1 := by
    exact_mod_cast Complex.norm_exp_ofReal_mul_I (k * θ)
  have hrange : IsPreconnected (range (u.curve.loop j)) :=
    isPreconnected_range (hγ.1 j).1.continuous
  have hK (t) : u.curve.loop j t ∈ connectedComponent (u.curve.loop j 0) :=
    hrange.subset_connectedComponent ⟨0, rfl⟩ ⟨t, rfl⟩
  obtain ⟨p₀, hp₀, hy₀⟩ := exists_eq_zero_of_hasWinding hγ (isHolomorphicMap_coord 1).1
    u.hasWinding_coord (fun j => by exact_mod_cast Nat.mul_pos hP (hμ j)) j
  obtain ⟨k, hk, a, ha, hab, hak⟩ := exists_discCoordinate (isHolomorphicMap_coord (u := u) 1)
    (fun s hs => by
      obtain ⟨θ, -, h1⟩ := exists_coord_eq_exp hP hQ hμ hu hs
      rw [h1, hnorm]) (fun c => by
      obtain ⟨e, e', he, -, -, -, h1⟩ :=
        toModuli_mem_fixedLocus.1 hu (Circle.exp (Complex.arg c / P))
      refine ⟨e', he, fun s =>
        (congrFun (h1 (.inr s)).1 1).trans (congrArg (· * u.coord (.inr s) 1) ?_)⟩
      show ((Circle.exp (Complex.arg c / P) ^ (P : ℤ) : Circle) : ℂ) = c
      rw [zpow_natCast, ← Circle.exp_natCast_mul, mul_div_cancel₀ _ (by exact_mod_cast hP.ne'),
        Circle.exp_arg]) (hloop 0) hp₀ hy₀
  have hper : Periodic (u.curve.loop j) 1 := fun t => ((hγ.1 j).2 t).1
  have hinj (t) (ht : t ∈ Ioo (0 : ℝ) 1) : a (u.curve.loop j t) ≠ a (u.curve.loop j 0) := by
    intro h
    obtain ⟨-, m, hm⟩ := hγ.eq_iff (hab.injOn (hK t) (hK 0) h)
    rw [zero_add] at hm
    have h1 : (0 : ℝ) < m ∧ (m : ℝ) < 1 := hm ▸ ht
    norm_cast at h1
    omega
  obtain ⟨hkμ, hsurj⟩ := eq_and_exists_of_hasWinding_pow (N := (P * μ j : ℕ))
    (a := fun t => a (u.curve.loop j t)) (ha.1.comp (hγ.1 j).1.continuous)
    (fun t => congrArg a (hper t)) (fun t => (hak _ (hK t)).2.2 (hloop t)) hinj hk
    (by exact_mod_cast Nat.mul_pos hP (hμ j))
    (by simpa only [(hak _ (hK _)).1] using u.hasWinding_coord j)
  obtain rfl : P * μ j = k := by exact_mod_cast hkμ
  -- the boundary
  have hbd (s) (hs : s ∈ connectedComponent (u.curve.loop j 0)) :
      s ∈ (𝓡∂ 2).boundary u.curve.bordered ↔ s ∈ range (u.curve.loop j) := by
    refine ⟨fun h => ?_, fun ⟨t, ht⟩ => ht ▸ hloop t⟩
    obtain ⟨t, ht⟩ := hsurj (a s) ((hak s hs).2.2 h)
    exact ⟨t, hab.injOn (hK t) hs ht⟩
  -- the coordinate `x` is a multiple of a power there
  obtain ⟨ζ, hζ, hx⟩ := exists_eq_mul_of_pow_eq hrange hP.ne' (f := fun s => u.coord (.inr s) 0)
    (g := fun s => a s ^ (Q * μ j)) (isHolomorphicMap_coord 0).1.continuousOn
    (ha.1.pow _).continuousOn (fun s ⟨t, hs⟩ => pow_ne_zero _ fun h => by
      have h1 := (hak _ (hK t)).2.2 (hloop t)
      rw [hs, h, norm_zero] at h1
      exact zero_ne_one h1) fun s ⟨t, hs⟩ => by
    obtain ⟨θ, h1, h2⟩ := exists_coord_eq_exp hP hQ hμ hu (hloop t)
    rw [(hak _ (hK t)).1, hs] at h2
    rw [← hs, h1, hs, ← Complex.exp_nat_mul, ← pow_mul, show Q * μ j * P = P * μ j * Q by ring,
      pow_mul, h2, ← Complex.exp_nat_mul]
    congr 1
    ring
  obtain ⟨η, hη, hη'⟩ := exists_pow_eq_of_coprime hPQ hP.ne' (hμ j) hζ
  have hη1 : ‖η‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk.ne').1 (by
    rw [← norm_pow, hη, norm_one])
  have hx' : ∀ s ∈ connectedComponent (u.curve.loop j 0),
      u.coord (.inr s) 0 - ζ * a s ^ (Q * μ j) = 0 := by
    refine IsHolomorphicMap.eq_zero_of_boundary (isHolomorphicMap_iff.2 ⟨(isHolomorphicMap_coord
      0).1.sub (continuous_const.mul (ha.1.pow _)), fun e he => ?_⟩) (hloop 0) fun s hs hsb => ?_
    · exact ((isHolomorphicMap_iff.1 (isHolomorphicMap_coord 0)).2 e he).sub
        (((isHolomorphicMap_iff.1 ha).2 e he).pow (Q * μ j) |>.const_mul ζ)
    · exact sub_eq_zero.2 (hx s ((hbd s hs).1 hsb))
  have hη0 : η ≠ 0 := fun h => by simp [h] at hη1
  refine ⟨fun s => η * a s, ha.comp (g := fun z => η * z)
    (differentiable_id.const_mul η).mdifferentiable, ⟨fun s hs => ?_, fun s hs s' hs' h => ?_,
    fun z hz => ?_⟩, fun s hs => ⟨?_, ?_⟩⟩
  · rw [mem_closedBall_zero_iff, norm_mul, hη1, one_mul]
    exact mem_closedBall_zero_iff.1 (hab.mapsTo hs)
  · exact hab.injOn hs hs' (mul_left_cancel₀ hη0 h)
  · obtain ⟨s, hs, h1⟩ := hab.surjOn (show η⁻¹ * z ∈ closedBall (0 : ℂ) 1 by
      rw [mem_closedBall_zero_iff, norm_mul, norm_inv, hη1, inv_one, one_mul]
      exact mem_closedBall_zero_iff.1 hz)
    exact ⟨s, hs, by beta_reduce; rw [h1, mul_inv_cancel_left₀ hη0]⟩
  · rw [norm_mul, hη1, one_mul, (hak s hs).2, hbd s hs]
  · have h1 := (u.mem_conifold (.inr s)).2 0 (base_eq_zero hP hQ hμ hu s)
    rw [mul_zero, mul_zero] at h1
    funext i
    fin_cases i
    · show u.coord (.inr s) 0 = (η * a s) ^ (Q * μ j)
      rw [mul_pow, hη', sub_eq_zero.1 (hx' s hs)]
    · show u.coord (.inr s) 1 = (η * a s) ^ (P * μ j)
      rw [mul_pow, hη, one_mul, (hak s hs).1]
    exacts [h1.1, h1.2]

end BorderedMap

end GromovWitten.FixedMaps
