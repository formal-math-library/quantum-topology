/-
The hyperelliptic sphere in the symmetric square of a hyperelliptic curve.
-/
import Canon.Lemmas.FloerAnalysis.Diag.HyperellipticType
import Canon.Lemmas.FloerAnalysis.Diag.SphereConstant
import Canon.Lemmas.RiemannSurface.SphereCharts
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The hyperelliptic sphere

A hyperelliptic curve is a double cover of the Riemann sphere.  Each point of the sphere has an
unordered pair of points over it, equal at a branch point, and this gives a map of the sphere into
the symmetric square of the curve.  Off the branch points the two points move holomorphically, and
so does their pair; at a branch point the pair is continuous, hence holomorphic.  The sum of the
coordinates of the two points is twice the coordinate of the point below them, so the derivative of
the map does not vanish.

## Main definitions

* `FloerAnalysis.Diag.Hyperelliptic.fibre`: the pair of the points over a point of one of the two
  affine pieces.
* `FloerAnalysis.Diag.Hyperelliptic.sphere`: the hyperelliptic sphere.

## Main results

* `FloerAnalysis.Diag.Hyperelliptic.mdifferentiable_fibre`: the pair is holomorphic.
* `FloerAnalysis.Diag.Hyperelliptic.mdifferentiable_sphere`,
  `FloerAnalysis.Diag.Hyperelliptic.isClosedEmbedding_sphere`: the hyperelliptic sphere is a
  holomorphic embedding.
-/

open Filter Function Polynomial Set SymmetricProductSpace Topology
open scoped Manifold ContDiff

noncomputable section

/-! ### Moving tuples of points -/

namespace SymmetricProductSpace

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- An unordered tuple of points that move holomorphically moves holomorphically. -/
theorem mdifferentiableAt_mk_comp {p : ℂ → Fin d → S} {z : ℂ}
    (hp : ∀ k, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w => p w k) z) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ)
      (fun w => (mk (p w) : SymmetricProductSpace S d)) z := by
  refine mdifferentiableAt_iff_target.2 ⟨mk.continuous.continuousAt.comp
    (continuousAt_pi.2 fun k => (hp k).continuousAt), ?_⟩
  obtain ⟨hφ, hsrc⟩ :=
    Classical.choose_spec (exists_mem_maximalAtlas_forall_mem_source (mk (p z)))
  set φ := Classical.choose (exists_mem_maximalAtlas_forall_mem_source (mk (p z)))
  have hk : ∀ k, DifferentiableAt ℂ (fun w => φ (p w k)) z := fun k =>
    mdifferentiableAt_iff_differentiableAt.1
      (((contMDiffAt_of_mem_maximalAtlas hφ (hsrc _ (mem_points_mk.2 ⟨k, rfl⟩))).mdifferentiableAt
        (by simp)).comp z (hp k))
  refine mdifferentiableAt_iff_differentiableAt.2 ?_
  refine (differentiableAt_coefficients_id_mk (differentiableAt_pi.2 hk)).congr_of_eventuallyEq
    (Eventually.of_forall fun w => ?_)
  funext i
  exact (coefficients_mk φ (p w) i).trans
    (coefficients_mk (fun z : ℂ => z) (fun k => φ (p w k)) i).symm

/-- The sum of a function over the points of an unordered tuple is holomorphic where the function
is holomorphic at the points. -/
theorem mdifferentiableAt_pointSum {f : S → ℂ} {U : Set S} (hU : IsOpen U)
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U) {s : SymmetricProductSpace S d}
    (hs : ∀ x ∈ points s, x ∈ U) :
    MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ)
      (FloerAnalysis.Diag.pointSum f : SymmetricProductSpace S d → ℂ) s := by
  obtain ⟨φ, hφ, hsφ⟩ := exists_mem_maximalAtlas_forall_mem_source s
  set c : OpenPartialHomeomorph (SymmetricProductSpace S d) (Fin d → ℂ) := chart φ
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω (SymmetricProductSpace S d) :=
    IsManifold.subset_maximalAtlas ⟨φ, hφ, rfl⟩
  have hsc : s ∈ c.source := hsφ
  have hg : DifferentiableOn ℂ (f ∘ φ.symm) (φ.target ∩ φ.symm ⁻¹' U) := fun z hz =>
    ((mdifferentiableAt_iff_differentiableAt.1
      (((hf _ hz.2).mdifferentiableAt (hU.mem_nhds hz.2)).comp z
        (((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
          (φ.open_target.mem_nhds hz.1)).mdifferentiableAt (by simp))))).differentiableWithinAt
  have hroots : ∀ z ∈ (monicPolynomial (c s)).roots, z ∈ φ.target ∩ φ.symm ⁻¹' U := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 (roots_monicPolynomial_coefficients φ s ▸ hz)
    refine ⟨φ.map_source (hsφ x hx), ?_⟩
    rw [mem_preimage, φ.left_inv (hsφ x hx)]
    exact hs x hx
  have h1 := (mdifferentiableAt_iff_differentiableAt.2
      (analyticAt_sum_roots (φ.isOpen_inter_preimage_symm hU) hg hroots).differentiableAt).comp s
    (((contMDiffOn_of_mem_maximalAtlas hc).contMDiffAt
      (c.open_source.mem_nhds hsc)).mdifferentiableAt (by simp))
  refine h1.congr_of_eventuallyEq (Filter.eventually_of_mem (c.open_source.mem_nhds hsc) ?_)
  intro t ht
  have hr : (monicPolynomial (c t)).roots = (points t).map φ :=
    roots_monicPolynomial_coefficients φ t
  simp only [comp_apply, hr, Multiset.map_map]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun x hx => by rw [φ.left_inv (ht x hx)])

end SymmetricProductSpace

/-! ### The fibres of the double cover -/

namespace FloerAnalysis.Diag.Hyperelliptic

variable {g : ℕ}

/-- On a piece the coordinates determine the point. -/
theorem injOn_coords (k : Bool) : InjOn (coords (g := g) k) (piece k) := fun r hr s hs h =>
  val_injective (by rw [← (coords_spec hr).2, ← (coords_spec hs).2, h])

/-- A point of one piece whose first coordinate is not zero lies on both pieces. -/
theorem mem_piece_of_ne {k k' : Bool} {r : Curve g} (hr : r ∈ piece k)
    (h : (coords k r).1 ≠ 0) : r ∈ piece k' := by
  obtain ⟨p, q, Y, hpq, -, hv⟩ := exists_enc r
  obtain ⟨hf, ht, hcf, hct⟩ := coords_of_eq_enc hpq hv
  cases k <;> cases k' <;> try exact hr
  · rw [hcf (hf.1 hr)] at h
    exact ht.2 (div_ne_zero_iff.1 h).1
  · rw [hct (ht.1 hr)] at h
    exact hf.2 (div_ne_zero_iff.1 h).1

/-- A map into a piece is continuous where its coordinates are. -/
theorem continuousAt_of_coords {k : Bool} {f : ℂ → Curve g} {z : ℂ} (hf : ∀ w, f w ∈ piece k)
    (hc : ContinuousAt (fun w => coords k (f w)) z) : ContinuousAt f z := by
  refine (IsInducing.subtypeVal (t := carrier g)).continuousAt_iff.2 ?_
  exact ((continuous_param g k).continuousAt.comp hc).congr
    (Eventually.of_forall fun w => (coords_spec (hf w)).2)

/-- A map into a piece is holomorphic where its coordinates are. -/
theorem mdifferentiableAt_of_coords {k : Bool} {f : ℂ → Curve g} {z : ℂ} (hf : ∀ w, f w ∈ piece k)
    (hd : DifferentiableAt ℂ (fun w => coords k (f w)) z) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z := by
  have hc := continuousAt_of_coords hf hd.continuousAt
  refine mdifferentiableAt_iff_target.2 ⟨hc, mdifferentiableAt_iff_differentiableAt.2 ?_⟩
  obtain ⟨k', hsub, he, -⟩ := chart_mem_atlas ℂ (f z)
  have hev : ∀ᶠ w in 𝓝 z, f w ∈ (chartAt ℂ (f z)).source :=
    hc.eventually ((chartAt ℂ (f z)).open_source.mem_nhds (mem_chart_source ℂ (f z)))
  have hd' : DifferentiableAt ℂ (fun w => coords k' (f w)) z := by
    by_cases hk : k = k'
    · exact hk ▸ hd
    have h0 := (coords_of_ne hk (hf z) (hsub (mem_chart_source ℂ (f z)))).1
    refine ((hd.fst.inv h0).prodMk (hd.snd.div (hd.fst.pow (g + 1)) (pow_ne_zero _ h0)))
      |>.congr_of_eventuallyEq ?_
    filter_upwards [hev] with w hw
    exact (coords_of_ne hk (hf w) (hsub hw)).2
  rcases he with he | he
  · exact hd'.fst.congr_of_eventuallyEq (hev.mono fun w hw => he _ hw)
  · exact hd'.snd.congr_of_eventuallyEq (hev.mono fun w hw => he _ hw)

/-- The point of the curve with given coordinates on a piece. -/
def point (k : Bool) (c : {c : ℂ × ℂ // c.2 ^ 2 = poly g k c.1}) : Curve g :=
  (exists_point c.2).choose

/-- The point with given coordinates lies on its piece and has these coordinates. -/
theorem point_spec {k : Bool} (c : {c : ℂ × ℂ // c.2 ^ 2 = poly g k c.1}) :
    point k c ∈ piece k ∧ coords k (point k c) = c :=
  (exists_point c.2).choose_spec.2

/-- The two points of the curve over the point `x` of a piece of the line, for a square root `y` of
the value of the polynomial of the piece. -/
def pair {k : Bool} {x y : ℂ} (h : y ^ 2 = poly g k x) : Fin 2 → Curve g :=
  ![point k ⟨(x, y), h⟩, point k ⟨(x, -y), by simpa using h⟩]

/-- The coordinates of the two points. -/
theorem pair_spec {k : Bool} {x y : ℂ} (h : y ^ 2 = poly g k x) :
    (pair h 0 ∈ piece k ∧ coords k (pair h 0) = (x, y)) ∧
      pair h 1 ∈ piece k ∧ coords k (pair h 1) = (x, -y) :=
  ⟨point_spec _, point_spec _⟩

/-- The unordered pair of the two points does not depend on the square root. -/
theorem mk_pair_eq {k : Bool} {x y y' : ℂ} (h : y ^ 2 = poly g k x) (h' : y' ^ 2 = poly g k x) :
    (mk (pair h) : SymmetricProductSpace (Curve g) 2) = mk (pair h') := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h.trans h'.symm) with rfl | rfl
  · rfl
  · refine (mk_eq_mk_iff _ _).2 ⟨Equiv.swap 0 1, funext fun i => ?_⟩
    fin_cases i <;> simp [pair]

/-- The *fibre* of the double cover of the line over the point `x` of a piece: the unordered pair
of the two points over `x`, equal at a branch point. -/
def fibre (g : ℕ) (k : Bool) (x : ℂ) : SymmetricProductSpace (Curve g) 2 :=
  mk (pair (k := k) (x := x) (y := poly g k x ^ ((2 : ℕ) : ℂ)⁻¹)
    (Complex.cpow_nat_inv_pow _ two_ne_zero))

/-- The fibre from any square root. -/
theorem fibre_eq {k : Bool} {x y : ℂ} (h : y ^ 2 = poly g k x) : fibre g k x = mk (pair h) :=
  mk_pair_eq _ h

/-- The fibre is continuous where a square root of the polynomial is. -/
theorem continuousAt_fibre_of_sqrt {k : Bool} {σ : ℂ → ℂ} (hσ : ∀ x, σ x ^ 2 = poly g k x) {x : ℂ}
    (hc : ContinuousAt σ x) : ContinuousAt (fibre g k) x := by
  have h : fibre g k = fun x => mk (pair (hσ x)) := funext fun x => fibre_eq (hσ x)
  rw [h]
  refine mk.continuous.continuousAt.comp (continuousAt_pi.2 fun i => ?_)
  fin_cases i
  · exact continuousAt_of_coords (fun w => (pair_spec (hσ w)).1.1)
      ((continuousAt_id.prodMk hc).congr
        (Eventually.of_forall fun w => (pair_spec (hσ w)).1.2.symm))
  · exact continuousAt_of_coords (fun w => (pair_spec (hσ w)).2.1)
      ((continuousAt_id.prodMk hc.neg).congr
        (Eventually.of_forall fun w => (pair_spec (hσ w)).2.2.symm))

/-- The fibre is holomorphic where a square root of the polynomial is. -/
theorem mdifferentiableAt_fibre_of_sqrt {k : Bool} {σ : ℂ → ℂ} (hσ : ∀ x, σ x ^ 2 = poly g k x)
    {x : ℂ} (hd : DifferentiableAt ℂ σ x) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin 2 → ℂ) (fibre g k) x := by
  have h : fibre g k = fun x => mk (pair (hσ x)) := funext fun x => fibre_eq (hσ x)
  rw [h]
  refine mdifferentiableAt_mk_comp fun i => ?_
  fin_cases i
  · exact mdifferentiableAt_of_coords (fun w => (pair_spec (hσ w)).1.1)
      ((differentiableAt_id.prodMk hd).congr_of_eventuallyEq
        (Eventually.of_forall fun w => (pair_spec (hσ w)).1.2))
  · exact mdifferentiableAt_of_coords (fun w => (pair_spec (hσ w)).2.1)
      ((differentiableAt_id.prodMk hd.neg).congr_of_eventuallyEq
        (Eventually.of_forall fun w => (pair_spec (hσ w)).2.2))

/-- The fibre is holomorphic off the branch points. -/
theorem mdifferentiableAt_fibre_of_ne {k : Bool} {x : ℂ} (hx : poly g k x ≠ 0) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin 2 → ℂ) (fibre g k) x := by
  obtain ⟨y, hy⟩ : ∃ y : ℂ, y ^ 2 = poly g k x := ⟨_, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  have h0 : y ^ 2 ≠ 0 := hy ▸ hx
  refine mdifferentiableAt_fibre_of_sqrt
    (σ := fun w => y * (poly g k w / y ^ 2) ^ ((2 : ℕ) : ℂ)⁻¹) (fun w => ?_) ?_
  · rw [mul_pow, Complex.cpow_nat_inv_pow _ two_ne_zero, mul_div_cancel₀ _ h0]
  · refine (((differentiable_poly g k x).div_const _).cpow_const ?_).const_mul y
    rw [hy, div_self hx]
    exact Complex.one_mem_slitPlane

/-- The fibre is continuous. -/
theorem continuous_fibre (k : Bool) : Continuous (fibre g k) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : poly g k x = 0
  · refine continuousAt_fibre_of_sqrt (σ := fun x => poly g k x ^ ((2 : ℕ) : ℂ)⁻¹)
      (fun x => Complex.cpow_nat_inv_pow _ two_ne_zero) ?_
    have h1 := Complex.continuousAt_cpow_zero_of_re_pos (z := ((2 : ℕ) : ℂ)⁻¹) (by norm_num)
    rw [← hx] at h1
    exact h1.comp (f := fun w => (poly g k w, ((2 : ℕ) : ℂ)⁻¹))
      ((differentiable_poly g k).continuous.continuousAt.prodMk continuousAt_const)
  · exact (mdifferentiableAt_fibre_of_ne hx).continuousAt

/-- The fibre is holomorphic. -/
theorem mdifferentiable_fibre (k : Bool) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 2 → ℂ) (fibre g k) := by
  intro x
  by_cases hx : poly g k x = 0
  · have hc := (continuous_fibre (g := g) k).continuousAt (x := x)
    refine mdifferentiableAt_iff_target.2 ⟨hc, mdifferentiableAt_iff_differentiableAt.2 ?_⟩
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      ((continuousAt_extChartAt (fibre g k x)).comp hc)).differentiableAt
    have hne := (differentiable_poly g k x).hasDerivAt.eventually_ne (c := 0)
      (deriv_poly_ne_zero hx)
    have hs := hc.eventually_mem
      ((chartAt (Fin 2 → ℂ) (fibre g k x)).open_source.mem_nhds (mem_chart_source _ _))
    filter_upwards [hne, hs.filter_mono nhdsWithin_le_nhds] with w hw hws
    exact mdifferentiableAt_iff_differentiableAt.1
      ((mdifferentiableAt_extChartAt hws).comp w (mdifferentiableAt_fibre_of_ne hw))
  · exact mdifferentiableAt_fibre_of_ne hx

/-- The points of the fibre over `x` are the points of the piece with first coordinate `x`. -/
theorem mem_points_fibre {k : Bool} {x : ℂ} {r : Curve g} :
    r ∈ points (fibre g k x) ↔ r ∈ piece k ∧ (coords k r).1 = x := by
  obtain ⟨y, hy⟩ : ∃ y : ℂ, y ^ 2 = poly g k x := ⟨_, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  obtain ⟨⟨h0, c0⟩, h1, c1⟩ := pair_spec hy
  rw [fibre_eq hy, mem_points_mk]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact ⟨h0, congrArg Prod.fst c0⟩
    · exact ⟨h1, congrArg Prod.fst c1⟩
  · rintro ⟨hr, hx⟩
    have h2 := (coords_spec hr).1
    rw [hx, ← hy] at h2
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
    · exact ⟨0, injOn_coords k h0 hr (c0.trans (Prod.ext hx h).symm)⟩
    · exact ⟨1, injOn_coords k h1 hr (c1.trans (Prod.ext hx h).symm)⟩

/-- The fibres of the two pieces agree over their common part. -/
theorem fibre_inv {k k' : Bool} (hk : k ≠ k') {x : ℂ} (hx : x ≠ 0) :
    fibre g k x = fibre g k' x⁻¹ := by
  obtain ⟨y, hy⟩ : ∃ y : ℂ, y ^ 2 = poly g k x := ⟨_, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  obtain ⟨⟨h0, c0⟩, h1, c1⟩ := pair_spec hy
  have h0' := mem_piece_of_ne (k' := k') h0 (by rw [c0]; exact hx)
  have h1' := mem_piece_of_ne (k' := k') h1 (by rw [c1]; exact hx)
  have c0' := (coords_of_ne hk h0 h0').2
  have c1' := (coords_of_ne hk h1 h1').2
  rw [c0] at c0'
  rw [c1] at c1'
  have hy' : (y / x ^ (g + 1)) ^ 2 = poly g k' x⁻¹ := by
    have := (coords_spec h0').1
    rwa [c0'] at this
  rw [fibre_eq hy, fibre_eq hy']
  obtain ⟨⟨h2, c2⟩, h3, c3⟩ := pair_spec hy'
  refine congrArg mk (funext fun i => ?_)
  fin_cases i
  · exact injOn_coords k' h0' h2 (c0'.trans c2.symm)
  · have c1'' : coords k' (pair hy 1) = (x⁻¹, -(y / x ^ (g + 1))) :=
      c1'.trans (Prod.ext rfl (neg_div _ _))
    exact injOn_coords k' h1' h3 (c1''.trans c3.symm)

/-- Distinct points of the line have distinct fibres. -/
theorem fibre_injective (k : Bool) : Injective (fibre g k) := fun x x' h => by
  have hx : ∃ r, r ∈ points (fibre g k x) := by
    obtain ⟨y, hy⟩ : ∃ y : ℂ, y ^ 2 = poly g k x := ⟨_, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
    exact ⟨pair hy 0, mem_points_fibre.2 ⟨(pair_spec hy).1.1, congrArg Prod.fst (pair_spec hy).1.2⟩⟩
  obtain ⟨r, hr⟩ := hx
  exact (mem_points_fibre.1 hr).2.symm.trans (mem_points_fibre.1 (h ▸ hr)).2

/-- The sum of the first coordinates of the points of the fibre over `x` is `2 x`. -/
theorem pointSum_fibre (k : Bool) (x : ℂ) :
    pointSum (fun r => (coords k r).1) (fibre g k x) = 2 * x := by
  obtain ⟨y, hy⟩ : ∃ y : ℂ, y ^ 2 = poly g k x := ⟨_, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  rw [fibre_eq hy, pointSum_mk, Fin.sum_univ_two, (pair_spec hy).1.2, (pair_spec hy).2.2]
  ring

/-- The derivative of the fibre is injective. -/
theorem injective_mfderiv_fibre (k : Bool) (x : ℂ) :
    Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin 2 → ℂ) (fibre g k) x) := by
  have h1 : MDifferentiableAt 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ)
      (pointSum (d := 2) fun r : Curve g => (coords k r).1) (fibre g k x) :=
    mdifferentiableAt_pointSum (isOpen_piece k)
      (fun r hr => (ContinuousLinearMap.fst ℂ ℂ ℂ).mdifferentiableAt.comp_mdifferentiableWithinAt r
        (mdifferentiableOn_coords k r hr)) fun r hr => (mem_points_fibre.1 hr).1
  have h2 := h1.hasMFDerivAt.comp x (mdifferentiable_fibre k x).hasMFDerivAt
  have h3 : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) (pointSum (fun r : Curve g => (coords k r).1) ∘ fibre g k) x
      ((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ) := by
    have h : pointSum (fun r : Curve g => (coords k r).1) ∘ fibre g k = fun x => 2 * x :=
      funext (pointSum_fibre k)
    rw [h]
    exact ((hasFDerivAt_id x).const_mul (2 : ℂ)).hasMFDerivAt
  intro v w hvw
  have h4 := fun v => congrArg (fun L : ℂ →L[ℂ] ℂ => L v) (hasMFDerivAt_unique h2 h3)
  have h5 : ((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ) v = ((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ) w :=
    (h4 v).symm.trans (Eq.trans (congrArg (mfderiv 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ)
      (pointSum (d := 2) fun r : Curve g => (coords k r).1) (fibre g k x)) hvw) (h4 w))
  exact smul_right_injective ℂ (two_ne_zero (α := ℂ)) h5

/-! ### The sphere -/

open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The *hyperelliptic sphere* in the symmetric square of the hyperelliptic curve: it sends a point
of the Riemann sphere to its fibre under the double cover. -/
def sphere (g : ℕ) (x : OnePoint ℂ) : SymmetricProductSpace (Curve g) 2 :=
  x.elim (fibre g true 0) (fibre g false)

/-- In each of the two coordinates of the Riemann sphere the hyperelliptic sphere is the fibre over
a piece of the line. -/
theorem exists_sphere_chartAt_symm (x : OnePoint ℂ) :
    ∃ k, ∀ w : ℂ, sphere g ((chartAt ℂ x).symm w) = fibre g k w := by
  induction x using OnePoint.rec with
  | infty =>
    refine ⟨true, fun w => ?_⟩
    show sphere g (sphereInv (w : OnePoint ℂ)) = _
    by_cases hw : w = 0
    · subst hw
      rw [sphereInv_zero]
      rfl
    · rw [sphereInv_coe_of_ne hw]
      exact (fibre_inv Bool.false_ne_true (inv_ne_zero hw)).trans (by rw [inv_inv])
  | coe z => exact ⟨false, fun w => rfl⟩

/-- The hyperelliptic sphere is a holomorphic map with injective derivative. -/
theorem mdifferentiable_sphere :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 2 → ℂ) (sphere g) ∧
      ∀ x, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin 2 → ℂ) (sphere g) x) := by
  refine forall_and.1 fun x => ?_
  obtain ⟨k, hk⟩ := exists_sphere_chartAt_symm (g := g) x
  have hx := mem_chart_source ℂ x
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ x) x := mdifferentiableAt_extChartAt hx
  have he : sphere g =ᶠ[𝓝 x] fibre g k ∘ chartAt ℂ x := by
    filter_upwards [(chartAt ℂ x).open_source.mem_nhds hx] with y hy
    rw [comp_apply, ← hk, (chartAt ℂ x).left_inv hy]
  refine ⟨((mdifferentiable_fibre k _).comp x h1).congr_of_eventuallyEq he, ?_⟩
  rw [he.mfderiv_eq, mfderiv_comp x (mdifferentiable_fibre k _) h1]
  exact (injective_mfderiv_fibre k _).comp
    (isInvertible_mfderiv_extChartAt (I := 𝓘(ℂ)) (by simp)).injective

/-- The hyperelliptic sphere is an embedding. -/
theorem isClosedEmbedding_sphere : IsClosedEmbedding (sphere g) := by
  refine (mdifferentiable_sphere (g := g)).1.continuous.isClosedEmbedding fun x y h => ?_
  have key : ∀ z : ℂ, fibre g true 0 ≠ fibre g false z := fun z h => by
    obtain ⟨p, hp⟩ := mk_surjective (fibre g true 0)
    have hr : p 0 ∈ points (fibre g true 0) := hp ▸ mem_points_mk.2 ⟨0, rfl⟩
    exact (coords_of_ne Bool.false_ne_true.symm (mem_points_fibre.1 hr).1
      (mem_points_fibre.1 (h ▸ hr)).1).1 (mem_points_fibre.1 hr).2
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe w => exact absurd h (key w)
  | coe z =>
    induction y using OnePoint.rec with
    | infty => exact absurd h.symm (key z)
    | coe w => exact congrArg _ (fibre_injective false h)

end FloerAnalysis.Diag.Hyperelliptic

end
