/-
Cocycles of constants with values in an acyclic flat bundle are coboundaries, with bounds.
-/
import Canon.Lemmas.Gauge.CylinderDecay.GapEnergy
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.PathConnected

/-!
# Constants on the overlaps of the boxes

For an acyclic constant cocycle `c` a family of fibre elements, one for each pair of inner boxes
that meet, that satisfies the cocycle identity is a coboundary: the closed one-form
`d (∑ δ, φ δ • z γ δ)` has a primitive.  By finite dimension a family that satisfies the identity
up to an error is a coboundary up to a multiple of the error.

## Main results

* `Gauge.CylinderDecay.Model.exists_coboundary_of_cocycle`: cocycles are coboundaries.
* `Gauge.CylinderDecay.Model.exists_coboundary_le`: near cocycles are near coboundaries.
-/

open scoped RealInnerProductSpace ContDiff Topology
open Filter Set MeasureTheory Function

noncomputable section

namespace Gauge.CylinderDecay

/-- The chain rule for a partial derivative of a map with values in a normed space. -/
theorem pd_comp_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {h : Coord → V}
    {f : Coord → Coord} {x : Coord} (hh : DifferentiableAt ℝ h (f x))
    (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    pd i (fun y => h (f y)) x = ∑ j, jac f x i j • pd j h (f x) := by
  have e : pd i (fun y => h (f y)) x = fderiv ℝ h (f x) (pd i f x) := by
    rw [pd, show (fun y => h (f y)) = h ∘ f from rfl, fderiv_comp x hh hf]
    rfl
  rw [e]
  conv_lhs => rw [pi_eq_sum_univ' (pd i f x)]
  simp only [map_sum, map_smul, jac, Matrix.of_apply, pd]

/-- A continuous linear map passes through a partial derivative. -/
theorem pd_map_comp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (L : V →L[ℝ] W) {h : Coord → V} {x : Coord} (hh : DifferentiableAt ℝ h x)
    (i : Fin 3) : pd i (fun y => L (h y)) x = L (pd i h x) := by
  simp only [pd]
  rw [show (fun y => L (h y)) = L ∘ h from rfl,
    (L.hasFDerivAt.comp x hh.hasFDerivAt).fderiv]
  rfl

/-- A function with vanishing partial derivatives on an open box is constant there. -/
theorem eq_of_pd_eq_zero_openBox {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {lo hi : Coord} {f : Coord → V} (hf : DifferentiableOn ℝ f (openBox lo hi))
    (h : ∀ i, ∀ x ∈ openBox lo hi, pd i f x = 0) {x y : Coord} (hx : x ∈ openBox lo hi)
    (hy : y ∈ openBox lo hi) : f x = f y := by
  refine (isOpen_openBox lo hi).is_const_of_fderiv_eq_zero
    (convex_pi fun i _ => convex_Ioo (lo i) (hi i)).isPreconnected hf (fun z hz => ?_) hx hy
  refine ContinuousLinearMap.coe_injective
    (LinearMap.pi_ext' fun k => LinearMap.ext_ring ?_)
  simpa [pd] using h k z hz

/-- A linear relation between finite-dimensional spaces comes with a bound: if `P` maps the kernel
of `L` into the range of `D`, then `P z` is within a multiple of `L z` of the image of an element
bounded by `z`. -/
theorem exists_bound_of_ker_le {Z W B : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] (L : Z →ₗ[ℝ] W)
    (D : B →ₗ[ℝ] Z) (P : Z →ₗ[ℝ] Z) (h : ∀ z, L z = 0 → P z ∈ LinearMap.range D) :
    ∃ C, 0 ≤ C ∧ ∀ z, ∃ b, ‖b‖ ≤ C * ‖z‖ ∧ ‖P z - D b‖ ≤ C * ‖L z‖ := by
  obtain ⟨T₀, hT₀⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨T, hT⟩ := LinearMap.exists_extend T₀
  obtain ⟨R₀, hR₀⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  obtain ⟨R, hR⟩ := LinearMap.exists_extend R₀
  have hLT : ∀ z, L (T (L z)) = L z := fun z => by
    have e1 : T (L z) = T₀ (L.rangeRestrict z) :=
      LinearMap.congr_fun hT (L.rangeRestrict z)
    rw [e1]
    exact congrArg Subtype.val (LinearMap.congr_fun hT₀ (L.rangeRestrict z))
  have hDR : ∀ v ∈ LinearMap.range D, D (R v) = v := by
    rintro _ ⟨b, rfl⟩
    have e1 : R (D b) = R₀ (D.rangeRestrict b) :=
      LinearMap.congr_fun hR (D.rangeRestrict b)
    rw [e1]
    exact congrArg Subtype.val (LinearMap.congr_fun hR₀ (D.rangeRestrict b))
  set S : Z →L[ℝ] B :=
    LinearMap.toContinuousLinearMap (R ∘ₗ P ∘ₗ (LinearMap.id - T ∘ₗ L))
  set U : W →L[ℝ] Z := LinearMap.toContinuousLinearMap (P ∘ₗ T)
  refine ⟨max ‖S‖ ‖U‖, le_max_of_le_left (norm_nonneg _), fun z => ⟨S z, ?_, ?_⟩⟩
  · exact (S.le_opNorm z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have hker : P (z - T (L z)) ∈ LinearMap.range D := h _ (by simp [hLT])
    have e : P z - D (S z) = U (L z) := by
      have h1 : D (S z) = P (z - T (L z)) := hDR _ hker
      rw [h1, map_sub, sub_sub_cancel]
      rfl
    rw [e]
    exact (U.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- The square of the norm of a finite family is at most the sum of the squares. -/
theorem pi_norm_sq_le_sum {κ : Type*} [Fintype κ] {V : Type*} [NormedAddCommGroup V] (f : κ → V) :
    ‖f‖ ^ 2 ≤ ∑ i, ‖f i‖ ^ 2 := by
  have h0 : 0 ≤ ∑ i, ‖f i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [← Real.sq_sqrt h0]
  refine pow_le_pow_left₀ (norm_nonneg _)
    ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_) 2
  exact Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (f := fun i => ‖f i‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

namespace Model

variable {ι : Type*} [Fintype ι] (Y : Model ι)

/-- Every inner box has a point. -/
theorem exists_mem_innerBox (γ : ι) : ∃ x, x ∈ Y.innerBox γ :=
  ⟨fun i => (Y.lo γ i + Y.hi γ i) / 2, fun i _ =>
    ⟨by linarith [Y.lo_lt_hi γ i], by linarith [Y.lo_lt_hi γ i]⟩⟩

/-- An inner box that meets another lies in the overlap and goes into the outer box. -/
theorem meets_near {γ δ : ι} (h : Y.Meets γ δ) :
    Icc (Y.lo δ) (Y.hi δ) ⊆ Y.O δ γ ∧
      MapsTo (Y.τ δ γ) (Icc (Y.lo δ) (Y.hi δ)) (Y.outerBox γ) :=
  Y.near γ δ h

/-- Three inner boxes with a common point meet in pairs. -/
theorem MeetsThree.meets {γ δ ε : ι} (h : Y.MeetsThree γ δ ε) :
    Y.Meets γ δ ∧ Y.Meets γ ε ∧ Y.Meets δ ε := by
  obtain ⟨x, hx, ⟨h1, h2⟩, h3, h4⟩ := h
  refine ⟨⟨x, hx, h1, h2⟩, ⟨x, hx, h3, h4⟩, ?_⟩
  obtain ⟨h5, h6⟩ := Y.τ_trans δ γ ε (Y.τ γ δ x) (Y.τ_mem γ δ h1) (by rwa [Y.τ_τ h1])
  refine ⟨Y.τ γ δ x, h2, h5, ?_⟩
  rw [h6, Y.τ_τ h1]
  exact h4

/-- Where a function of the partition does not vanish, the inner boxes meet. -/
theorem mem_of_φ_ne_zero {γ δ : ι} {x : Coord} (hx : x ∈ Y.Q γ) (h : Y.φ γ δ x ≠ 0) :
    x ∈ Y.O γ δ ∧ Y.τ γ δ x ∈ Y.innerBox δ := by
  have hO : x ∈ Y.O γ δ := by
    by_contra hn
    exact h (Y.φ_eq_zero γ δ x hx hn)
  refine ⟨hO, Y.φ_support δ (subset_tsupport _ ?_)⟩
  rwa [mem_support, ← Y.φ_trans γ δ δ x hO]

/-- **Cocycles with values in an acyclic flat bundle are coboundaries.** -/
theorem exists_coboundary_of_cocycle {c : ι → ι → (Fib →L[ℝ] Fib)} (hac : Y.IsAcyclic c) {z : ι → ι → Fib}
    (hz : ∀ γ δ ε, Y.MeetsThree γ δ ε → z γ ε = z γ δ + c γ δ (z δ ε)) :
    ∃ b : ι → Fib, ∀ γ δ, Y.Meets γ δ → z γ δ = b γ - c γ δ (b δ) := by
  set σ : ι → Coord → Fib := fun γ x => ∑ δ, Y.φ γ δ x • z γ δ with hσ
  have hσs : ∀ γ, ContDiffOn ℝ ∞ (σ γ) (Y.Q γ) := fun γ =>
    ContDiffOn.sum fun δ _ => (Y.φ_smoothOn γ δ).smul contDiffOn_const
  have hbox : ∀ γ, IsOpen (Y.innerBox γ) := fun γ => isOpen_openBox _ _
  have key : ∀ γ δ x, x ∈ Y.innerBox γ → x ∈ Y.O γ δ → Y.τ γ δ x ∈ Y.innerBox δ →
      σ γ x = c γ δ (σ δ (Y.τ γ δ x)) + z γ δ := by
    intro γ δ x hx h1 h2
    have hq := Y.innerBox_subset_Q γ hx
    have e : σ γ x = ∑ ε, Y.φ γ ε x • (z γ δ + c γ δ (z δ ε)) := by
      refine Finset.sum_congr rfl fun ε _ => ?_
      rcases eq_or_ne (Y.φ γ ε x) 0 with h0 | h0
      · simp [h0]
      · obtain ⟨h3, h4⟩ := Y.mem_of_φ_ne_zero hq h0
        rw [hz γ δ ε ⟨x, hx, ⟨h1, h2⟩, h3, h4⟩]
    rw [e]
    simp only [hσ, smul_add, Finset.sum_add_distrib, map_sum, map_smul]
    rw [← Finset.sum_smul, Y.φ_sum γ x hq, one_smul, add_comm]
    simp only [Y.φ_trans γ δ _ x h1]
  obtain ⟨ζ, hζs, hζd, hζc⟩ := hac (fun γ i => pd i (σ γ))
    (fun γ i => (contDiffOn_pd (Y.isOpen_Q γ) (hσs γ) i).mono (Y.innerBox_subset_Q γ))
    (fun γ i j x hx => pd_comm (Y.isOpen_Q γ) (hσs γ) (Y.innerBox_subset_Q γ hx) i j)
    (fun γ δ x hx h1 h2 i => by
      have hev : σ γ =ᶠ[𝓝 x] fun y => c γ δ (σ δ (Y.τ γ δ y)) + z γ δ := by
        have ho : IsOpen (Y.innerBox γ ∩ (Y.O γ δ ∩ Y.τ γ δ ⁻¹' Y.innerBox δ)) :=
          (hbox γ).inter
            ((Y.τ_smooth γ δ).continuousOn.isOpen_inter_preimage (Y.isOpen_O γ δ) (hbox δ))
        filter_upwards [ho.mem_nhds ⟨hx, h1, h2⟩] with y hy using key γ δ y hy.1 hy.2.1 hy.2.2
      have hd := differentiableAt_of_contDiffOn (Y.isOpen_Q δ) (hσs δ)
        (Y.innerBox_subset_Q δ h2)
      have hdt : DifferentiableAt ℝ (fun y => σ δ (Y.τ γ δ y)) x :=
        hd.comp x (Y.differentiableAt_τ h1)
      have hcd : DifferentiableAt ℝ (fun y => c γ δ (σ δ (Y.τ γ δ y))) x :=
        (c γ δ).differentiableAt.comp x hdt
      rw [pd_congr hev i, pd_add hcd (differentiableAt_const _),
        pd_map_comp (c γ δ) hdt i, pd_comp_smul hd (Y.differentiableAt_τ h1) i]
      simp [pd])
  choose p hp using Y.exists_mem_innerBox
  refine ⟨fun γ => σ γ (p γ) - ζ γ (p γ), fun γ δ hm => ?_⟩
  have hcon : ∀ γ, ∀ x ∈ Y.innerBox γ, σ γ x - ζ γ x = σ γ (p γ) - ζ γ (p γ) := by
    intro γ x hx
    have d1 : ∀ y ∈ Y.innerBox γ, DifferentiableAt ℝ (σ γ) y := fun y hy =>
      differentiableAt_of_contDiffOn (Y.isOpen_Q γ) (hσs γ) (Y.innerBox_subset_Q γ hy)
    have d2 : ∀ y ∈ Y.innerBox γ, DifferentiableAt ℝ (ζ γ) y := fun y hy =>
      differentiableAt_of_contDiffOn (hbox γ) (hζs γ) hy
    refine eq_of_pd_eq_zero_openBox (f := fun y => σ γ y - ζ γ y) (fun y hy =>
      ((d1 y hy).sub (d2 y hy)).differentiableWithinAt) (fun i y hy => ?_) hx (hp γ)
    rw [pd_sub (d1 y hy) (d2 y hy), ← hζd γ i y hy, sub_self]
  obtain ⟨x, hx, h1, h2⟩ := hm
  show z γ δ = σ γ (p γ) - ζ γ (p γ) - c γ δ (σ δ (p δ) - ζ δ (p δ))
  rw [← hcon γ x hx, ← hcon δ _ h2, key γ δ x hx h1 h2, hζc γ δ x hx h1 h2, map_sub]
  abel

open Classical in
/-- **Near cocycles are near coboundaries.**  Constants that satisfy the cocycle identity up to
errors are, up to a multiple of the errors, the coboundary of constants bounded by them. -/
theorem exists_coboundary_le {c : ι → ι → (Fib →L[ℝ] Fib)} (hac : Y.IsAcyclic c) :
    ∃ C, 0 ≤ C ∧ ∀ z : ι → ι → Fib, ∃ b : ι → Fib,
      (∀ γ, ‖b γ‖ ^ 2 ≤ C * ∑ α, ∑ β, ‖z α β‖ ^ 2) ∧
      ∀ γ δ, Y.Meets γ δ → ‖z γ δ - (b γ - c γ δ (b δ))‖ ^ 2 ≤
        C * ∑ α, ∑ β, ∑ ε, if Y.MeetsThree α β ε then
          ‖z α ε - z α β - c α β (z β ε)‖ ^ 2 else 0 := by
  let L : (ι → ι → Fib) →ₗ[ℝ] (ι → ι → ι → Fib) :=
    { toFun := fun z α β ε =>
        if Y.MeetsThree α β ε then z α ε - z α β - c α β (z β ε) else 0
      map_add' := fun z z' => by
        funext α β ε
        simp only [Pi.add_apply, map_add]
        split_ifs <;> abel
      map_smul' := fun r z => by
        funext α β ε
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
        split_ifs <;> simp [smul_sub] }
  let P : (ι → ι → Fib) →ₗ[ℝ] (ι → ι → Fib) :=
    { toFun := fun z α β => if Y.Meets α β then z α β else 0
      map_add' := fun z z' => by
        funext α β
        simp only [Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun r z => by
        funext α β
        simp only [Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }
  let D : (ι → Fib) →ₗ[ℝ] (ι → ι → Fib) :=
    { toFun := fun b α β => if Y.Meets α β then b α - c α β (b β) else 0
      map_add' := fun b b' => by
        funext α β
        simp only [Pi.add_apply, map_add]
        split_ifs <;> abel
      map_smul' := fun r b => by
        funext α β
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
        split_ifs <;> simp [smul_sub] }
  obtain ⟨C, hC, h⟩ := exists_bound_of_ker_le L D P fun z hz => by
    obtain ⟨b, hb⟩ := Y.exists_coboundary_of_cocycle hac (z := z) fun α β ε hm => by
      have h0 : L z α β ε = 0 := by rw [hz]; rfl
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, if_pos hm] at h0
      rwa [sub_sub, sub_eq_zero] at h0
    refine ⟨b, ?_⟩
    funext α β
    simp only [P, D, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hm
    · exact (hb α β hm).symm
    · rfl
  refine ⟨C ^ 2, sq_nonneg C, fun z => ?_⟩
  obtain ⟨b, hb1, hb2⟩ := h z
  refine ⟨b, fun γ => ?_, fun γ δ hm => ?_⟩
  · calc ‖b γ‖ ^ 2 ≤ (C * ‖z‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm b γ).trans hb1) 2
      _ ≤ _ := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left ((pi_norm_sq_le_sum z).trans
            (Finset.sum_le_sum fun α _ => pi_norm_sq_le_sum (z α))) (sq_nonneg C)
  · have e : z γ δ - (b γ - c γ δ (b δ)) = (P z - D b) γ δ := by
      simp [P, D, hm]
    have hL : ∀ α β ε, ‖L z α β ε‖ ^ 2 =
        if Y.MeetsThree α β ε then ‖z α ε - z α β - c α β (z β ε)‖ ^ 2 else 0 := by
      intro α β ε
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs <;> simp
    simp only [← hL]
    calc ‖z γ δ - (b γ - c γ δ (b δ))‖ ^ 2 ≤ (C * ‖L z‖) ^ 2 := by
          rw [e]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (((norm_le_pi_norm ((P z - D b) γ) δ).trans (norm_le_pi_norm (P z - D b) γ)).trans hb2) 2
      _ ≤ _ := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left ((pi_norm_sq_le_sum (L z)).trans
            (Finset.sum_le_sum fun α _ => (pi_norm_sq_le_sum (L z α)).trans
              (Finset.sum_le_sum fun β _ => pi_norm_sq_le_sum (L z α β)))) (sq_nonneg C)

end Model

end Gauge.CylinderDecay

end
