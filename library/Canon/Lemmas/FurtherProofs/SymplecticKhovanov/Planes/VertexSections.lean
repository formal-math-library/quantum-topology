/-
The fibres over the vertices are crossed sections.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CornerSections
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Vertices

/-!
# The fibres over the vertices

Near the fibre over a vertex the shifted submanifold is a product with lines parallel to the axes,
and the structures are products.  So the fibre is a crossed section: the lines `x + y = 0` are the
axes turned by an eighth of a full turn.

## Main definitions

* `SymplecticKhovanov.axisMap S`: the linear map that carries the real vectors to the axes.

## Main results

* `SymplecticKhovanov.IsResolved.isCrossedSection`: the fibres are crossed sections.
* `SymplecticKhovanov.isLinearization_crossedRep`: the linearised equations of their strips.
* `SymplecticKhovanov.IsResolved.isDiscBetween_vertex_iff`: the discs over a vertex.
-/

open Set Metric HeegaardFloer SeidelSmith FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs
open scoped Manifold ContDiff Topology

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-! ### The lines -/

variable {N : ℕ} (S : Fin N → Bool)

/-- Multiplication by `1` on the planes in `S` and by `i` on the others. -/
def axisMap : (Fin N → ℂ) →L[ℝ] (Fin N → ℂ) := ContinuousLinearMap.mul ℝ (Fin N → ℂ) (corner 1 S)

/-- The angles from the axes to the lines `x + y = 0`. -/
def axisAngle (k : Fin N) : ℝ := if S k then -(Real.pi / 4) else Real.pi / 4

variable {S}

/-- The coordinates of the images. -/
theorem axisMap_apply (w : Fin N → ℂ) (k : Fin N) :
    axisMap S w k = (if S k then 1 else Complex.I) * w k := by
  change corner 1 S k * w k = _
  unfold corner
  split_ifs <;> simp

/-- The map is invertible. -/
theorem isUnit_axisMap : IsUnit (axisMap S) := by
  have h : ∀ k, corner 1 S k ≠ 0 := fun k => by
    unfold corner
    split_ifs <;> simp
  exact (Units.mk (axisMap S) (ContinuousLinearMap.mul ℝ (Fin N → ℂ) (corner 1 S)⁻¹)
    (ContinuousLinearMap.ext fun w => funext fun k => mul_inv_cancel_left₀ (h k) (w k))
    (ContinuousLinearMap.ext fun w => funext fun k => inv_mul_cancel_left₀ (h k) (w k))).isUnit

/-- The map commutes with multiplication by `i`. -/
theorem axisMap_smul_I (w : Fin N → ℂ) : axisMap S (Complex.I • w) = Complex.I • axisMap S w :=
  mul_smul_comm _ _ _

/-- The image of the real vectors. -/
theorem image_axisMap : axisMap S '' realVectors N = axes S := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩ k
    have h : (w k).im = 0 := hw k
    rw [axisMap_apply]
    split_ifs <;> simp [h]
  · intro hv
    refine ⟨fun k => if S k then v k else -Complex.I * v k, fun k => ?_, funext fun k => ?_⟩
    · have h := hv k
      change (if S k then v k else -Complex.I * v k).im = 0
      split_ifs at h ⊢ <;> simp [h]
    · rw [axisMap_apply]
      split_ifs
      · rw [one_mul]
      · rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

/-- The direction of the lines. -/
theorem exp_axisAngle (k : Fin N) : (if S k then 1 else Complex.I) *
    Complex.exp ((axisAngle S k : ℂ) * Complex.I * (1 : ℝ)) =
      ((if S k then √2 / 2 else -(√2 / 2) : ℝ) : ℂ) * (1 - Complex.I) := by
  unfold axisAngle
  rw [Complex.ofReal_one, mul_one, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  split_ifs
  · rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    ring
  · rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    linear_combination (√2 / 2 : ℂ) * Complex.I_mul_I

/-- The image of the turned real vectors. -/
theorem image_axisMap_endRotation :
    axisMap S '' (TR.endRotation (axisAngle S) 1 '' realVectors N) = antidiagonal N := by
  have key : ∀ (w : Fin N → ℂ) k, axisMap S (TR.endRotation (axisAngle S) 1 w) k =
      ((if S k then √2 / 2 else -(√2 / 2) : ℝ) : ℂ) * (1 - Complex.I) * w k := fun w k => by
    rw [axisMap_apply, TR.endRotation_apply, ← mul_assoc, exp_axisAngle]
  ext v
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩ k
    have h : (w k).im = 0 := hw k
    rw [key]
    simp [h]
  · intro hv
    refine ⟨_, ⟨fun k => ((if S k then √2 else -√2 : ℝ) * (v k).re : ℝ), fun k => rfl, rfl⟩,
      funext fun k => ?_⟩
    have h : (v k).im = -(v k).re := by linarith [show (v k).re + (v k).im = 0 from hv k]
    have h2 : (if S k then √2 / 2 else -(√2 / 2)) * ((if S k then √2 else -√2) * (v k).re) =
        (v k).re := by
      have h3 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
      split_ifs <;> linear_combination (v k).re / 2 * h3
    rw [key, mul_right_comm, ← Complex.ofReal_mul, h2]
    exact Complex.ext (by simp) (by simp [h])

/-- The angles are not multiples of `π`. -/
theorem isGeneric_axisAngle : IsGeneric (axisAngle S) := fun k n h => by
  have h1 : (if S k then -1 else 1 : ℝ) = 4 * n := by
    have := Real.pi_pos
    unfold axisAngle at h
    split_ifs at h ⊢ <;> field_simp at h <;> linarith
  have h2 : (if S k then -1 else 1 : ℤ) = 4 * n := mod_cast h1
  split_ifs at h2 <;> omega

/-! ### The tangent spaces -/

/-- The tangent vectors of the lines. -/
theorem tangentVectors_antidiagonal {ζ : Fin N → ℂ} (h : ζ ∈ antidiagonal N) :
    tangentVectors (d := N) (antidiagonal N) ζ = antidiagonal N :=
  tangentVectors_subspace
    { carrier := antidiagonal N
      add_mem' {v w} hv hw k := by
        simpa [add_add_add_comm] using congrArg₂ (· + ·) (hv k) (hw k)
      zero_mem' k := by simp
      smul_mem' c v hv k := by simpa [← mul_add] using Or.inr (hv k) } h

/-- The tangent vectors of a translate of a subspace. -/
theorem tangentVectors_sub_mem (U : Submodule ℝ (Fin N → ℂ)) (a : Fin N → ℂ) :
    tangentVectors (d := N) {ζ | ζ - a ∈ U} a = U := by
  have hc : ∀ (b : Fin N → ℂ) (c : ℝ → Fin N → ℂ), ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin N → ℂ) ∞ c →
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin N → ℂ) ∞ (fun t => c t + b) ∧
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin N → ℂ) (fun t => c t + b) 0 =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin N → ℂ) c 0 := fun b c hc =>
    ⟨(hc.contDiff.add contDiff_const).contMDiff, by
      rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, fderiv_add_const]⟩
  refine Eq.trans ?_ (tangentVectors_subspace U U.zero_mem)
  ext v
  constructor
  · rintro ⟨c, hcs, hcU, h0, rfl⟩
    refine ⟨fun t => c t + -a, (hc (-a) c hcs).1, ?_, by simp [h0],
      congrArg (fun L : ℝ →L[ℝ] Fin N → ℂ => L 1) (hc (-a) c hcs).2⟩
    rintro _ ⟨t, rfl⟩
    simpa [sub_eq_add_neg] using hcU ⟨t, rfl⟩
  · rintro ⟨c, hcs, hcU, h0, rfl⟩
    refine ⟨fun t => c t + a, (hc a c hcs).1, ?_, by simp [h0],
      congrArg (fun L : ℝ →L[ℝ] Fin N → ℂ => L 1) (hc a c hcs).2⟩
    rintro _ ⟨t, rfl⟩
    simpa using hcU ⟨t, rfl⟩

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  {L : (Fin N → Bool) → Set M} {V : Set (M × (Fin N → ℂ))} {L₀ : Set M}

namespace IsResolved

variable (hV : IsResolved (d := d) L V)
include hV

/-- The tangent vectors of the shifted submanifold over a vertex. -/
theorem tangentVectors_shift (m : M) :
    tangentVectors (d := d + N) (shiftPlanes 1 '' V) (m, vertex S) =
      joinEquiv d N '' (tangentVectors (L S) m ×ˢ axes S) := by
  rw [← tangentVectors_sub_mem (axes S) (vertex S)]
  refine (tangentVectors_congr ?_).trans (tangentVectors_prod (L S) _ (m, vertex S))
  have h : ∀ᶠ p : M × (Fin N → ℂ) in 𝓝 (m, vertex S), ∀ k, ‖p.2 k - vertex S k‖ < 1 / 4 := by
    refine Filter.eventually_all.2 fun k => ?_
    have hc : Continuous fun p : M × (Fin N → ℂ) => ‖p.2 k - vertex S k‖ := by fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (by norm_num)
  exact h.mono fun p hp => hV.mem_shift_iff fun k => (hp k).le

/-! ### The crossed sections -/

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {E : Type*} [Norm E] {ι : M → E} {R : ℝ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))}

omit hV in
/-- Away from the origins of the planes the structures are products. -/
theorem _root_.SymplecticKhovanov.eq_blockMap (hA : IsSheared (fun _ => J) (planeShears N ι R) A)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p : M × (Fin N → ℂ)} (hp : ∀ k, 1 / 2 ≤ ‖p.2 k‖) : A s p =
      (blockMap (joinSplitting d N) (J s p.1) (Gauge.mulI N) :
        (Fin (d + N) → ℂ) →L[ℝ] Fin (d + N) → ℂ) := by
  rw [hA.eq_product s hs p fun h => h.2.1.elim fun k hk => (hp k).not_gt hk]
  refine ContinuousLinearMap.ext fun V => ?_
  obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d N).surjective V
  refine (shearedMap_joinEquiv _ _ a t).trans (Eq.trans ?_ (blockMap_join _ _ (a, t)).symm)
  rw [zero_apply, add_zero]
  rfl

/-- **The fibres over the vertices are crossed sections.** -/
theorem isCrossedSection (hA : IsSheared (fun _ => J) (planeShears N ι R) A) (S : Fin N → Bool) :
    IsCrossedSection (joinSplitting d N) (axisAngle S) (fibreInclusion (vertex S))
      (fun _ => (joinSplitting d N).inr.comp (axisMap S)) J A L₀ (L S) (L₀ ×ˢ antidiagonal N)
      (shiftPlanes 1 '' V) := by
  have h0 := vertex_mem_antidiagonal S
  refine isCrossedSection_fibreInclusion isGeneric_axisAngle isUnit_axisMap axisMap_smul_I
    (fun s hs m => eq_blockMap hA hs fun k => (half_lt_norm_vertex S k).le)
    (fun m hm => ⟨hm, h0⟩) (fun m hm => hV.mem_shift_vertex_iff.2 hm) (fun m _ => ?_) fun m _ => ?_
  · rw [image_axisMap_endRotation]
    exact (tangentVectors_prod L₀ _ (m, vertex S)).trans
      (congrArg (fun U => joinEquiv d N '' (tangentVectors L₀ m ×ˢ U))
        (tangentVectors_antidiagonal h0))
  · rw [image_axisMap]
    exact hV.tangentVectors_shift m

/-! ### Discs over a vertex -/

variable (hA : IsSheared (fun _ => J) (planeShears N ι R) A) {x y : M}
include hA

omit hV in
/-- **Over a vertex linearised equations of the fibre are linearised equations of the product.** -/
theorem _root_.SymplecticKhovanov.isLinearization_crossedRep {φ : WhitneyClass L₀ (L S) x y}
    {r : StripRep d M} (hr : r.IsOver φ) (hlin : r.IsLinearization J) :
    (crossedRep (joinSplitting d N) (axisAngle S) (fibreInclusion (vertex S))
      (fun _ => (joinSplitting d N).inr.comp (axisMap S)) r).IsLinearization A := by
  have hJ := hA.isAlmostComplexPath_fibre (vertex S)
  have hI := PlaneModel.isAlmostComplexPath_smul_I N
  refine (isLinearization_crossedRep_fibreInclusion hI isUnit_axisMap
    (Sα := antidiagonal N) (Sβ := {ζ | ζ - vertex S ∈ axes S})
    (vertex_mem_antidiagonal S) (by simp)
    ((tangentVectors_antidiagonal (vertex_mem_antidiagonal S)).trans
      image_axisMap_endRotation.symm)
    ((tangentVectors_sub_mem _ _).trans image_axisMap.symm) hJ hr hlin).congr_path
      (isAlmostComplexPath_prodPath hJ hI) hA.isAlmostComplexPath
      (S := {p | ∀ k, 1 / 2 < ‖p.2 k‖}) (fun s hs p hp => ?_) fun p _ => ?_
  · exact (prodPath_apply _ _ s p).trans (eq_blockMap hA hs fun k => (hp k).le).symm
  · have ho : IsOpen {p : M × (Fin N → ℂ) | ∀ k, 1 / 2 < ‖p.2 k‖} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (by fun_prop)
    rw [ho.interior_eq]
    exact subset_closure fun k => half_lt_norm_vertex S k

/-- **The discs over a vertex** are those of the pair there. -/
theorem isDiscBetween_vertex_iff {w : C(closedBall (0 : ℂ) 1, M)} :
    IsDiscBetween (L₀ ×ˢ antidiagonal N) (shiftPlanes 1 '' V) A (x, vertex S) (y, vertex S)
      ((fibreInclusion (vertex S)).comp w) ↔ IsDiscBetween L₀ (L S) J x y w := by
  have h0 := vertex_mem_antidiagonal S
  have hh := hA.isHolomorphicDisk_iff (K := J) (w := w) (v := .const _ (vertex S)) fun z =>
    ⟨fun h => h.2.1.elim fun k hk => (half_lt_norm_vertex S k).not_gt hk, rfl⟩
  constructor
  · rintro ⟨hx, hy, ⟨h1, h2, h3, h4⟩, hu⟩
    exact ⟨⟨hx.1.1, hV.mem_shift_vertex_iff.1 hx.2⟩, ⟨hy.1.1, hV.mem_shift_vertex_iff.1 hy.2⟩,
      ⟨fun z hz => congrArg Prod.fst (h1 z hz), fun z hz => congrArg Prod.fst (h2 z hz),
        fun z hz hz' => (h3 z hz hz').1, fun z hz hz' => hV.mem_shift_vertex_iff.1 (h4 z hz hz')⟩,
      (hh.1 hu).1⟩
  · rintro ⟨hx, hy, ⟨h1, h2, h3, h4⟩, hw⟩
    exact ⟨⟨⟨hx.1, h0⟩, hV.mem_shift_vertex_iff.2 hx.2⟩, ⟨⟨hy.1, h0⟩,
      hV.mem_shift_vertex_iff.2 hy.2⟩, ⟨fun z hz => Prod.ext (h1 z hz) rfl,
        fun z hz => Prod.ext (h2 z hz) rfl, fun z hz hz' => ⟨h3 z hz hz', h0⟩,
        fun z hz hz' => hV.mem_shift_vertex_iff.2 (h4 z hz hz')⟩,
      hh.2 ⟨hw, PlaneModel.isHolomorphicDisk_constDisk _ _⟩⟩

end IsResolved

end SymplecticKhovanov
