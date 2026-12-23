/-
Orientations of surfaces in `ℝ × S³` and fields that turn their tangent planes.
-/
import Canon.Geometry.Manifold.EmbeddedSubmanifoldWithCorners
import Canon.Lemmas.InstantonFloer.StructureFields
import Canon.Lemmas.InstantonFloer.TurnField
import Canon.Lemmas.Manifold.Orientation.OfForm
import Canon.Lemmas.Manifold.Orientation.Sign
import Mathlib.Algebra.Order.Star.Real

/-!
# Orientations and fields that turn the tangent planes

A surface in `ℝ × S³` is orientable exactly when the tangent spaces of `ℝ × S³` have complex
structures along it that carry its tangent planes into themselves and vary continuously.  An
orientation chooses one of the two unit vectors on the axis of each tangent plane.  Conversely a
complex structure turns all tangent vectors of the surface to the same side.

## Main results

* `SingularInstanton.exists_turnsTangentPlanes`: **orientations give fields.**
* `SingularInstanton.nonempty_orientation_of_mapsTo`: **complex structures give orientations.**
-/

open scoped Quaternion ContDiff Topology Manifold RealInnerProductSpace
open Set Filter Matrix
open FurtherProofs.SingularCube

noncomputable section

namespace SingularInstanton

private theorem continuousAt_turnAxis {X : Type*} [TopologicalSpace X] {f g : X → Fin 4 → ℝ} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun y => turnAxis (f y) (g y)) x := by
  have h : Continuous fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => turnAxis z.1 z.2 := by
    refine continuous_pi fun k => ?_
    fin_cases k <;> simp only [turnAxis] <;> fun_prop
  exact h.continuousAt.comp (hf.prodMk hg)

/-- A square root of `-1` on a plane of `ℝ⁴` turns all vectors of the plane to the same side. -/
theorem turnAxis_mul_pos {J : Matrix (Fin 4) (Fin 4) ℝ} {a b : Fin 4 → ℝ} {α β γ δ x y : ℝ}
    (h : turnAxis a b ≠ 0) (hJ : J * J = -1) (ha : J *ᵥ a = α • a + β • b)
    (hb : J *ᵥ b = γ • a + δ • b) (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < (turnAxis (x • a + y • b) (J *ᵥ (x • a + y • b)) ⬝ᵥ turnAxis a b) *
      (turnAxis a (J *ᵥ a) ⬝ᵥ turnAxis a b) := by
  have h1 : -a = (α ^ 2 + β * γ) • a + (α * β + β * δ) • b := by
    have h0 : J *ᵥ (J *ᵥ a) = -a := by rw [mulVec_mulVec, hJ, neg_mulVec, one_mulVec]
    rw [← h0, ha, mulVec_add, mulVec_smul, mulVec_smul, ha, hb]
    module
  have h2 : α ^ 2 + β * γ = -1 := by
    have h3 := turnAxis_add_add a b (α ^ 2 + β * γ) (α * β + β * δ) 0 1
    have h4 := turnAxis_add_add a b (-1) 0 0 1
    rw [← h1] at h3
    simp only [neg_smul, one_smul, zero_smul, add_zero, zero_add, mul_one, mul_zero, sub_zero]
      at h3 h4
    refine smul_left_injective ℝ h ?_
    simp only [← h3, h4, neg_smul, one_smul]
  have h3 : α * β + β * δ = 0 := by
    have h3 := turnAxis_add_add a b 1 0 (α ^ 2 + β * γ) (α * β + β * δ)
    have h4 := turnAxis_add_add a b 1 0 (-1) 0
    rw [← h1] at h3
    simp only [neg_smul, one_smul, zero_smul, add_zero, one_mul, zero_mul, mul_zero, sub_zero]
      at h3 h4
    exact (smul_eq_zero.1 (h3.symm.trans h4)).resolve_right h
  have hβ : β ≠ 0 := fun h0 => by
    rw [h0] at h2
    nlinarith [sq_nonneg α]
  have hG : 0 < turnAxis a b ⬝ᵥ turnAxis a b := dotProduct_self_star_pos_iff.2 h
  have h4 : J *ᵥ (x • a + y • b) = (x * α + y * γ) • a + (x * β + y * δ) • b := by
    rw [mulVec_add, mulVec_smul, mulVec_smul, ha, hb]
    module
  have h5 := turnAxis_add_add a b 1 0 α β
  rw [one_smul, zero_smul, add_zero, ← ha] at h5
  rw [h4, turnAxis_add_add, h5, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have h6 : 0 < (β * x - α * y) ^ 2 + y ^ 2 := by
    rcases eq_or_ne y 0 with rfl | hy
    · simpa using sq_pos_of_ne_zero (mul_ne_zero hβ (hxy.resolve_right (by simp)))
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
  have h7 : (x * (x * β + y * δ) - y * (x * α + y * γ)) * β = (β * x - α * y) ^ 2 + y ^ 2 := by
    linear_combination (x * y) * h3 - y ^ 2 * h2
  have h8 := mul_pos h6 (mul_pos hG hG)
  rw [← h7] at h8
  linarith

/-- The components of a vector at the point `p`, in the frame of `ℝ × S³`. -/
def toComponents (p : ℝ × ℍ[ℝ]) : ℝ × ℍ[ℝ] →ₗ[ℝ] Fin 4 → ℝ where
  toFun w := vecCons w.1 fun k => ⟪w.2, p.2 * imUnit k⟫
  map_add' v w := by
    ext μ
    refine Fin.cases ?_ (fun k => ?_) μ <;> simp [inner_add_left]
  map_smul' r w := by
    ext μ
    refine Fin.cases ?_ (fun k => ?_) μ <;> simp [inner_smul_left]

theorem ofComponents_toComponents {p w : ℝ × ℍ[ℝ]} (hp : ‖p.2‖ = 1) (hw : ⟪p.2, w.2⟫ = 0) :
    ofComponents p (toComponents p w) = w :=
  Prod.ext rfl (sum_inner_smul_mul_imUnit hp hw)

variable {S : Set (ℝ × ℍ[ℝ])} [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

/-- The components of the images of the tangent vectors of the surface. -/
def tangentComponents (q : S) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] Fin 4 → ℝ :=
  toComponents q.1 ∘ₗ (mvfderiv (𝓡 2) (Subtype.val : S → ℝ × ℍ[ℝ]) q).toLinearMap

variable (hι : Manifold.IsEmbeddedSubmanifold (𝓡 2) 𝓘(ℝ, ℝ × ℍ[ℝ]) (Subtype.val : S → ℝ × ℍ[ℝ]))
include hι

/-- Functions that are constant on the surface have the derivative zero along it. -/
private theorem fderiv_mvfderiv_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ × ℍ[ℝ] → F} {q : S} {z : F} (hg : DifferentiableAt ℝ g q)
    (h : ∀ᶠ x : S in 𝓝 q, g x = z) (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ g q (mvfderiv (𝓡 2) (Subtype.val : S → ℝ × ℍ[ℝ]) q v) = 0 := by
  have h1 := mfderiv_comp_apply q hg.mdifferentiableAt
    (hι.contMDiff.mdifferentiableAt (by simp)) v
  rw [mfderiv_eq_fderiv] at h1
  refine h1.symm.trans ?_
  have h2 : (g ∘ Subtype.val : S → F) =ᶠ[𝓝 q] fun _ => z := h
  rw [h2.mfderiv_eq, mfderiv_const]
  rfl

theorem ofComponents_tangentComponents (hS : IsSurface S) (q : S)
    (v : EuclideanSpace ℝ (Fin 2)) : ofComponents q (tangentComponents q v) =
      mvfderiv (𝓡 2) (Subtype.val : S → ℝ × ℍ[ℝ]) q v := by
  refine ofComponents_toComponents (hS.1 q q.2) ?_
  have h1 := fderiv_mvfderiv_eq_zero hι (q := q) (g := fun p => ‖p.2‖ ^ 2) (z := 1)
    (differentiableAt_snd.norm_sq ℝ) (.of_forall fun x => by simp [hS.1 x x.2]) v
  have h2 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := (q : ℝ × ℍ[ℝ]))).norm_sq).fderiv
  rw [h2] at h1
  have h3 : 2 * ⟪(q : ℝ × ℍ[ℝ]).2, (mvfderiv (𝓡 2) (Subtype.val : S → ℝ × ℍ[ℝ]) q v).2⟫ = 0 := by
    simpa [-mul_eq_zero] using h1
  exact (mul_eq_zero.1 h3).resolve_left two_ne_zero

/-- The images of the tangent vectors are tangent to the surface. -/
theorem tangentComponents_mem (hS : IsSurface S) (q : S) (v : EuclideanSpace ℝ (Fin 2)) :
    tangentComponents q v ∈ tangentVectors S q := by
  have hp := hS.1 q q.2
  have hp0 := toCylinder_of_norm_eq_one hp
  obtain ⟨U, ζ, hU, hζ⟩ := hS.2 q.1.1 q.1.2 hp
  have ho := (isOpen_overCylinder hζ.1).mem_nhds (⟨fun h0 => by simp [h0] at hp, by rwa [hp0]⟩ :
    (q : ℝ × ℍ[ℝ]) ∈ overCylinder U)
  have hg := (hζ.2.1.contDiffAt ho).differentiableAt (by simp)
  rw [hζ.mem_tangentVectors_iff hS q.2 hU, surfaceDeriv_eq_fderiv hp hg,
    ofComponents_tangentComponents hι hS]
  refine fderiv_mvfderiv_eq_zero hι hg (z := 0) ?_ v
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (hζ.1.mem_nhds hU)]
    with x hx
  have hx1 := hS.1 x x.2
  simpa [hx1] using (hζ.2.2.1 x.1.1 x.1.2 hx1 hx).2 x.2

theorem tangentComponents_injective (hS : IsSurface S) (q : S) :
    Function.Injective (tangentComponents q) := fun v w h =>
  hι.injective_mfderiv q (by
    have h1 := congrArg (ofComponents q) h
    rwa [ofComponents_tangentComponents hι hS, ofComponents_tangentComponents hι hS] at h1)

/-- Near each point the images of a vector of the preferred chart there are continuous. -/
theorem continuousAt_tangentComponents (x₀ : S) (v : EuclideanSpace ℝ (Fin 2)) :
    ContinuousAt (fun x => tangentComponents x (tangentCoordChange (𝓡 2) x₀ x x v)) x₀ := by
  have h1 := (Manifold.continuousAt_mvfderiv_comp_tangentCoordChange
    ((hι.contMDiff x₀).of_le (by simp))).clm_apply (continuousAt_const (y := v))
  refine continuousAt_pi.2 fun μ => ?_
  refine Fin.cases h1.fst (fun k => ?_) μ
  exact h1.snd.inner (continuous_subtype_val.snd.continuousAt.mul continuousAt_const)

omit [IsManifold (𝓡 2) ∞ S] hι in
theorem tangentComponents_eq (q : S) (u : EuclideanSpace ℝ (Fin 2)) : tangentComponents q u =
    u 0 • tangentComponents q (EuclideanSpace.single 0 1) +
      u 1 • tangentComponents q (EuclideanSpace.single 1 1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext i
  fin_cases i <;> simp

omit hι in
/-- The axis of the tangent plane, given by the preferred chart. -/
def planeAxis (q : S) : Fin 3 → ℝ :=
  turnAxis (tangentComponents q (EuclideanSpace.single 0 1))
    (tangentComponents q (EuclideanSpace.single 1 1))

omit [IsManifold (𝓡 2) ∞ S] hι in
theorem turnAxis_tangentComponents (q : S)
    (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    turnAxis (tangentComponents q (T (EuclideanSpace.single 0 1)))
      (tangentComponents q (T (EuclideanSpace.single 1 1))) = T.det • planeAxis q := by
  rw [tangentComponents_eq q (T _), tangentComponents_eq q (T (EuclideanSpace.single 1 1)),
    turnAxis_add_add]
  congr 1
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]
  ring

theorem planeAxis_ne_zero (hS : IsSurface S) (q : S) : planeAxis q ≠ 0 := by
  intro h
  have hi := tangentComponents_injective hι hS q
  set a := tangentComponents q (EuclideanSpace.single 0 1)
  have h1 := smul_eq_smul_of_turnAxis_eq_zero h
  rw [← map_smul, ← map_smul] at h1
  have h2 := congrFun (congrArg (WithLp.ofLp) (hi h1)) 1
  have h3 : a ⬝ᵥ a = 0 := by simpa using h2
  have h4 := hi ((dotProduct_self_eq_zero.1 h3).trans (map_zero _).symm)
  simpa using congrFun (congrArg (WithLp.ofLp) h4) 0

/-- The tangent vectors of the surface are the images. -/
theorem mem_tangentVectors_iff_exists (hS : IsSurface S) {q : S} {c : Fin 4 → ℝ} :
    c ∈ tangentVectors S q ↔ ∃ v, tangentComponents q v = c := by
  refine ⟨fun hc => ?_, fun ⟨v, hv⟩ => hv ▸ tangentComponents_mem hι hS q v⟩
  have hi : LinearIndependent ℝ ![tangentComponents q (EuclideanSpace.single 0 1),
      tangentComponents q (EuclideanSpace.single 1 1)] := by
    refine LinearIndependent.pair_iff.2 fun x y h => ?_
    rw [← map_smul, ← map_smul, ← map_add] at h
    have h1 := tangentComponents_injective hι hS q (h.trans (map_zero _).symm)
    exact ⟨by simpa using congrFun (congrArg WithLp.ofLp h1) 0,
      by simpa using congrFun (congrArg WithLp.ofLp h1) 1⟩
  obtain ⟨x, y, rfl⟩ := exists_eq_add_of_mem_tangentVectors hS q.2
    (tangentComponents_mem hι hS q _) (tangentComponents_mem hι hS q _) hi hc
  exact ⟨x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1, by simp⟩

/-- **Orientations give fields:** an orientable surface in `ℝ × S³` has a continuous field of unit
vectors that turns its tangent planes. -/
theorem exists_turnsTangentPlanes (hS : IsSurface S) (o : Manifold.Orientation (𝓡 2) S) :
    ∃ n, TurnsTangentPlanes S n := by
  classical
  let κ := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation
  let u : (Fin 3 → ℝ) → Fin 3 → ℝ := fun z => (√(z ⬝ᵥ z))⁻¹ • z
  have hz {z : Fin 3 → ℝ} (h : z ≠ 0) : 0 < z ⬝ᵥ z := dotProduct_self_star_pos_iff.2 h
  have hs (x : S) : o.sign κ x = 1 ∨ o.sign κ x = -1 := by
    unfold Manifold.Orientation.sign
    split_ifs <;> simp
  let n : ℝ × ℍ[ℝ] → Fin 3 → ℝ := fun p =>
    if h : p ∈ S then o.sign κ ⟨p, h⟩ • u (planeAxis ⟨p, h⟩) else 0
  have hn (q : S) : n q = o.sign κ q • u (planeAxis q) := dif_pos q.2
  refine ⟨n, continuousOn_iff_continuous_domRestrict.2 ((continuous_congr hn).2
    (continuous_iff_continuousAt.2 fun x₀ => ?_)), fun p hp => ?_⟩
  · let m : S → Fin 3 → ℝ := fun x => turnAxis
      (tangentComponents x (tangentCoordChange (𝓡 2) x₀ x x (EuclideanSpace.single 0 1)))
      (tangentComponents x (tangentCoordChange (𝓡 2) x₀ x x (EuclideanSpace.single 1 1)))
    have hm : ContinuousAt m x₀ := continuousAt_turnAxis (continuousAt_tangentComponents hι x₀ _)
      (continuousAt_tangentComponents hι x₀ _)
    have hm1 (x : S) : m x = (tangentCoordChange (𝓡 2) x₀ x x).det • planeAxis x :=
      turnAxis_tangentComponents x _
    have hd {x : S} (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) x₀).source) :=
      Manifold.det_tangentCoordChange_mul_det (I := 𝓡 2) (mem_chart_source _ x) hx
    have hm0 : m x₀ ≠ 0 := hm1 x₀ ▸ smul_ne_zero
      (left_ne_zero_of_mul_eq_one (hd (mem_chart_source _ x₀))) (planeAxis_ne_zero hι hS x₀)
    have h1 : ContinuousAt (fun x => o.sign κ x₀ • u (m x)) x₀ := by
      have h2 : ContinuousAt (fun x => m x ⬝ᵥ m x) x₀ :=
        tendsto_finsetSum _ fun k _ => (continuousAt_pi.1 hm k).mul (continuousAt_pi.1 hm k)
      exact ((h2.sqrt.inv₀ (Real.sqrt_ne_zero'.2 (hz hm0))).smul hm).const_smul (o.sign κ x₀)
    refine h1.congr ?_
    filter_upwards [o.eventually_sign_mul_det_pos κ x₀,
      chart_source_mem_nhds (EuclideanSpace ℝ (Fin 2)) x₀] with x hx hx0
    have h2 := hd hx0
    set d := (tangentCoordChange (𝓡 2) x₀ x x).det
    have h3 : √(m x ⬝ᵥ m x) = |d| * √(planeAxis x ⬝ᵥ planeAxis x) := by
      rw [hm1, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul,
        Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self_eq_abs]
    have h4 : o.sign κ x₀ * (|d|⁻¹ * d) = o.sign κ x := by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos (h2 ▸ one_pos) with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · rw [abs_of_pos h5, inv_mul_cancel₀ h5.ne', mul_one]
        have h7 := pos_of_mul_pos_left hx h6.le
        rcases hs x with h8 | h8 <;> rcases hs x₀ with h9 | h9 <;>
          simp only [h8, h9] at h7 ⊢ <;> linarith
      · rw [abs_of_neg h5, inv_neg, neg_mul, inv_mul_cancel₀ h5.ne, mul_neg_one]
        have h7 := neg_of_mul_pos_left hx h6.le
        rcases hs x with h8 | h8 <;> rcases hs x₀ with h9 | h9 <;>
          simp only [h8, h9] at h7 ⊢ <;> linarith
    rw [← h4]
    simp only [u, h3]
    rw [hm1, mul_inv, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  · rw [hn ⟨p, hp⟩]
    set q : S := ⟨p, hp⟩
    refine ⟨?_, fun c hc => ?_⟩
    · have h1 := hz (planeAxis_ne_zero hι hS q)
      simp only [u, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      set r := √(planeAxis q ⬝ᵥ planeAxis q)
      have h2 : r⁻¹ * r⁻¹ * (planeAxis q ⬝ᵥ planeAxis q) = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt h1.le, inv_mul_cancel₀ h1.ne']
      linear_combination (o.sign κ q * o.sign κ q) * h2 + mul_self_eq_one_iff.2 (hs q)
    · obtain ⟨v, rfl⟩ := (mem_tangentVectors_iff_exists hι hS (q := q)).1 hc
      refine (mem_tangentVectors_iff_exists hι hS (q := q)).2 ?_
      have h1 (r : ℝ) (z : Fin 3 → ℝ) : turnMatrix (r • z) = r • turnMatrix z := by
        ext μ ν
        fin_cases μ <;> fin_cases ν <;> simp [turnMatrix]
      simp only [u, h1, smul_mulVec]
      rw [tangentComponents_eq q v, mulVec_add, mulVec_smul, mulVec_smul, planeAxis,
        turnMatrix_turnAxis_left, turnMatrix_turnAxis_right]
      simp only [← map_smul, ← map_sub, ← map_add]
      exact ⟨_, rfl⟩

/-- **Complex structures give orientations:** a surface in `ℝ × S³` is orientable if the tangent
spaces of `ℝ × S³` have complex structures along it that carry its tangent planes into themselves
and vary continuously. -/
theorem nonempty_orientation_of_mapsTo (hS : IsSurface S) {J : ℝ × ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ}
    (hJ : ContinuousOn J S) (hJ1 : ∀ p ∈ S, J p * J p = -1)
    (h : ∀ p ∈ S, MapsTo (J p).mulVec (tangentVectors S p) (tangentVectors S p)) :
    Nonempty (Manifold.Orientation (𝓡 2) S) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let ε : S → EuclideanSpace ℝ (Fin 2) → ℝ := fun q v =>
    turnAxis (tangentComponents q v) (J q *ᵥ tangentComponents q v) ⬝ᵥ planeAxis q
  have hpos (q : S) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) : 0 < ε q v * ε q e₀ := by
    have h1 (w : EuclideanSpace ℝ (Fin 2)) := (mem_tangentVectors_iff_exists hι hS).1
      (h q q.2 (tangentComponents_mem hι hS q w))
    obtain ⟨v₀, h2⟩ := h1 (EuclideanSpace.single 0 1)
    obtain ⟨v₁, h3⟩ := h1 (EuclideanSpace.single 1 1)
    have h4 := turnAxis_mul_pos (planeAxis_ne_zero hι hS q) (hJ1 q q.2)
      (h2.symm.trans (tangentComponents_eq q v₀)) (h3.symm.trans (tangentComponents_eq q v₁))
      (x := v 0) (y := v 1) (by
        by_contra! h0
        exact hv (by ext i; fin_cases i; exacts [h0.1, h0.2]))
    rwa [← tangentComponents_eq] at h4
  refine Exists.nonempty (Manifold.Orientation.exists_of_sign
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation (fun q => ε q e₀) fun x₀ => ?_)
  -- the sign in the preferred chart at `x₀`
  let c : S → Fin 4 → ℝ := fun x => tangentComponents x (tangentCoordChange (𝓡 2) x₀ x x e₀)
  let m : S → Fin 3 → ℝ := fun x => turnAxis (c x)
    (tangentComponents x (tangentCoordChange (𝓡 2) x₀ x x (EuclideanSpace.single 1 1)))
  have hc : ContinuousAt c x₀ := continuousAt_tangentComponents hι x₀ _
  have hm : ContinuousAt m x₀ := continuousAt_turnAxis hc (continuousAt_tangentComponents hι x₀ _)
  have hm1 (x : S) : m x = (tangentCoordChange (𝓡 2) x₀ x x).det • planeAxis x :=
    turnAxis_tangentComponents x _
  have hJc : ContinuousAt (fun x : S => J x *ᵥ c x) x₀ := by
    have h1 : ContinuousAt (fun x : S => J x) x₀ :=
      (continuousOn_iff_continuous_domRestrict.1 hJ).continuousAt
    refine continuousAt_pi.2 fun μ => ?_
    change ContinuousAt (fun x : S => ∑ ν, J x μ ν * c x ν) x₀
    exact tendsto_finsetSum _ fun ν _ =>
      (continuousAt_pi.1 (continuousAt_pi.1 h1 μ) ν).mul (continuousAt_pi.1 hc ν)
  have hδ : ContinuousAt (fun x => (turnAxis (c x) (J x *ᵥ c x) ⬝ᵥ m x) * ε x₀ e₀) x₀ :=
    ContinuousAt.mul (tendsto_finsetSum _ fun k _ => (continuousAt_pi.1
      (continuousAt_turnAxis hc hJc) k).mul (continuousAt_pi.1 hm k)) continuousAt_const
  have hT : tangentCoordChange (𝓡 2) x₀ x₀ x₀ = ContinuousLinearMap.id ℝ _ :=
    ContinuousLinearMap.ext fun v => tangentCoordChange_self (mem_extChartAt_source x₀)
  have h0 : 0 < (turnAxis (c x₀) (J x₀ *ᵥ c x₀) ⬝ᵥ m x₀) * ε x₀ e₀ := by
    simp only [c, m, hT, ContinuousLinearMap.id_apply]
    exact hpos x₀ (by simp [e₀])
  filter_upwards [hδ.eventually_const_lt h0, chart_source_mem_nhds (EuclideanSpace ℝ (Fin 2)) x₀]
    with x hx hx0
  have h2 := Manifold.det_tangentCoordChange_mul_det (I := 𝓡 2) (mem_chart_source _ x) hx0
  have h3 := hpos x (v := tangentCoordChange (𝓡 2) x₀ x x e₀) (fun h0 => by
    simp [show c x = 0 by simp only [c, h0, map_zero], turnAxis] at hx)
  rw [hm1, dotProduct_smul, smul_eq_mul] at hx
  set d := (tangentCoordChange (𝓡 2) x₀ x x).det
  set d' := (tangentCoordChange (𝓡 2) x x₀ x).det
  refine pos_of_mul_pos_right (a := (d * ε x (tangentCoordChange (𝓡 2) x₀ x x e₀)) ^ 2) ?_
    (sq_nonneg _)
  have h4 := mul_pos (mul_pos hx h3) (h2 ▸ one_pos : 0 < d * d')
  refine h4.trans_eq ?_
  simp only [ε, c]
  ring

end SingularInstanton
