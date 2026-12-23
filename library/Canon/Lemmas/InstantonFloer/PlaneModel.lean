import Canon.Geometry.Manifold.Bordism.Cobordism
import Canon.Geometry.Manifold.VectorBundle.Tangent
import Canon.Lemmas.InstantonFloer.PlaneSurface
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.LinearAlgebra.Orientation

/-!
# The plane bundles over the double of `ℝ⁴` along a plane

The planes over the two points of the double cover above a point of the plane are glued off it by
the maps `w ↦ v w̄`, where `v` is the normal coordinate.  In the frames of the bundle they are the
planes perpendicular to the first coordinate axis.
-/

open Bundle Topology MulOpposite Manifold Set
open scoped ContDiff ComplexConjugate

noncomputable section

namespace InstantonFloer.PlaneSurface

open Manifold.PlaneTube

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

/-! ### Rotations -/

/-- The rotation of `ℝ³` with a given matrix. -/
def rotate (g : SO3) : ℝ³ →ₗᵢ[ℝ] ℝ³ where
  toFun u := WithLp.toLp 2 (g.1.mulVec u.ofLp)
  map_add' u v := by
    ext1
    simp [Matrix.mulVec_add]
  map_smul' c u := by
    ext1
    simp [Matrix.mulVec_smul]
  norm_map' u := by
    have h : g.1.transpose * g.1 = 1 := by
      have := (Matrix.mem_specialUnitaryGroup_iff.1 g.2).1.1
      simpa [Matrix.star_eq_conjTranspose] using this
    have key : g.1.mulVec u.ofLp ⬝ᵥ g.1.mulVec u.ofLp = u.ofLp ⬝ᵥ u.ofLp := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, h, Matrix.vecMul_one]
    have hn : ∀ v : ℝ³, ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := fun v => by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [dotProduct, sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by
      rw [hn, hn]
      exact key)

theorem rotate_mul (g h : SO3) (u : ℝ³) : rotate (g * h) u = rotate g (rotate h u) :=
  congrArg (WithLp.toLp 2) (Matrix.mulVec_mulVec u.ofLp g.1 h.1).symm

theorem continuous_inv_SO3 : Continuous fun g : SO3 => g⁻¹ :=
  continuous_induced_rng.2 (continuous_subtype_val.star (R := Matrix (Fin 3) (Fin 3) ℝ))

theorem continuous_rotate : Continuous fun p : SO3 × ℝ³ => rotate p.1 p.2 :=
  (PiLp.continuous_toLp 2 _).comp ((continuous_subtype_val.comp continuous_fst).matrix_mulVec
    ((PiLp.continuous_ofLp 2 _).comp continuous_snd))

/-- The inclusion `(a, b) ↦ (0, a, b)`. -/
def xiPerp : ℝ² →ₗᵢ[ℝ] ℝ³ where
  toFun u := WithLp.toLp 2 ![0, u 0, u 1]
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' c u := by ext i; fin_cases i <;> simp
  norm_map' u := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_succ]

/-! ### The maps `w ↦ v w̄` -/

/-- A vector of the plane as a complex number. -/
def toC : ℝ² ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

/-- The map `ρ(v) : w ↦ v w̄`. -/
def rho : ℂ →ₗ[ℝ] ℝ² →ₗ[ℝ] ℝ² :=
  LinearMap.mk₂ ℝ (fun z w => toC.symm (z * conj (toC w)))
    (fun z z' w => by rw [add_mul, map_add]) (fun c z w => by rw [smul_mul_assoc, map_smul])
    (fun z w w' => by rw [map_add, map_add, mul_add, map_add])
    (fun c z w => by
      have : conj (c • toC w) = c • conj (toC w) := by simp
      rw [map_smul, this, mul_smul_comm, map_smul])

theorem norm_rho (z : ℂ) (w : ℝ²) : ‖rho z w‖ = ‖z‖ * ‖w‖ := by
  have h : ‖toC.symm (z * conj (toC w))‖ = ‖z‖ * ‖w‖ := by
    rw [LinearIsometryEquiv.norm_map, norm_mul, RCLike.norm_conj, LinearIsometryEquiv.norm_map]
  exact h

theorem rho_rho {z : ℂ} (hz : ‖z‖ = 1) (w : ℝ²) : rho z (rho z w) = w := by
  have h : toC.symm (z * conj (toC (toC.symm (z * conj (toC w))))) = w := by
    rw [LinearIsometryEquiv.apply_symm_apply, map_mul (starRingEnd ℂ), Complex.conj_conj,
      ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    simp
  exact h

theorem rho_apply (z : ℂ) (w : ℝ²) :
    rho z w 0 = z.re * w 0 + z.im * w 1 ∧ rho z w 1 = z.im * w 0 - z.re * w 1 := by
  have h1 : ∀ c : ℂ, (toC.symm c).ofLp = ![c.re, c.im] := Complex.orthonormalBasisOneI_repr_apply
  have h2 : toC w = w 0 + w 1 * Complex.I := Complex.orthonormalBasisOneI_repr_symm_apply w
  constructor
  · simp [rho, h1, h2]
  · simp [rho, h1, h2]
    ring

theorem continuous_rho : Continuous fun p : ℂ × ℝ² => rho p.1 p.2 := by
  have h : Continuous fun p : ℂ × ℝ² => toC.symm (p.1 * conj (toC p.2)) := by fun_prop
  exact h

/-! ### Orientations -/

theorem det_pos_iff {e c : Module.Basis (Fin 2) ℝ ℝ²} :
    c.orientation = e.orientation ↔
      0 < (e 0 0 * e 1 1 - e 0 1 * e 1 0) * (c 0 0 * c 1 1 - c 0 1 * c 1 0) := by
  let s : Module.Basis (Fin 2) ℝ ℝ² := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hs : ∀ f : Fin 2 → ℝ², s.det f = f 0 0 * f 1 1 - f 0 1 * f 1 0 := fun f => by
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    simp [s, Module.Basis.toMatrix_apply]
    ring
  have h : s.det c = s.det e * e.det c := by
    conv_lhs => rw [s.det.eq_smul_basis_det e]
    simp
  rw [eq_comm, Module.Basis.orientation_eq_iff_det_pos, ← hs, ← hs, h]
  have h0 : s.det e ≠ 0 := (s.isUnit_det e).ne_zero
  rw [← mul_assoc]
  exact (mul_pos_iff_of_pos_left (mul_self_pos.2 h0)).symm

/-- The maps `ρ(v)` reverse orientation. -/
theorem orientation_eq_neg {z : ℂ} {c c' : Module.Basis (Fin 2) ℝ ℝ²}
    (h : ∀ j, c j = rho z (c' j)) : c.orientation = -c'.orientation := by
  refine (c'.orientation_ne_iff_eq_neg _).1 fun h' => ?_
  have h1 := det_pos_iff.1 h'
  rw [h, h, (rho_apply _ _).1, (rho_apply _ _).1, (rho_apply _ _).2, (rho_apply _ _).2] at h1
  nlinarith [mul_nonneg (add_nonneg (sq_nonneg z.re) (sq_nonneg z.im))
    (sq_nonneg (c' 0 0 * c' 1 1 - c' 0 1 * c' 1 0))]

/-- The standard basis of `ℝ⁴`. -/
abbrev stdBasis : Module.Basis (Fin 4) ℝ ℝ⁴ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

/-- The standard orientation of `ℝ⁴`. -/
def orientation : TangentOrientation (𝓡 4) ℝ⁴ 4 where
  toFun _ := stdBasis.orientation
  exists_frame _ := by
    refine ⟨Set.univ, Filter.univ_mem,
      fun i x => (tangentBundleModelSpaceHomeomorph (𝓡 4)).symm (x, stdBasis i), fun i =>
        ((tangentBundleModelSpaceHomeomorph (𝓡 4)).symm.continuous.comp
          (continuous_id.prodMk continuous_const)).continuousOn, true, fun x _ => ?_⟩
    refine ⟨stdBasis, fun i => ?_, iff_of_true rfl rfl⟩
    simp only [tangentBundleModelSpaceHomeomorph_coe_symm]
    exact ⟨rfl, rfl⟩

theorem orientation_eq_std_iff {a : Module.Basis (Fin 4) ℝ ℝ⁴} {b : Fin 2 → ℝ²}
    (h0 : a 0 = inclL (b 0)) (h1 : a 1 = inclL (b 1)) :
    a.orientation = stdBasis.orientation ↔ 0 < (b 0 0 * b 1 1 - b 0 1 * b 1 0) *
      (a 2 2 * a 3 3 - a 2 3 * a 3 2) := by
  rw [eq_comm, Module.Basis.orientation_eq_iff_det_pos, Module.Basis.det_apply]
  have : (stdBasis.toMatrix a).det = (b 0 0 * b 1 1 - b 0 1 * b 1 0) *
      (a 2 2 * a 3 3 - a 2 3 * a 3 2) := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Module.Basis.toMatrix_apply, stdBasis,
      Fin.succAbove, h0, h1, inclL]
    ring
  rw [this]

/-- Evaluation at `w` carries the orientation of the normal planes to that of the planes. -/
theorem orientation_eq_iff {w : ℝ²} {b c : Module.Basis (Fin 2) ℝ ℝ²}
    {a : Module.Basis (Fin 4) ℝ ℝ⁴} (h0 : a 0 = inclL (b 0)) (h1 : a 1 = inclL (b 1))
    (h2 : c 0 = rho (normal (a 2)) w) (h3 : c 1 = rho (normal (a 3)) w) :
    a.orientation = stdBasis.orientation ↔ c.orientation = b.orientation := by
  have hw : 0 < w 0 ^ 2 + w 1 ^ 2 := by
    have hw0 : w ≠ 0 := fun h => c.ne_zero 0 (by rw [h2, h, map_zero])
    have := sq_pos_of_pos (norm_pos_iff.2 hw0)
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at this
  have hd : c 0 0 * c 1 1 - c 0 1 * c 1 0 =
      (w 0 ^ 2 + w 1 ^ 2) * (a 2 2 * a 3 3 - a 2 3 * a 3 2) := by
    rw [h2, h3, (rho_apply _ _).1, (rho_apply _ _).1, (rho_apply _ _).2, (rho_apply _ _).2]
    simp only [normal]
    ring
  rw [orientation_eq_std_iff (b := b) h0 h1, det_pos_iff, hd, mul_left_comm]
  exact (mul_pos_iff_of_pos_left hw).symm

/-! ### Normal vectors of the plane -/

theorem isSmoothImmersion_incl : IsSmoothImmersion (𝓡 2) (𝓡 4) incl := by
  refine ⟨incl.contMDiff, fun x => ?_⟩
  rw [mfderiv_incl]
  exact Function.LeftInverse.injective tangentL_inclL

theorem hasMFDerivAt_line (x u : ℝ⁴) : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4) (fun r : ℝ => x + r • u) 0
    (ContinuousLinearMap.toSpanSingleton ℝ u) :=
  ((ContinuousLinearMap.toSpanSingleton ℝ u).hasFDerivAt.const_add x).hasMFDerivAt

/-- The derivative of the standard tubular neighbourhood along the class of a vector is this vector
up to a tangent vector of the plane. -/
theorem exists_hasMFDerivAt_tube (x : ℝ²) (w : TangentSpace (𝓡 4) (incl x)) :
    ∃ u ∈ quotientNormalBundle.tangent (𝓡 2) (𝓡 4) incl x,
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4)
        (fun r : ℝ => tube (quotientNormalBundle.mk (𝓡 4) incl _ x (r • w))) 0
        (ContinuousLinearMap.toSpanSingleton ℝ (w + u)) := by
  have key (w : ℝ⁴) : ∃ u : ℝ⁴, normalL u = 0 ∧ HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4)
      (fun r : ℝ => inclL x + normalL (r • w)) 0
      (ContinuousLinearMap.toSpanSingleton ℝ (w + u)) := by
    refine ⟨-inclL (tangentL w), by rw [map_neg, normalL_inclL, neg_zero], ?_⟩
    have h : w + -inclL (tangentL w) = normalL w := by
      rw [← sub_eq_add_neg, sub_eq_iff_eq_add', inclL_tangentL_add_normalL]
    have h' : (fun r : ℝ => inclL x + normalL (r • w)) = fun r => inclL x + r • normalL w :=
      funext fun r => by rw [map_smul]
    rw [h, h']
    exact hasMFDerivAt_line _ _
  exact (key w).imp fun u h => ⟨mem_tangentSub.2 h.1, h.2⟩

theorem inner_inclL (a : ℝ²) (v : ℝ⁴) : inner ℝ (inclL a) v = inner ℝ a (tangentL v) := by
  simp [PiLp.inner_apply, inclL, tangentL, Fin.sum_univ_succ]

/-- The normal space of the plane consists of the vectors `(0, 0, a, b)`. -/
theorem mem_normalSpace {x : ℝ²} {v : ℝ⁴} :
    v ∈ normalSpace (𝓡 2) (𝓡 4) incl x ↔ tangentL v = 0 := by
  have h : v ∈ normalSpace (𝓡 2) (𝓡 4) incl x ↔ ∀ a : ℝ², inner ℝ (inclL a) v = 0 := by
    refine (Submodule.mem_orthogonal _ _).trans ⟨fun h a => h (inclL a) ⟨a, ?_⟩, ?_⟩
    · exact congrArg (fun L : ℝ² →L[ℝ] ℝ⁴ => L a) (mfderiv_incl x)
    · rintro h _ ⟨a, rfl⟩
      have := congrArg (fun L : ℝ² →L[ℝ] ℝ⁴ => L a) (mfderiv_incl x)
      refine (congrArg (fun u : ℝ⁴ => inner ℝ u v) this).trans (h a)
  simp only [h, inner_inclL]
  exact ⟨fun h => inner_self_eq_zero.1 (h _), fun h a => by rw [h, inner_zero_right]⟩

/-- The normal coordinate as a linear map. -/
def normalC : ℝ⁴ →ₗ[ℝ] ℂ where
  toFun := normal
  map_add' v w := rfl
  map_smul' c v := by
    refine Complex.ext ?_ ?_ <;> simp [normal]

/-- The normal coordinate of a normal vector. -/
def normalCoordAt (x : ℝ²) : normalSpace (𝓡 2) (𝓡 4) incl x →ₗ[ℝ] ℂ :=
  normalC.comp (Submodule.subtype (normalSpace (𝓡 2) (𝓡 4) incl x))

theorem norm_normalC {v : ℝ⁴} (h : tangentL v = 0) : ‖normalC v‖ = ‖v‖ := by
  have h0 : v 0 = 0 := congrArg (fun u : ℝ² => u 0) h
  have h1 : v 1 = 0 := congrArg (fun u : ℝ² => u 1) h
  rw [EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq]
  simp [Fin.sum_univ_succ, h0, h1]
  rfl

theorem norm_normalCoordAt {x : ℝ²} (v : normalSpace (𝓡 2) (𝓡 4) incl x) :
    ‖normalCoordAt x v‖ = ‖v‖ :=
  (norm_normalC (mem_normalSpace.1 v.2)).trans norm_tangentSpace_vectorSpace.symm

/-! ### The planes in the frames -/

theorem rotate_clutchingMap {z : ℂ} (hz : z ≠ 0) (w : ℝ²) :
    rotate (clutchingMap z) (xiPerp w) = xiPerp (rho (‖z‖⁻¹ • z) w) := by
  have h1 : ∀ c : ℂ, (toC.symm c).ofLp = ![c.re, c.im] := Complex.orthonormalBasisOneI_repr_apply
  have h2 : toC w = w 0 + w 1 * Complex.I := Complex.orthonormalBasisOneI_repr_symm_apply w
  ext i
  fin_cases i <;>
    simp [rotate, xiPerp, rho, clutchingMap, dotProduct, Fin.sum_univ_three,
      Complex.cos_arg hz, Complex.sin_arg, h1, h2] <;>
    ring

theorem twist_mul_clutchingMap (b : Bool) (z : ℂ) : twist b z * clutchingMap z = twist (!b) z := by
  cases b
  exacts [clutchingMap_mul_self z, one_mul _]

theorem rotate_twist_rho (g : SO3) (b : Bool) {z : ℂ} (hz : z ≠ 0) (w : ℝ²) :
    rotate (g * twist b z) (xiPerp (rho (‖z‖⁻¹ • z) w)) = rotate (g * twist (!b) z) (xiPerp w) := by
  rw [← rotate_clutchingMap hz, ← rotate_mul, mul_assoc, twist_mul_clutchingMap]

/-- A point of the bundle in the frame over its sheet. -/
theorem frame_eq {x : ℝ²} {b : Bool} {v : ℝ⁴} (hv : tangentL v = 0) {r : Total}
    (hr : r.pt = NonHausdorffDouble.ofSection (fun _ => (x, b)) (inclL x + normalL v)) :
    frame b (inclL x + v, (twist b (normal v))⁻¹ * r.fr) = r := by
  have hv' : normalL v = v := by simpa [hv] using inclL_tangentL_add_normalL v
  have hn : normal (inclL x + v) = normal v := by
    refine Complex.ext ?_ ?_ <;> simp [normal, inclL]
  refine Total.ext ?_ (by simp [frame, hn])
  rw [hr, hv']
  refine double_ext ?_
  by_cases h : inclL x + v ∈ range incl
  · have hx : tangentL (inclL x + v) = x := by rw [map_add, tangentL_inclL, hv, add_zero]
    simp [frame, toSum_lift_of_mem h, NonHausdorffDouble.ofSection, h, hx]
  · simp [frame, toSum_lift_of_notMem h, NonHausdorffDouble.ofSection, h]

theorem continuous_rotate_frame {T : Type} [TopologicalSpace T] {x u : T → ℝ²} {b : T → Bool}
    {v : T → ℝ⁴} {r : T → Total} (hv : ∀ s, tangentL (v s) = 0)
    (hr : ∀ s, (r s).pt = NonHausdorffDouble.ofSection (fun _ => (x s, b s))
      (inclL (x s) + normalL (v s)))
    (hb : Continuous b) (hu : Continuous u) (hr' : Continuous r) :
    Continuous fun s => rotate ((r s).fr⁻¹ * twist (b s) (normal (v s))) (xiPerp (u s)) := by
  refine continuous_iff_continuousAt.2 fun s₀ => ?_
  have hb' : ∀ᶠ s in 𝓝 s₀, b s = b s₀ :=
    hb.continuousAt.preimage_mem_nhds ((isOpen_discrete {b s₀}).mem_nhds rfl)
  have hf : ContinuousAt (fun s => (inclL (x s) + v s, (twist (b s₀) (normal (v s)))⁻¹ * (r s).fr))
      s₀ := by
    refine (isOpenEmbedding_frame (b s₀)).isInducing.continuousAt_iff.2 ?_
    refine hr'.continuousAt.congr (hb'.mono fun s hs => ?_)
    rw [← hs]
    exact (frame_eq (hv s) (hr s)).symm
  have h0 := (continuous_inv_SO3.continuousAt.comp hf.snd).prodMk
    (xiPerp.continuous.comp hu).continuousAt
  have h := continuous_rotate.continuousAt.comp h0
  refine h.congr (hb'.mono fun s hs => ?_)
  simp [hs]

theorem isDoubleCover_fst : IsDoubleCover (Prod.fst : ℝ² × Bool → ℝ²) := by
  have h : ∀ k, IsEvenlyCovered (Prod.fst : ℝ² × Bool → ℝ²) k Bool := fun k =>
    ⟨inferInstance, Set.univ, trivial, isOpen_univ, isOpen_univ,
      (Homeomorph.Set.univ _).trans
        ((Homeomorph.Set.univ ℝ²).symm.prodCongr (Homeomorph.refl Bool)), fun _ => rfl⟩
  refine ⟨fun k => (h k).to_isEvenlyCovered_preimage, fun k => ?_⟩
  rw [← Nat.card_congr (h k).fiberHomeomorph.toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_bool]

end InstantonFloer.PlaneSurface
