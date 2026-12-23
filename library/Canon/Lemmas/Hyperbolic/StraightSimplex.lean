/-
Straight simplices of hyperbolic 3-space.
-/
import Canon.Lemmas.Hyperbolic.IsometryExtension
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Straight simplices

In the hyperboloid model the straight simplex with vertices `v 0, …, v k` is the radial
projection of the affine simplex that the points of the hyperboloid span in `ℝ⁴`. This file
defines it in the upper half-space and proves what straightening needs: it is continuous in the
vertices and the weights, commutes with every isometry and with reindexing of the vertices, has
the given vertices, and stays in horoballs and balls.

## Main definitions

* `Manifold3.Straighten.rayPoint`: the point of hyperbolic space on a future timelike ray.
* `Manifold3.Straighten.straightPoint`: the point of a straight simplex with given weights.
* `Manifold3.Straighten.straightSimplex`: the straight simplex as a continuous map.
* `Manifold3.Straighten.IsStraightConvex`: the sets that contain the straight simplices on their
  points.
-/

open Set Real Hyperbolic Hyperbolic.UpperHalfSpace

noncomputable section

namespace Manifold3.Straighten

/-- The open future cone of the Lorentz product of `ℝ⁴`. -/
def futureCone : Set (Fin 4 → ℝ) :=
  {X | lorentz X X < 0 ∧ 0 < X 0}

/-- A vector of the future cone has `X 3 < X 0`. -/
theorem sub_pos_of_mem_futureCone {X : Fin 4 → ℝ} (h : X ∈ futureCone) : 0 < X 0 - X 3 := by
  obtain ⟨h1, h0⟩ := h
  rw [lorentz_apply] at h1
  by_contra hle
  have h' : X 0 ≤ X 3 := by linarith
  nlinarith [mul_self_le_mul_self h0.le h', sq_nonneg (X 1), sq_nonneg (X 2)]

open scoped Classical in
/-- The point of the upper half-space on the ray through a vector `X` of the future cone, namely
`((X₁ + i X₂) / (X₀ - X₃), √(-⟪X, X⟫) / (X₀ - X₃))`; other vectors go to a fixed point. -/
def rayPoint (X : Fin 4 → ℝ) : UpperHalfSpace :=
  if h : X ∈ futureCone then
    mk ⟨X 1 / (X 0 - X 3), X 2 / (X 0 - X 3)⟩ (√(-lorentz X X) / (X 0 - X 3))
      (div_pos (sqrt_pos.2 (neg_pos.2 h.1)) (sub_pos_of_mem_futureCone h))
  else mk 0 1 one_pos

/-- The boundary coordinate of the point on a future timelike ray. -/
theorem rayPoint_z {X : Fin 4 → ℝ} (h : X ∈ futureCone) :
    (rayPoint X).z = ⟨X 1 / (X 0 - X 3), X 2 / (X 0 - X 3)⟩ := by
  rw [rayPoint, dif_pos h, mk_z]

/-- The height of the point on a future timelike ray. -/
theorem rayPoint_t {X : Fin 4 → ℝ} (h : X ∈ futureCone) :
    (rayPoint X).t = √(-lorentz X X) / (X 0 - X 3) := by
  rw [rayPoint, dif_pos h, mk_t]

/-- The point on the ray through `X` is, in the hyperboloid model, `X` normalised. -/
theorem toHyperboloid_rayPoint {X : Fin 4 → ℝ} (h : X ∈ futureCone) :
    toHyperboloid (rayPoint X) = (√(-lorentz X X))⁻¹ • X := by
  have hd := sub_pos_of_mem_futureCone h
  have hs : 0 < √(-lorentz X X) := sqrt_pos.2 (neg_pos.2 h.1)
  have hsq : √(-lorentz X X) ^ 2 = -lorentz X X := sq_sqrt (neg_pos.2 h.1).le
  generalize hr : √(-lorentz X X) = r at hs hsq
  have hl := lorentz_apply X X
  funext i
  fin_cases i <;>
    simp [toHyperboloid, rayPoint_z h, rayPoint_t h, Complex.normSq_apply, hr] <;>
    field_simp <;> nlinarith

/-- The point on a ray does not depend on the vector of the ray. -/
theorem rayPoint_smul {c : ℝ} (hc : 0 < c) {X : Fin 4 → ℝ} (h : X ∈ futureCone) :
    rayPoint (c • X) = rayPoint X := by
  have hq : -lorentz (c • X) (c • X) = c ^ 2 * -lorentz X X := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  have hpos : 0 < -lorentz X X := neg_pos.2 h.1
  have hc' : c • X ∈ futureCone :=
    ⟨neg_pos.1 (by rw [hq]; positivity), by simpa using mul_pos hc h.2⟩
  refine toHyperboloid_injective ?_
  rw [toHyperboloid_rayPoint hc', toHyperboloid_rayPoint h, hq, sqrt_mul (sq_nonneg c),
    sqrt_sq hc.le, smul_smul, mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- The points of the hyperboloid lie in the future cone. -/
theorem toHyperboloid_mem_futureCone (p : UpperHalfSpace) : toHyperboloid p ∈ futureCone :=
  ⟨by rw [lorentz_toHyperboloid_self]; norm_num, toHyperboloid_zero_pos p⟩

/-- The point on the ray through a point of the hyperboloid is that point. -/
theorem rayPoint_toHyperboloid (p : UpperHalfSpace) : rayPoint (toHyperboloid p) = p := by
  refine toHyperboloid_injective ?_
  rw [toHyperboloid_rayPoint (toHyperboloid_mem_futureCone p), lorentz_toHyperboloid_self]
  simp

/-- The Lorentz product is continuous on the diagonal. -/
theorem continuous_lorentz_self : Continuous fun X : Fin 4 → ℝ => lorentz X X := by
  simp only [lorentz_apply]
  fun_prop

/-- The future cone is open. -/
theorem isOpen_futureCone : IsOpen futureCone :=
  (isOpen_lt continuous_lorentz_self continuous_const).inter
    (isOpen_lt continuous_const (continuous_apply 0))

/-- The point on a ray depends continuously on the ray. -/
theorem continuousOn_rayPoint : ContinuousOn rayPoint futureCone := by
  rw [continuousOn_iff_continuous_domRestrict, isOpenEmbedding_coords.isEmbedding.continuous_iff]
  have h : coords ∘ futureCone.domRestrict rayPoint = fun X : futureCone =>
      ((((X.1 1 / (X.1 0 - X.1 3) : ℝ) : ℂ) + ((X.1 2 / (X.1 0 - X.1 3) : ℝ) : ℂ) * Complex.I),
        √(-lorentz X.1 X.1) / (X.1 0 - X.1 3)) := by
    funext X
    refine Prod.ext ?_ (by simp [rayPoint_t X.2])
    apply Complex.ext <;> simp [rayPoint_z X.2, -Complex.ofReal_div]
  rw [h]
  have hX : ∀ i, Continuous fun X : futureCone => X.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  have hd : ∀ X : futureCone, X.1 0 - X.1 3 ≠ 0 := fun X => (sub_pos_of_mem_futureCone X.2).ne'
  have hden := (hX 0).sub (hX 3)
  exact ((Complex.continuous_ofReal.comp ((hX 1).div hden hd)).add
    ((Complex.continuous_ofReal.comp ((hX 2).div hden hd)).mul continuous_const)).prodMk
      (((continuous_lorentz_self.comp continuous_subtype_val).neg.sqrt).div hden hd)

/-- The points of the hyperboloid depend continuously on the points of the upper half-space. -/
theorem continuous_toHyperboloid : Continuous toHyperboloid := by
  have hz : Continuous fun p : UpperHalfSpace => p.z := continuous_fst.comp continuous_coords
  have ht : Continuous fun p : UpperHalfSpace => p.t := continuous_snd.comp continuous_coords
  have ht0 : ∀ p : UpperHalfSpace, p.t ≠ 0 := fun p => p.t_pos.ne'
  have hn : Continuous fun p : UpperHalfSpace => Complex.normSq p.z :=
    Complex.continuous_normSq.comp hz
  have h2 : ∀ p : UpperHalfSpace, 2 * p.t ≠ 0 := fun p => mul_ne_zero two_ne_zero (ht0 p)
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact ((continuous_const.add (hn.add (ht.pow 2))).div (continuous_const.mul ht) h2)
  · exact (Complex.continuous_re.comp hz).div ht ht0
  · exact (Complex.continuous_im.comp hz).div ht ht0
  · exact ((hn.add (ht.pow 2)).sub continuous_const).div (continuous_const.mul ht) h2

section Simplex

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The vector `∑ wᵢ Lᵢ` of a family of weights and of the hyperboloid points `Lᵢ` of `v`. -/
def weightedSum (v : ι → UpperHalfSpace) (w : ι → ℝ) : Fin 4 → ℝ :=
  ∑ i, w i • toHyperboloid (v i)

/-- A convex combination of points of the hyperboloid has Lorentz square at most `-1`. -/
theorem lorentz_weightedSum_le (v : ι → UpperHalfSpace) (w : stdSimplex ℝ ι) :
    lorentz (weightedSum v w) (weightedSum v w) ≤ -1 := by
  have h : ∀ i j, w i * (w j * lorentz (toHyperboloid (v j)) (toHyperboloid (v i))) ≤
      -(w i * w j) := fun i j => by
    rw [lorentz_toHyperboloid]
    nlinarith [mul_nonneg (stdSimplex.zero_le w i) (stdSimplex.zero_le w j),
      one_le_cosh (dist (v j) (v i))]
  calc lorentz (weightedSum v w) (weightedSum v w)
      = ∑ i, ∑ j, w i * (w j * lorentz (toHyperboloid (v j)) (toHyperboloid (v i))) := by
        simp only [weightedSum, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
          smul_eq_mul, Finset.mul_sum]
    _ ≤ ∑ i, ∑ j, -(w i * w j) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = -1 := by
        simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, stdSimplex.sum_eq_one, mul_one]

/-- A convex combination of points of the hyperboloid lies in the future cone. -/
theorem weightedSum_mem_futureCone (v : ι → UpperHalfSpace) (w : stdSimplex ℝ ι) :
    weightedSum v w ∈ futureCone := by
  refine ⟨by linarith [lorentz_weightedSum_le v w], ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
    by_contra h
    simp only [not_exists, not_lt] at h
    exact one_ne_zero ((stdSimplex.sum_eq_one w).symm.trans
      (Finset.sum_eq_zero fun i _ => (h i).antisymm (stdSimplex.zero_le w i)))
  simp only [weightedSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_pos'
    (fun j _ => mul_nonneg (stdSimplex.zero_le w j) (toHyperboloid_zero_pos _).le)
    ⟨i, Finset.mem_univ i, mul_pos hi (toHyperboloid_zero_pos _)⟩

/-- The point with weights `w` of the straight simplex with vertices `v`: the point on the ray
through `∑ wᵢ Lᵢ`, where `Lᵢ` is the hyperboloid point of `v i`. -/
def straightPoint (v : ι → UpperHalfSpace) (w : stdSimplex ℝ ι) : UpperHalfSpace :=
  rayPoint (weightedSum v w)

/-- A straight simplex depends continuously on its vertices and weights together. -/
theorem continuous_straightPoint :
    Continuous fun x : (ι → UpperHalfSpace) × stdSimplex ℝ ι => straightPoint x.1 x.2 := by
  have h : Continuous fun x : (ι → UpperHalfSpace) × stdSimplex ℝ ι => weightedSum x.1 x.2 := by
    refine continuous_finsetSum _ fun i _ => ?_
    have h1 : Continuous fun x : (ι → UpperHalfSpace) × stdSimplex ℝ ι => x.2 i :=
      Continuous.comp (g := fun w : stdSimplex ℝ ι => w i)
        ((continuous_apply i).comp continuous_subtype_val) continuous_snd
    have h2 : Continuous fun x : (ι → UpperHalfSpace) × stdSimplex ℝ ι => toHyperboloid (x.1 i) :=
      continuous_toHyperboloid.comp ((continuous_apply i).comp continuous_fst)
    exact h1.smul h2
  exact continuousOn_rayPoint.comp_continuous h fun x => weightedSum_mem_futureCone x.1 x.2

/-- The straight simplex with vertices `v`, as a continuous map. -/
def straightSimplex (v : ι → UpperHalfSpace) : C(stdSimplex ℝ ι, UpperHalfSpace) :=
  ⟨fun w => straightPoint v w, by
    simpa only [Function.comp_def] using
      (continuous_straightPoint (ι := ι)).comp (Continuous.prodMk_right v)⟩

/-- The values of a straight simplex. -/
theorem straightSimplex_apply (v : ι → UpperHalfSpace) (w : stdSimplex ℝ ι) :
    straightSimplex v w = straightPoint v w :=
  rfl

/-- Reindexing the vertices of a straight simplex: weights on `ι` pushed to `κ` by `f` give the
point of the straight simplex on the vertices `v ∘ f`. -/
theorem straightPoint_map (f : ι → κ) (v : κ → UpperHalfSpace) (w : stdSimplex ℝ ι) :
    straightPoint v (stdSimplex.map f w) = straightPoint (v ∘ f) w := by
  classical
  have h : weightedSum v (stdSimplex.map f w : κ → ℝ) = weightedSum (v ∘ f) w := by
    simp only [weightedSum, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
      Finset.sum_smul, Function.comp_apply]
    rw [← Finset.sum_fiberwise Finset.univ f
      fun i => w i • toHyperboloid (v (f i))]
    exact Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
  exact congrArg rayPoint h

/-- A straight simplex has the vertices from which it is made. -/
theorem straightPoint_vertex [DecidableEq ι] (v : ι → UpperHalfSpace) (i : ι) :
    straightPoint v (stdSimplex.vertex i) = v i := by
  have h : weightedSum v (stdSimplex.vertex i : stdSimplex ℝ ι) = toHyperboloid (v i) := by
    simp [weightedSum, Pi.single_apply]
  rw [straightPoint, h, rayPoint_toHyperboloid]

/-- An isometry of hyperbolic 3-space is linear in the hyperboloid model. -/
theorem exists_linearMap_toHyperboloid (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    ∃ T : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ), (∀ x y, lorentz (T x) (T y) = lorentz x y) ∧
      ∀ p, T (toHyperboloid p) = toHyperboloid (g p) := by
  obtain ⟨a, -, hv⟩ := exists_linearIndependent_toHyperboloid (U := univ) isOpen_univ
    ⟨mk 0 1 one_pos, trivial⟩
  let b := basisOfLinearIndependentOfCardEqFinrank hv (by simp)
  have hb : ∀ i, b i = toHyperboloid (a i) := fun i => by simp [b]
  let T := b.constr ℝ fun i => toHyperboloid (g (a i))
  have hTa : ∀ i, T (toHyperboloid (a i)) = toHyperboloid (g (a i)) := fun i => by
    rw [← hb]
    exact b.constr_basis ℝ _ i
  have hT : ∀ x y, lorentz (T x) (T y) = lorentz x y := by
    have h : lorentz.compl₁₂ T T = lorentz := b.ext fun i => b.ext fun j => by
      rw [LinearMap.compl₁₂_apply, hb, hb, hTa, hTa, lorentz_toHyperboloid, lorentz_toHyperboloid,
        g.dist_eq]
    exact fun x y => LinearMap.congr_fun₂ h x y
  have hw : LinearIndependent ℝ fun i => toHyperboloid (g (a i)) :=
    linearIndependent_of_lorentz_eq hv fun i j => by
      rw [lorentz_toHyperboloid, lorentz_toHyperboloid, g.dist_eq]
  refine ⟨T, hT, fun p => sub_eq_zero.1 (eq_zero_of_lorentz_eq_zero hw fun j => ?_)⟩
  rw [map_sub, LinearMap.sub_apply, lorentz_toHyperboloid, g.dist_eq, ← hTa, hT,
    lorentz_toHyperboloid, sub_self]

/-- Straight simplices commute with all isometries of hyperbolic 3-space. -/
theorem straightPoint_isometryEquiv (g : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (v : ι → UpperHalfSpace) (w : stdSimplex ℝ ι) :
    straightPoint (fun i => g (v i)) w = g (straightPoint v w) := by
  obtain ⟨T, hT, hg⟩ := exists_linearMap_toHyperboloid g
  have hX := weightedSum_mem_futureCone v w
  have hY := weightedSum_mem_futureCone (fun i => g (v i)) w
  have hsum : T (weightedSum v w) = weightedSum (fun i => g (v i)) w := by
    simp [weightedSum, hg]
  refine toHyperboloid_injective ?_
  rw [← hg, straightPoint, straightPoint, toHyperboloid_rayPoint hX, toHyperboloid_rayPoint hY,
    map_smul, ← hsum, hT]

end Simplex

/-- A set of hyperbolic 3-space is straight convex if it contains every straight simplex with
vertices in it. -/
def IsStraightConvex (C : Set UpperHalfSpace) : Prop :=
  ∀ ⦃k : ℕ⦄ (v : Fin (k + 1) → UpperHalfSpace), (∀ i, v i ∈ C) →
    ∀ w, straightPoint v w ∈ C

/-- The image of a straight convex set by an isometry is straight convex. -/
theorem IsStraightConvex.image {C : Set UpperHalfSpace} (hC : IsStraightConvex C)
    (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) : IsStraightConvex (g '' C) := by
  intro k v hv w
  choose u hu hgu using hv
  refine ⟨straightPoint u w, hC u hu w, ?_⟩
  rw [← straightPoint_isometryEquiv g u w, funext hgu]

/-- In the hyperboloid model `X₀ - X₃` is the inverse of the height. -/
theorem toHyperboloid_zero_sub_three (p : UpperHalfSpace) :
    toHyperboloid p 0 - toHyperboloid p 3 = p.t⁻¹ := by
  have hp := p.t_pos
  simp only [toHyperboloid, Matrix.cons_val_zero, Matrix.cons_val]
  field_simp
  ring

/-- The horoballs centred at infinity are straight convex. -/
theorem isStraightConvex_horoball (c : ℝ) : IsStraightConvex {p : UpperHalfSpace | c < p.t} := by
  intro k v hv w
  rcases le_or_gt c 0 with hc | hc
  · exact hc.trans_lt (straightPoint v w).t_pos
  have hX := weightedSum_mem_futureCone v w
  have h1 : 1 ≤ √(-lorentz (weightedSum v w) (weightedSum v w)) :=
    one_le_sqrt.2 (by linarith [lorentz_weightedSum_le v w])
  have h2 : weightedSum v w 0 - weightedSum v w 3 < c⁻¹ := by
    calc weightedSum v w 0 - weightedSum v w 3
        = ∑ i, w i * (v i).t⁻¹ := by
          simp [weightedSum, ← Finset.sum_sub_distrib, ← mul_sub, toHyperboloid_zero_sub_three]
      _ < ∑ i, w i * c⁻¹ := by
          obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((stdSimplex.sum_eq_one w).trans_ne one_ne_zero)
          exact Finset.sum_lt_sum
            (fun j _ => mul_le_mul_of_nonneg_left (inv_anti₀ hc (hv j).le) (stdSimplex.zero_le w j))
            ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left
              ((inv_lt_inv₀ (v i).t_pos hc).2 (hv i)) ((stdSimplex.zero_le w i).lt_of_ne hi.symm)⟩
      _ = c⁻¹ := by rw [← Finset.sum_mul, stdSimplex.sum_eq_one, one_mul]
  change c < (straightPoint v w).t
  rw [straightPoint, rayPoint_t hX, lt_div_iff₀ (sub_pos_of_mem_futureCone hX)]
  calc c * (weightedSum v w 0 - weightedSum v w 3) < c * c⁻¹ := mul_lt_mul_of_pos_left h2 hc
    _ ≤ √(-lorentz (weightedSum v w) (weightedSum v w)) := by rwa [mul_inv_cancel₀ hc.ne']

/-- The balls of hyperbolic 3-space are straight convex. -/
theorem isStraightConvex_closedBall (q : UpperHalfSpace) (r : ℝ) :
    IsStraightConvex (Metric.closedBall q r) := by
  intro k v hv w
  have hr : 0 ≤ r := dist_nonneg.trans (hv 0)
  have hX := weightedSum_mem_futureCone v w
  have h1 : 1 ≤ √(-lorentz (weightedSum v w) (weightedSum v w)) :=
    one_le_sqrt.2 (by linarith [lorentz_weightedSum_le v w])
  have h2 : lorentz (toHyperboloid q) (weightedSum v w) ≥ -cosh r := by
    calc lorentz (toHyperboloid q) (weightedSum v w)
        = ∑ i, w i * -cosh (dist q (v i)) := by
          simp [weightedSum, lorentz_toHyperboloid]
      _ ≥ ∑ i, w i * -cosh r :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (neg_le_neg (cosh_le_cosh.2 (by
            rw [abs_of_nonneg dist_nonneg, abs_of_nonneg hr, dist_comm]; exact hv i)))
            (stdSimplex.zero_le w i)
      _ = -cosh r := by rw [← Finset.sum_mul, stdSimplex.sum_eq_one, one_mul]
  have h3 : cosh (dist q (straightPoint v w)) ≤ cosh r := by
    have h := lorentz_toHyperboloid q (straightPoint v w)
    rw [straightPoint, toHyperboloid_rayPoint hX, map_smul, smul_eq_mul] at h
    have hi : (√(-lorentz (weightedSum v w) (weightedSum v w)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    have hi0 : 0 ≤ (√(-lorentz (weightedSum v w) (weightedSum v w)))⁻¹ := by positivity
    rw [straightPoint]
    nlinarith [cosh_pos r]
  rw [Metric.mem_closedBall, dist_comm]
  simpa [abs_of_nonneg dist_nonneg, abs_of_nonneg hr] using cosh_le_cosh.1 h3

end Manifold3.Straighten
