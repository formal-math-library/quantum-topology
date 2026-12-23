/-
The class of the collapse loop is the official generator up to a reflection.
-/
import Canon.Lemmas.HomotopyGroup.SphereSelfMap
import Canon.Published2.HomotopyGroup.SphereGenerator

/-!
# Two generators of the homotopy group of a sphere

The proofs use the class of a map that collapses the boundary of the cube to the north pole
`(1, 0, …, 0)` of the sphere.  The official generator is the class of a map that collapses the
boundary to the opposite point.

## Main results

* `Published2.Links.HomotopyGroup.piMap_reflection_collapseClass`: the reflection in the first
  coordinate carries the first class to the official generator.
* `Published2.Links.HomotopyGroup.piMap_halfTurn_collapseClass`: a half turn, which preserves the
  orientation, carries it to the inverse of the official generator.
-/

open Metric SphereCollapse DeltaGeneratedQuillen Published2.HomotopyGroup
open scoped unitInterval Topology Topology.Homotopy

noncomputable section

namespace Published2.Links.HomotopyGroup

variable {n d : ℕ}

/-- The self-map of the sphere that multiplies the coordinates by the signs `ε`. -/
def signMap (ε : Fin (n + 1) → ℤˣ) : C(roundSphere n, roundSphere n) where
  toFun x := ⟨WithLp.toLp 2 fun i => ((ε i : ℤ) : ℝ) * x.1 i, by
    have hx := mem_sphere_zero_iff_norm.1 x.2
    have hε : ∀ i, ((ε i : ℤ) : ℝ) ^ 2 = 1 := fun i => by
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
    rw [mem_sphere_zero_iff_norm, ← hx, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [mul_pow, hε]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    exact continuous_const.mul ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val)

/-- The point of the sphere whose stereographic projection from `(-1, 0, …, 0)` is `w / s`. -/
def stereo (s : ℝ) (w : Fin n → ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (s ^ 2 + ∑ i, w i ^ 2)⁻¹ • vec (s ^ 2 - ∑ i, w i ^ 2) fun i => 2 * s * w i

/-- The denominator of the formula for `stereo` is not zero when `s` is one for `w = 0`. -/
theorem stereo_denominator_pos {s : ℝ} {w : Fin n → ℝ} (h : w = 0 → s = 1) :
    0 < s ^ 2 + ∑ i, w i ^ 2 := by
  refine (add_nonneg (sq_nonneg s) (Finset.sum_nonneg fun i _ => sq_nonneg (w i))).lt_of_ne' ?_
  intro h0
  have h1 := (add_eq_zero_iff_of_nonneg (sq_nonneg s)
    (Finset.sum_nonneg fun i _ => sq_nonneg (w i))).1 h0
  have hw : w = 0 := funext fun i => by
    simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (w i)).1 h1.2 i
      (Finset.mem_univ i)
  simp [h hw] at h1

/-- The point `stereo s w` lies on the unit sphere. -/
theorem norm_stereo {s : ℝ} {w : Fin n → ℝ} (h : w = 0 → s = 1) : ‖stereo s w‖ = 1 := by
  have hD := stereo_denominator_pos h
  have h2 : ‖vec (s ^ 2 - ∑ i, w i ^ 2) fun i => 2 * s * w i‖ = s ^ 2 + ∑ i, w i ^ 2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) hD.le).1 ?_
    rw [norm_sq_vec]
    simp only [mul_pow, ← Finset.mul_sum]
    ring
  rw [stereo, norm_smul, h2, norm_inv, Real.norm_of_nonneg hD.le, inv_mul_cancel₀ hD.ne']

/-- The point `stereo s w` depends continuously on `s` and `w`. -/
theorem continuous_stereo {α : Type*} [TopologicalSpace α] {s : α → ℝ} {w : α → Fin n → ℝ}
    (hs : Continuous s) (hw : Continuous w) (h : ∀ a, w a = 0 → s a = 1) :
    Continuous fun a => stereo (s a) (w a) := by
  have hi : ∀ i, Continuous fun a => w a i := fun i => (continuous_apply i).comp hw
  have hq : Continuous fun a => ∑ i, w a i ^ 2 := continuous_finsetSum _ fun i _ => (hi i).pow 2
  exact (((hs.pow 2).add hq).inv₀ fun a => (stereo_denominator_pos (h a)).ne').smul
    (continuous_vec ((hs.pow 2).sub hq)
      (continuous_pi fun i => (continuous_const.mul hs).mul (hi i)))

/-- The path from the distance to the boundary of the cube `[-1, 1]^n` to the product of the numbers
`1 - wᵢ ^ 2`.  All its functions vanish on the boundary. -/
def weight (t : I) (u : Fin n → I) : ℝ :=
  (1 - t) * (1 - ‖centre u‖) + t * ∏ i, (1 - centre u i ^ 2)

/-- Each function of the path is one at the centre of the cube. -/
theorem weight_eq_one (t : I) {u : Fin n → I} (h : centre u = 0) : weight t u = 1 := by
  simp [weight, h]

/-- Each function of the path vanishes on the boundary of the cube. -/
theorem weight_eq_zero (t : I) {u : Fin n → I} (h : u ∈ Cube.boundary (Fin n)) :
    weight t u = 0 := by
  obtain ⟨i, hi⟩ := id h
  have hq : ∏ i, (1 - centre u i ^ 2) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by
    rcases hi with h | h <;> norm_num [centre, h])
  rw [weight, hq, (norm_centre_eq_one_iff u).2 h, sub_self, mul_zero, mul_zero, add_zero]

/-- The path of functions is continuous. -/
theorem continuous_weight : Continuous fun p : I × (Fin n → I) => weight p.1 p.2 := by
  have hc : Continuous fun p : I × (Fin n → I) => centre p.2 :=
    continuous_centre.comp continuous_snd
  have hi : ∀ i, Continuous fun p : I × (Fin n → I) => centre p.2 i := fun i =>
    (continuous_apply i).comp hc
  unfold weight
  fun_prop

/-- The maps from the cube to the sphere that the functions `weight t` give. -/
def collapseFamily : C(I × (Fin n → I), roundSphere n) where
  toFun p := ⟨stereo (weight p.1 p.2) (centre p.2),
    mem_sphere_zero_iff_norm.2 (norm_stereo (weight_eq_one p.1))⟩
  continuous_toFun := Continuous.subtype_mk (continuous_stereo continuous_weight
    (continuous_centre.comp continuous_snd) fun p => weight_eq_one p.1) _

/-- The maps of the family send the boundary of the cube to one point. -/
theorem collapseFamily_boundary (t : I) {u : Fin n → I} (h : u ∈ Cube.boundary (Fin n)) :
    collapseFamily (t, u) = ⟨-EuclideanSpace.single 0 1, by simp⟩ := by
  have hD := stereo_denominator_pos (weight_eq_one t (u := u))
  rw [weight_eq_zero t h, zero_pow two_ne_zero, zero_add] at hD
  refine Subtype.ext ?_
  change stereo (weight t u) (centre u) = _
  rw [weight_eq_zero t h, stereo, smul_vec]
  refine PiLp.ext (Fin.cases ?_ fun i => ?_)
  · simp [hD.ne']
  · simp

/-- The reflection in the first coordinate, after the collapse map, begins the family. -/
theorem signMap_collapse (u : Fin n → I) :
    signMap (Pi.mulSingle 0 (-1)) (collapse n u) = collapseFamily (0, u) := by
  have hw : weight 0 u = 1 - ‖centre u‖ := by simp [weight]
  refine Subtype.ext ?_
  change WithLp.toLp 2 (fun i => (((Pi.mulSingle 0 (-1) : Fin (n + 1) → ℤˣ) i : ℤ) : ℝ) *
    sph (centre u) i) = stereo (weight 0 u) (centre u)
  rw [hw, sph, stereo, smul_vec, smul_vec, add_comm (∑ i, centre u i ^ 2)]
  refine PiLp.ext (Fin.cases ?_ fun i => ?_)
  · simp
    ring
  · simp [Fin.succ_ne_zero]

/-- The official collapse map ends the family. -/
theorem sphereCollapse_eq (u : Fin n → I) : sphereCollapse n u = collapseFamily (1, u) := by
  have hw : weight 1 u = ∏ i, (1 - centre u i ^ 2) := by simp [weight]
  refine Subtype.ext ?_
  change _ = stereo (weight 1 u) (centre u)
  rw [hw]
  rfl

/-- A change of signs that includes the first coordinate carries the north pole to the base point of
the official generator. -/
theorem signMap_northPole {ε : Fin (n + 1) → ℤˣ} (h : ε 0 = -1) :
    signMap ε (northPole n) = ⟨-EuclideanSpace.single 0 1, by simp⟩ := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  by_cases hi : i = 0
  · subst hi
    simp [signMap, northPole, h]
  · simp [signMap, northPole, hi]

/-- The reflection of the sphere in the first coordinate. -/
abbrev reflection (n : ℕ) : C(roundSphere n, roundSphere n) := signMap (Pi.mulSingle 0 (-1))

/-- The half turn of the sphere that changes the signs of the first two coordinates. -/
abbrev halfTurn (d : ℕ) : C(roundSphere (d + 1), roundSphere (d + 1)) :=
  signMap (Pi.mulSingle 0 (-1) * Pi.mulSingle 1 (-1))

/-- **The generators agree up to a reflection**: the reflection in the first coordinate carries the
class of the collapse loop to the official generator. -/
theorem piMap_reflection_collapseClass (d : ℕ) :
    piMap (reflection (d + 1)) (signMap_northPole (by simp)) (d + 1) (collapseClass d) =
      sphereGenerator (d + 1) :=
  Quotient.sound ⟨homotopyRelOf collapseFamily (fun u => (signMap_collapse u).symm)
    (fun u => (sphereCollapse_eq u).symm) fun t u hu =>
      (collapseFamily_boundary t hu).trans
        ((collapseFamily_boundary 0 hu).symm.trans (signMap_collapse u).symm)⟩

/-- The half turn of the collapse map is the reflection of the reversed collapse map. -/
theorem halfTurn_collapse (u : Fin (d + 1) → I) :
    halfTurn d (collapse (d + 1) u) =
      reflection (d + 1) (collapse (d + 1) fun j => if j = 0 then σ (u 0) else u j) := by
  set v : Fin (d + 1) → I := fun j => if j = 0 then σ (u 0) else u j with hv
  have hc : ∀ i, centre v i = if i = 0 then -centre u i else centre u i := fun i => by
    by_cases hi : i = 0
    · subst hi
      simp [centre, hv]
      ring
    · simp [centre, hv, hi]
  have hsq : ∀ i, centre v i ^ 2 = centre u i ^ 2 := fun i => by
    rw [hc]
    split_ifs <;> simp
  have hn : ‖centre v‖ = ‖centre u‖ := by
    rw [Pi.norm_def, Pi.norm_def]
    refine congrArg _ (Finset.sup_congr rfl fun i _ => ?_)
    rw [hc]
    split_ifs <;> simp
  refine Subtype.ext (PiLp.ext fun j => ?_)
  change (((Pi.mulSingle 0 (-1) * Pi.mulSingle 1 (-1) : Fin (d + 2) → ℤˣ) j : ℤ) : ℝ) *
    sph (centre u) j = (((Pi.mulSingle 0 (-1) : Fin (d + 2) → ℤˣ) j : ℤ) : ℝ) * sph (centre v) j
  simp only [sph, smul_vec, hsq, hn]
  refine Fin.cases ?_ (fun i => ?_) j
  · simp
  · rw [vec_succ, vec_succ, hc]
    by_cases hi : i = 0
    · subst hi
      simp
    · have : i.succ ≠ 1 := fun h => hi (Fin.succ_injective _ h)
      simp [hi, this, Fin.succ_ne_zero]

/-- **The generators have opposite orientations**: the half turn carries the class of the collapse
loop to the inverse of the official generator. -/
theorem piMap_halfTurn_collapseClass (d : ℕ) :
    piMap (halfTurn d) (signMap_northPole (by simp)) (d + 1) (collapseClass d) =
      (sphereGenerator (d + 1))⁻¹ := by
  rw [← piMap_reflection_collapseClass]
  refine Eq.trans ?_ (HomotopyGroup.inv_spec (i := 0)).symm
  refine congrArg _ (GenLoop.ext _ _ fun u => halfTurn_collapse u)

end Published2.Links.HomotopyGroup
