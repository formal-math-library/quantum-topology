/-
A truncated tetrahedron in the metric model of hyperbolic space, in the coordinates of its faces.
-/
import Canon.Lemmas.Hyperbolic.SheetVector
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.BlockMap
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Normals

/-!
# Face coordinates of a truncated tetrahedron

A point `X` of the metric upper half-space has the vector `sheetVector X` on the hyperboloid and,
for a truncated tetrahedron, the pairings `faceCoord X` with the unit normals of the faces.  These
coordinates, normalised to sum one, identify the tetrahedron with the polytope of `BlockMap`.

## Main result

* `UpperHalfSpace.TruncatedTetrahedron.exists_homeomorph_openPolytope`.
-/

noncomputable section

open Matrix Real Set Topology Filter

namespace UpperHalfSpace.TruncatedTetrahedron

open Hyperbolic.UpperHalfSpace

variable (T : TruncatedTetrahedron)

/-- The pairings of a point with the unit normals of the faces. -/
def faceCoord (X : Hyperbolic.UpperHalfSpace) : Fin 4 → ℝ :=
  fun i => minkowskiPairing (sheetVector X) (T.unitNormal i)

/-- The truncated tetrahedron in the metric model. -/
def body : Set Hyperbolic.UpperHalfSpace :=
  {X | ∀ i, 0 ≤ T.faceCoord X i ∧ 0 ≤ (T.vertexGram *ᵥ T.faceCoord X) i}

/-- A point from its face coordinates. -/
theorem sum_faceCoord_smul (X : Hyperbolic.UpperHalfSpace) :
    ∑ s, T.faceCoord X s • T.dualVertex s = sheetVector X :=
  T.sum_pairing_smul_dualVertex _

/-- The pairings with the scaled vertices. -/
theorem vertexGram_mulVec_faceCoord (X : Hyperbolic.UpperHalfSpace) (t : Fin 4) :
    (T.vertexGram *ᵥ T.faceCoord X) t = minkowskiPairing (sheetVector X) (T.dualVertex t) := by
  rw [T.minkowskiPairing_eq_sum, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [vertexGram, of_apply, faceCoord]
  rw [minkowskiPairing_comm (T.dualVertex t), mul_comm]

/-- The face coordinates lie on the quadric of the vertex pairings. -/
theorem faceCoord_quadratic (X : Hyperbolic.UpperHalfSpace) :
    T.faceCoord X ⬝ᵥ (T.vertexGram *ᵥ T.faceCoord X) = 1 := by
  rw [← sheetVector_self X, T.minkowskiPairing_eq_sum (sheetVector X) (sheetVector X), dotProduct]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [T.vertexGram_mulVec_faceCoord, minkowskiPairing_comm (T.dualVertex s)]
  rfl

/-- The face coordinates depend continuously on the point. -/
theorem continuous_faceCoord : Continuous T.faceCoord := by
  refine continuous_pi fun i => ?_
  have := continuous_sheetVector
  simp only [faceCoord, minkowskiPairing]
  fun_prop

/-- A point is determined by its face coordinates. -/
theorem faceCoord_injective : Function.Injective T.faceCoord := fun X Y h =>
  sheetVector_injective (by rw [← T.sum_faceCoord_smul X, ← T.sum_faceCoord_smul Y, h])

/-- The truncated tetrahedron of the half-space with its Minkowski coordinates. -/
theorem body_eq_image : T.body = toCoord '' T.toSet := by
  ext X
  simp only [body, Set.mem_ofPred_eq, T.vertexGram_mulVec_faceCoord, T.toSet_eq]
  constructor
  · exact fun hX => ⟨toCoord.symm X, hX, by simp⟩
  · rintro ⟨p, hp, rfl⟩ i
    simpa [faceCoord, sheetVector] using hp i

/-- The truncated tetrahedron is closed. -/
theorem isClosed_body : IsClosed T.body := by
  have h := T.continuous_faceCoord
  simp only [body, ofPred_forall, ofPred_and]
  exact isClosed_iInter fun i => (isClosed_le continuous_const ((continuous_apply i).comp h)).inter
    (isClosed_le continuous_const (((by simp only [mulVec, dotProduct]; fun_prop :
      Continuous fun u : Fin 4 → ℝ => (T.vertexGram *ᵥ u) i)).comp h))

/-- Nonnegative coordinates on the quadric are those of a point. -/
theorem exists_faceCoord_eq {u : Fin 4 → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hq : u ⬝ᵥ (T.vertexGram *ᵥ u) = 1) : ∃ X, T.faceCoord X = u := by
  set y := ∑ s, u s • T.dualVertex s with hy
  have hcoord : ∀ i, minkowskiPairing y (T.unitNormal i) = u i := fun i => by
    simp [hy, minkowskiPairing_sum_left, minkowskiPairing_smul_left,
      T.minkowskiPairing_dualVertex_unitNormal]
  have hyy : minkowskiPairing y y = 1 := by
    rw [T.minkowskiPairing_eq_sum y y, ← hq, dotProduct]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hcoord, mulVec, dotProduct]
    congr 1
    simp only [hy, minkowskiPairing_sum_right, minkowskiPairing_smul_right, vertexGram, of_apply]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  obtain ⟨i, hi⟩ : ∃ i, 0 < u i := by
    by_contra hn
    simp only [not_exists, not_lt] at hn
    have : u = 0 := funext fun i => le_antisymm (hn i) (hu i)
    simp [this] at hq
  have hpos : 0 < minkowskiPairing T.axis y := by
    simp only [hy, minkowskiPairing_sum_right, minkowskiPairing_smul_right]
    exact lt_of_lt_of_le (mul_pos hi (T.axis_dualVertex_pos i))
      (Finset.single_le_sum (fun s _ => mul_nonneg (hu s) (T.axis_dualVertex_pos s).le)
        (Finset.mem_univ i))
  obtain ⟨X, hX⟩ := exists_sheetVector_eq hyy ((minkowskiPairing_pos_iff T.axis_self_pos
    (hyy.symm ▸ one_pos) T.axis_zero_pos).1 hpos)
  exact ⟨X, funext fun i => by rw [faceCoord, hX, hcoord]⟩

/-- The coordinates of a point of the tetrahedron have a positive sum. -/
theorem sum_faceCoord_pos {X : Hyperbolic.UpperHalfSpace} (hX : X ∈ T.body) :
    0 < ∑ i, T.faceCoord X i := by
  refine (Finset.sum_nonneg fun i _ => (hX i).1).lt_of_ne fun e => ?_
  have h0 : T.faceCoord X = 0 := funext fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => (hX j).1).1 e.symm i (Finset.mem_univ i)
  have := T.faceCoord_quadratic X
  simp [h0] at this

/-- **The tetrahedron is the polytope without its ideal points**, in normalised face
coordinates. -/
theorem exists_homeomorph_openPolytope :
    ∃ e : T.body ≃ₜ openPolytope T.vertexGram, ∀ X : T.body,
      (e X).1 = (∑ i, T.faceCoord X i)⁻¹ • T.faceCoord X := by
  set V := T.vertexGram
  have hscale : ∀ (s : ℝ) (u : Fin 4 → ℝ), (s • u) ⬝ᵥ (V *ᵥ (s • u)) = s ^ 2 * (u ⬝ᵥ (V *ᵥ u)) :=
    fun s u => by rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  have hmem : ∀ X : T.body,
      (∑ i, T.faceCoord X i)⁻¹ • T.faceCoord X ∈ openPolytope V := fun X => by
    have hs := T.sum_faceCoord_pos X.2
    refine ⟨⟨⟨fun i => mul_nonneg (inv_nonneg.2 hs.le) (X.2 i).1, ?_⟩, fun i => ?_⟩, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hs.ne']
    · simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 hs.le) (X.2 i).2
    · rw [hscale, T.faceCoord_quadratic, mul_one]
      positivity
  have hex : ∀ p : openPolytope V, ∃ X : T.body,
      T.faceCoord X = (√(p.1 ⬝ᵥ (V *ᵥ p.1)))⁻¹ • p.1 := fun p => by
    have hpos := Real.sqrt_pos.2 p.2.2
    obtain ⟨X, hX⟩ := T.exists_faceCoord_eq (u := (√(p.1 ⬝ᵥ (V *ᵥ p.1)))⁻¹ • p.1)
      (fun i => mul_nonneg (inv_nonneg.2 hpos.le) (p.2.1.1.1 i)) (by
        rw [hscale, inv_pow, Real.sq_sqrt p.2.2.le, inv_mul_cancel₀ p.2.2.ne'])
    refine ⟨⟨X, fun i => ?_⟩, hX⟩
    rw [hX]
    simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg (inv_nonneg.2 hpos.le) (p.2.1.1.1 i),
      mul_nonneg (inv_nonneg.2 hpos.le) (p.2.1.2 i)⟩
  choose G hG using hex
  have hGc : Continuous G := by
    refine Continuous.subtype_mk (continuous_of_continuous_sheetVector ?_) fun p => (G p).2
    have : (fun p => sheetVector (G p).1) =
        fun p => ∑ s, ((√(p.1 ⬝ᵥ (V *ᵥ p.1)))⁻¹ • p.1) s • T.dualVertex s := by
      funext p
      rw [← hG p, T.sum_faceCoord_smul]
    rw [this]
    have hq : Continuous fun p : openPolytope V => (√(p.1 ⬝ᵥ (V *ᵥ p.1)))⁻¹ :=
      (Real.continuous_sqrt.comp ((by simp only [mulVec, dotProduct]; fun_prop :
        Continuous fun u : Fin 4 → ℝ => u ⬝ᵥ (V *ᵥ u)).comp continuous_subtype_val)).inv₀
        fun p => (Real.sqrt_pos.2 p.2.2).ne'
    exact continuous_finsetSum _ fun s _ =>
      ((hq.mul ((continuous_apply s).comp continuous_subtype_val)).smul continuous_const)
  have hFc : Continuous fun X : T.body => (∑ i, T.faceCoord X i)⁻¹ • T.faceCoord X := by
    have h := T.continuous_faceCoord.comp (continuous_subtype_val (p := (· ∈ T.body)))
    exact ((continuous_finsetSum _ fun i _ => (continuous_apply i).comp h).inv₀
      fun X => (T.sum_faceCoord_pos X.2).ne').smul h
  let E : T.body ≃ openPolytope V :=
    ⟨fun X => ⟨_, hmem X⟩, G, fun X => ?_, fun p => ?_⟩
  refine ⟨⟨E, hFc.subtype_mk _, hGc⟩, fun X => rfl⟩
  · refine Subtype.ext (T.faceCoord_injective ?_)
    have hs := T.sum_faceCoord_pos X.2
    rw [hG, hscale, T.faceCoord_quadratic, mul_one, Real.sqrt_sq (inv_nonneg.2 hs.le), inv_inv,
      smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  · refine Subtype.ext ?_
    have hpos := Real.sqrt_pos.2 p.2.2
    simp only [hG, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, p.2.1.1.2, mul_one, smul_smul,
      inv_inv, mul_inv_cancel₀ hpos.ne', one_smul]

end UpperHalfSpace.TruncatedTetrahedron
