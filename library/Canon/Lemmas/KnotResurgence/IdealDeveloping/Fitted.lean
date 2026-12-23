/-
Decorations of the tetrahedra of an ideal triangulation that fit across the faces.
-/
import Canon.Lemmas.KnotResurgence.IdealDeveloping.Interior
import Canon.Lemmas.Hyperbolic.StructureLift
import Canon.KnotResurgence.ShapeHolonomy
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Fitting decorations

Positively oriented shapes place each tetrahedron at `∞, 0, 1, z`; null vectors at these points
with equal pairings on glued edges make the straightened tetrahedra fit across the faces.  If they
project onto the interior of the triangulation by the projection of a complete structure, each
face carries an element of the group that matches the decorations at its two sides, and the two
straightened tetrahedra lie on opposite sides of their common face.

## Main definitions

* `TuraevViro.IdealDeveloping.FittedDecoration`: decorations that fit across the faces.
* `TuraevViro.IdealDeveloping.IsPlacement`: placed straightened tetrahedra project to the interior.

## Main results

* `TuraevViro.IdealDeveloping.IsPlacement.exists_crossing`: the group element of a face.
-/

noncomputable section

open Matrix Set Topology
open UpperHalfSpace (minkowskiPairing minkowskiPairing_smul_left minkowskiPairing_smul_right)
open Hyperbolic Hyperbolic.UpperHalfSpace

namespace TuraevViro.IdealDeveloping

open GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {z : T.Tet → ℂ}

variable (T z) in
/-- Positively oriented shapes with null vectors at the vertices whose pairings agree on glued
edges. -/
structure FittedDecoration where
  /-- The length of the null vector at a vertex. -/
  scale : T.Tet → Fin 4 → ℝ
  /-- The lengths are positive. -/
  scale_pos : ∀ t a, 0 < scale t a
  /-- The shapes are positively oriented. -/
  im_pos : ∀ t, 0 < (z t).im
  /-- Glued edges have equal pairings. -/
  pairing_eq : ∀ f b c, b ≠ (T.side (f, false)).2 → c ≠ (T.side (f, false)).2 →
    minkowskiPairing
        (scale (T.side (f, true)).1 (T.perm f b) •
          nullVector (idealVertices (z (T.side (f, true)).1) (T.perm f b)))
        (scale (T.side (f, true)).1 (T.perm f c) •
          nullVector (idealVertices (z (T.side (f, true)).1) (T.perm f c))) =
      minkowskiPairing
        (scale (T.side (f, false)).1 b • nullVector (idealVertices (z (T.side (f, false)).1) b))
        (scale (T.side (f, false)).1 c • nullVector (idealVertices (z (T.side (f, false)).1) c))

/-- The ideal vertices of a nondegenerate shape are distinct. -/
theorem idealVertices_injective {w : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1) :
    Function.Injective (idealVertices w) := by
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp [idealVertices, h0, h1, Ne.symm h0, Ne.symm h1]

namespace FittedDecoration

variable (F : FittedDecoration T z)

theorem ne_zero (F : FittedDecoration T z) (t : T.Tet) : z t ≠ 0 :=
    fun h => by simpa [h] using F.im_pos t

theorem ne_one (F : FittedDecoration T z) (t : T.Tet) : z t ≠ 1 :=
    fun h => by simpa [h] using F.im_pos t

/-- The decoration. -/
def vec (t : T.Tet) (a : Fin 4) : Fin 4 → ℝ :=
  F.scale t a • nullVector (idealVertices (z t) a)

theorem isDecoration (t : T.Tet) : IsDecoration (F.vec t) where
  null a := by
    simp [vec, minkowskiPairing_smul_left, minkowskiPairing_smul_right]
  future a := mul_pos (F.scale_pos t a) (nullVector_zero_pos _)
  pos a b hab := by
    simp only [vec, minkowskiPairing_smul_left, minkowskiPairing_smul_right]
    exact mul_pos (F.scale_pos t _) (mul_pos (F.scale_pos t _) (minkowskiPairing_nullVector_pos
      ((idealVertices_injective (F.ne_zero t) (F.ne_one t)).ne hab)))

/-- The determinant of a decoration is negative for positive orientation. -/
theorem det_vec_neg (t : T.Tet) : (Matrix.of (F.vec t)).det < 0 := by
  have h : (Matrix.of (F.vec t)).det = (∏ a, F.scale t a) * (-(z t).im / 2) := by
    have e : Matrix.of (F.vec t) =
        Matrix.diagonal (F.scale t) * Matrix.of fun a => nullVector (idealVertices (z t) a) := by
      ext a i
      simp [vec, Matrix.diagonal_mul]
    rw [e, Matrix.det_mul, Matrix.det_diagonal]
    congr 1
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, idealVertices, nullVector_infty,
      nullVector_coe, Fin.succAbove]
    ring
  rw [h]
  exact mul_neg_of_pos_of_neg (Finset.prod_pos fun a _ => F.scale_pos t a)
    (by linarith [F.im_pos t])

theorem linearIndependent_vec (t : T.Tet) : LinearIndependent ℝ (F.vec t) :=
  Matrix.linearIndependent_rows_of_det_ne_zero (F.det_vec_neg t).ne

/-- Matrices that carry two vectors of the decoration to one carry their points to one. -/
theorem point_eq_of_vec_eq {A B : Matrix.SpecialLinearGroup (Fin 2) ℂ} {t t' : T.Tet}
    {a a' : Fin 4} (h : moebiusLinear A (F.vec t a) = moebiusLinear B (F.vec t' a')) :
    moebiusAtInfinity A (idealVertices (z t) a) =
      moebiusAtInfinity B (idealVertices (z t') a') := by
  obtain ⟨κ, hκ, e⟩ := exists_smul_nullVector A (idealVertices (z t) a)
  obtain ⟨κ', -, e'⟩ := exists_smul_nullVector B (idealVertices (z t') a')
  rw [vec, vec, map_smul, map_smul, e, e', smul_smul, smul_smul] at h
  refine eq_of_nullVector_eq_smul (c := (F.scale t a * κ)⁻¹ * (F.scale t' a' * κ')) ?_
  rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ (mul_pos (F.scale_pos t a) hκ).ne', one_smul]

end FittedDecoration

/-- The determinant of the rows carried by a linear map. -/
theorem det_of_map (L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (E : Fin 4 → Fin 4 → ℝ) :
    (Matrix.of fun a => L (E a)).det = LinearMap.det L * (Matrix.of E).det := by
  have e : (Matrix.of fun a => L (E a)) = Matrix.of E * (LinearMap.toMatrix' L)ᵀ := by
    ext a i
    rw [Matrix.of_apply, ← LinearMap.toMatrix'_mulVec L (E a)]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [e, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix', mul_comm]

/-- Composition multiplies the orientations. -/
theorem mul_mem_orientationPreserving_iff (f g : Hyperbolic.UpperHalfSpace ≃ᵢ
    Hyperbolic.UpperHalfSpace) :
    f * g ∈ orientationPreserving ↔ (f ∈ orientationPreserving ↔ g ∈ orientationPreserving) := by
  simp only [orientationPreserving, ← det_linearOf_pos_iff, linearOf_mul, LinearMap.det_comp]
  constructor
  · intro h
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact iff_of_true h1 h2
    · exact iff_of_false h1.not_gt h2.not_gt
  · intro h
    rcases (det_linearOf_ne_zero f).lt_or_gt with h1 | h1
    · exact mul_pos_of_neg_of_neg h1
        ((det_linearOf_ne_zero g).lt_or_gt.resolve_right fun h2 => h1.not_gt (h.2 h2))
    · exact mul_pos h1 (h.1 h1)

variable {hI : ∀ t a, T.ideal t a} (F : FittedDecoration T z)

variable (hI) in
/-- The isometries `G` place the straightened tetrahedra over the interior. -/
def IsPlacement (S : CompleteStructure (InteriorSpace T))
    (G : T.Tet → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) : Prop :=
  ∀ t x, S.proj (G t (straighten (F.isDecoration t) x)) = interiorPoint hI t x

variable {F} {S : CompleteStructure (InteriorSpace T)}
  {G : T.Tet → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}

/-- **The group element of a face** carries the decoration of its first side to that of its
second, and it matches the orientations of the two tetrahedra. -/
theorem IsPlacement.exists_crossing (hG : IsPlacement hI F S G) (f : T.Face)
    (hsign : Equiv.Perm.sign (T.perm f) = -1) :
    ∃ γ ∈ S.Γ,
      (γ * G (T.side (f, false)).1 ∈ orientationPreserving ↔
        G (T.side (f, true)).1 ∈ orientationPreserving) ∧
      ∀ b ≠ (T.side (f, false)).2,
        linearOf (γ * G (T.side (f, false)).1) (F.vec (T.side (f, false)).1 b) =
          linearOf (G (T.side (f, true)).1) (F.vec (T.side (f, true)).1 (T.perm f b)) := by
  set t := (T.side (f, false)).1 with ht
  set a := (T.side (f, false)).2 with ha
  set t' := (T.side (f, true)).1 with ht'
  set π := T.perm f with hπ
  set hE := F.isDecoration t
  set hE' := F.isDecoration t'
  have hcov := S.proj_isQuotientCoveringMap
  have hside : ∀ x : OpenTruncated, x.1 a = 0 →
      S.proj (G t (straighten hE x)) = S.proj (G t' (straighten hE' (permTruncated π x))) :=
    fun x hx => by
      rw [hG, hG, interiorPoint_eq_iff hI]
      exact .rel _ _ ⟨f, rfl, hx, rfl, rfl⟩
  -- the element of the group of the face
  let x₀ : OpenTruncated := edgeMid (show a + 1 ≠ a + 2 by simp)
  have hx₀ : x₀.1 a = 0 := by simp [x₀, edgeMid]
  obtain ⟨γ, hγ⟩ := hcov.apply_eq_iff_mem_orbit.1 (hside x₀ hx₀).symm
  have hγ' : γ.1 (G t (straighten hE x₀)) = G t' (straighten hE' (permTruncated π x₀)) := hγ
  set K := (G t')⁻¹ * (γ.1 * G t) with hKdef
  have hK : γ.1 * G t = G t' * K := (mul_inv_cancel_left _ _).symm
  have hKside : ∀ x : OpenTruncated, x.1 a = 0 →
      K (straighten hE x) = straighten hE' (permTruncated π x) := by
    have : PreconnectedSpace {x : OpenTruncated | x.1 a = 0} :=
      Subtype.preconnectedSpace (isPreconnected_side a)
    have heq : (fun x : {x : OpenTruncated | x.1 a = 0} => γ.1 (G t (straighten hE x.1))) =
        fun x => G t' (straighten hE' (permTruncated π x.1)) :=
      hcov.isCoveringMap.eq_of_comp_eq
        (γ.1.continuous.comp ((G t).continuous.comp
          ((continuous_straighten hE).comp continuous_subtype_val)))
        ((G t').continuous.comp ((continuous_straighten hE').comp
          ((continuous_permTruncated π).comp continuous_subtype_val)))
        (funext fun x => (S.proj_apply_of_mem γ.2 _).trans (hside x.1 x.2)) ⟨x₀, hx₀⟩ hγ'
    intro x hx
    have := congrFun heq ⟨x, hx⟩
    simp only [hKdef, IsometryEquiv.mul_apply]
    rw [this, IsometryEquiv.inv_apply_self]
  have hmap : ∀ b ≠ a, linearOf K (F.vec t b) = F.vec t' (π b) := fun b hb =>
    map_eq_of_straighten hE hE' hKside
      (fun b c hb hc => F.pairing_eq f b c hb hc) hb
  refine ⟨γ.1, γ.2, ?_, fun b hb => ?_⟩
  swap
  · rw [hK, linearOf_mul, LinearMap.comp_apply, hmap b hb]
  rw [hK, mul_mem_orientationPreserving_iff]
  suffices h : K ∈ orientationPreserving by tauto
  rw [orientationPreserving, ← det_linearOf_pos_iff]
  -- the coordinates of the image of the vertex off the face
  have hli : LinearIndependent ℝ (F.vec t' ∘ π) :=
    (F.linearIndependent_vec t').comp _ π.injective
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  set c : Fin 4 → ℝ := B.equivFun (linearOf K (F.vec t a)) with hc
  have hsum : linearOf K (F.vec t a) = ∑ k, c k • F.vec t' (π k) := by
    conv_lhs => rw [← B.sum_equivFun (linearOf K (F.vec t a))]
    exact Finset.sum_congr rfl fun k _ => by simp [hc, B]
  have hdet : LinearMap.det (linearOf K) * (Matrix.of (F.vec t)).det =
      -(c a * (Matrix.of (F.vec t')).det) := by
    have e : (Matrix.of fun b => linearOf K (F.vec t b)) =
        (Matrix.of (F.vec t' ∘ π)).updateRow a
          (∑ k, c k • (Matrix.of (F.vec t' ∘ π)) k) := by
      ext b i
      rcases eq_or_ne b a with rfl | hb
      · simp [hsum]
      · simp [Matrix.updateRow_ne hb, hmap b hb]
    rw [← det_of_map, e, Matrix.det_updateRow_sum,
      show Matrix.of (F.vec t' ∘ π) = (Matrix.of (F.vec t')).submatrix π id from rfl,
      Matrix.det_permute, hπ, hsign]
    simp
  have hca : c a < 0 := by
    by_contra hca
    have hca' : 0 < c a := (not_lt.1 hca).lt_of_ne fun h => by
      rw [← h, zero_mul, neg_zero] at hdet
      exact mul_ne_zero (det_linearOf_ne_zero K) (F.det_vec_neg t).ne hdet
    -- a point deep in `t` near the face is carried into the interior of `t'`
    obtain ⟨ε, hε, hεc⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ k, 0 < (if k = a then 0 else (1 : ℝ)) + ε * c k := by
      refine ⟨(1 + ∑ k, |c k|)⁻¹, by positivity, fun k => ?_⟩
      have hp : 0 < 1 + ∑ k, |c k| := by positivity
      have hk : |c k| ≤ ∑ k, |c k| :=
        Finset.single_le_sum (fun k _ => abs_nonneg (c k)) (Finset.mem_univ k)
      split_ifs with h
      · subst h
        positivity
      · rw [inv_mul_eq_div, ← neg_lt_iff_pos_add', lt_div_iff₀ hp]
        linarith [neg_abs_le (c k)]
    set w : Fin 4 → ℝ := fun k => if k = a then ε else 1 with hwdef
    have hw : ∀ k, 0 < w k := fun k => by
      rw [hwdef]
      dsimp only
      split_ifs <;> positivity
    set u := ∑ k, w k • F.vec t k with hu
    have huu : 0 < minkowskiPairing u u :=
      hE.sq_pos (fun k => (hw k).le) (show (0 : Fin 4) ≠ 1 by decide) (hw 0) (hw 1)
    set r := (√(minkowskiPairing u u))⁻¹ with hr
    have hr0 : 0 < r := inv_pos.2 (Real.sqrt_pos.2 huu)
    obtain ⟨X, hX⟩ := exists_sheetVector_eq (x := r • u)
      (by rw [minkowskiPairing_smul_left, minkowskiPairing_smul_right, hr]
          field_simp
          rw [Real.sq_sqrt huu.le])
      (mul_pos hr0 (hE.sum_zero_pos (fun k => (hw k).le) (hw 0)))
    obtain ⟨x, hx, hxw⟩ := exists_straighten_eq (X := X) hE (c := fun k => r * w k)
      (fun k => (mul_pos hr0 (hw k)).le)
      (by rw [hX, hu, Finset.smul_sum]; simp [smul_smul])
    have hxpos : ∀ k, 0 < x.1 k := fun k => (x.2.1.1 k).lt_of_ne fun h =>
      (mul_pos hr0 (hw k)).ne' ((hxw k).1 h.symm)
    have hLu : linearOf K u =
        ∑ k, ((if k = a then 0 else (1 : ℝ)) + ε * c k) • F.vec t' (π k) := by
      have e : ∀ k, w k • linearOf K (F.vec t k) = (if k = a then 0 else (1 : ℝ)) •
          F.vec t' (π k) + if k = a then ε • ∑ j, c j • F.vec t' (π j) else 0 := fun k => by
        rw [hwdef]
        dsimp only
        split_ifs with h
        · subst h
          simp [hsum]
        · simp [hmap k h]
      simp only [hu, map_sum, map_smul, e, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Finset.smul_sum, smul_smul, add_smul]
    obtain ⟨y, hy, hyc⟩ := exists_straighten_eq (X := K X) hE'
      (c := fun j => r * ((if π.symm j = a then 0 else (1 : ℝ)) + ε * c (π.symm j)))
      (fun j => (mul_pos hr0 (hεc _)).le) (by
        rw [← linearOf_sheetVector, hX, map_smul, hLu, Finset.smul_sum, ← Equiv.sum_comp π.symm]
        simp [smul_smul])
    have hypos : ∀ j, 0 < y.1 j := fun j => (y.2.1.1 j).lt_of_ne fun h =>
      (mul_pos hr0 (hεc _)).ne' ((hyc j).1 h.symm)
    have heq : interiorPoint hI t x = interiorPoint hI t' y := by
      rw [← hG, ← hG, hx, hy, ← IsometryEquiv.mul_apply, ← hK, IsometryEquiv.mul_apply,
        S.proj_apply_of_mem γ.2]
    obtain ⟨htt, hxy⟩ := eq_of_interiorPoint_eq hI hxpos heq
    -- then the group element fixes a point, so the face is glued to itself by the identity
    have hKX : K X = X := by
      conv_rhs => rw [← hx]
      rw [← hy, ← hxy]
      simp only [htt]
    have hγ1 : γ.1 = 1 := S.free _ γ.2 (G t X) <| by
      rw [← IsometryEquiv.mul_apply, hK, IsometryEquiv.mul_apply, hKX, ← htt]
    have hfix : ∀ b ≠ a, π b = b := fun b hb => by
      have h := hmap b hb
      rw [hKdef, hγ1, one_mul, ← htt, inv_mul_cancel, linearOf_one, LinearMap.id_apply] at h
      exact ((F.linearIndependent_vec t).injective h).symm
    have hπ1 : π = 1 := Equiv.ext fun b => by
      rcases eq_or_ne b a with rfl | hb
      · by_contra hne
        have hne' : π a ≠ a := hne
        exact hne' (π.injective (hfix _ hne'))
      · exact hfix b hb
    rw [hπ1] at hsign
    simp at hsign
  have hpos : 0 < -(c a * (Matrix.of (F.vec t')).det) * (Matrix.of (F.vec t)).det⁻¹ :=
    mul_pos_of_neg_of_neg (neg_lt_zero.2 (mul_pos_of_neg_of_neg hca (F.det_vec_neg t')))
      (inv_lt_zero.2 (F.det_vec_neg t))
  rwa [← hdet, mul_assoc, mul_inv_cancel₀ (F.det_vec_neg t).ne, mul_one] at hpos

/-- **The group element across any side.** -/
theorem IsPlacement.exists_step (hG : IsPlacement hI F S G)
    (hsign : ∀ f, Equiv.Perm.sign (T.perm f) = -1) (t : T.Tet) (b : Fin 4) :
    ∃ γ ∈ S.Γ,
      (γ * G t ∈ orientationPreserving ↔ G (T.neighbourSide t b).1 ∈ orientationPreserving) ∧
      ∀ c ≠ b, linearOf (γ * G t) (F.vec t c) =
        linearOf (G (T.neighbourSide t b).1)
          (F.vec (T.neighbourSide t b).1 (T.gluingPerm t b c)) := by
  obtain ⟨⟨f, s⟩, hs⟩ : ∃ p, T.side p = (t, b) := T.side.surjective _
  have h1 : (T.side.symm (t, b)) = (f, s) := by rw [← hs, Equiv.symm_apply_apply]
  obtain ⟨γ, hγ, hor, hmap⟩ := hG.exists_crossing f (hsign f)
  cases s
  · obtain rfl : (T.side (f, false)).1 = t := by rw [hs]
    obtain rfl : (T.side (f, false)).2 = b := by rw [hs]
    refine ⟨γ, hγ, ?_⟩
    simp only [neighbourSide, gluingPerm, h1]
    exact ⟨hor, hmap⟩
  · obtain rfl : (T.side (f, true)).1 = t := by rw [hs]
    obtain rfl : (T.side (f, true)).2 = b := by rw [hs]
    refine ⟨γ⁻¹, S.Γ.inv_mem hγ, ?_, fun c hc => ?_⟩
    · simp only [neighbourSide, h1, Bool.not_true, mul_mem_orientationPreserving_iff,
        inv_mem_iff] at hor ⊢
      tauto
    · simp only [neighbourSide, gluingPerm, h1, Bool.not_true, if_true]
      have hne : (T.perm f).symm c ≠ (T.side (f, false)).2 := fun h =>
        hc (by rw [← T.perm_apex f, ← h, Equiv.apply_symm_apply])
      have h := hmap _ hne
      rw [Equiv.apply_symm_apply] at h
      rw [linearOf_mul, LinearMap.comp_apply, ← h, linearOf_mul, LinearMap.comp_apply,
        ← LinearMap.comp_apply, ← linearOf_mul, inv_mul_cancel, linearOf_one, LinearMap.id_apply]

end TuraevViro.IdealDeveloping
