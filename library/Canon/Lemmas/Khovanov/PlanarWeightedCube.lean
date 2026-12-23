/-
Lee's weighted cube of a planar diagram, acting on the Khovanov chains.
-/
import Canon.Khovanov.LeePhi
import Canon.Lemmas.Khovanov.CircleWeightCurrent
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Khovanov.IncidenceBridge
import Canon.Lemmas.Khovanov.LeeCube
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# The cube of a planar diagram as matrices on its chains

* `KhovanovB.planarLeeCube`: the incidence matrix of Lee's cube of a diagram; with weights on
  the arcs that give every circle `-1`, `0` or `1` it is a `CircleWeight.IsLeeCube`.
* `KhovanovB.chainHom`: integer matrices on the generators, acting on columns, act on the chains
  over any commutative ring; a transposed matrix acts by `Matrix.vecMulLinear`.
* `KhovanovB.cubeIncidence_mul_eq`, `KhovanovB.cubeIncidence_phi_eq`: Khovanov's differential and
  Lee's `Φ` are the parts of Lee's matrix that keep, and that change, the degree.
-/

namespace KhovanovB

open Diagram Matrix

universe u

/-- The incidence matrix of Lee's cube of a diagram, on states with labels of their circles. -/
def planarLeeCube (D : PD) :
    Matrix (Σ s : D.State, D.Circle s → Bool) (Σ s : D.State, D.Circle s → Bool) ℤ :=
  Matrix.of fun x y => CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) LeeCube.leeMul LeeCube.leeComul x y

/-- Every edge of the cube of a planar diagram merges two circles or splits one. -/
theorem mergeOrSplit_planar {D : PD} (h : D.IsPlanar) (s s' : D.State) (c : D.Crossing)
    (hs : s c = false) (hs' : s' = Function.update s c true) :
    CubeCommutes.MergeOrSplit (D.circleOf s) (D.circleOf s') (D.edgeOf (c, 0))
      (D.edgeOf (c, 2)) :=
  CubeCommutes.mergeOrSplit_of_forall D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) (fun s c hs => h.circleOf_merge_or_split s c hs) s s' c hs hs'

/-- Lee's cube of a diagram with weights on the arcs that give every circle `-1`, `0` or `1`. -/
theorem isLeeCube_planar (D : PD) (w : D.Edge → ℤ)
    (hw : ∀ s C, |CircleWeight.circleWeight (D.circleOf s) w C| ≤ 1) :
    CircleWeight.IsLeeCube D.circleOf w (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      LeeCube.leeMul LeeCube.leeComul (planarLeeCube D) where
  surj := D.circleOf_surjective
  mergeOrSplit := mergeOrSplit_planar D.isPlanar
  weight := hw
  m_support := by decide
  Δ_support := by decide
  m_left := by decide
  m_right := by decide
  Δ_left := by decide
  Δ_right := by decide
  incidence _ _ := rfl
  sq := by
    have h := LeeCube.leeMatrix_mul_self D.circleOf (fun c => D.edgeOf (c, 0))
      (fun c => D.edgeOf (c, 2)) D.circleOf_surjective (mergeOrSplit_planar D.isPlanar)
    ext x y
    have hxy := congrFun (congrFun h x) y
    simp only [Matrix.mul_apply, LeeCube.leeMatrix, Matrix.zero_apply] at hxy
    simp only [Matrix.mul_apply, planarLeeCube, Matrix.of_apply, Matrix.zero_apply]
    exact_mod_cast hxy

/-- Integer matrices on the generators act on the chains, on columns. -/
noncomputable def chainHom (R : Type u) [CommRing R] (D : PD) :
    Matrix (Σ s : D.State, D.Circle s → Bool) (Σ s : D.State, D.Circle s → Bool) ℤ →+*
      Module.End R (EnhancedState D → R) :=
  (Matrix.toLinAlgEquiv'.toAlgHom.toRingHom.comp
    (Matrix.reindexAlgEquiv R R (EnhancedState.equivSigma D).symm).toAlgHom.toRingHom).comp
      (Int.castRingHom R).mapMatrix

/-- A transposed matrix acts as the matrix with the same entries acts on rows. -/
theorem chainHom_transpose (R : Type u) [CommRing R] (D : PD)
    (M : Matrix (Σ s : D.State, D.Circle s → Bool) (Σ s : D.State, D.Circle s → Bool) ℤ) :
    chainHom R D Mᵀ = Matrix.vecMulLinear (Matrix.of fun x y : EnhancedState D =>
      (M (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D y) : R)) := by
  refine LinearMap.ext fun f => ?_
  show Matrix.mulVec ((Mᵀ.map fun z : ℤ => (z : R)).submatrix (EnhancedState.equivSigma D)
    (EnhancedState.equivSigma D)) f = Matrix.vecMul f _
  rw [← Matrix.mulVec_transpose]
  rfl

/-- Over a field of characteristic zero an endomorphism of the chains whose double vanishes is
zero. -/
theorem end_eq_zero_of_add_self (K : Type u) [Field K] [CharZero K] (D : PD)
    (T : Module.End K (EnhancedState D → K)) (h : T + T = 0) : T = 0 := by
  have h2 : (2 : K) • T = 0 := by rw [two_smul, h]
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

variable (D : PD) (x y : EnhancedState D)

/-- Khovanov's incidence numbers are Lee's between generators of equal degree, and zero
otherwise. -/
theorem cubeIncidence_mul_eq :
    cubeIncidence mulCoeff comulCoeff D x y =
      if y.qDegree = x.qDegree then
        planarLeeCube D (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D y)
      else 0 := by
  have hm : mulCoeff = CubeCommutes.mulCoeff :=
    funext fun a => funext fun b => funext fun c => mulCoeff_eq_cube a b c
  have hΔ : comulCoeff = CubeCommutes.comulCoeff :=
    funext fun a => funext fun b => funext fun c => comulCoeff_eq_cube a b c
  rw [cubeIncidence_eq_of_isPlanar D.isPlanar, qDegree_eq_cube, qDegree_eq_cube, hm, hΔ]
  exact CircleWeight.cubeIncidence_mulCoeff_eq (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) D.circleOf_surjective (mergeOrSplit_planar D.isPlanar)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) _ _

/-- Lee's map `Φ` has the incidence numbers of Lee's cube between generators of different degree,
and zero otherwise. -/
theorem cubeIncidence_phi_eq :
    cubeIncidence phiMulCoeff phiComulCoeff D x y =
      if y.qDegree = x.qDegree then 0 else
        planarLeeCube D (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D y) := by
  have hlin : planarLeeCube D (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D y) =
      cubeIncidence mulCoeff comulCoeff D x y + cubeIncidence phiMulCoeff phiComulCoeff D x y := by
    rw [cubeIncidence_eq_of_isPlanar D.isPlanar, cubeIncidence_eq_of_isPlanar D.isPlanar,
      CubeCommutes.cubeIncidence_eq, CubeCommutes.cubeIncidence_eq, planarLeeCube,
      Matrix.of_apply, CubeCommutes.cubeIncidence_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← mul_add]
    congr 1
    have h1 : ∀ a b c, LeeCube.leeMul a b c = mulCoeff a b c + phiMulCoeff a b c := by decide
    have h2 : ∀ a b c, LeeCube.leeComul a b c = comulCoeff a b c + phiComulCoeff a b c := by
      decide
    simp only [CubeCommutes.edgeEntry, CubeCommutes.edgeCoeff, h1, h2]
    split_ifs <;> simp
  rw [cubeIncidence_mul_eq] at hlin
  split_ifs at hlin ⊢ <;> linarith

end KhovanovB
