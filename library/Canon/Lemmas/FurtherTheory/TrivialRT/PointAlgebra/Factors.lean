import Canon.Lemmas.FurtherTheory.TrivialRT.EulerValue

/-!
# The algebra of a surface acts at its edges

The state space of a ribbonisation has a factor for every edge of the end, the algebra of the
surface that meets the end there, and this algebra acts on the factor.

## Main definitions

* `FurtherTheory.EulerRT.mulFactor`: multiplication in one factor of a tensor product of algebras.
* `FurtherTheory.EulerRT.mulEdge`: multiplication at one edge of an end.
-/

universe u

open Finset DefectTQFT DefectTQFT.StratifiedComplex
  DefectTQFT.Ribbonisation

noncomputable section

namespace FurtherTheory.EulerRT

variable {k : Type u} [Field k]

section Algebra

variable (A : SurfaceAlgebra k)

theorem sum_coord_vec_mul_coord (z x : A.carrier) (i : ℕ) :
    ∑ y : Fin A.rank, A.coord i (z * A.vec y) * A.coord y x = A.coord i (z * x) :=
  sum_apply_vec_mul_coord A (A.coord i ∘ₗ LinearMap.mulLeft k z) x

theorem sum_coord_vec_mul_copairingVec {z : A.carrier} (hz : ∀ x, z * x = x * z) (i j : ℕ) :
    ∑ y : Fin A.rank, A.coord i (z * A.vec y) * A.coord j (A.copairingVec y) =
      A.coord j (z * A.copairingVec i) := by
  have hcomm : ∀ y, A.coord j (A.copairingVec y) = A.coord y (A.copairingVec j) := fun y => by
    simpa using A.coord_mul_copairingVec_comm (c := 1) (by simp) y j
  simp only [hcomm]
  rw [sum_coord_vec_mul_coord, A.coord_mul_copairingVec_comm hz]

end Algebra

section Factor

variable {ι : Type*} [DecidableEq ι] (A : ι → SurfaceAlgebra k)

/-- Multiplication by an element in one factor of a tensor product of algebras, in coordinates. -/
def mulFactor (i : ι) (z : (A i).carrier) :
    ((∀ i, Fin (A i).rank) → k) →ₗ[k] (∀ i, Fin (A i).rank) → k where
  toFun v a := ∑ y : Fin (A i).rank, (A i).coord (a i) (z * (A i).vec y) * v (Function.update a i y)
  map_add' v w := funext fun a => by
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' r v := funext fun a => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_left_comm r]

variable {A}

theorem mulFactor_apply (i : ι) (z : (A i).carrier) (v : (∀ i, Fin (A i).rank) → k)
    (a : ∀ i, Fin (A i).rank) : mulFactor A i z v a =
      ∑ y : Fin (A i).rank,
        (A i).coord (a i) (z * (A i).vec y) * v (Function.update a i y) := rfl

/-- A factor that does not see the index passes through. -/
theorem mulFactor_mul {i : ι} (z : (A i).carrier) {v w : (∀ i, Fin (A i).rank) → k}
    (hw : ∀ a y, w (Function.update a i y) = w a) (a : ∀ i, Fin (A i).rank) :
    mulFactor A i z (fun a => v a * w a) a = mulFactor A i z v a * w a := by
  simp only [mulFactor_apply, hw, sum_mul, mul_assoc]

/-- The adjoint of the multiplication in a factor. -/
theorem sum_mul_mulFactor [Fintype ι] (i : ι) (z : (A i).carrier)
    (v w : (∀ i, Fin (A i).rank) → k) :
    ∑ a, v a * mulFactor A i z w a =
      ∑ a, (∑ x : Fin (A i).rank,
        (A i).coord x (z * (A i).vec (a i)) * v (Function.update a i x)) * w a := by
  refine sum_eq_of_one i fun a => ?_
  simp only [mulFactor_apply, Function.update_self, Function.update_idem, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

end Factor

section Edge

variable {P : Type (u + 1)} {M : StratifiedComplex (trivialRTLabels k P) 1}

open Classical in
/-- Multiplication by an element of the algebra in the factor of one edge of an end. -/
def mulEdge (s : SurfaceCell M) (z : s.label.carrier) :
    (EndColouring M → k) →ₗ[k] EndColouring M → k where
  toFun g a := ∑ v : Fin s.label.rank,
    s.label.coord (a.1 s) (z * s.label.vec v) * g (Function.update a.1 s v, a.2)
  map_add' g h := funext fun a => by
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' r g := funext fun a => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_left_comm r]

open Classical in
theorem mulEdge_apply (s : SurfaceCell M) (z : s.label.carrier) (g : EndColouring M → k)
    (a : EndColouring M) : mulEdge s z g a = ∑ v : Fin s.label.rank,
      s.label.coord (a.1 s) (z * s.label.vec v) * g (Function.update a.1 s v, a.2) := rfl

open Classical in
/-- The algebra acts. -/
theorem mulEdge_mul (s : SurfaceCell M) (x y : s.label.carrier) :
    mulEdge s (x * y) = mulEdge s x ∘ₗ mulEdge s y := by
  refine LinearMap.ext fun g => funext fun a => ?_
  simp only [LinearMap.comp_apply, mulEdge_apply, Function.update_self, Function.update_idem,
    mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_assoc, ← sum_coord_vec_mul_coord, sum_mul]
  exact sum_congr rfl fun v _ => mul_assoc _ _ _

open Classical in
theorem mulEdge_add (s : SurfaceCell M) (x y : s.label.carrier) :
    mulEdge s (x + y) = mulEdge s x + mulEdge s y :=
  LinearMap.ext fun g => funext fun a => by
    simp only [LinearMap.add_apply, Pi.add_apply, mulEdge_apply, add_mul, map_add, sum_add_distrib]

open Classical in
theorem mulEdge_smul (s : SurfaceCell M) (r : k) (x : s.label.carrier) :
    mulEdge s (r • x) = r • mulEdge s x :=
  LinearMap.ext fun g => funext fun a => by
    simp only [LinearMap.smul_apply, Pi.smul_apply, mulEdge_apply, smul_mul_assoc, map_smul,
      smul_eq_mul, mul_sum, mul_assoc]

/-- The unit acts by the identity. -/
theorem mulEdge_one (s : SurfaceCell M) : mulEdge s 1 = LinearMap.id := by
  classical
  refine LinearMap.ext fun g => funext fun a => ?_
  have h : ∀ v : Fin s.label.rank, s.label.coord (a.1 s) (s.label.vec v) =
      if a.1 s = v then 1 else 0 := fun v => by
    rw [coord_vec _ (a.1 s).isLt v.isLt]
    exact if_congr Fin.val_inj rfl rfl
  rw [mulEdge_apply]
  simp only [one_mul, h, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true,
    Function.update_eq_self]
  rfl

/-- Multiplication at an edge does not see the labels of points. -/
theorem mulEdge_comp_endColouring {P' : Type (u + 1)}
    {f : ∀ i, trivialRTLabels k P i → trivialRTLabels k P' i} (hf : FixesStrata f)
    (s : SurfaceCell M) (z : s.label.carrier) (g : EndColouring (M.mapLabel f) → k) :
    mulEdge s z (g ∘ endColouring hf M) =
      mulEdge (surfaceCell hf M s) z g ∘ endColouring hf M := by
  classical
  funext a
  refine (mulEdge_apply s z _ a).trans (Eq.trans (sum_congr rfl fun v _ => ?_)
    (mulEdge_apply (surfaceCell hf M s) z g (endColouring hf M a)).symm)
  refine congrArg (fun b => s.label.coord (a.1 s) (z * s.label.vec v) * g b)
    (Prod.ext (funext fun t => ?_) rfl)
  obtain ⟨t, rfl⟩ := (surfaceCell hf M).surjective t
  by_cases ht : t = s
  · subst ht
    exact (Function.update_self t v a.1).trans
      (Function.update_self (surfaceCell hf M t) v (endColouring hf M a).1).symm
  · exact (Function.update_of_ne ht v a.1).trans (Function.update_of_ne
      ((surfaceCell hf M).injective.ne ht) v (endColouring hf M a).1).symm

end Edge

end FurtherTheory.EulerRT
