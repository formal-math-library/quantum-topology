/-
The one-loop invariant and the choice of an edge and of a meridian loop.
-/
import Canon.Lemmas.Checks.OneLoopQuadType
import Canon.Lemmas.Checks.PeripheralHolonomy
import Canon.Lemmas.FurtherTheory.KnotResurgence.MeridianPeripheral
import Canon.Lemmas.ThreeDIndex.Homology.Turning

/-!
# The choices in the one-loop invariant

The matrix of the one-loop invariant has the row of a peripheral loop in place of that of an edge.
With one cusp the rows of all edges add up to zero, and the rows of two loops that represent one
curve on the cusp differ by a combination of them.  So neither choice matters.

## Main result

* `TuraevViro.GluedTetrahedra.oneLoopInvariant_eq_of_represents`: the value depends neither on the
  edge nor on the loop that represents the curve, and on the order of the edges only by its sign.

## See more

* T. Dimofte, S. Garoufalidis, *The quantum content of the gluing equations*, Theorem 1.3.
-/

noncomputable section

open Finset Matrix SpineCalculus

namespace TuraevViro.GluedTetrahedra

/-- If the rows of a matrix add up to zero, any of them can give way to a further row, and this
matters modulo the rows only. -/
theorem _root_.Matrix.det_updateRow_add_sum {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (hA : ∑ i, A i = 0) (v c : n → R) (a b : n) :
    (A.updateRow b (v + ∑ i, c i • A i)).det = (A.updateRow a v).det := by
  have h0 : A.det = 0 := by
    have h := det_updateRow_sum A a fun _ => 1
    rw [one_smul] at h
    rw [← h]
    exact det_eq_zero_of_row_eq_zero a fun j => by simp [hA]
  rw [det_updateRow_add, det_updateRow_sum, h0, smul_zero, add_zero]
  rcases eq_or_ne a b with rfl | hab
  · rfl
  have h1 := det_updateRow_sum (A.updateRow b v) a fun i => if i = b then 0 else 1
  have h2 : ∑ i, (if i = b then (0 : R) else 1) • A.updateRow b v i = -A b := by
    rw [← add_eq_zero_iff_eq_neg, ← hA, ← add_sum_erase _ _ (mem_univ b), if_pos rfl, zero_smul,
      zero_add, add_comm, ← add_sum_erase _ (fun i => A i) (mem_univ b)]
    refine congrArg _ (sum_congr rfl fun i hi => ?_)
    rw [if_neg (ne_of_mem_erase hi), one_smul, updateRow_ne (ne_of_mem_erase hi)]
  have h3 : (A.updateRow b v).updateRow a (A b) =
      (A.updateRow a v).submatrix (Equiv.swap a b) id := by
    ext i t
    rcases eq_or_ne i a with rfl | hia
    · simp [updateRow_ne hab.symm]
    · rcases eq_or_ne i b with rfl | hib
      · simp [updateRow_ne hia]
      · simp [Equiv.swap_apply_of_ne_of_ne hia hib, updateRow_ne hib, updateRow_ne hia]
  rw [if_neg hab, one_smul, h2, ← neg_one_smul R (A b), det_updateRow_smul, h3, det_permute,
    Equiv.Perm.sign_swap hab] at h1
  rw [← h1]
  simp

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The differences of the entries of a turning row are sums of fluxes. -/
theorem turningRow_sub (w : T.Tet → Fin 4 → Fin 4 → ℤ) (t : T.Tet) (j : Fin 3) :
    turningRow w t (j + 1) - turningRow w t (j + 2) = ∑ a, T.sideFlux w t a (typePartner j a) := by
  simp only [turningRow, sideFlux_typePartner, sum_sub_distrib]

open Classical in
/-- The turning row of weights of the vertices is a combination of the rows of the edges. -/
theorem turningRow_vertexWeight (h : T.IsOrientedIdeal) (u : T.CuspVertex → ℤ) (t : T.Tet)
    (j : Fin 3) : turningRow (T.vertexWeight u) t j =
      ∑ e, (∑ v with CuspVertex.edge T v = e, u v) * (T.edgeCount e t j : ℤ) := by
  have h0 := sum_cornerWeight_eq h u 0 t j
  simp only [Pi.zero_apply, add_zero, sum_const_zero] at h0
  rw [← h0]
  have key : ∀ j (π : Equiv.Perm (Fin 4)),
      Equiv.Perm.sign π = 1 ∧ (leadingEdge π).parameterIndex = j →
        π 1 = typePartner j (π 0) := by decide +kernel
  have inj : ∀ j (π σ : Equiv.Perm (Fin 4)),
      Equiv.Perm.sign π = 1 ∧ (leadingEdge π).parameterIndex = j →
        Equiv.Perm.sign σ = 1 ∧ (leadingEdge σ).parameterIndex = j → π 0 = σ 0 → π = σ := by
    decide +kernel
  have surj : ∀ j a, ∃ π : Equiv.Perm (Fin 4),
      (Equiv.Perm.sign π = 1 ∧ (leadingEdge π).parameterIndex = j) ∧ π 0 = a := by decide +kernel
  refine (sum_nbij (fun π => π 0) (fun _ _ => mem_univ _)
    (fun π hπ σ hσ => inj j π σ (by simpa using hπ) (by simpa using hσ))
    (fun a _ => by simpa using surj j a) fun π hπ => ?_).symm
  rw [← key j π (by simpa using hπ)]

/-- The rows of two loops of one class differ by a combination of the rows of the edges. -/
theorem exists_cornerCount_sub_eq (h : T.IsOrientedIdeal) {L L' : T.CuspLoop}
    (hL : loopClass L = loopClass L') : ∃ U : T.Edge → ℤ, ∀ t j,
      L'.cornerCount t (j + 1) - L'.cornerCount t (j + 2) =
        L.cornerCount t (j + 1) - L.cornerCount t (j + 2) +
          ∑ e, U e * ((T.edgeCount e t (j + 1) : ℤ) - T.edgeCount e t (j + 2)) := by
  classical
  have hmem := QuotientAddGroup.eq.1 hL.symm
  rw [AddSubgroup.mem_addSubgroupOf] at hmem
  obtain ⟨u, hu⟩ := hmem
  refine ⟨fun e => ∑ v with CuspVertex.edge T v = e, u v, fun t j => ?_⟩
  simp only [mul_sub, sum_sub_distrib, ← turningRow_vertexWeight h, ← turningRow_loopWeight,
    turningRow_sub]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  have h1 := congrFun (congrFun (congrFun hu t) a) (typePartner j a)
  simp only [NeumannZagier.sideFlux_loopWeight_eq_neg]
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, Pi.add_apply, Pi.neg_apply] at h1 ⊢
  linarith

open Classical in
/-- **The one-loop invariant depends neither on the edge nor on the meridian loop.**  With one
cusp, the row of any edge may give way to that of any loop that represents the curve; the order of
the edges matters only for the sign. -/
theorem oneLoopInvariant_eq_of_represents (hT : T.IsOneCusped) (e e' : T.Tet ≃ T.Edge)
    (r r' : Fin 1 ↪ T.Tet) {L L' : T.CuspLoop} {μ : C(Circle, M)} (hL : L.Represents μ)
    (hL' : L'.Represents μ) (z : T.Tet → ℂ) (f : T.Tet → Fin 3 → ℤ) :
    T.oneLoopInvariant e' r' (fun _ => L') z f =
      (Equiv.Perm.sign (e'.trans e.symm) : ℤ) * T.oneLoopInvariant e r (fun _ => L) z f := by
  obtain ⟨U, hU⟩ := exists_cornerCount_sub_eq hT.1
    (Checks.PeripheralHolonomy.loopClass_eq_of_represents
      (FurtherTheory.KnotResurgence.isTorusCusped_of_isOneCusped hT) hL hL')
  let w (x : T.Tet → Fin 3 → ℤ) (t : T.Tet) : ℂ :=
    ((x t 2 : ℂ) - x t 1) * (z t)⁻¹ + ((x t 0 : ℂ) - x t 1) * (1 - 1 / z t)
  let A : Matrix T.Tet T.Tet ℂ := Matrix.of fun i => w fun t j => (T.edgeCount (e i) t j : ℤ)
  have key : ∀ (e' : T.Tet ≃ T.Edge) (r : Fin 1 ↪ T.Tet) (L : T.CuspLoop),
      T.oneLoopInvariant e' r (fun _ => L) z f = (Equiv.Perm.sign (e'.trans e.symm) : ℤ) *
        (A.updateRow (e.symm (e' (r 0))) (w L.cornerCount)).det *
          (∏ t, z t ^ f t 2 * (1 - 1 / z t) ^ (-f t 0)) / 2 := fun e' r L => by
    rw [Checks.OneLoopQuadType.oneLoopInvariant_eq, ← det_permute]
    congr 3
    ext i t
    rcases eq_or_ne i (r 0) with rfl | hi
    · simp [Checks.OneLoopQuadType.gluingMatrix_apply_embedding, w]
    · have hi' : ¬∃ a, r a = i := fun ⟨a, ha⟩ => hi (by rw [← ha, Subsingleton.elim a 0])
      have hne : e.symm (e' i) ≠ e.symm (e' (r 0)) :=
        (e'.trans e.symm).injective.ne hi
      simp [Checks.OneLoopQuadType.gluingMatrix_apply_edge _ _ _ _ hi', updateRow_ne hne, A, w]
  have hA : ∑ i, A i = 0 := by
    funext t
    have h : ∀ j, ∑ i, (T.edgeCount (e i) t j : ℂ) = 2 := fun j => by
      have h1 := T.sum_mul_edgeCount (fun _ => (1 : ℂ)) t j
      rw [← e.sum_comp] at h1
      simp only [one_mul, pairWeight] at h1
      exact h1.trans (by norm_num)
    refine (Finset.sum_apply t univ fun i => A i).trans ?_
    simp [A, w, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, h]
  have hw : w L'.cornerCount = w L.cornerCount + ∑ i, (U (e i) : ℂ) • A i := by
    funext t
    have h1 := congrArg (Int.cast : ℤ → ℂ) (hU t 0)
    have h2 := congrArg (Int.cast : ℤ → ℂ) (hU t 2)
    rw [← e.sum_comp] at h1 h2
    rw [show (0 : Fin 3) + 1 = 1 by decide, show (0 : Fin 3) + 2 = 2 by decide] at h1
    rw [show (2 : Fin 3) + 1 = 0 by decide, show (2 : Fin 3) + 2 = 1 by decide] at h2
    push_cast [mul_sub, Finset.sum_sub_distrib] at h1 h2
    have h3 : ∀ i, (U (e i) : ℂ) * A i t =
        (U (e i) * T.edgeCount (e i) t 2 - U (e i) * T.edgeCount (e i) t 1) * (z t)⁻¹ +
          (U (e i) * T.edgeCount (e i) t 0 - U (e i) * T.edgeCount (e i) t 1) * (1 - 1 / z t) :=
      fun i => by
        simp only [A, w, Matrix.of_apply, Int.cast_natCast]
        ring
    refine Eq.trans ?_ (congrArg (w L.cornerCount t + ·)
      (Finset.sum_apply t univ fun i => (U (e i) : ℂ) • A i).symm)
    show w L'.cornerCount t = w L.cornerCount t + ∑ i, (U (e i) : ℂ) * A i t
    simp only [h3, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, w]
    linear_combination -(z t)⁻¹ * h1 + (1 - 1 / z t) * h2
  rw [key, key e r L, hw, det_updateRow_add_sum A hA _ _ (e.symm (e (r 0)))]
  simp [mul_assoc, mul_div_assoc]

end TuraevViro.GluedTetrahedra

end
