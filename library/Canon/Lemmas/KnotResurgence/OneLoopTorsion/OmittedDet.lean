/-
The incidence determinant of omitted edges.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.FrameCoords
import Canon.Lemmas.LinearAlgebra.SquareDet
import Canon.Lemmas.ThreeDIndex.BasicEdges
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The omitted edges

The weights killed by the gluing rows are the halves of the sums over the ends of labels of the
cusps with constant parity.  When the kept rows are an integral basis, these restrict to a
bijection onto all weights of the omitted edges, so the incidence matrix of omitted edges and
cusps has determinant `2` up to sign.

## Main results

* `TuraevViro.GluedTetrahedra.sqDet_cuspIncidence`: the squared determinant is `4`.
-/

noncomputable section

open Finset Matrix

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- Two cusps meet in a tetrahedron. -/
def CuspAdjacent (x y : T.Cusp) : Prop :=
  ∃ t a b, T.cuspAt t a = x ∧ T.cuspAt t b = y

/-- Labels with even sums along the edges have one parity on connected cusps. -/
theorem two_dvd_sub_of_connected {w : T.Cusp → ℤ}
    (hw : ∀ t a b, a ≠ b → 2 ∣ w (T.cuspAt t a) + w (T.cuspAt t b)) {x y : T.Cusp}
    (h : Relation.ReflTransGen CuspAdjacent x y) : 2 ∣ w y - w x := by
  induction h with
  | refl => simp
  | @tail y z _ hyz ih =>
    obtain ⟨t, a, b, rfl, rfl⟩ := hyz
    by_cases hab : a = b
    · rwa [← hab]
    · have := hw t a b hab
      omega

open Classical in
/-- **The incidence determinant of omitted edges.** -/
theorem sqDet_cuspIncidence {ι : Type*} [Fintype ι]
    (hconn : ∀ x y : T.Cusp, Relation.ReflTransGen CuspAdjacent x y) (h₀ : T.Cusp)
    (e : T.Tet ≃ T.Edge) (r : ι ↪ T.Tet) (c : ι ≃ T.Cusp) {Q : T.Tet → Fin 3}
    (hB : T.IsBasicEdges Q ((univ \ univ.map r).map e.toEmbedding)) :
    (Matrix.of fun k h => (T.cuspIncidence h (e (r k)) : ℂ)).sqDet = 4 := by
  let R : Matrix ι T.Cusp ℤ := Matrix.of fun k h =>
    if h = h₀ then 1 else (T.cuspIncidence h (e (r k)) : ℤ)
  have hout : ∀ k, e (r k) ∉ (univ \ univ.map r).map e.toEmbedding := fun k => by simp
  -- every weight of the omitted edges comes from one parity class of labels
  have hsurj : ∀ s : ι → ℤ, ∃ v : T.Cusp → ℤ, R *ᵥ v = s := by
    intro s
    obtain ⟨-, -, hspan⟩ := hB
    let k₀ : T.Edge → ℤ := Function.extend (fun k => e (r k)) s 0
    have hmem : ∑ x, k₀ x • T.edgeEquationRow Q x ∈ Submodule.span ℤ (Set.range
        fun x : {x // x ∈ (univ \ univ.map r).map e.toEmbedding} => T.edgeEquationRow Q x.1) :=
      sum_mem fun x _ => Submodule.smul_mem _ _ (hspan x)
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hmem
    let l : T.Edge → ℤ := k₀ - T.extendWeights ((univ \ univ.map r).map e.toEmbedding) g
    have hl : l ∈ T.redundantWeights := by
      rw [← T.sum_smul_edgeEquationRow_eq_zero_iff Q]
      simp only [l, Pi.sub_apply, sub_smul, sum_sub_distrib]
      rw [T.sum_extendWeights_smul, hg, sub_self]
    have hls : ∀ k, l (e (r k)) = s k := fun k => by
      simp only [l, Pi.sub_apply, extendWeights, dif_neg (hout k), sub_zero, k₀]
      exact (e.injective.comp r.injective).extend_apply s 0 k
    obtain ⟨w, hw⟩ := (T.mem_redundantWeights_iff l).1 hl
    let w' : T.Cusp → ℤ := w
    have hpar : ∀ h, 2 ∣ w' h - w' h₀ := fun h =>
      two_dvd_sub_of_connected (fun t a b hab => ⟨_, (hw t a b hab).symm⟩) (hconn h₀ h)
    choose d hd using hpar
    refine ⟨fun h => if h = h₀ then w' h₀ else d h, funext fun k => ?_⟩
    rw [← hls k]
    obtain ⟨t, a, b, hab, he⟩ := T.exists_joinEdge (e (r k))
    have h2 : (2 : ℤ) * l (T.joinEdge t a b) = w' (T.cuspAt t a) + w' (T.cuspAt t b) := hw t a b hab
    have hinc : ∀ h, (T.cuspIncidence h (e (r k)) : ℤ) =
        (if T.cuspAt t a = h then 1 else 0) + if T.cuspAt t b = h then 1 else 0 := fun h => by
      rw [he, cuspIncidence_joinEdge h t hab]
      push_cast
      rfl
    have hsum : ∀ x : T.Cusp, ∑ h, (if x = h then (w' h - w' h₀) else 0) = w' x - w' h₀ := fun x =>
      by simp
    refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
    rw [he, h2]
    simp only [Matrix.mulVec, dotProduct, R, Matrix.of_apply]
    rw [← sum_sdiff (subset_univ {h₀}), sum_singleton, if_pos rfl, one_mul, if_pos rfl, add_comm]
    rw [sum_congr rfl fun h hh => by
      rw [if_neg (by simpa using hh), if_neg (by simpa using hh), hinc], mul_add]
    have e1 : 2 * ∑ h ∈ univ \ {h₀}, (((if T.cuspAt t a = h then 1 else 0) +
        if T.cuspAt t b = h then 1 else 0) * d h) =
        ∑ h, ((if T.cuspAt t a = h then (w' h - w' h₀) else 0) +
          if T.cuspAt t b = h then (w' h - w' h₀) else 0) := by
      rw [mul_sum]
      refine (sum_subset (subset_univ _) fun h _ hh => ?_).trans (sum_congr rfl fun h _ => ?_)
      · obtain rfl : h = h₀ := by simpa using hh
        have := hd h
        rw [sub_self] at this
        rw [show d h = 0 by omega, mul_zero, mul_zero]
      · rw [hd h]
        split_ifs <;> ring
    rw [e1, sum_add_distrib, hsum, hsum]
    ring
  choose v hv using fun i : ι => hsurj (Pi.single i 1)
  have hR : R.sqDet = 1 := by
    refine R.sqDet_eq_one_of_mul_eq_one (Matrix.of fun h i => v i h) (Fintype.card_congr c) ?_
    ext k i
    rw [Matrix.one_apply, ← Pi.single_apply, ← congrFun (hv i) k]
    rfl
  -- the change to the basis of one parity class
  let u : T.Cusp → ℤ := fun h => if h = h₀ then 0 else 1
  let U : Matrix T.Cusp T.Cusp ℤ :=
    1 + replicateCol Unit u * replicateRow Unit (Pi.single h₀ (1 : ℤ))
  let d : T.Cusp → ℤ := fun h => if h = h₀ then 1 else 2
  have hU : (U * diagonal d).sqDet = (∏ h, d h) ^ 2 := by
    rw [sqDet_eq_sq, det_mul, det_diagonal, det_one_add_replicateCol_mul_replicateRow]
    simp [u]
  let K : Matrix ι T.Cusp ℤ := Matrix.of fun k h => (T.cuspIncidence h (e (r k)) : ℤ)
  have hKP : K * (U * diagonal d) = diagonal (fun _ : ι => (2 : ℤ)) * R := by
    ext k h
    have hUe : ∀ j, U j h = (if j = h then 1 else 0) + if h = h₀ then u j else 0 := fun j => by
      simp [U, Matrix.one_apply, Matrix.mul_apply, Pi.single_apply]
    rw [diagonal_mul, Matrix.mul_apply]
    simp only [mul_diagonal, hUe, K, R, Matrix.of_apply, d]
    by_cases hh : h = h₀
    · subst hh
      obtain ⟨t, a, b, hab, he⟩ := T.exists_joinEdge (e (r k))
      have hu : ∀ j, (if j = h then (1 : ℤ) else 0) + u j = 1 := fun j => by
        simp only [u]; split_ifs <;> rfl
      simp only [if_pos, hu, mul_one, he, cuspIncidence_joinEdge _ t hab]
      push_cast
      simp [sum_add_distrib]
    · simp [hh, mul_comm]
  have hfin : K.sqDet = 4 := by
    have h1 := congrArg Matrix.sqDet hKP
    rw [sqDet_mul K _ (Fintype.card_congr c) rfl, sqDet_mul _ R rfl (Fintype.card_congr c), hR,
      mul_one, hU, sqDet_eq_sq, det_diagonal, ← Equiv.prod_comp c.symm] at h1
    rw [← mul_prod_erase univ d (mem_univ h₀), ← mul_prod_erase univ _ (mem_univ h₀)] at h1
    have hd2 : ∏ h ∈ univ.erase h₀, d h = ∏ h ∈ univ.erase h₀, (2 : ℤ) :=
      prod_congr rfl fun h hh => if_neg (mem_erase.1 hh).1
    rw [hd2, show d h₀ = 1 from if_pos rfl, one_mul, mul_pow, mul_comm] at h1
    exact (mul_left_cancel₀ (pow_ne_zero _ (prod_ne_zero_iff.2 fun _ _ => two_ne_zero))
      (h1.trans (mul_comm _ _))).trans (by norm_num)
  rw [show (Matrix.of fun k h => (T.cuspIncidence h (e (r k)) : ℂ)) =
      K.map (Int.castRingHom ℂ) from
    Matrix.ext fun k h => by simp [K], sqDet_map, hfin]
  simp

end TuraevViro.GluedTetrahedra

end
