/-
The Seifert framing of a fibre of a plumbing.
-/
import Canon.GukovManolescu.Plumbing

/-!
# The framing shift of the fibre over a vertex

The shift `x_v`, `M x = e_v`, does not depend on the solution `x` as the linking matrix `M` is
symmetric, and it is `(M⁻¹)_{vv}` for invertible `M`.

* `Plumbing.Graph.apply_eq_of_mulVec_eq_single`: independence of the solution.
* `Plumbing.Graph.isSeifertFraming_iff`: a Seifert framing is `x_v` for a solution `x`.
* `Plumbing.Graph.isSeifertFraming_iff_eq_inv`: for invertible `M` it exists and is unique.
* `Plumbing.Graph.seifertCoefficient_eq_of_mulVec_eq_single`: the value through a solution.
* `Plumbing.Graph.seifertCoefficient_eq_of_det_ne_zero`: the value for invertible `M`.
-/

open Matrix

namespace Plumbing.Graph

variable {s : ℕ} (Γ : Graph s)

/-- The linking matrix is symmetric. -/
theorem linkingMatrix_transpose : Γ.linkingMatrixᵀ = Γ.linkingMatrix := by
  classical
  ext i j
  simp only [Matrix.transpose_apply, linkingMatrix, Matrix.of_apply, eq_comm (a := j) (b := i),
    Γ.graph.adj_comm j i]
  split_ifs with h
  · rw [h]
  all_goals rfl

/-- A Seifert framing of the fibre over `v` is the entry `x_v` of a solution of `M x = e_v`. -/
theorem isSeifertFraming_iff {v : Fin s} {m : ℚ} :
    Γ.IsSeifertFraming v m ↔ ∃ x : Fin s → ℚ,
      (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)) *ᵥ x = Pi.single v 1 ∧ x v = m := by
  classical
  rw [IsSeifertFraming, Submodule.mem_span_range_iff_exists_fun]
  have hsymm : ∀ i j, Γ.linkingMatrix j i = Γ.linkingMatrix i j := fun i j =>
    congrFun (congrFun Γ.linkingMatrix_transpose i) j
  have key : ∀ x : Fin s → ℚ, (∑ j, x j • Γ.surgeryRelation v j) =
      ((Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)) *ᵥ x, x v) := by
    intro x
    refine Prod.ext (funext fun i => ?_) ?_
    · simp [surgeryRelation, mulVec, dotProduct, Prod.fst_sum, hsymm i, mul_comm]
    · simp [surgeryRelation, Pi.single_apply, Prod.snd_sum]
  simp [key, Prod.ext_iff]

/-- Two rational solutions of `M x = e_v` have the same entry at `v`. -/
theorem apply_eq_of_mulVec_eq_single {v : Fin s} {x y : Fin s → ℚ}
    (hx : (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)) *ᵥ x = Pi.single v 1)
    (hy : (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)) *ᵥ y = Pi.single v 1) : x v = y v := by
  classical
  set M : Matrix (Fin s) (Fin s) ℚ := Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)
  have hsymm : Mᵀ = M := by rw [← Matrix.transpose_map, linkingMatrix_transpose]
  calc x v = x ⬝ᵥ Pi.single v 1 := by simp
    _ = x ⬝ᵥ M *ᵥ y := by rw [hy]
    _ = (M *ᵥ x) ⬝ᵥ y := by rw [dotProduct_mulVec, ← mulVec_transpose, hsymm]
    _ = y v := by rw [hx]; simp

/-- A fibre has at most one Seifert framing. -/
theorem IsSeifertFraming.unique {v : Fin s} {m m' : ℚ} (h : Γ.IsSeifertFraming v m)
    (h' : Γ.IsSeifertFraming v m') : m = m' := by
  obtain ⟨x, hx, rfl⟩ := Γ.isSeifertFraming_iff.1 h
  obtain ⟨y, hy, rfl⟩ := Γ.isSeifertFraming_iff.1 h'
  exact Γ.apply_eq_of_mulVec_eq_single hx hy

/-- **The Seifert framing exists and is unique** if the closed plumbed manifold is a rational
homology sphere: then the coefficient is the entry of the inverse linking matrix. -/
theorem isSeifertFraming_iff_eq_inv (hM : Γ.linkingMatrix.det ≠ 0) {v : Fin s} {m : ℚ} :
    Γ.IsSeifertFraming v m ↔ m = (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ v v := by
  have h : IsUnit (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)).det := by
    rw [isUnit_iff_ne_zero, ← Int.cast_det]
    exact Int.cast_ne_zero.2 hM
  have hx : (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)) *ᵥ
      ((Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ Pi.single v 1) = Pi.single v 1 := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ h, one_mulVec]
  have hv := Γ.isSeifertFraming_iff.2 ⟨_, hx, rfl⟩
  rw [mulVec_single_one, col_apply] at hv
  exact ⟨fun h' => IsSeifertFraming.unique Γ h' hv, fun h' => by rwa [h']⟩

/-- The coefficient through any solution of `M x = e_v`. -/
theorem seifertCoefficient_eq_of_mulVec_eq_single {v : Fin s} {n : ℕ} {k : Fin n.succ → ℤ}
    (hk : (chainPair (List.ofFn k)).2 ≠ 0) {x : Fin s → ℚ}
    (hx : (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)) *ᵥ x = Pi.single v 1) :
    Γ.seifertCoefficient v k = ((chainFraction (List.ofFn k) - x v : ℚ) : WithTop ℚ) := by
  have hm : Γ.IsSeifertFraming v (x v) := Γ.isSeifertFraming_iff.2 ⟨x, hx, rfl⟩
  have h : (chainPair (List.ofFn k)).2 ≠ 0 ∧ ∃! m, Γ.IsSeifertFraming v m :=
    ⟨hk, _, hm, fun _ h' => IsSeifertFraming.unique Γ h' hm⟩
  rw [seifertCoefficient, dif_pos h, IsSeifertFraming.unique Γ (Classical.choose_spec h.2).1 hm]

/-- For an invertible linking matrix the coefficient is the continued fraction of the chain less
`(M⁻¹)_{vv}`. -/
theorem seifertCoefficient_eq_of_det_ne_zero (hM : Γ.linkingMatrix.det ≠ 0) (v : Fin s) {n : ℕ}
    (k) :
    Γ.seifertCoefficient v (n := n) k = if (chainPair (List.ofFn k)).2 = 0 then ⊤ else
      ((chainFraction (List.ofFn k) - (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ v v : ℚ) :
        WithTop ℚ) := by
  classical
  set M : Matrix (Fin s) (Fin s) ℚ := Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)
  have hu : IsUnit M.det := by
    rw [isUnit_iff_ne_zero, show M.det = ((Γ.linkingMatrix.det : ℤ) : ℚ) from
      ((Int.castRingHom ℚ).map_det Γ.linkingMatrix).symm]
    exact Int.cast_ne_zero.2 hM
  have hsol : M *ᵥ (M⁻¹ *ᵥ Pi.single v 1) = Pi.single v 1 := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  by_cases hc : (chainPair (List.ofFn k)).2 = 0
  · rw [seifertCoefficient, dif_neg (fun h => h.1 hc), if_pos hc]
  · rw [if_neg hc, Γ.seifertCoefficient_eq_of_mulVec_eq_single hc hsol]
    simp [M, mulVec_single]

end Plumbing.Graph
