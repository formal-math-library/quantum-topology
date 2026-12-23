/-
Intertwiners into the dilation of a conditional expectation.
-/
import Canon.Lemmas.FurtherNotions.KosakiIndex.Cyclic
import Canon.Lemmas.FurtherNotions.KosakiIndex.Dilation
import Canon.Lemmas.VonNeumann.NormalHom.Structure

/-!
# Intertwiners into the dilation of a conditional expectation

Let `E` be a normal conditional expectation of `M` onto `N` with a dilation `E x = V⋆ π(x) V`.  The
intertwiners `T` of the defining representation of `M` with `π` give operators `V⋆ T` in the
commutant of `N` for which the inverse of `E` is bounded, and their values are dense.

## Main results

* `FurtherNotions.kosakiIndex.IsDilation.adjoint_comp_mem`: `V⋆ T` is in the commutant of `N`.
* `FurtherNotions.kosakiIndex.IsDilation.inverseWeight_le`: the bound for the inverse.
* `FurtherNotions.kosakiIndex.apply_cyclicProjection_mem_closure`: the density.
-/

universe u

open scoped InnerProductSpace ENNReal NNReal
open VonNeumannAlgebra

noncomputable section

namespace FurtherNotions.kosakiIndex

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}
  {π : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)} {V : H →L[ℂ] K}

/-- The map into a dilation of an expectation onto `N` intertwines the actions of `N`. -/
theorem IsDilation.apply_apply (D : IsDilation E π V)
    (hE : Subfactor.IsExpectation N M E) {x : M.toStarSubalgebra} (hx : (x : H →L[ℂ] H) ∈ N)
    (v : H) : π x (V v) = V ((x : H →L[ℂ] H) v) := by
  refine D.dense_span.eq_of_inner_right ℂ fun ξ hξ => ?_
  induction hξ using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => simp only [inner_add_left, ha, hb]
  | smul c a _ ha => simp only [inner_smul_left, ha]
  | mem ξ h =>
    obtain ⟨⟨y, w⟩, rfl⟩ := h
    have h1 := D.inner_apply_apply y 1 w ((x : H →L[ℂ] H) v)
    have h2 := D.inner_apply_apply y x w v
    rw [map_one, one_apply_eq_self] at h1
    rw [h1, h2, hE.map_mul_right (star_mem y.2) hx]
    simp

/-- An intertwiner `T` of the defining representation into the dilation gives an operator `V⋆ T`
in the commutant of `N`. -/
theorem IsDilation.adjoint_comp_mem (D : IsDilation E π V)
    (hE : Subfactor.IsExpectation N M E) {T : H →L[ℂ] K}
    (hT : ∀ x : M.toStarSubalgebra, T ∘L (x : H →L[ℂ] H) = π x ∘L T) :
    V.adjoint ∘L T ∈ N.commutant := by
  refine mem_commutant_iff.2 fun x hx => ?_
  let X : M.toStarSubalgebra := ⟨x, hE.le hx⟩
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
  have h2 : T (x v) = π X (T v) := congrArg (fun A : H →L[ℂ] K => A v) (hT X)
  have h3 : π (star X) (V w) = V (star x w) := D.apply_apply hE (star_mem hx) w
  calc ⟪w, x (V.adjoint (T v))⟫_ℂ = ⟪V (star x w), T v⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.adjoint_inner_right,
          ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪w, V.adjoint (T (x v))⟫_ℂ := by
        rw [← h3, map_star, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left, ← h2, ContinuousLinearMap.adjoint_inner_right]

/-- An intertwiner `T` of the defining representation into the dilation gives an operator `V⋆ T`
for which the inverse of `E` is at most the square of the norm of `T`. -/
theorem IsDilation.inverseWeight_le (D : IsDilation E π V) {T : H →L[ℂ] K}
    (hT : ∀ x : M.toStarSubalgebra, T ∘L (x : H →L[ℂ] H) = π x ∘L T) (ζ : H) :
    inverseWeight M E (star (V.adjoint ∘L T) * (V.adjoint ∘L T)) ζ ≤ ‖T ζ‖ₑ ^ 2 := by
  refine iSup_le fun ⟨n, b, hb⟩ => ?_
  rw [rowForm_star_mul_self]
  set w : Fin n → H := fun i => (V.adjoint ∘L T) (star (b i) ζ) with hw
  set W := ∑ i, ‖w i‖ ^ 2 with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => sq_nonneg _
  let x : Fin n → M.toStarSubalgebra := fun i => ⟨b i, hb.mem i⟩
  have h1 : ‖∑ i, π (x i) (V (w i))‖ ^ 2 ≤ W := (D.norm_sum_sq _ x w).trans_le (hb.le w)
  have h2 : ⟪∑ i, π (x i) (V (w i)), T ζ⟫_ℂ = (W : ℂ) := by
    rw [sum_inner, hW, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 : T (star (b i) ζ) = π (star (x i)) (T ζ) :=
      congrArg (fun A : H →L[ℂ] K => A ζ) (hT (star (x i)))
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, ← h3, ← ContinuousLinearMap.adjoint_inner_right, Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (w i)
  have h3 : W ≤ ‖∑ i, π (x i) (V (w i))‖ * ‖T ζ‖ := by
    calc W = ‖⟪∑ i, π (x i) (V (w i)), T ζ⟫_ℂ‖ := by
          rw [h2, Complex.norm_real, Real.norm_of_nonneg hW0]
      _ ≤ _ := norm_inner_le_norm _ _
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [sq_nonneg (‖∑ i, π (x i) (V (w i))‖ - ‖T ζ‖)]

/-- The projection onto the closure of `M' v` is in `M`. -/
theorem cyclicProjection_commutant_mem (M : VonNeumannAlgebra H) (v : H) :
    cyclicProjection M.commutant v ∈ M := by
  simpa only [commutant_commutant] using cyclicProjection_mem M.commutant v

/-- The values at `v` of the intertwiners of the defining representation with a normal
representation `π` are dense in the range of `π(p)` for the projection `p` onto the closure of
`M' v`. -/
theorem apply_cyclicProjection_mem_closure (hπ : IsNormalMap fun x => π x) (v : H) (u : K) :
    π ⟨cyclicProjection M.commutant v, cyclicProjection_commutant_mem M v⟩ u ∈
      closure {w | ∃ T : H →L[ℂ] K,
        (∀ x : M.toStarSubalgebra, T ∘L (x : H →L[ℂ] H) = π x ∘L T) ∧ T v = w} := by
  set P : M.toStarSubalgebra :=
    ⟨cyclicProjection M.commutant v, cyclicProjection_commutant_mem M v⟩ with hP
  have hPs : star P = P :=
    Subtype.ext (isStarProjection_cyclicProjection M.commutant v).isSelfAdjoint
  let L : Submodule ℂ K :=
    { carrier := {w | ∃ T : H →L[ℂ] K,
        (∀ x : M.toStarSubalgebra, T ∘L (x : H →L[ℂ] H) = π x ∘L T) ∧ T v = w}
      zero_mem' := ⟨0, fun x => by simp, rfl⟩
      add_mem' := by
        rintro _ _ ⟨T, hT, rfl⟩ ⟨T', hT', rfl⟩
        exact ⟨T + T', fun x => by rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
          hT, hT'], rfl⟩
      smul_mem' := by
        rintro c _ ⟨T, hT, rfl⟩
        exact ⟨c • T, fun x => by rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
          hT], rfl⟩ }
  change π P u ∈ (L.topologicalClosure : Set K)
  rw [← L.orthogonal_orthogonal_eq_closure, SetLike.mem_coe, Submodule.mem_orthogonal]
  intro ζ hζ
  suffices h : π P ζ = 0 by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, ← map_star,
      hPs, h, inner_zero_left]
  by_contra hne
  obtain ⟨T, w, hT, hTw⟩ := IsNormalMap.exists_intertwiner_inner_ne_zero π hπ hne
  refine hTw ?_
  have h1 : T (cyclicProjection M.commutant v w) = π P (T w) :=
    congrArg (fun A : H →L[ℂ] K => A w) (hT P)
  rw [← hPs, map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    ← h1]
  refine closure_minimal (t := {y : H | ⟪ζ, T y⟫_ℂ = 0}) ?_
    (isClosed_eq (continuous_const.inner T.continuous) continuous_const)
    ((Bicommutant.orbitClosure M.commutant.toStarSubalgebra v).starProjection_apply_mem w)
  rintro _ ⟨y, hy, rfl⟩
  refine Submodule.inner_left_of_mem_orthogonal (K := L) ⟨T ∘L y, fun x => ?_, rfl⟩ hζ
  rw [← ContinuousLinearMap.comp_assoc, ← hT, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.comp_assoc]
  exact congrArg (T ∘L ·) (mem_commutant_iff.1 hy _ x.2).symm

end FurtherNotions.kosakiIndex

end
