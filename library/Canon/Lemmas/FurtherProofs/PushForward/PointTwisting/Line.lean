/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.RepresentationClass
import Canon.Lemmas.FurtherProofs.PushForward.PointTwisting.Invariant
import Canon.Lemmas.FurtherProofs.PushForward.PointTwisting.Units

/-!
# The class of the trivial representation at a point

## Main results

* `KTheory.CompactOperatorBundle.IsSplitRepresentationClass.exists_isTrivialLine`: it is the class
  of an idempotent of rank one with invariant image.
* `KTheory.CompactOperatorBundle.IsTrivialLine.isLineUnits`: the matrix units between such an
  idempotent and an invariant subspace.
-/

open InnerProductSpace

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G Y H Q : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace Q] [MulAction G Q] {σ : CompactOperatorBundle G Y H Q}

/-- At the frame `q`, which the group moves by the operators `π g`, the entries of the matrix `e`
are the operators of rank one of the vectors `w` and `f`, which are invariant for `ρ ⊗ π`. -/
structure IsTrivialLine (σ : CompactOperatorBundle G Y H Q) (q : Q)
    (π : G →* unitary (H →L[ℂ] H)) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : G →* Matrix κ κ ℂ) (e : Matrix κ κ (Unitization ℂ σ.sectionAlgebra)) (w f : κ → H) :
    Prop where
  /-- The group moves the frame by the operators. -/
  smul_frame : ∀ g, g • q = σ.act q (π g)
  /-- The matrix has no scalar part. -/
  fst_eq : ∀ n m, (e n m).fst = 0
  /-- The entries have rank one. -/
  operatorAt_eq : ∀ n m, σ.operatorAt q (e n m) = rankOne ℂ (w n) (f m)
  /-- The functional takes the value one on the vector. -/
  sum_inner : ∑ n, inner ℂ (f n) (w n) = 1
  /-- The vector is invariant. -/
  sum_smul_left : ∀ g n, ∑ m, ρ g n m • (π g : H →L[ℂ] H) (w m) = w n
  /-- The functional is invariant. -/
  sum_smul_right : ∀ g n, ∑ m, (starRingEnd ℂ) (ρ g m n) • f m = (π g : H →L[ℂ] H) (f n)

/-- The class of the trivial representation is that of such a line. -/
theorem IsSplitRepresentationClass.exists_isTrivialLine [Unique Y] {c : equivariantK0 σ.action}
    (hc : σ.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c) :
    ∃ (q : Q) (π : G →* unitary (H →L[ℂ] H)) (e : EquivariantIdempotent σ.action)
      (w f : Fin e.rank → H), (∀ v, Continuous fun g => (π g : H →L[ℂ] H) v) ∧
        σ.IsTrivialLine q π e.rep e.matrix w f ∧ c = equivariantK0.of e := by
  obtain ⟨q, π, e, T, hπ, hq, h0, hce, hT, hr, hV⟩ := hc
  rw [matrixOperator_idempotent e q h0] at hr
  obtain ⟨S, hS⟩ := exists_coordinates _ T hT hr
  let w : Fin e.rank → H := T 1
  let φ : (Fin e.rank → H) →L[ℂ] ℂ := (ContinuousLinearMap.proj 0).comp S
  let f : Fin e.rank → H := fun n => (toDual ℂ H).symm
    (φ.comp (ContinuousLinearMap.single ℂ (fun _ : Fin e.rank => H) n))
  have hf : ∀ n v, inner ℂ (f n) v = φ (Pi.single n v) := fun n v => by
    simp [f]
  have hE : ∀ x, matrixOperator q e.matrix x = φ x • w := fun x => by
    rw [← hS, ← map_smul]
    congr 1
    ext i
    simp [φ, Subsingleton.elim i 0]
  have hop : ∀ n m, σ.operatorAt q (e.matrix n m) = rankOne ℂ (w n) (f m) := fun n m => by
    ext v
    have h := congrFun (hE (Pi.single m v)) n
    rw [matrixOperator_apply, Finset.sum_eq_single m (fun b _ hb => by simp [hb]) (by simp),
      Pi.single_eq_same] at h
    rw [h, rankOne_apply, hf]
    rfl
  have hw : φ w = 1 := by
    obtain ⟨x, hx⟩ : w ∈ Set.range (matrixOperator q e.matrix) := hr ▸ ⟨1, rfl⟩
    have h : T (S w) = w := by
      rw [hS, ← hx, ← matrixOperator_mul, e.isIdempotentElem.eq]
    exact congrFun (hT h) 0
  have hsum : ∑ n, inner ℂ (f n) (w n) = 1 := by
    rw [← hw]
    simp only [hf]
    rw [← map_sum, Finset.univ_sum_single]
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    simp [h] at hsum
  have hinv : ∀ g n, ∑ m, e.rep g n m • (π g : H →L[ℂ] H) (w m) = w n := fun g n => by
    have h := hV g 1 n
    rw [MonoidHom.one_apply, Matrix.one_mulVec] at h
    exact h.symm
  refine ⟨q, π, e, w, f, hπ, ⟨hq, h0, hop, hsum, hinv, fun g n => ?_⟩, hce⟩
  have h := congrArg (σ.operatorAt q) (congrFun (congrFun (e.equivariant g) i) n)
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul, AlgHom.commutes,
    σ.operatorAt_action (hq g), hop] at h
  refine ext_inner_right ℂ fun u => ?_
  have hu := DFunLike.congr_fun h u
  simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
    sum_apply, smul_apply, mul_apply_eq_comp, rankOne_apply, map_smul] at hu
  simp only [smul_comm _ (inner ℂ (f n) _), ← Finset.smul_sum, hinv] at hu
  simp only [smul_smul, ← Finset.sum_smul] at hu
  rw [sum_inner, ← ContinuousLinearMap.adjoint_inner_right]
  simp only [inner_smul_left, Complex.conj_conj]
  exact (smul_left_injective ℂ hi hu).symm

variable {q : Q} {π : G →* unitary (H →L[ℂ] H)} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {ρ : G →* Matrix κ κ ℂ} {e : Matrix κ κ (Unitization ℂ σ.sectionAlgebra)} {w f : κ → H}

/-- Sections with operators of rank one between the vectors of the line and those of an invariant
subspace are units for the line. -/
theorem IsTrivialLine.isLineUnits [Subsingleton Y] (h : σ.IsTrivialLine q π ρ e w f)
    (V : FiniteInvariant ((unitary (H →L[ℂ] H)).subtype.comp π))
    {j j' : Fin V.dim → κ → σ.sectionAlgebra}
    (hj : ∀ a n, (j a n).1 q = rankOne ℂ (V.vec a) (f n))
    (hj' : ∀ a n, (j' a n).1 q = rankOne ℂ (w n) (V.vec a)) :
    IsLineUnits σ.action V.matrixRep ρ e
      (fun a n => (j a n : Unitization ℂ σ.sectionAlgebra)) (fun a n => j' a n) := by
  have key : ∀ {x y : Unitization ℂ σ.sectionAlgebra},
      Unitization.fstHom ℂ σ.sectionAlgebra x = Unitization.fstHom ℂ σ.sectionAlgebra y →
      σ.operatorAt q x = σ.operatorAt q y → x = y := fun h₀ h => σ.eq_of_operatorAt_eq q h₀ h
  have he : ∀ n m, Unitization.fstHom ℂ σ.sectionAlgebra (e n m) = 0 := h.fst_eq
  refine ⟨fun a b n m => ?_, fun a n => ?_, fun a n => ?_, fun g a n => ?_, fun g a n => ?_⟩
  · refine key ?_ ?_
    · split <;> simp [he]
    · rw [map_mul, operatorAt_inr, operatorAt_inr, hj, hj', ContinuousLinearMap.mul_def,
        rankOne_comp_rankOne, V.inner_vec]
      split <;> simp [h.operatorAt_eq]
  · refine key (by simp) ?_
    simp only [map_sum, map_mul, operatorAt_inr, hj, h.operatorAt_eq, ContinuousLinearMap.mul_def,
      rankOne_comp_rankOne, ← Finset.sum_smul, h.sum_inner, one_smul]
  · refine key (by simp) ?_
    simp only [map_sum, map_mul, operatorAt_inr, hj', h.operatorAt_eq, ContinuousLinearMap.mul_def,
      rankOne_comp_rankOne, ← Finset.sum_smul, h.sum_inner, one_smul]
  · refine key (by rw [σ.fstHom_action]; simp) ?_
    rw [σ.operatorAt_action (h.smul_frame g), operatorAt_inr, hj, unitary_mul_rankOne_mul_star,
      ← V.sum_matrixRep_smul, ← h.sum_smul_right]
    ext v
    simp only [map_sum, map_smul, operatorAt_inr, hj, sum_apply, smul_apply, rankOne_apply,
      inner_smul_left, Complex.conj_conj, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => by rw [mul_assoc]
  · refine key ?_ ?_
    · simp [σ.fstHom_action]
    · have ha : V.vec a = (π g : H →L[ℂ] H) (star (π g : H →L[ℂ] H) (V.vec a)) :=
        (apply_star_apply _ _).symm
      simp only [map_sum, map_smul, σ.operatorAt_action (h.smul_frame g), operatorAt_inr, hj',
        unitary_mul_rankOne_mul_star]
      rw [← h.sum_smul_left g n, ha, ← V.sum_conj_matrixRep_smul]
      ext v
      simp only [map_sum, map_smul, sum_apply, smul_apply, rankOne_apply, inner_smul_left,
        Complex.conj_conj, smul_smul]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => by
        rw [mul_comm (V.matrixRep g a b), mul_assoc]

/-- The value of an entry of a line at the frame. -/
theorem IsTrivialLine.snd_apply (h : σ.IsTrivialLine q π ρ e w f) (n m : κ) :
    (e n m).snd.1 q = rankOne ℂ (w n) (f m) := by
  rw [← h.operatorAt_eq, operatorAt_apply, h.fst_eq, map_zero, zero_add]

/-- The vectors of a line lie in an invariant subspace of finite dimension. -/
theorem IsTrivialLine.exists_finiteInvariant (h : σ.IsTrivialLine q π ρ e w f) :
    ∃ V : FiniteInvariant ((unitary (H →L[ℂ] H)).subtype.comp π),
      ∀ n, w n ∈ V.1 ∧ f n ∈ V.1 := by
  have hw : ∀ g n, (π g : H →L[ℂ] H) (w n) = ∑ m, ρ g⁻¹ n m • w m := fun g n => by
    have h₁ : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    symm
    calc ∑ m, ρ g⁻¹ n m • w m = ∑ m, ρ g⁻¹ n m • ∑ k, ρ g m k • (π g : H →L[ℂ] H) (w k) :=
          Finset.sum_congr rfl fun m _ => by rw [h.sum_smul_left]
      _ = ∑ k, (ρ g⁻¹ * ρ g) n k • (π g : H →L[ℂ] H) (w k) := by
          simp only [Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
          exact Finset.sum_comm
      _ = (π g : H →L[ℂ] H) (w n) := by simp [h₁, Matrix.one_apply]
  refine ⟨⟨Submodule.span ℂ (Set.range w ∪ Set.range f), ?_, fun g x hx => ?_⟩, fun n =>
    ⟨Submodule.subset_span (Or.inl ⟨n, rfl⟩), Submodule.subset_span (Or.inr ⟨n, rfl⟩)⟩⟩
  · exact FiniteDimensional.span_of_finite ℂ ((Set.finite_range w).union (Set.finite_range f))
  · induction hx using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · exact (hw g n).symm ▸ Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _
          (Submodule.subset_span (Or.inl ⟨m, rfl⟩))
      · exact h.sum_smul_right g n ▸ Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _
          (Submodule.subset_span (Or.inr ⟨m, rfl⟩))
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

section Coordinates

variable (h : σ.IsTrivialLine q π ρ e w f)
  {V : FiniteInvariant ((unitary (H →L[ℂ] H)).subtype.comp π)}

include h

/-- The coordinates of the functional of a line are invariant. -/
theorem IsTrivialLine.sum_inner_mul (g : G) (n : κ) (a : Fin V.dim) :
    ∑ m, ∑ b, inner ℂ (f m) (V.vec b) * (ρ g m n * V.matrixRep g b a) =
      inner ℂ (f n) (V.vec a) := by
  have hu : inner ℂ (f n) (V.vec a) =
      inner ℂ ((π g : H →L[ℂ] H) (f n)) ((π g : H →L[ℂ] H) (V.vec a)) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      star_apply_apply]
  rw [hu, ← h.sum_smul_right g n, ← V.sum_matrixRep_smul, _root_.sum_inner]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [inner_smul_left, Complex.conj_conj, inner_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [inner_smul_right]; ring

variable (hV : ∀ n, w n ∈ V.1)

include hV

/-- The coordinates of the vectors of a line in an invariant subspace pair to one. -/
theorem IsTrivialLine.sum_inner_mul_inner :
    ∑ n, ∑ a, inner ℂ (f n) (V.vec a) * inner ℂ (V.vec a) (w n) = 1 := by
  rw [← h.sum_inner]
  refine Finset.sum_congr rfl fun n _ => ?_
  conv_rhs => rw [← V.sum_inner_smul (hV n), inner_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [inner_smul_right, mul_comm]

/-- The coordinates of the vector of a line are invariant. -/
theorem IsTrivialLine.sum_mul_inner (g : G) (n : κ) (a : Fin V.dim) :
    ∑ m, ∑ b, ρ g n m * V.matrixRep g a b * inner ℂ (V.vec b) (w m) = inner ℂ (V.vec a) (w n) := by
  rw [← h.sum_smul_left g n, inner_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  conv_rhs => rw [← V.sum_inner_smul (hV m), map_sum, inner_smul_right, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, inner_smul_right, mul_assoc, mul_comm (inner ℂ (V.vec b) (w m))]
  rfl

end Coordinates

end KTheory.CompactOperatorBundle
