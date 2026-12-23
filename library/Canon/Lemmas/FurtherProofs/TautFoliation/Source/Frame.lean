/-
Positive frames of three-manifolds.
-/
import Canon.Lemmas.GaugeAnalysis.ContactExistence.Perturbation
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Manifold.Orientation.Euclidean

/-!
# Positive frames of three-manifolds

A map of space into an oriented three-manifold preserves orientation at a point when it carries the
standard frame to a positive frame.  Positive frames are detected by a three-form.

## Main results

* `FurtherProofs.TautFoliation.preservesAt_euclidean_iff`
* `FurtherProofs.TautFoliation.exists_isPositiveAt`: a positive three-form.
* `FurtherProofs.TautFoliation.exists_pos_apply`: two independent vectors are part of a positive
  frame.
-/

open Filter Manifold Module Set
open scoped ContDiff Topology
open GaugeAnalysis.ContactExistence (Space3 IsPositiveAt apply_frame_eq exists_positive_basis frame
  isPositiveAt_iff)

noncomputable section

namespace FurtherProofs.TautFoliation

section Linear

/-- Two independent vectors are completed to a positive frame by a vector between them. -/
theorem exists_pos_apply {Ω : Space3 [⋀^Fin 3]→L[ℝ] ℝ} (hΩ : Ω ≠ 0) {u w : Space3}
    (h : LinearIndependent ℝ ![u, w]) : ∃ v, 0 < Ω ![u, v, w] := by
  by_contra! hn
  have hu (x : Space3) : ![u, x, w] = Function.update ![u, 0, w] 1 x := by
    ext i : 1
    fin_cases i <;> rfl
  have h0 (v : Space3) : Ω ![u, v, w] = 0 := by
    refine le_antisymm (hn v) ?_
    have h1 := hn (-v)
    rwa [hu, ← Ω.coe_toAlternatingMap, AlternatingMap.map_update_neg, ← hu, neg_nonpos] at h1
  obtain ⟨v, hv⟩ : ∃ v, v ∉ Submodule.span ℝ (range ![u, w]) := by
    by_contra! hv
    have h1 : Submodule.span ℝ (range ![u, w]) = ⊤ := eq_top_iff.2 fun v _ => hv v
    have h2 := finrank_range_le_card (R := ℝ) ![u, w]
    rw [Set.finrank, h1, finrank_top, finrank_euclideanSpace_fin] at h2
    norm_num at h2
  have hl : LinearIndependent ℝ ![v, u, w] := linearIndependent_finCons.2 ⟨h, hv⟩
  have h1 : Ω ![v, u, w] = 0 := by
    have h2 : ![v, u, w] = ![u, v, w] ∘ Equiv.swap 0 1 := by
      ext i : 1
      fin_cases i <;> rfl
    rw [h2, ← Ω.coe_toAlternatingMap, AlternatingMap.map_swap _ _ (by decide : (0 : Fin 3) ≠ 1),
      Ω.coe_toAlternatingMap, h0, neg_zero]
  have h2 := Ω.toAlternatingMap.eq_smul_basis_det
    (basisOfLinearIndependentOfCardEqFinrank hl (by simp))
  rw [coe_basisOfLinearIndependentOfCardEqFinrank, Ω.coe_toAlternatingMap, h1, zero_smul] at h2
  exact hΩ (ContinuousAlternatingMap.toAlternatingMap_injective h2)

/-- A three-form is linear in the second vector. -/
theorem threeForm_smul_add_smul (W : Space3 [⋀^Fin 3]→L[ℝ] ℝ) (u v v' w : Space3) (a b : ℝ) :
    W ![u, a • v + b • v', w] = a * W ![u, v, w] + b * W ![u, v', w] := by
  have h1 (x : Space3) : ![u, x, w] = Function.update ![u, 0, w] 1 x := by
    ext i : 1
    fin_cases i <;> rfl
  rw [h1, W.map_update_add, W.map_update_smul, W.map_update_smul, ← h1, ← h1, smul_eq_mul,
    smul_eq_mul]

/-- A three-form does not see multiples of one vector in another. -/
theorem threeForm_add_smul (W : Space3 [⋀^Fin 3]→L[ℝ] ℝ) (u v w : Space3) (k : ℝ) :
    W ![u, v + k • w, w] = W ![u, v, w] := by
  have h1 : W ![u, w, w] = 0 :=
    W.map_eq_zero_of_eq ![u, w, w] (i := 1) (j := 2) rfl (by decide)
  have h2 := threeForm_smul_add_smul W u v w w 1 k
  rwa [one_smul, one_mul, h1, mul_zero, add_zero] at h2

/-- Every frame of space has a three-form with value one on it. -/
theorem exists_apply_eq_one (c : Basis (Fin 3) ℝ Space3) :
    ∃ W : Space3 [⋀^Fin 3]→L[ℝ] ℝ, W c = 1 := by
  refine ⟨⟨⟨c.det.toMultilinearMap, ?_⟩, c.det.map_eq_zero_of_eq'⟩, c.det_self⟩
  exact Continuous.matrix_det (continuous_matrix fun i j =>
    (c.coord i).continuous_of_finiteDimensional.comp (continuous_apply j))

end Linear

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- An oriented manifold has a positive three-form, not continuous in general. -/
theorem exists_isPositiveAt (o : Manifold.Orientation (𝓡 3) M) :
    ∃ Ω : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ, ∀ x, IsPositiveAt o Ω x := by
  choose b hb using exists_positive_basis o
  choose Ω hΩ using fun x => exists_apply_eq_one ((b x).reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))))
  refine ⟨Ω, fun x => (isPositiveAt_iff Ω (hb x)).2 ?_⟩
  exact one_pos.trans_eq ((hΩ x).symm.trans (congrArg (Ω x)
    (funext fun i => (b x).reindex_apply _ i)))

/-- A map of space preserves orientation at a point when a positive form is positive on the images
of the standard frame. -/
theorem preservesAt_euclidean_iff {f : Space3 → M} {p : Space3}
    {Ω : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ} (hΩ : IsPositiveAt o Ω (f p)) :
    (Manifold.Orientation.euclidean 3).PreservesAt o f p ↔
      0 < Ω (f p) fun i => mfderiv (𝓡 3) (𝓡 3) f p (EuclideanSpace.single i 1) := by
  let e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm
  let b₀ : Basis (Fin (finrank ℝ Space3)) ℝ Space3 :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex e
  have hb₀ : (Manifold.Orientation.euclidean 3).toFun p = b₀.orientation :=
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation_reindex _).symm
  have hb₀' (i : Fin 3) : b₀ (e i) = EuclideanSpace.single i 1 := by
    simp [b₀]
  have key (A : Space3 ≃ₗ[ℝ] TangentSpace (𝓡 3) (f p)) :
      _root_.Orientation.reindex ℝ (TangentSpace (𝓡 3) (f p)) (finCongr A.finrank_eq)
        (_root_.Orientation.map (Fin (finrank ℝ Space3)) A
          ((Manifold.Orientation.euclidean 3).toFun p)) = (b₀.map A).orientation := by
    rw [hb₀, Basis.orientation_map]
    exact (congrArg (fun k => _root_.Orientation.reindex ℝ (TangentSpace (𝓡 3) (f p)) k _)
      (finCongr_refl A.finrank_eq)).trans
        (DFunLike.congr_fun (_root_.Orientation.reindex_refl ℝ _) _)
  constructor
  · rintro ⟨A, hA, h⟩
    refine (hΩ (b₀.map A) ((key A).symm.trans h)).trans_eq (congrArg _ (funext fun i => ?_))
    exact (congrArg A (hb₀' i)).trans (hA _)
  · intro h
    obtain ⟨c, hc⟩ := exists_positive_basis o (f p)
    have hli : LinearIndependent ℝ fun i : Fin 3 =>
        mfderiv (𝓡 3) (𝓡 3) f p (EuclideanSpace.single i 1) := by
      by_contra hn
      exact h.ne' ((Ω (f p)).toAlternatingMap.map_linearDependent _ hn)
    let b := (basisOfLinearIndependentOfCardEqFinrank (V := TangentSpace (𝓡 3) (f p)) hli
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm).reindex e
    have hb (i : Fin 3) : b (e i) = mfderiv (𝓡 3) (𝓡 3) f p (EuclideanSpace.single i 1) := by
      rw [Basis.reindex_apply, Equiv.symm_apply_apply]
      exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) i
    have hbc := apply_frame_eq Ω b c
    have hbo : b.orientation = o.toFun (f p) := by
      rw [← hc, eq_comm, Basis.orientation_eq_iff_det_pos]
      refine pos_of_mul_pos_left (b := Ω (f p) (frame c)) ?_ (hΩ c hc).le
      rw [← hbc]
      exact h.trans_eq (congrArg _ (funext fun i => (hb i).symm))
    let A : Space3 ≃ₗ[ℝ] TangentSpace (𝓡 3) (f p) := b₀.equiv b (Equiv.refl _)
    refine ⟨A, fun v => LinearMap.congr_fun (f := A.toLinearMap)
      (g := (mfderiv (𝓡 3) (𝓡 3) f p).toLinearMap) (b₀.ext fun j => ?_) v, (key A).trans ?_⟩
    · obtain ⟨i, rfl⟩ := e.surjective j
      have h1 : A (b₀ (e i)) = b (e i) := Basis.equiv_apply ..
      have h2 := congrArg (mfderiv (𝓡 3) (𝓡 3) f p) (hb₀' i)
      exact (h1.trans (hb i)).trans h2.symm
    · rw [← hbo, Basis.map_equiv, Equiv.refl_symm, Basis.reindex_refl]

/-- A map of space with a period preserves orientation at a point when it does so at the point
moved by the period. -/
theorem preservesAt_of_add {X : Space3 → M} (hX : ContMDiff (𝓡 3) (𝓡 3) ∞ X) {a z : Space3}
    (ha : ∀ z, X (z + a) = X z)
    (h : (Manifold.Orientation.euclidean 3).PreservesAt o X (z + a)) :
    (Manifold.Orientation.euclidean 3).PreservesAt o X z := by
  have h1 : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (fun z : Space3 => z + a) z := by
    refine ⟨LinearEquiv.refl ℝ Space3, fun v => ?_, ?_⟩
    · rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
      rfl
    · change _ = (Manifold.Orientation.euclidean 3).toFun z
      generalize (Manifold.Orientation.euclidean 3).toFun z = w
      induction w using Module.Ray.ind with | _ u hu => rfl
  refine (Manifold.Orientation.PreservesAt.comp (f := fun z : Space3 => z + a) h h1
    ((hX _).mdifferentiableAt (by simp))
    (differentiableAt_id.add_const a).mdifferentiableAt).congr_of_eventuallyEq ?_
  exact Eventually.of_forall ha

end FurtherProofs.TautFoliation
