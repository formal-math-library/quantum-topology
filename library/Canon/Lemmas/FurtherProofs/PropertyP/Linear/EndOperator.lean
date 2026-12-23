/-
The deformation operator and its formal adjoint in the flat coordinates of a torus end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TurnedDeformation
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.EndDivergence
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.SlabEstimate

/-!
# The deformation operator on torus ends

In the flat coordinates of a torus end the deformation operator of a connection is the operator of
Dirac type of the pull-back with constant symbol, up to rotations of the values.

## Main definitions

* `FurtherProofs.PropertyP.TorusEnd.pullForm Φ u`: one-forms in the coordinates of the end.
* `FurtherProofs.PropertyP.TorusEnd.pullValue Φ b`: pairs of a function and a self-dual form.

## Main results

* `FurtherProofs.PropertyP.TorusEnd.covDirac_pullForm`: the deformation operator.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold Gauge.CurvatureEstimates

noncomputable section

namespace FurtherProofs.PropertyP.TorusEnd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  (Φ : TorusEnd e G) {y : Space 4} {u b : M → FormSpace}

/-- A one-form in the coordinates of the end. -/
def pullForm (u : M → FormSpace) (y : Space 4) : FormSpace :=
  formTurn (Φ.turnAt y) (u (Φ.coord y))

/-- A pair of a function and a self-dual form in the coordinates of the end. -/
def pullValue (b : M → FormSpace) (y : Space 4) : FormSpace :=
  formTurn (valueTurn (Φ.turnAt y)) (b (Φ.coord y))

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {he : IsLocalFrameOn I E ∞ e univ} {A : Fin 4 → M → ℍ[ℝ]}

omit [BoundarylessManifold I M] in
/-- The coefficients of a form in the coordinates of the end. -/
theorem pullForm_apply (he : IsLocalFrameOn I E ∞ e univ) (u : M → FormSpace) (i : Fin 4)
    (hy : 0 < y 0) : Φ.pullForm u y i = Φ.form he (fun i x => u x i) i y :=
  (Φ.form_apply (he := he) (A := fun i x => u x i) hy i).symm

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- The coefficients of a smooth form are smooth. -/
theorem contMDiff_coefficient (hu : ContMDiff I 𝓘(ℝ, FormSpace) ∞ u) (i : Fin 4) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => u x i :=
  (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) i : FormSpace →L[ℝ] ℍ[ℝ]).contDiff.comp_contMDiff hu

/-- A smooth form in the coordinates of the end is smooth. -/
theorem contDiffOn_pullForm (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I 𝓘(ℝ, FormSpace) ∞ u) : ContDiffOn ℝ ∞ (Φ.pullForm u) (slab (Ioi 0)) :=
  (contDiffOn_piLp 2).2 fun i => (Φ.contDiffOn_form (he := he) (contMDiff_coefficient hu) i).congr
    fun _ hz => Φ.pullForm_apply he u i hz

/-- The covariant exterior derivative in the coordinates of the end. -/
theorem covD_form_sub (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) {a : Fin 4 → M → ℍ[ℝ]}
    (ha : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a i)) (hy : 0 < y 0) (j l : Fin 4) :
    covD quaternionBracket (Φ.form he A) j (Φ.form he a l) y -
      covD quaternionBracket (Φ.form he A) l (Φ.form he a j) y =
      rotated (Φ.turnAt y) (fun k m => covExtDeriv he A a k m (Φ.coord y)) j l := by
  have hS := isOpen_slab (isOpen_Ioi (a := (0 : ℝ)))
  have hd {B : Fin 4 → M → ℍ[ℝ]} (hB : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (B i)) (i : Fin 4) :
      DifferentiableAt ℝ (Φ.form he B i) y :=
    differentiableAt_of_contDiffOn hS (Φ.contDiffOn_form hB i) hy
  have h1 (i : Fin 4) : EqOn (Φ.form he (A + a) i) (fun z => Φ.form he A i z + Φ.form he a i z)
      (slab (Ioi 0)) := fun z hz => by
    simp only [Φ.form_apply hz, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  have h2 (k i : Fin 4) : pd k (Φ.form he (A + a) i) y =
      pd k (Φ.form he A i) y + pd k (Φ.form he a i) y := by
    rw [pd_congr hS (h1 i) hy, pd_add (hd hA i) (hd ha i)]
  have h3 := Φ.curv_form (he := he) (A := A + a) (fun i => (hA i).add (ha i)) hy j l
  have h4 := Φ.curv_form (he := he) hA hy j l
  have hm {B : Fin 4 → M → ℍ[ℝ]} (hB : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (B i)) (i : Fin 4) :
      MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (B i) (Φ.coord y) := (hB i).mdifferentiableAt (by simp)
  have h5 : rotated (Φ.turnAt y) (fun k m => ⁅a k (Φ.coord y), a m (Φ.coord y)⁆) j l =
      quaternionBracket.toCLM (Φ.form he a j y) (Φ.form he a l y) := by
    rw [quaternionBracket_apply, Φ.form_apply hy, Φ.form_apply hy]
    simp only [rotated, Ring.lie_def, Finset.sum_mul_sum, smul_mul_smul_comm, smul_sub,
      Finset.sum_sub_distrib, turnAt]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]
  have h6 : rotated (Φ.turnAt y) (fun k m => curvature he (A + a) k m (Φ.coord y)) j l =
      rotated (Φ.turnAt y) (fun k m => curvature he A k m (Φ.coord y)) j l +
        rotated (Φ.turnAt y) (fun k m => covExtDeriv he A a k m (Φ.coord y)) j l +
          quaternionBracket.toCLM (Φ.form he a j y) (Φ.form he a l y) := by
    rw [← h5]
    simp only [rotated, curvature_add he (hm hA) (hm ha), smul_add, Finset.sum_add_distrib]
  have h7 := (h3.trans h6).symm
  rw [← turnAt] at h4
  rw [← h4, curv, curv, h2, h2, h1 j hy, h1 l hy] at h7
  simp only [map_add, add_apply] at h7
  rw [covD, covD, quaternionBracket.skew (Φ.form he A l y)]
  linear_combination (norm := module) -h7

/-- The covariant derivatives of a form in the coordinates of the end. -/
theorem covD_pullForm (hu : ContMDiff I 𝓘(ℝ, FormSpace) ∞ u) (hy : 0 < y 0) (j i : Fin 4) :
    covD coefficientBracket (formConnection (Φ.form he A)) j (Φ.pullForm u) y i =
      covD quaternionBracket (Φ.form he A) j (Φ.form he (fun i x => u x i) i) y := by
  have hS := isOpen_slab (isOpen_Ioi (a := (0 : ℝ)))
  rw [covD_apply (differentiableAt_of_contDiffOn hS (Φ.contDiffOn_pullForm he hu) hy)]
  exact covD_congr hS (fun z hz => Φ.pullForm_apply he u i hz) hy j

/-- The covariant divergence in the coordinates of the end. -/
theorem sum_covD_form {a : Fin 4 → M → ℍ[ℝ]} (ha : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a i))
    (hy : 0 < y 0) : ∑ k, covD quaternionBracket (Φ.form he A) k (Φ.form he a k) y =
      covDivergence he A a (Φ.coord y) := by
  have h1 : ∑ k, pd k (Φ.form he a k) y = ∑ l, (frameDeriv e l (a l) (Φ.coord y) +
      frameDivergence he l (Φ.coord y) • a l (Φ.coord y)) := by
    rw [← Φ.sum_pd_field he hy fun l => (ha l).mdifferentiableAt (by simp)]
    exact Finset.sum_congr rfl fun k _ =>
      pd_congr (isOpen_slab isOpen_Ioi) (fun z hz => Φ.form_apply hz k) hy k
  have h2 : ∑ k, quaternionBracket.toCLM (Φ.form he A k y) (Φ.form he a k y) =
      ∑ l, ⁅A l (Φ.coord y), a l (Φ.coord y)⁆ := by
    have h3 (p w : Fin 4 → ℍ[ℝ]) : ∑ k, (∑ l, Φ.turnAt y k l • p l) * ∑ m, Φ.turnAt y k m • w m =
        ∑ l, p l * w l := by
      simp only [Finset.sum_mul_sum, smul_mul_smul_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, sum_turnAt_mul_turnAt', ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [quaternionBracket_apply, Φ.form_apply hy, Finset.sum_sub_distrib, Ring.lie_def]
    exact congrArg₂ (· - ·) (h3 _ _) (h3 _ _)
  simp only [covD, Finset.sum_add_distrib, h1, h2, covDivergence]

/-- **The deformation operator** in the coordinates of the end. -/
theorem covDirac_pullForm (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))
    (hu : ContMDiff I 𝓘(ℝ, FormSpace) ∞ u) (hy : 0 < y 0) :
    covDirac coefficientBracket (formConnection (Φ.form he A)) deformationSymbol (Φ.pullForm u) y =
      Φ.pullValue (fun x => ∑ k, deformationSymbol k (frameDeriv e k u x) +
        deformationPotential he A x (u x)) y := by
  have ha := contMDiff_coefficient hu
  have h1 : ∑ k, deformationSymbol k (frameDeriv e k u (Φ.coord y)) +
      deformationPotential he A (Φ.coord y) (u (Φ.coord y)) =
      WithLp.toLp 2 fun i => deformation he A (fun i x => u x i) i (Φ.coord y) := by
    have h2 (k : Fin 4) : frameDeriv e k u (Φ.coord y) =
        WithLp.toLp 2 fun i => frameDeriv e k (fun x => u x i) (Φ.coord y) := by
      ext i : 1
      exact (frameDeriv_clm_apply e k (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) i : FormSpace →L[ℝ] ℍ[ℝ])
        (hu.mdifferentiableAt (by simp))).symm
    simp only [toLp_deformation, h2]
  rw [pullValue, h1]
  ext i : 1
  rw [covDirac, WithLp.ofLp_sum, Finset.sum_apply]
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [formTurn_valueTurn_zero]
    simp only [deformationSymbol_apply_zero, Φ.covD_pullForm hu hy]
    exact Φ.sum_covD_form ha hy
  · rw [formTurn_valueTurn_succ]
    have h2 := selfDual_rotated_eq (Φ.turn_mem (torusCoord Φ.length y).2)
      (F := fun k m => covExtDeriv he A (fun i x => u x i) k m (Φ.coord y)) (fun k m => by
        rw [covExtDeriv, covExtDeriv, extDeriv_swap]
        abel) i
    refine Eq.trans ?_ h2
    simp only [deformationSymbol_apply_succ, selfDual, Φ.covD_pullForm hu hy,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact congrArg₂ (· + ·) (Φ.covD_form_sub hA ha hy _ _) (Φ.covD_form_sub hA ha hy _ _)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- The rotation of the values is smooth. -/
theorem contDiff_valueTurn (i j : Fin 4) :
    ContDiff ℝ ∞ fun y => valueTurn (Φ.turnAt y) i j := by
  have h (i j k l) : ContDiff ℝ ∞ fun y => minor (Φ.turnAt y i) (Φ.turnAt y j) k l :=
    ((Φ.contDiff_turnAt i k).mul (Φ.contDiff_turnAt j l)).sub
      ((Φ.contDiff_turnAt i l).mul (Φ.contDiff_turnAt j k))
  refine Fin.cases contDiff_const (fun i => ?_) i
  refine Fin.cases contDiff_const (fun j => ?_) j
  exact (h 0 i.succ 0 j.succ).add (h 0 i.succ (j + 1).succ (j + 2).succ)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- A smooth value in the coordinates of the end is smooth. -/
theorem contDiffOn_pullValue (hb : ContMDiff I 𝓘(ℝ, FormSpace) ∞ b) :
    ContDiffOn ℝ ∞ (Φ.pullValue b) (slab (Ioi 0)) :=
  (contDiffOn_piLp 2).2 fun i =>
    (ContDiffOn.sum fun j _ => (Φ.contDiff_valueTurn i j).contDiffOn.smul
      ((contMDiff_coefficient hb j).comp_contMDiffOn Φ.contMDiffOn_coord).contDiffOn :
    ContDiffOn ℝ ∞ (fun y => ∑ j, valueTurn (Φ.turnAt y) i j • b (Φ.coord y) j) (slab (Ioi 0)))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- The rotation of forms preserves inner products. -/
theorem inner_formTurn (y : Space 4) (p w : FormSpace) :
    ⟪formTurn (Φ.turnAt y) p, formTurn (Φ.turnAt y) w⟫ = ⟪p, w⟫ :=
  (⟨(formTurn (Φ.turnAt y)).toLinearMap, norm_formTurn (Matrix.mem_specialOrthogonalGroup_iff.1
    (Φ.turn_mem _)).1⟩ : FormSpace →ₗᵢ[ℝ] FormSpace).inner_map_map p w

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- The rotation of values preserves inner products. -/
theorem inner_formTurn_valueTurn (y : Space 4) (p w : FormSpace) :
    ⟪formTurn (valueTurn (Φ.turnAt y)) p, formTurn (valueTurn (Φ.turnAt y)) w⟫ = ⟪p, w⟫ :=
  (⟨(formTurn (valueTurn (Φ.turnAt y))).toLinearMap, norm_formTurn_valueTurn (Φ.turn_mem _)⟩ :
    FormSpace →ₗᵢ[ℝ] FormSpace).inner_map_map p w

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- The pairing of the symbol in the coordinates of the end. -/
theorem sum_turnAt_smul_inner (y : Space 4) (p w : FormSpace) (k : Fin 4) :
    ∑ l, Φ.turnAt y k l • ⟪deformationSymbol l p, w⟫ = ⟪deformationSymbol k
      (formTurn (Φ.turnAt y) p), formTurn (valueTurn (Φ.turnAt y)) w⟫ := by
  have h (l : Fin 4) : ⟪deformationSymbol l p, w⟫ = ∑ j, Φ.turnAt y j l * ⟪deformationSymbol j
      (formTurn (Φ.turnAt y) p), formTurn (valueTurn (Φ.turnAt y)) w⟫ := by
    rw [← Φ.inner_formTurn_valueTurn y, turnAt, formTurn_deformationSymbol (Φ.turn_mem _),
      sum_inner]
    simp only [real_inner_smul_left]
  simp only [h, smul_eq_mul, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, sum_turnAt_mul_turnAt, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

/-- **The formal adjoint of the deformation operator** in the coordinates of the end. -/
theorem covDirac_pullValue (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))
    (hb : ContMDiff I 𝓘(ℝ, FormSpace) ∞ b) (hy : 0 < y 0) :
    covDirac coefficientBracket (formConnection (Φ.form he A))
        (fun k => -ContinuousLinearMap.adjoint (deformationSymbol k)) (Φ.pullValue b) y =
      Φ.pullForm (fun x => ∑ k, -ContinuousLinearMap.adjoint (deformationSymbol k)
        (frameDeriv e k b x) + (ContinuousLinearMap.adjoint (deformationPotential he A x) -
          ∑ k, frameDivergence he k x • ContinuousLinearMap.adjoint (deformationSymbol k)) (b x))
        y := by
  have hS := isOpen_slab (isOpen_Ioi (a := (0 : ℝ)))
  set D := covDirac coefficientBracket (formConnection (Φ.form he A))
    (fun k => -ContinuousLinearMap.adjoint (deformationSymbol k)) (Φ.pullValue b) y
  have key (p : FormSpace) : ⟪formTurn (Φ.turnAt y) p, D⟫ = ⟪p, ∑ k,
      -ContinuousLinearMap.adjoint (deformationSymbol k) (frameDeriv e k b (Φ.coord y)) +
        (ContinuousLinearMap.adjoint (deformationPotential he A (Φ.coord y)) -
          ∑ k, frameDivergence he k (Φ.coord y) •
            ContinuousLinearMap.adjoint (deformationSymbol k)) (b (Φ.coord y))⟫ := by
    have hp : ContMDiff I 𝓘(ℝ, FormSpace) ∞ fun _ : M => p := contMDiff_const
    have h1 := sum_pd_inner_symbol (β := coefficientBracket) (γ := deformationSymbol)
      (a := formConnection (Φ.form he A)) (x := y)
      (fun k p => deformationSymbol_mapForm (quaternionBracket.toCLM (Φ.form he A k y)) k p)
      (differentiableAt_of_contDiffOn hS (Φ.contDiffOn_pullForm he hp) hy)
      (differentiableAt_of_contDiffOn hS (Φ.contDiffOn_pullValue hb) hy)
    let X : Fin 4 → M → ℝ := fun l x => ⟪deformationSymbol l p, b x⟫
    have hX (l : Fin 4) : frameDeriv e l (X l) (Φ.coord y) =
        ⟪deformationSymbol l p, frameDeriv e l b (Φ.coord y)⟫ :=
      frameDeriv_clm_apply e l (innerSL ℝ (deformationSymbol l p)) (hb.mdifferentiableAt (by simp))
    have h2 := Φ.sum_pd_field he hy (X := X) fun l =>
      (innerSL ℝ (deformationSymbol l p)).contDiff.comp_contMDiff hb |>.mdifferentiableAt (by simp)
    have h3 (k : Fin 4) : (fun z => ∑ l, Φ.turnAt z k l • X l (Φ.coord z)) =
        fun z => ⟪deformationSymbol k (Φ.pullForm (fun _ => p) z), Φ.pullValue b z⟫ :=
      funext fun z => Φ.sum_turnAt_smul_inner z p (b (Φ.coord z)) k
    have h4 (k : Fin 4) : frameDeriv e k (fun _ : M => p) (Φ.coord y) = 0 :=
      frameDeriv_fun_const e k p _
    simp only [h3, hX] at h2
    rw [h2, Φ.covDirac_pullForm hA hp hy, pullValue, pullValue, inner_formTurn_valueTurn] at h1
    simp only [h4, map_zero, Finset.sum_const_zero, zero_add, Finset.sum_add_distrib] at h1
    rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq] at h1
    refine h1.trans ?_
    simp only [inner_add_right, inner_sum, inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
      _root_.sub_apply, inner_sub_right, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply,
      real_inner_smul_right, Finset.sum_neg_distrib, smul_eq_mul, X]
    ring
  have hs : Function.Surjective (formTurn (Φ.turnAt y)) :=
    LinearMap.surjective_of_injective (f := (formTurn (Φ.turnAt y)).toLinearMap)
      ((injective_iff_map_eq_zero (formTurn (Φ.turnAt y))).2 fun p hp => by
        rw [← inner_self_eq_zero (𝕜 := ℝ), ← Φ.inner_formTurn y, hp, inner_zero_left])
  refine ext_inner_left ℝ fun w => ?_
  obtain ⟨p, rfl⟩ := hs w
  rw [key, pullForm, inner_formTurn]

end FurtherProofs.PropertyP.TorusEnd
