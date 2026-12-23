/-
The semion plaquette operators of the mirror braiding.
-/
import Canon.HigherFusion.WalkerWang.HalfSpace
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.SignSteps

/-!
# The mirror braiding of the semions

The F-symbols of the theories of `ℤˣ` are real, so with the mirror braiding every entry of a
plaquette operator is the complex conjugate of the entry with the braiding.

## Main results

* `HigherFusion.WalkerWang.plaquetteOp_mirror_entry`: this conjugation.
-/

namespace HigherFusion.WalkerWang

open CombinatorialMapB LatticeConjectures LatticeConjectures.SignModel FusionTheory

set_option synthInstance.maxSize 2000

/-- The F-symbols of the theories of `ℤˣ` are real. -/
theorem conj_F_signTheory (w : Bool) (a b c u : ℤˣ) (l r) :
    (starRingEnd ℂ) ((signTheory w).F a b c u l r) = (signTheory w).F a b c u l r := by
  change (starRingEnd ℂ) (signCocycle w a b c) = signCocycle w a b c
  cases w
  · simp [signCocycle]
  · simp only [signCocycle, semionCocycle, cond_true]
    split_ifs <;> simp

/-- The exchanges of the mirror braiding are conjugate. -/
theorem mirror_R_signBraiding (w : Bool) (a b c : ℤˣ) (i j) :
    (mirrorBraiding (signBraiding w)).R a b c i j =
      (starRingEnd ℂ) ((signBraiding w).R a b c i j) := by
  simp only [mirrorBraiding, Matrix.conjTranspose_apply, signBraiding_R, Complex.star_def]
  congr 1
  cases w <;> simp [signPhase, semionPhase, and_comm]

/-- The twists of the mirror braiding are conjugate. -/
theorem mirror_spin_signBraiding (w : Bool) (a : ℤˣ) :
    (signTheory w).topologicalSpin (mirrorBraiding (signBraiding w)) a =
      (starRingEnd ℂ) ((signTheory w).topologicalSpin (signBraiding w) a) := by
  simp [topologicalSpin, Matrix.trace, mirror_R_signBraiding, map_sum]

variable {D V E F : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] {Γ : CombinatorialMapB D V E F} {P : Type}
  (L : PlaquetteCurves Γ P) (b : {dir : E → D // Γ.IsBranching dir}) (w : Bool)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- A slide does not see the braiding and has real entries. -/
theorem conj_slideMatrix (s : ℤˣ) (d : D) (X' X) :
    (starRingEnd ℂ) ((signTheory w).slideMatrix Γ b s d X' X) =
      (signTheory w).slideMatrix Γ b s d X' X := by
  unfold FusionTheory.slideMatrix
  split_ifs <;>
    simp only [Matrix.sum_apply, map_sum, Matrix.single_apply, apply_ite (starRingEnd ℂ),
      map_zero, map_mul, Complex.conj_ofReal, Complex.star_def,
      conj_F_signTheory]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- A swing in the mirror is the conjugate one. -/
theorem crossMatrix_mirror (s : ℤˣ) (d : D) (top back : Bool) (X' X) :
    (signTheory w).crossMatrix (mirrorBraiding (signBraiding w)) Γ b s d top back X' X =
      (starRingEnd ℂ) ((signTheory w).crossMatrix (signBraiding w) Γ b s d top back X' X) := by
  unfold FusionTheory.crossMatrix
  split_ifs <;> simp only [Matrix.sum_apply, map_sum, Matrix.single_apply,
    apply_ite (starRingEnd ℂ), map_zero, map_mul, map_one, Complex.star_def,
    mirror_R_signBraiding, mirror_spin_signBraiding]

omit [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- A passage in the mirror is the conjugate one. -/
theorem passMatrix_mirror (s : ℤˣ) (down above : Bool) (X' X) :
    passMatrix (signTheory w) (mirrorBraiding (signBraiding w)) s down above X' X =
      (starRingEnd ℂ) (passMatrix (signTheory w) (signBraiding w) s down above X' X) := by
  have hk : ∀ (U X W X' : ℤˣ) (ψ : (signTheory w).V s X U) (ψ₀ : (signTheory w).V s X W)
      (ψ' : (signTheory w).V s W X') (ψ₀' : (signTheory w).V s U X') (e : ℤˣ)
      (ξ : (signTheory w).V s s e) (ξ' : (signTheory w).V s s e) (η : (signTheory w).V e X X'),
      star ((signTheory w).F s s X X' ⟨e, ξ, η⟩ ⟨U, ψ₀', ψ⟩) *
          (if above then (mirrorBraiding (signBraiding w)).R s s e ξ ξ'
            else star ((mirrorBraiding (signBraiding w)).R s s e ξ' ξ)) *
            (signTheory w).F s s X X' ⟨e, ξ', η⟩ ⟨W, ψ', ψ₀⟩ =
        (starRingEnd ℂ) (star ((signTheory w).F s s X X' ⟨e, ξ, η⟩ ⟨U, ψ₀', ψ⟩) *
          (if above then (signBraiding w).R s s e ξ ξ'
            else star ((signBraiding w).R s s e ξ' ξ)) *
            (signTheory w).F s s X X' ⟨e, ξ', η⟩ ⟨W, ψ', ψ₀⟩) := by
    intros
    cases above <;> simp only [Bool.false_eq_true, if_false, if_true, map_mul, Complex.star_def,
      conj_F_signTheory, mirror_R_signBraiding, Complex.conj_conj]
  suffices h : passMatrix (signTheory w) (mirrorBraiding (signBraiding w)) s down above =
      (starRingEnd ℂ).mapMatrix (passMatrix (signTheory w) (signBraiding w) s down above) from
    (congrFun (congrFun h X') X).trans rfl
  clear X' X
  rw [passMatrix, passMatrix]
  rw [map_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun ψ₀ _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun ψ' _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun ψ₀' _ => ?_
  simp only [hk U X W Y ψ ψ₀ ψ' ψ₀']
  cases down <;> simp only [Bool.false_eq_true, if_false, if_true, RingHom.mapMatrix_apply,
    Matrix.map_single, map_mul, map_sum, Complex.conj_ofReal, Complex.star_def,
    Complex.conj_conj]

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The steps of the mirror braiding are the conjugate ones. -/
theorem stepMatrix_mirror (p : P) (s : ℤˣ) (a : LoopStep D) :
    L.stepMatrix (signTheory w) (mirrorBraiding (signBraiding w)) b p s a =
      (starRingEnd ℂ).mapMatrix (L.stepMatrix (signTheory w) (signBraiding w) b p s a) := by
  ext X' X
  rcases a with (d | ⟨d, top, back⟩) | (top | ⟨down, above⟩)
  · simp only [PlaquetteCurves.stepMatrix, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply]
    split_ifs <;> simp [conj_slideMatrix]
  · simp only [PlaquetteCurves.stepMatrix, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, crossMatrix_mirror]
    split_ifs <;> simp
  · cases top <;> simp [PlaquetteCurves.stepMatrix, Matrix.one_apply, mirror_spin_signBraiding,
      apply_ite (starRingEnd ℂ)]
  · simp only [PlaquetteCurves.stepMatrix, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply]
    split_ifs
    swap
    · simp
    exact passMatrix_mirror w s down above _ _

/-- An entry of a string operator of the mirror braiding is the conjugate one. -/
theorem loopOp_mirror_entry (p : P) (s : ℤˣ) (c c') :
    L.loopOp (signTheory w) (mirrorBraiding (signBraiding w)) b p s (EuclideanSpace.single c 1) c' =
      (starRingEnd ℂ)
        (L.loopOp (signTheory w) (signBraiding w) b p s (EuclideanSpace.single c 1) c') := by
  simp only [PlaquetteCurves.loopOp, WalkerWangTest.toEuclideanCLM_single, Matrix.of_apply]
  have hT : L.transferMatrix (signTheory w) (mirrorBraiding (signBraiding w)) b p s =
      (starRingEnd ℂ).mapMatrix (L.transferMatrix (signTheory w) (signBraiding w) b p s) := by
    simp only [PlaquetteCurves.transferMatrix]
    rw [map_list_prod, List.map_reverse, List.map_map,
      List.map_congr_left (g := (starRingEnd ℂ).mapMatrix ∘
        L.stepMatrix (signTheory w) (signBraiding w) b p s)
        fun a _ => stepMatrix_mirror L b w p s a]
  have hw : ∀ old new out ψ ψ', (starRingEnd ℂ)
      (PlaquetteCurves.endWeight (signTheory w) s old new out ψ ψ') =
      PlaquetteCurves.endWeight (signTheory w) s old new out ψ ψ' := by
    intros
    unfold PlaquetteCurves.endWeight
    split_ifs <;> simp
  rw [hT, apply_ite (starRingEnd ℂ), map_zero]
  refine if_congr Iff.rfl ?_ rfl
  simp only [map_sum]
  refine Finset.sum_congr rfl fun X' _ => Finset.sum_congr rfl fun X _ => ?_
  rw [apply_ite (starRingEnd ℂ), map_zero]
  refine if_congr Iff.rfl ?_ rfl
  simp only [map_sum]
  refine Finset.sum_congr rfl fun ψ _ => Finset.sum_congr rfl fun ψ' _ => ?_
  rw [map_mul, hw]
  rfl

/-- An entry of a plaquette operator of the mirror braiding is the conjugate one. -/
theorem plaquetteOp_mirror_entry (p : P) (c c') :
    L.plaquetteOp (signTheory w) (mirrorBraiding (signBraiding w)) b p
        (EuclideanSpace.single c 1) c' =
      (starRingEnd ℂ)
        (L.plaquetteOp (signTheory w) (signBraiding w) b p (EuclideanSpace.single c 1) c') := by
  simp [PlaquetteCurves.plaquetteOp, loopOp_mirror_entry, Complex.conj_ofReal]

end HigherFusion.WalkerWang
