/-
The cubic of a moment map for SL₃ and its values on cotangent bundles and slices.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.CotangentPoints
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Interface
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CapMoment
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SpecialLinearDual

/-!
# The cubic of a moment map

A linear map out of `𝔰𝔩₃` is a traceless matrix, whose determinant is an invariant cubic.  It is
natural in algebra maps and odd, so the two comoment maps of `T*SL₃` have opposite cubics.

## Main definitions

* `GarsideBaxter.MooreTachikawa.SlThree.cubicMoment φ`: the determinant.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.cubicMoment_cotangent`: the opposite cubics.
* `GarsideBaxter.MooreTachikawa.SlThree.exists_cotangent_point`,
  `GarsideBaxter.MooreTachikawa.SlThree.exists_sliceBundle_point`: points with given moments.
-/

noncomputable section

open HopfAlgebra ComplexAlgebraicGroup WithConv
open SlThree (Lie mat mat_injective)

namespace GarsideBaxter.MooreTachikawa.SlThree

variable {A B : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

/-- The determinant of the matrix of a linear map out of `𝔰𝔩₃`. -/
def cubicMoment (φ : Lie →ₗ[ℂ] A) : A :=
  (Matrix.of fun i j ↦ φ (dualVector i j)).det

/-- The cubic is natural in algebra maps. -/
theorem map_cubicMoment (f : A →ₐ[ℂ] B) (φ : Lie →ₗ[ℂ] A) :
    f (cubicMoment φ) = cubicMoment (f.toLinearMap ∘ₗ φ) := by
  rw [cubicMoment, AlgHom.map_det]
  rfl

/-- The cubic is odd. -/
theorem cubicMoment_neg (φ : Lie →ₗ[ℂ] A) : cubicMoment (-φ) = -cubicMoment φ := by
  rw [cubicMoment, cubicMoment, show (Matrix.of fun i j ↦ (-φ) (dualVector i j)) =
    -Matrix.of (fun i j ↦ φ (dualVector i j)) from rfl, Matrix.det_neg]
  simp
  ring

/-- The cubic of the trace form of a traceless matrix is its determinant. -/
theorem cubicMoment_traceDual {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.trace = 0) :
    cubicMoment (traceDual M) = M.det := by
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  exact (trace_mul_dualVector M i j).trans (by rw [hM, mul_zero, sub_zero])

/-- The cubic is invariant under the adjoint action. -/
theorem cubicMoment_comp_adjoint (ν : Module.Dual ℂ Lie) (g : (specialLinear 3).Point) :
    cubicMoment (ν ∘ₗ PointDerivation.adjoint g) = cubicMoment ν := by
  obtain ⟨M, ⟨hM, rfl⟩, -⟩ := existsUnique_eq_traceDual ν
  have h : (pointMatrix g).1 * (pointMatrix g).1.adjugate = 1 := by
    rw [Matrix.mul_adjugate, (pointMatrix g).2, one_smul]
  rw [traceDual_comp_adjoint, cubicMoment_traceDual, cubicMoment_traceDual hM]
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_adjugate, (pointMatrix g).2]
    simp
  · rw [Matrix.trace_mul_cycle, h, Matrix.one_mul, hM]

section Cotangent

variable {T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ specialLinear 3)
    fun _ : Unit ↦ specialLinear 3)}
  {e : (specialLinear 3).CotangentFunctions ≃ₐ[ℂ] T.carrier}
  (hT : T.IsCotangentTrivialization e)
include hT

/-- The value of the left comoment at `(g, ν)`. -/
theorem eval_comoment_left (g : (specialLinear 3).Point) (ν : Module.Dual ℂ Lie) :
    ((cotangentEval g ν).comp e.symm.toAlgHom).toLinearMap ∘ₗ
        (T.action (.inl ())).comoment = ν ∘ₗ PointDerivation.adjoint (pointInv g) := by
  exact LinearMap.ext fun ξ ↦ (congrArg (SymmetricAlgebra.lift ν) (hT.comoment_left g ξ)).trans
    (SymmetricAlgebra.lift_ι_apply ν _)

/-- The value of the right comoment at `(g, ν)`. -/
theorem eval_comoment_right (g : (specialLinear 3).Point) (ν : Module.Dual ℂ Lie) :
    ((cotangentEval g ν).comp e.symm.toAlgHom).toLinearMap ∘ₗ
        (T.action (.inr ())).comoment = -ν := by
  have hfib : ∀ ζ : Lie, restrictFibre g (fibreFunction ζ) = SymmetricAlgebra.ι ℂ Lie ζ :=
    fun ζ ↦ by simp [restrictFibre]
  refine LinearMap.ext fun η ↦
    (congrArg ((cotangentEval g ν).comp e.symm.toAlgHom) (hT.comoment_right η)).trans
      ((map_neg _ _).trans (congrArg Neg.neg ?_))
  exact (congrArg (cotangentEval g ν) (e.symm_apply_apply _)).trans
    ((congrArg (SymmetricAlgebra.lift ν) (hfib η)).trans (SymmetricAlgebra.lift_ι_apply ν η))

/-- In `T*SL₃` the cubics of the two comoment maps are opposite. -/
theorem cubicMoment_cotangent :
    cubicMoment (T.action (.inl ())).comoment + cubicMoment (T.action (.inr ())).comoment = 0 := by
  refine e.symm.injective (eq_of_cotangentEval fun g ν ↦ ?_)
  change ((cotangentEval g ν).comp e.symm.toAlgHom) _ = cotangentEval g ν (e.symm 0)
  let f := (cotangentEval g ν).comp e.symm.toAlgHom
  rw [map_zero, map_zero]
  refine (map_add f _ _).trans ((congrArg₂ (· + ·)
    ((map_cubicMoment f _).trans ((congrArg cubicMoment (eval_comoment_left hT g ν)).trans
      (cubicMoment_comp_adjoint ν (pointInv g))))
    ((map_cubicMoment f _).trans ((congrArg cubicMoment (eval_comoment_right hT g ν)).trans
      (cubicMoment_neg ν)))).trans (add_neg_cancel _))

end Cotangent

/-- The cubics of the two factors of a cotangent bundle are opposite. -/
theorem cubicMoment_isCotangentAlong {α : Type}
    {X : HamiltonianAlgebra fun _ : α ↦ specialLinear 3} {u : Unit ⊕ Unit ≃ α}
    (hX : X.IsCotangentAlong u) {a b : α} (hab : a ≠ b) :
    cubicMoment (X.action a).comoment + cubicMoment (X.action b).comoment = 0 := by
  obtain ⟨e, he⟩ := hX
  obtain ⟨⟨⟩ | ⟨⟩, rfl⟩ := u.surjective a <;> obtain ⟨⟨⟩ | ⟨⟩, rfl⟩ := u.surjective b
  · exact absurd rfl hab
  · exact cubicMoment_cotangent he
  · exact (add_comm _ _).trans (cubicMoment_cotangent he)
  · exact absurd rfl hab

/-- A point of a cotangent bundle with moments `-s` and `-t` for forms that a point of the group
carries to the negatives of one another. -/
theorem exists_cotangent_point {α : Type}
    {X : HamiltonianAlgebra fun _ : α ↦ specialLinear 3} {u : Unit ⊕ Unit ≃ α}
    (hX : X.IsCotangentAlong u) {a b : α} (hab : a ≠ b) {s t : Module.Dual ℂ Lie}
    {g : (specialLinear 3).Point} (hs : t ∘ₗ PointDerivation.adjoint (pointInv g) = -s)
    (ht : s ∘ₗ PointDerivation.adjoint (pointInv g) = -t) :
    ∃ χ : X.carrier →ₐ[ℂ] ℂ, χ.toLinearMap ∘ₗ (X.action a).comoment = -s ∧
      χ.toLinearMap ∘ₗ (X.action b).comoment = -t := by
  obtain ⟨e, he⟩ := hX
  obtain ⟨⟨⟩ | ⟨⟩, rfl⟩ := u.surjective a <;> obtain ⟨⟨⟩ | ⟨⟩, rfl⟩ := u.surjective b
  · exact absurd rfl hab
  · exact ⟨_, (eval_comoment_left he g t).trans hs, eval_comoment_right he g t⟩
  · exact ⟨_, eval_comoment_right he g s, (eval_comoment_left he g s).trans ht⟩
  · exact absurd rfl hab

/-- Every form of a slice is the moment of a point of its bundle. -/
theorem exists_sliceBundle_point {S : Set (Module.Dual ℂ Lie)}
    {Z : HamiltonianAlgebra fun _ : Unit ↦ specialLinear 3}
    (hZ : HamiltonianAlgebra.IsSliceBundle S Z) {s : Module.Dual ℂ Lie} (hs : s ∈ S) :
    ∃ ψ : Z.carrier →ₐ[ℂ] ℂ, ψ.toLinearMap ∘ₗ (Z.action ()).comoment = s := by
  obtain ⟨-, T, e, π, hT, hπ, hker, -, -, -, hcom⟩ := isSliceBundle_iff.mp hZ
  let χ : T.carrier →ₐ[ℂ] ℂ := (cotangentEval unitPoint s).comp e.symm.toAlgHom
  have hχ : ∀ x, π x = 0 → χ x = 0 := fun x hx ↦
    (hker (e.symm x)).mp ((congrArg π (e.apply_symm_apply x)).trans hx) unitPoint s hs
  let q := Ideal.quotientKerAlgEquivOfSurjective hπ
  let ψ : Z.carrier →ₐ[ℂ] ℂ :=
    (Ideal.Quotient.liftₐ (RingHom.ker π) χ fun x hx ↦ hχ x hx).comp q.symm.toAlgHom
  have hψ : ∀ x, ψ (π x) = χ x := fun x ↦ by
    have h : q.symm (π x) = Ideal.Quotient.mk _ x := q.injective ((q.apply_symm_apply _).trans rfl)
    simp only [ψ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, h]
    rfl
  refine ⟨ψ, LinearMap.ext fun ξ ↦ ?_⟩
  have hone : PointDerivation.adjoint (pointInv (unitPoint (G := specialLinear 3))) ξ = ξ := by
    conv_lhs => rw [← PointDerivation.adjoint_one ξ]
    exact adjoint_pointInv_adjoint unitPoint ξ
  calc ψ ((Z.action ()).comoment ξ) = χ ((T.action (.inl ())).comoment ξ) :=
        (congrArg ψ (hcom ξ).symm).trans (hψ _)
    _ = s (PointDerivation.adjoint (pointInv unitPoint) ξ) :=
        LinearMap.congr_fun (eval_comoment_left hT unitPoint s) ξ
    _ = s ξ := congrArg s hone

end GarsideBaxter.MooreTachikawa.SlThree
