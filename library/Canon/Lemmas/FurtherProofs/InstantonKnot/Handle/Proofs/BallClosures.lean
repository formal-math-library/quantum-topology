/-
A closure of the ball with one suture has homology.
-/
import Canon.Bridge.Proofs.Surface.ClosedModel
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.MiddleCircle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Official
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.TwistedRotation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.CrossingParity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Weights
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SewnTori
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.RealSurface
import Canon.Lemmas.Sutured.ClosureSurface
import Canon.Sutured.Models.ClosureTransport
import Canon.Surface.Torus

/-!
# A closure of the ball

The ball with one suture is the product of a disc and an interval.  So the product of a closed
surface and the circle is a closure of it.  If the genus is two, the instanton homology of this
closure is a line.

## Main results

* `FurtherProofs.InstantonKnot.Handle.exists_closure_product`: the closure.
* `FurtherProofs.InstantonKnot.Handle.exists_closure_ball`: a closure with homology exists.
-/

open scoped Manifold ContDiff
open Set Function Module Topology Manifold Sutured Sutured.Test InstantonFloer.Admissible
open FurtherProofs.PropertyP (SewnTori isOfType_sewnTori)

noncomputable section

namespace FurtherProofs.InstantonKnot.Handle

variable {R : Type} [TopologicalSpace R] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) R] {g : ℕ}

section Product

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {θ : Y → ℂ}
  (Θ : (Circle × R) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 2), 𝓡 3⟯ Y)

include Θ

/-- The surface of a product with the circle. -/
theorem isOfType_of_diffeomorph (hR : Surface.IsOfType R g 0 0) (hθ : ∀ z p, θ (Θ (z, p)) = -z) :
    Surface.IsOfType {y | θ y = 1} g 0 0 := by
  have h (y : Y) : θ y = 1 ↔ (Θ.symm y).1 = -1 := by
    rw [← Θ.apply_symm_apply y, ← Prod.mk.eta (p := Θ.symm y), hθ, Θ.symm_apply_apply,
      neg_eq_iff_eq_neg]
    exact ⟨fun h => Circle.ext h, fun h => congrArg _ h⟩
  exact hR.of_homeomorph
    { toFun := fun p => ⟨Θ (-1, p), by simp [hθ]⟩
      invFun := fun y => (Θ.symm y).2
      left_inv := fun p => by simp
      right_inv := fun y => Subtype.ext <|
        (congrArg Θ (Prod.ext ((h y).1 y.2).symm rfl : (-1, (Θ.symm y).2) = Θ.symm y)).trans
          (Θ.apply_symm_apply _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- A diffeomorphism makes a product. -/
theorem isProduct_of_diffeomorph (hθ : ∀ z p, θ (Θ (z, p)) = -z) : IsProduct R θ := by
  let N : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle :=
    { toEquiv := Equiv.mulLeft (-1)
      contMDiff_toFun := contMDiff_const.mul contMDiff_id
      contMDiff_invFun := contMDiff_const.mul contMDiff_id }
  refine ⟨fun p => Θ (-1 * Circle.exp (2 * Real.pi * p.2), p.1), fun p => ?_, fun p t => ?_,
    ⟨mapsTo_univ _ _, fun p hp q hq h => ?_, fun y _ => ?_⟩, fun p t => ?_⟩
  · exact IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorph.prodMap
      (Diffeomorph.refl (𝓡 2) R ∞).isLocalDiffeomorph
      (isLocalDiffeomorph_circleExp_mul Real.two_pi_pos.ne') p)
      (((Diffeomorph.prodComm (𝓡 2) (𝓡 1) R Circle ∞).trans ((N.prodCongr (.refl _ _ _)).trans
        Θ)).isLocalDiffeomorph _)
  · simp only [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (Θ.injective h)
    exact Prod.ext h2 (bijOn_circleExp.injOn hp.2 hq.2 (mul_left_cancel h1))
  · obtain ⟨t, ht, h1⟩ := bijOn_circleExp.surjOn (mem_univ ((-1)⁻¹ * (Θ.symm y).1))
    exact ⟨((Θ.symm y).2, t), ⟨mem_univ _, ht⟩, by
      simp only at h1 ⊢
      rw [h1, mul_inv_cancel_left]
      exact Θ.apply_symm_apply y⟩
  · rw [hθ]
    simp

end Product

/-- The circles of the product are standard curves. -/
theorem isStandardCurve_of_diffeomorph {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {C : ballSutured.Closure oY}
    (Θ : (Circle × R) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 2), 𝓡 3⟯ Y) {s : R} {t : C.T}
    (hΘ : ∀ z p, C.dual (Θ (z, p)) = -z) (ht : t ∉ TopManifold.boundary 2 C.T)
    (hT : ∀ a : Icc (-1 : ℝ) 1, C.inclT (a, t) = Θ (Circle.exp (Real.pi * a), s)) :
    IsStandardCurve C (range fun z => Θ (z, s)) := by
  have hφ : ContMDiff (𝓡 3) (𝓡 1) ∞ fun y => (Θ.symm y).1 := contMDiff_fst.comp Θ.symm.contMDiff
  have hd : C.dual = fun y => ((-1 * (Θ.symm y).1 : Circle) : ℂ) := funext fun y => by
    simpa using hΘ (Θ.symm y).1 (Θ.symm y).2
  refine ⟨hd ▸ isTransverseCurve_range (Θ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const))
    hφ (by simp) (contMDiff_const.mul hφ) (b := -1) (n := 1) (by simp) (by simp), t, ht, ?_,
    Subset.antisymm ?_ ?_⟩
  · rw [hT, hT, exp_pi_mul_eq_exp_pi (by norm_num), exp_pi_mul_eq_exp_pi (by norm_num)]
  · rintro _ ⟨z, rfl⟩
    have h := Complex.arg_mem_Ioc (z : ℂ)
    refine ⟨(⟨Complex.arg z / Real.pi, ?_, ?_⟩, t), rfl, ?_⟩
    · rw [le_div_iff₀ Real.pi_pos]
      linarith [h.1]
    · rw [div_le_one Real.pi_pos]
      exact h.2
    · rw [hT, mul_div_cancel₀ _ Real.pi_ne_zero, Circle.exp_arg]
  · rintro _ ⟨⟨a, _⟩, rfl, rfl⟩
    exact ⟨_, (hT a).symm⟩

variable [IsManifold (𝓡 2) ∞ R]

/-- Every point of a surface lies in a smooth plane. -/
theorem exists_plane (x : R) :
    ∃ e : ℂ → R, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ e ∧ IsOpenEmbedding e ∧ e 0 = x := by
  obtain ⟨i, hi, hi', h0⟩ := Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin 2)) x
  let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  have h : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (i ∘ L) := fun z =>
    IsLocalDiffeomorphAt.comp _ _ (L.toDiffeomorph.isLocalDiffeomorph z) (hi (L z))
  exact ⟨i ∘ L, h, h.isLocalHomeomorph.isOpenEmbedding_of_injective (hi'.comp L.injective),
    by simp [h0]⟩

/-- **The product of the circle and a surface is a closure of the ball.** -/
theorem exists_closure_product (hR : Surface.IsOfType R g 0 0)
    (oR : Manifold.Orientation (𝓡 2) R) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y)
      (_ : IsManifold (𝓡 3) ∞ Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (oY : Manifold.Orientation (𝓡 3) Y) (C : ballSutured.Closure oY)
      (Θ : (Circle × R) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 2), 𝓡 3⟯ Y) (s : R), C.genusT = g ∧
        (∀ z p, C.dual (Θ (z, p)) = -z) ∧ ∃ t ∉ TopManifold.boundary 2 C.T,
          ∀ a : Icc (-1 : ℝ) 1, C.inclT (a, t) = Θ (Circle.exp (Real.pi * a), s) := by
  have : T2Space R := hR.t2Space
  have : CompactSpace R := hR.compactSpace
  have : ConnectedSpace R := hR.connectedSpace
  obtain ⟨x⟩ : Nonempty R := inferInstance
  obtain ⟨e, he, hi, -⟩ := exists_plane x
  let D := OverHalfSpace.diffeomorph 2 R ∞
  have hp (y : OverHalfSpace 2 R) : Surface.IsPlanarAt y := by
    obtain ⟨e, -, hi, h⟩ := exists_plane (D.symm y)
    have h1 := (Surface.isPlanarAt_iff_of_isOpenEmbedding (D.toHomeomorph.isOpenEmbedding.comp hi)
      (x := 0)).2 ((Surface.isPlanarAt_homeomorph_iff
        Complex.orthonormalBasisOneI.repr.toHomeomorph).1 (Surface.isPlanarAt_euclideanSpace _))
    simpa [h] using h1
  have hd : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (D ∘ e) := fun z =>
    IsLocalDiffeomorphAt.comp _ _ (he z) (D.isLocalDiffeomorph _)
  have he' : IsOpenEmbedding (D ∘ e) := D.toHomeomorph.isOpenEmbedding.comp hi
  obtain ⟨o, -, ho⟩ := exists_orientation_ballInclusion
    (EuclideanProdOverHalfSpace.orientation circleSphereCoord circleSphereCoord_inr_zero
      (Surface.circleOrientation.prod (OverHalfSpace.orientation 2 oR))) hd.contMDiff
      fun z => ((hd z).bijective_mfderiv (by simp)).1
  obtain ⟨Y, _, _, _, oY, Ψ, hΨ⟩ := o.exists_overEuclidean (m := 3) (by simp)
  have : T2Space Y := Ψ.toHomeomorph.t2Space
  have : CompactSpace Y := Ψ.toHomeomorph.compactSpace
  let Θ : (Circle × R) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 2), 𝓡 3⟯ Y :=
    (((Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr D).trans (EuclideanProdOverHalfSpace.diffeomorph
      circleSphereCoord circleSphereCoord_inr_zero _ ∞)).trans Ψ
  have h2 {u : ℂ} (h : (D ∘ e) u = D (e 2)) : ‖u‖ = 2 := by
    rw [he'.injective h, Complex.norm_two]
  refine ⟨Y, _, _, inferInstance, inferInstance, inferInstance, oY,
    (ballClosure he' hd.contMDiff (hR.of_homeomorph D.toHomeomorph) hp o ho).transport Ψ hΨ, Θ, e 2,
    rfl, fun z p => ?_, ⟨D (e 2), mem_discComplement.2 fun u hu h => ?_⟩, fun h => ?_, fun a => rfl⟩
  · change ballDual (Ψ.symm (Ψ (circleTimesMk (z, D p)))) = _
    rw [Ψ.symm_apply_apply, ballDual, circleTimesCoord_mk]
  · linarith [h2 h]
  · obtain ⟨z, hz⟩ := (boundary_discComplement he' hp).subset h
    have h3 := h2 (congrArg Subtype.val hz)
    rw [Circle.norm_coe] at h3
    norm_num at h3

/-- **The ball with one suture has a closure with homology.** -/
theorem exists_closure_ball (L : Laws) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y)
      (_ : IsManifold (𝓡 3) ∞ Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (oY : Manifold.Orientation (𝓡 3) Y) (C : ballSutured.Closure oY) (w : Set Y),
        2 ≤ C.genus ∧ C.HasNonseparatingCurve ∧ IsStandardCurve C w ∧
          ∀ (a : FloerData oY w) (d : OrientationData a),
            d.suturedHomology C.fibreSurface ≠ ⊥ := by
  obtain ⟨oS⟩ := StableMappingClass.Moduli.exists_orientation_real SewnTori
  obtain ⟨R, _, _, _, oR, Φ, -⟩ := oS.exists_overEuclidean Complex.finrank_real_complex
  have hR : Surface.IsOfType R 2 0 0 := isOfType_sewnTori.of_homeomorph Φ.toHomeomorph
  obtain ⟨Y, _, _, _, _, _, oY, C, Θ, s, hg, hΘ, t, ht, hT⟩ := exists_closure_product hR oR
  have := connectedSpace_of_isBalanced C isBalanced_ballSutured
  have hS := isOfType_of_diffeomorph Θ hR hΘ
  have hC : C.surface = {y | C.dual y = 1} := ext fun y => (C.dual_eq_one y).symm
  have hg2 : C.genus = 2 := by
    rw [SuturedManifold.Closure.genus, hC, hS.eulerCharacteristic_eq_of_compact.2]
    norm_num
  have hw := isStandardCurve_of_diffeomorph Θ hΘ ht hT
  obtain ⟨k, hk, hkd, hkT⟩ := C.isOfType.exists_isEmbedding_isConnected_compl (by omega)
  refine ⟨Y, _, _, inferInstance, inferInstance, inferInstance, oY, C, _, hg2.ge,
    C.hasNonseparatingCurve_of_isConnected_compl isBalanced_ballSutured.2.2 k hk hkd hkT, hw,
    fun a d h0 => ?_⟩
  have h1 : IsOddSurface (range fun z => Θ (z, s)) C.dual 2 :=
    ⟨⟨C.contMDiff_dual, C.norm_dual⟩, fun y hy =>
      mfderiv_ne_zero_of_angularForm_ne_zero (C.dual_regular y hy), hS, hw.1, hC ▸ hw.isOddCurve.2⟩
  have h2 : finrank ℂ ↥(topEigenspace (d.muOfMap C.dual) d.muPoint 2) = 1 :=
    L.finrank_topEigenspace (A := h1.marked oY) two_pos h1 (isProduct_of_diffeomorph Θ hΘ) d
  rw [d.suturedHomology_closure hw.isOddCurve.meetsOddly, hg2] at h0
  rw [h0, finrank_bot] at h2
  exact zero_ne_one h2

end FurtherProofs.InstantonKnot.Handle

end
