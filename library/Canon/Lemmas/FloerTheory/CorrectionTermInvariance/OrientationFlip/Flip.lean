/-
An almost complex structure turned into one of the reversed orientation by a function.
-/
import Canon.FloerAnalysis.SpinCFour
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.TangentSection
import Canon.Lemmas.NegativeDefiniteFilling.ChernClass.TangentPlanes
import Canon.Lemmas.FloerTheory.CorrectionTermInvariance.OrientationFlip.GradientField
import Canon.Lemmas.FloerTheory.CorrectionTermInvariance.OrientationFlip.Normal
import Canon.Manifold.Morse
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Structures of the reversed orientation

Let `f` be a function on a four-manifold with finitely many critical points, all interior, and
`ν` a field with `df ν > 0` off them.  Off the critical points and the punctures of a pair
`(J, P)` the map `C v = v + 2 (df (J v) / df ν) J ν` is an involution of determinant `-1`, so
`C J C` is an almost complex structure of the reversed orientation.  Along a piece of the
boundary on which `f` is locally constant it has the positive normals of `J`.

## Main definitions

* `FloerTheory.CorrectionTermInvariance.turn`: the involution `C`.

## Main results

* `FloerTheory.CorrectionTermInvariance.exists_spinC_neg`: a structure of the reversed orientation
  with all the restrictions to such pieces.
-/

open scoped Manifold ContDiff
open Set Module FloerAnalysis

noncomputable section

namespace FloerTheory.CorrectionTermInvariance

section LinearAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V]
  [ContinuousSMul ℝ V] (α : V →L[ℝ] ℝ) (J : V →L[ℝ] V) (n : V)

/-- The map `v ↦ v + 2 (α (J v) / α n) J n`. -/
def turn : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V + ((2 / α n) • α.comp J).smulRight (J n)

theorem turn_apply (v : V) : turn α J n v = v + (2 / α n * α (J v)) • J n := rfl

variable {α J n} (hJ : ∀ v, J (J v) = -v) (hn : α n ≠ 0)
include hJ hn

/-- The map is an involution. -/
theorem turn_turn (v : V) : turn α J n (turn α J n v) = v := by
  simp only [turn_apply, map_add, map_smul, hJ, map_neg]
  match_scalars
  · ring
  · field_simp
    ring

/-- Conjugating `J` by the map gives a complex structure. -/
theorem turn_conj_sq (v : V) :
    turn α J n (J (turn α J n (turn α J n (J (turn α J n v))))) = -v := by
  rw [turn_turn hJ hn, hJ, map_neg, turn_turn hJ hn]

/-- The map has determinant `-1`. -/
theorem det_turn [FiniteDimensional ℝ V] : LinearMap.det (turn α J n).toLinearMap = -1 := by
  have h : (turn α J n).toLinearMap =
      LinearMap.transvection (((2 / α n) • α.comp J).toLinearMap) (J n) :=
    LinearMap.ext fun v => by simp [turn_apply, LinearMap.transvection.apply]
  rw [h, LinearMap.transvection.det]
  simp only [ContinuousLinearMap.coe_coe, smul_apply,
    ContinuousLinearMap.comp_apply, hJ, map_neg, smul_eq_mul]
  field_simp
  ring

/-- A basis for `C J C` is carried by `C` to one for `J`, and `C` reverses orientations. -/
theorem orientation_turn [FiniteDimensional ℝ V] (o : Orientation ℝ V (Fin (finrank ℝ V)))
    (e : Fin 4 ≃ Fin (finrank ℝ V))
    (ho : ∀ b : Basis (Fin 4) ℝ V, b 1 = J (b 0) → b 3 = J (b 2) →
      (b.reindex e).orientation = o)
    (b : Basis (Fin 4) ℝ V) (h1 : b 1 = turn α J n (J (turn α J n (b 0))))
    (h3 : b 3 = turn α J n (J (turn α J n (b 2)))) : (b.reindex e).orientation = -o := by
  let C : V ≃ₗ[ℝ] V := LinearEquiv.ofInvolutive (turn α J n).toLinearMap (turn_turn hJ hn)
  have hC : ∀ v, C v = turn α J n v := fun _ => rfl
  have h := ho (b.map C) (by simp [hC, h1, turn_turn hJ hn]) (by simp [hC, h3, turn_turn hJ hn])
  have hr : (b.map C).reindex e = (b.reindex e).map C := Basis.eq_of_apply_eq fun i => by simp
  rw [hr, Basis.orientation_map] at h
  rw [← h, (Orientation.map_eq_neg_iff_det_neg _ C (by simp)).2 ?_]
  · exact (_root_.Orientation.neg_neg_eq _).symm
  · change LinearMap.det (turn α J n).toLinearMap < 0
    rw [det_turn hJ hn]
    norm_num

/-- A vector of the kernel of `α` whose image by `C J C` is in the kernel is a complex tangency
of `J`. -/
theorem apply_turn_conj_eq_zero {v : V} (hv : α v = 0)
    (h : α (turn α J n (J (turn α J n v))) = 0) :
    α (J v) = 0 := by
  simp only [turn_apply, map_add, map_smul, hJ, map_neg, smul_eq_mul, hv] at h
  field_simp at h
  have h2 : (α n ^ 2 + 4 * α (J n) ^ 2) * α (J v) = 0 := by linear_combination -h
  exact (mul_eq_zero.1 h2).resolve_left (by positivity)

omit hn in
/-- On the complex tangencies `C J C` is `J`. -/
theorem turn_conj_eq {v : V} (hv : α v = 0) (h : α (J v) = 0) :
    turn α J n (J (turn α J n v)) = J v := by
  simp [turn_apply, h, hJ, hv]

end LinearAlgebra

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}

/-- Turning is continuous on continuous families of vectors off punctures and critical points. -/
theorem continuous_turn (T : AlmostComplexPair oX) {f : X → ℝ}
    (hf : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ f) {ν : ∀ x : X, TangentSpace (𝓡∂ 4) x}
    (hν : Continuous fun x => (⟨x, ν x⟩ : TangentBundle (𝓡∂ 4) X)) {Z : Type} [TopologicalSpace Z]
    {b : Z → X} {σ : ∀ z, TangentSpace (𝓡∂ 4) (b z)}
    (hσ : Continuous fun z => (⟨b z, σ z⟩ : TangentBundle (𝓡∂ 4) X))
    (hP : ∀ z, b z ∉ T.punctures) (hne : ∀ z, differential f (b z) (ν (b z)) ≠ 0) :
    Continuous fun z =>
      (⟨b z, turn (differential f (b z)) (T.J (b z)) (ν (b z)) (σ z)⟩ :
        TangentBundle (𝓡∂ 4) X) := by
  have hb : Continuous b := (FiberBundle.continuous_proj _ _).comp hσ
  have hJ : ∀ {τ : ∀ z, TangentSpace (𝓡∂ 4) (b z)},
      Continuous (fun z => (⟨b z, τ z⟩ : TangentBundle (𝓡∂ 4) X)) →
      Continuous fun z => (⟨b z, T.J (b z) (τ z)⟩ : TangentBundle (𝓡∂ 4) X) :=
    fun hτ => continuous_iff_continuousAt.2 fun _ => T.continuousAt_J hP hτ.continuousAt
  have hc : Continuous fun z => 2 / differential f (b z) (ν (b z)) *
      differential f (b z) (T.J (b z) (σ z)) :=
    (continuous_const.div (continuous_differential hf (hν.comp hb)) hne).mul
      (continuous_differential hf (hJ hσ))
  simpa only [turn_apply, one_smul] using continuousOn_univ.1
    (Manifold.continuousOn_tangent_smul_add_smul (a := fun _ => (1 : ℝ)) hσ.continuousOn
      (hJ (hν.comp hb)).continuousOn continuousOn_const hc.continuousOn)

variable [T2Space X] [CompactSpace X]

/-- **A structure of the reversed orientation with the same restrictions** to the pieces of the
boundary on which the function is locally constant. -/
theorem exists_spinC_neg (s : SpinCStructure oX) {f : X → ℝ}
    (hf : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ f)
    (hfin : {x | Manifold.IsCriticalPoint (𝓡∂ 4) f x}.Finite)
    (hint : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) f x → (𝓡∂ 4).IsInteriorPoint x) :
    ∃ s' : SpinCStructure (-oX), ∀ (Y : Type) [TopologicalSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      (oY : Manifold.Orientation (𝓡 3) Y) (j : Y → X) (t : Manifold.VectorFieldClass (𝓡 3) Y),
      (∀ y v, differential f (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y v) = 0) →
        RestrictsTo oY j s t → RestrictsTo oY j s' t := by
  classical
  obtain ⟨T, rfl⟩ := Quot.exists_rep s
  obtain ⟨ν, hν, hpos⟩ := exists_continuous_field hf
  let P := T.punctures ∪ hfin.toFinset
  have hP : ∀ {x}, x ∉ P → x ∉ T.punctures ∧ differential f x (ν x) ≠ 0 := fun {x} hx => by
    simp only [P, Finset.mem_union, not_or, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx
    exact ⟨hx.1, (hpos x fun h => hx.2 ⟨hf.mdifferentiableAt (by simp), h⟩).ne'⟩
  let J' : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x := fun x =>
    if x ∈ P then 0 else
      (turn (differential f x) (T.J x) (ν x)).comp
        ((T.J x).comp (turn (differential f x) (T.J x) (ν x)))
  have hJ' : ∀ {x}, x ∉ P → ∀ v, J' x v = turn (differential f x) (T.J x) (ν x)
      (T.J x (turn (differential f x) (T.J x) (ν x) v)) := fun {x} hx v => by
    simp only [J', if_neg hx, ContinuousLinearMap.comp_apply]
  let S : AlmostComplexPair (-oX) :=
    { punctures := P
      isInterior := fun x hx => (Finset.mem_union.1 hx).elim (T.isInterior x)
        fun h => hint x (hfin.mem_toFinset.1 h)
      J := J'
      eq_zero := fun x hx => if_pos hx
      isAlmostComplex := by
        refine ⟨?_, fun t _ x hx => ⟨fun v => ?_, fun b h1 h3 => ?_⟩⟩
        · rw [continuousOn_iff_continuous_domRestrict]
          let D := Icc (0 : ℝ) 1 ×ˢ (Bundle.TotalSpace.proj ⁻¹' (P : Set X)ᶜ :
            Set (TangentBundle (𝓡∂ 4) X))
          have hD : ∀ z : D, z.1.2.1 ∉ P := fun z => z.2.2
          have h1 := continuous_turn T hf hν (b := fun z : D => z.1.2.1)
            (σ := fun z => z.1.2.2) (continuous_snd.comp continuous_subtype_val)
            (fun z => (hP (hD z)).1) fun z => (hP (hD z)).2
          have h2 := continuous_turn T hf hν (b := fun z : D => z.1.2.1)
            (σ := fun z => T.J z.1.2.1 (turn (differential f z.1.2.1) (T.J z.1.2.1) (ν z.1.2.1)
              z.1.2.2))
            (continuous_iff_continuousAt.2 fun _ =>
              T.continuousAt_J (fun z => (hP (hD z)).1) h1.continuousAt)
            (fun z => (hP (hD z)).1) fun z => (hP (hD z)).2
          exact h2.congr fun z => Bundle.TotalSpace.ext rfl (heq_of_eq (hJ' (hD z) _).symm)
        · change J' x (J' x v) = -v
          rw [hJ' hx, hJ' hx]
          exact turn_conj_sq (T.J_J (hP hx).1) (hP hx).2 v
        · have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 4) x) :=
            inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)))
          exact orientation_turn (T.J_J (hP hx).1) (hP hx).2 (oX.toFun x) _
            (T.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) x (hP hx).1).2 b
            (h1.trans (hJ' hx _)) (h3.trans (hJ' hx _)) }
  refine ⟨S.spinC, fun Y _ _ _ oY j t hjf h => ?_⟩
  obtain ⟨u, hu, hn, rfl⟩ := exists_isPositiveNormal_of_restrictsTo T h
  refine ⟨h.1, S, rfl, u, hu, fun y => ?_, rfl⟩
  have hy : j y ∉ P := fun hy => by
    have h1 := h.1.2.2.2 y
    rw [← ModelWithCorners.compl_interior] at h1
    exact h1 (S.isInterior _ hy)
  obtain ⟨hn1, hn2⟩ := hn y
  have hJJ := T.J_J (hP hy).1
  refine ⟨fun w hw => hn1 w ?_, fun b h0 h12 => hn2 b h0 ?_⟩
  · have e : J' (j y) _ = _ := hw
    rw [hJ' hy] at e
    have hz := apply_turn_conj_eq_zero hJJ (hP hy).2 (hjf y (u y))
      ((congrArg (differential f (j y)) e).trans (hjf y w))
    rwa [turn_conj_eq hJJ (hjf y (u y)) hz] at e
  · have e : J' (j y) _ = _ := h12
    rw [hJ' hy] at e
    have hz := apply_turn_conj_eq_zero hJJ (hP hy).2 (hjf y (b 1))
      ((congrArg (differential f (j y)) e).trans (hjf y (b 2)))
    rwa [turn_conj_eq hJJ (hjf y (b 1)) hz] at e

end FloerTheory.CorrectionTermInvariance
