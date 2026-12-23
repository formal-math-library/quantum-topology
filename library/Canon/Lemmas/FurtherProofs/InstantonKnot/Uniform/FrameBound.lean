/-
Bounds of the frames of gauges and of the Levi-Civita connection along local diffeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.GaugeBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Uniform.PointBound

/-!
# Frames along local diffeomorphisms

Along a local diffeomorphism from a vector space the frame of a gauge becomes a frame of fields on
this space, and their brackets give the Levi-Civita connection.  So the derivatives of these fields
and of the connection have bounds if the components of the derivative of the map have.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.bracket_comp`: the brackets.
* `FurtherProofs.InstantonKnot.MetricFrame.exists_hasPointBounds`: the bounds.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- The brackets of the frame of a gauge along a local diffeomorphism. -/
theorem bracket_comp (hZ : Module.finrank ℝ Z = n) {k : T.Index} {θ : Z → M}
    (hθ : ContMDiff 𝓘(ℝ, Z) I ∞ θ) {z : Z} (hz : θ z ∈ T.source k) {w : Fin n → Z → Z}
    (hw : ∀ᶠ y in 𝓝 z, ∀ i, mfderiv 𝓘(ℝ, Z) I θ y (w i y) = T.gauge k i (θ y)) (i j m : Fin n) :
    T.bracket k i j m (θ z) = T.component k θ m z (VectorField.lieBracket ℝ (w i) (w j) z) := by
  have h2 : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le h2
  have hinv : ∀ᶠ y in 𝓝 z, (mfderiv 𝓘(ℝ, Z) I θ y).IsInvertible := by
    filter_upwards [hw, ((T.isOpen_source k).preimage hθ.continuous).mem_nhds hz] with y hy hyk
    let b := (T.isLocalFrameOn_gauge k).toBasisAt hyk
    let A : Z →L[ℝ] E := mfderiv 𝓘(ℝ, Z) I θ y
    have h3 : Function.Surjective A := fun v =>
      ⟨∑ i, b.repr v i • w i y, (map_sum _ _ _).trans ((Finset.sum_congr rfl fun i _ =>
        (map_smul _ _ _).trans (congrArg (b.repr v i • ·) ((hy i).trans
          ((T.isLocalFrameOn_gauge k).toBasisAt_coe hyk i).symm))).trans (b.sum_repr v))⟩
    have h4 : Module.finrank ℝ Z = Module.finrank ℝ E :=
      hZ.trans ((Module.finrank_eq_card_basis b).trans (Fintype.card_fin n)).symm
    exact ⟨(LinearEquiv.ofBijective A.toLinearMap
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap) h4).2 h3,
        h3⟩).toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ => rfl⟩
  have hE (X Y : (x : Z) → TangentSpace 𝓘(ℝ, Z) x) :
      VectorField.mlieBracket 𝓘(ℝ, Z) X Y = VectorField.lieBracket ℝ X Y := by
    rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
    exact VectorField.lieBracketWithin_univ
  have h3 (i) : VectorField.mpullback 𝓘(ℝ, Z) I θ (T.gauge k i) =ᶠ[𝓝 z] w i := by
    filter_upwards [hw, hinv] with y hy hy'
    exact hy'.inverse_apply_eq.2 (hy i).symm
  have h4 (i) := ((T.isLocalFrameOn_gauge k).contMDiffAt (T.isOpen_source k) hz
    i).mdifferentiableAt (by simp)
  have h5 := (VectorField.mpullback_mlieBracket (h4 i) (h4 j) (hθ z) h2).trans
    (((h3 i).mlieBracket_vectorField_eq (h3 j)).trans (congrFun (hE (w i) (w j)) z))
  rw [← h5]
  exact congrArg ((T.isLocalFrameOn_gauge k).coeff m (θ z))
    (hinv.self_of_nhds.self_apply_inverse _).symm

variable {Λ : Type*} {D : Subalgebra ℝ≥0 (Λ → ℝ≥0)} {m : ℕ} {k : Λ → T.Index} {θ : Λ → Z → M}
  {z : Λ → Z}

/-- **The frames of gauges along local diffeomorphisms.** -/
theorem exists_hasPointBounds (hZ : Module.finrank ℝ Z = n)
    (hθ : ∀ l, ContMDiff 𝓘(ℝ, Z) I ∞ (θ l)) (hz : ∀ l, θ l (z l) ∈ T.source (k l))
    (hc : ∀ i, HasPointBounds D (m + 1) (fun l => T.component (k l) (θ l) i) z) {K : Λ → ℝ≥0}
    (hK : K ∈ D) (h : ∀ l v, ‖v‖ ≤ K l * ‖fun i => T.component (k l) (θ l) i (z l) v‖) :
    ∃ w : Fin n → Λ → Z → Z, (∀ i, HasPointBounds D (m + 1) (w i) z) ∧
      (∀ l, ∀ᶠ y in 𝓝 (z l), ∀ i, mfderiv 𝓘(ℝ, Z) I (θ l) y (w i l y) =
        T.gauge (k l) i (θ l y)) ∧
      ∀ i a b, HasPointBounds D m (fun l y => T.leviCivita (k l) i a b (θ l y)) z := by
  let Φ (l : Λ) (y : Z) : Z →L[ℝ] Fin n → ℝ :=
    ContinuousLinearMap.pi fun i => T.component (k l) (θ l) i y
  have hΦ : HasPointBounds D (m + 1) Φ z := by
    refine (HasPointBounds.sum (s := Finset.univ) fun i _ => (hc i).clm
      (ContinuousLinearMap.compL ℝ Z ℝ (Fin n → ℝ) (ContinuousLinearMap.single ℝ (fun _ => ℝ) i))
        ).congr fun l => .of_forall fun y => ?_
    ext v j
    simp [Φ, Pi.single_apply]
  have he (l) : ∃ e : Z ≃L[ℝ] (Fin n → ℝ), Φ l (z l) = e ∧
      ‖(e.symm : (Fin n → ℝ) →L[ℝ] Z)‖₊ ≤ K l := by
    have h1 : Function.Injective (Φ l (z l)).toLinearMap :=
      (injective_iff_map_eq_zero _).2 fun v hv => norm_le_zero_iff.1 ((h l v).trans_eq (by
        rw [show (fun i => T.component (k l) (θ l) i (z l) v) = 0 from hv, norm_zero, mul_zero]))
    let e := (LinearEquiv.ofInjectiveOfFinrankEq _ h1 (by simpa using hZ)).toContinuousLinearEquiv
    have he (v) : e v = Φ l (z l) v := rfl
    refine ⟨e, rfl, ContinuousLinearMap.opNorm_le_bound _ (K l).2 fun x => ?_⟩
    have h2 := h l (e.symm x)
    rwa [show (fun i => T.component (k l) (θ l) i (z l) (e.symm x)) = x from
      e.apply_symm_apply x] at h2
  choose e he using he
  have hw (i : Fin n) := ((hΦ.inverse e (fun l => (he l).1) hK fun l => (he l).2).clm
    (ContinuousLinearMap.apply ℝ Z (Pi.single i 1 : Fin n → ℝ)))
  have hw' (l) : ∀ᶠ y in 𝓝 (z l), ∀ i, mfderiv 𝓘(ℝ, Z) I (θ l) y
      ((Φ l y).inverse (Pi.single i 1)) = T.gauge (k l) i (θ l y) := by
    have h1 : ∀ᶠ y in 𝓝 (z l), (Φ l y).IsInvertible :=
      (hΦ.contDiffAt l).continuousAt.eventually_mem ((he l).1 ▸ (e l).nhds)
    filter_upwards [h1, ((T.isOpen_source (k l)).preimage (hθ l).continuous).mem_nhds (hz l)]
      with y hy hyk i
    have h2 := (T.isLocalFrameOn_gauge (k l)).coeff_sum_eq
      (fun _ => (mfderiv 𝓘(ℝ, Z) I (θ l) y ((Φ l y).inverse (Pi.single i 1)) : E)) hyk
    have h3 := hy.self_apply_inverse (Pi.single i 1)
    refine h2.trans ((Finset.sum_congr rfl fun j _ => congrArg (· • T.gauge (k l) j (θ l y))
      (congrFun h3 j)).trans ?_)
    simp [Pi.single_apply]
  have hb (i a b) : HasPointBounds D m (fun l y => T.bracket (k l) i a b (θ l y)) z := by
    have h1 (i) := (hw i).mono (Nat.le_succ m)
    refine (((hc b).mono (Nat.le_succ m)).clm_apply (((hw a).fderiv.clm_apply (h1 i)).sub
      ((hw i).fderiv.clm_apply (h1 a)))).congr fun l => ?_
    filter_upwards [(hw' l).eventually_nhds, ((T.isOpen_source (k l)).preimage
      (hθ l).continuous).mem_nhds (hz l)] with y hy hyk
    exact T.bracket_comp hZ (hθ l) hyk hy i a b
  refine ⟨_, hw, hw', fun i a b => ?_⟩
  refine (((hb i a b).sub (hb a b i)).add (hb b i a)).mul (.const' 2⁻¹)
    |>.congr fun l => .of_forall fun y => ?_
  exact div_eq_mul_inv _ _

end FurtherProofs.InstantonKnot.MetricFrame
