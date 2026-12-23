/-
The isotropy of an orbifold acts on functions and one-forms.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PointCoordinates
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FormAlgebra
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TwistedPoint
import Canon.Lemmas.FurtherProofs.Orbifold.Isotropy
import Canon.Lemmas.FurtherProofs.Orbifold.Singular

/-!
# The functions and one-forms at a singular point

At a singular point of an orbifold some move which keeps the point turns the frame.  So it acts on
the one-forms there.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.exists_turn_carry_ne`: the move.
* `FurtherProofs.Orbifold.MetricFrame.isTwistedAt_formAlgebra`: functions and one-forms.
-/

open scoped Manifold Quaternion Topology
open Set Filter Manifold

namespace FurtherProofs.Orbifold.MetricFrame

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {x : X}

/-- **At a singular point** some move which keeps the point turns the frame. -/
theorem exists_turn_carry_ne {n : ℕ} (T : MetricFrame I X n) (hx : x ∈ singularSet I X)
    {k : T.cover.Index} (hk : lift x ∈ T.cover.source k) :
    ∃ m : Move I X, lift x ∈ (move m).source ∧ move m (lift x) = lift x ∧
      T.cover.turn (T.carry m k) (lift x) ≠ T.cover.turn k (lift x) := by
  set y : Cover I X := lift x
  by_contra! h
  obtain ⟨W, s, hyW, -, hW, hs⟩ := exists_isUniformized_centred (univ_mem (f := 𝓝 y))
  obtain ⟨φ, -, hφ, hφ'⟩ := T.cover.exists_pointCoordinates hk
  have hf := contMDiffAt_average (T := T) (k := k) hW hyW hs hφ
  have hf' := mfderiv_average hk hW hyW hs hφ.self_of_nhds hφ'
  have hmove := average_move hk hW hyW hs (hφ.mono fun _ h => h.continuousAt)
  set f := T.average k y s φ
  have h1 (m : Move I X) (hm : m ∈ s) (v : EuclideanSpace ℝ (Fin n)) :
      T.isotropy k y m v = v := by
    have h2 : T.cover.change k (T.carry m k) y = 1 := by
      rw [InstantonKnot.MetricFrame.change, h m (hW.subset_source hm hyW) (hs m hm)]
      exact T.cover.turn_mul_transpose k y
    refine PiLp.ext fun i => ?_
    simp [isotropy, InstantonKnot.rotateForm_apply, h2, Matrix.one_apply]
  -- the averaged coordinates are injective near the point
  let D : E →L[ℝ] EuclideanSpace ℝ (Fin n) := mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f y
  let b : Module.Basis (Fin n) ℝ E := (T.cover.isLocalFrameOn_gauge k).toBasisAt hk
  let L : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    b.equiv (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (Equiv.refl _)
  have hD : (D : E →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = L := b.ext fun i => by
    refine (congrArg D ((T.cover.isLocalFrameOn_gauge k).toBasisAt_coe hk i)).trans
      ((hf' i).trans ?_)
    simp [L]
    rfl
  obtain ⟨Φ, hyΦ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint hf (show Function.Bijective D by
      rw [show ⇑D = L from congrArg DFunLike.coe hD]
      exact L.bijective)
  have h2 : ∀ᶠ u in 𝓝 y, ∀ m ∈ s, move m u = u := by
    filter_upwards [hmove, Φ.open_source.mem_nhds hyΦ, (eventually_all_finset s).2 fun m hm =>
      (hW.tendsto_move hyW hs hm).eventually (Φ.open_source.mem_nhds hyΦ)] with u hu hu' hu'' m hm
    refine Φ.injOn (hu'' m hm) hu' ?_
    exact (hΦ (hu'' m hm)).symm.trans ((hu m hm).trans ((h1 m hm _).trans (hΦ hu')))
  refine hx _ (inter_mem h2 (hW.isOpen.mem_nhds hyW)) fun u hu v hv huv => ?_
  obtain ⟨m, hm, rfl⟩ := hW.surjOn hu.2 ⟨hv.2, huv.symm⟩
  exact (hu.1 m hm).symm

/-- **The functions and one-forms** are twisted at the singular points. -/
theorem isTwistedAt_formAlgebra (T : MetricFrame I X 3) (hx : x ∈ singularSet I X) :
    T.formAlgebra.IsTwistedAt x := by
  obtain ⟨m, hm, hmx, h⟩ := T.exists_turn_carry_ne hx (T.cover.mem_source_index (lift x))
  obtain ⟨v, hv⟩ : ∃ v, T.formAlgebra.cover.turn (T.carry m (T.cover.index (lift x))) (lift x) v ≠
      T.formAlgebra.cover.turn (T.cover.index (lift x)) (lift x) v := by
    by_contra! h1
    have h2 (v : ℍ[ℝ]) := (T.turn_formAlgebra _ _ v).symm.trans ((h1 v).trans
      (T.turn_formAlgebra _ _ v))
    have h3 := h2 ⟨0, 1, 0, 0⟩
    have h4 := h2 ⟨0, 0, 1, 0⟩
    have h5 := h2 ⟨0, 0, 0, 1⟩
    simp only [mul_zero, mul_one, add_zero, zero_add] at h3 h4 h5
    refine h (Matrix.ext fun i j => ?_)
    fin_cases j <;> fin_cases i
    exacts [congrArg (·.imI) h3, congrArg (·.imJ) h3, congrArg (·.imK) h3, congrArg (·.imI) h4,
      congrArg (·.imJ) h4, congrArg (·.imK) h4, congrArg (·.imI) h5, congrArg (·.imJ) h5,
      congrArg (·.imK) h5]
  exact MetricBundle.isTwistedAt_of_turn_ne _ hm hmx (T.cover.mem_source_index _) hv

end FurtherProofs.Orbifold.MetricFrame
