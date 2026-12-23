import Canon.Lemmas.NegativeDefiniteFilling.LoopSurgery.Positivity
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.LoopSurgery.PositivePath

/-!
# Structures read in a positive frame

Let `A` be a positive continuous frame of a four-manifold along a map, with vectors of
`ℝ³ × ℝ` as coordinates.  A continuous complex structure read in it is a continuous field of
endomorphisms of `ℝ³ × ℝ`, which is positive exactly when the structure induces the orientation.
Of a positive structure `M` the vectors `x` of `ℝ³` with a positive upright part of `M (x, 0)` are
the ones that make `(x, q, M q)` positive for `q` in the complex line of `ℝ³`; the vector
`upright M` is one of them.

## Main definitions

* `FloerAnalysis.IsTubeReading oX b A`: `A` is such a frame along `b`.
* `FloerAnalysis.tubeRead A J`, `FloerAnalysis.tubeWrite A M`: the passage between structures.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.IsTubeReading.continuousWithinAt_inverse`: coordinates
  are continuous.
* `FurtherProofs.DInvariant.FloerAnalysis.IsTubeReading.isPositiveTubeMap_iff`: positivity and
  orientation.
* `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.snd_apply_upright_pos`: the upright part at
  `upright M`. -/

open Set Filter Function Module

open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

namespace LoopSurgery

open _root_.FloerAnalysis.LoopSurgery

@[reducible] private def E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The quadruples `(x, 0), (p, a), (q, 0), (y, 0)` in coordinates. -/
theorem tubeBasis_det_slice (x q y p : E3) (a : ℝ) :
    tubeBasis.det ![(x, (0 : ℝ)), (p, a), (q, 0), (y, 0)] =
      a * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![x, q, y] := by
  rw [Basis.det_apply, Basis.det_apply, Matrix.det_succ_row _ 3]
  simp [Basis.toMatrix_apply, tubeBasis_repr, Fin.sum_univ_four, Matrix.det_fin_three,
    Fin.succAbove]
  left
  ring

variable {M : TubeVector →L[ℝ] TubeVector}

/-- The image of `upright M` has a positive upright part. -/
theorem snd_apply_upright_pos (hsq : ∀ v, M (M v) = -v) : 0 < (M (upright M, 0)).2 := by
  have h := congrArg Prod.snd (hsq (0, 1))
  have e : M (0, 1) = (M (0, 1)).2 • ((0 : E3), (1 : ℝ)) - (upright M, 0) :=
    Prod.ext (by simp [upright]) (by simp)
  rw [e, map_sub, map_smul] at h
  simp only [Prod.snd_sub, Prod.smul_snd, Prod.snd_neg, smul_eq_mul] at h
  nlinarith [mul_self_nonneg (M (0, 1)).2]

/-- A vector of the slice whose image lies in the slice. -/
theorem exists_slice_complexLine (M : TubeVector →L[ℝ] TubeVector) :
    ∃ q : E3, q ≠ 0 ∧ (M (q, 0)).2 = 0 := by
  let φ : E3 →ₗ[ℝ] ℝ :=
    (LinearMap.snd ℝ E3 ℝ).comp (M.toLinearMap.comp (LinearMap.inl ℝ E3 ℝ))
  have h := φ.finrank_range_add_finrank_ker
  have hr : finrank ℝ (LinearMap.range φ) ≤ 1 :=
    (Submodule.finrank_le _).trans_eq (finrank_self ℝ)
  have hk : 0 < finrank ℝ (LinearMap.ker φ) := by
    rw [finrank_euclideanSpace_fin] at h
    omega
  obtain ⟨⟨q, hq⟩, hq0⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hk
  exact ⟨q, fun h0 => hq0 (Subtype.ext h0), hq⟩

/-- A vector with upright part of the image not zero and a vector of the complex line of the
slice give, with the image of the latter, independent vectors. -/
theorem linearIndependent_slice (hsq : ∀ v, M (M v) = -v) {x q : E3} (hx : (M (x, 0)).2 ≠ 0)
    (hq : q ≠ 0) (hq2 : (M (q, 0)).2 = 0) :
    LinearIndependent ℝ ![x, q, (M (q, 0)).1] := by
  have hMq : M (q, 0) = ((M (q, 0)).1, (0 : ℝ)) := Prod.ext rfl hq2
  have hMy : M ((M (q, 0)).1, 0) = (-q, 0) := by
    rw [← hMq, hsq]
    simp
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  simp only [Fin.sum_univ_three, Matrix.cons_val] at hg
  have h : g 0 • M (x, 0) + g 1 • M (q, 0) + g 2 • M ((M (q, 0)).1, 0) = 0 := by
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    refine (congrArg M (Prod.ext ?_ ?_ : _ = (0 : TubeVector))).trans (map_zero M)
    · simpa using hg
    · simp
  rw [hMy, hMq] at h
  have h0 : g 0 = 0 := by
    have h2 := congrArg Prod.snd h
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero, Prod.snd_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_right hx
  have h1 := congrArg Prod.fst h
  simp only [h0, zero_smul, zero_add, Prod.fst_add, Prod.smul_fst, Prod.fst_zero] at h1
  rw [h0, zero_smul, zero_add] at hg
  have hz : (g 1 * g 1 + g 2 * g 2) • q = 0 := by
    linear_combination (norm := module) g 1 • hg - g 2 • h1
  obtain ⟨h3, h4⟩ :=
    mul_self_add_mul_self_eq_zero.1 ((smul_eq_zero.1 hz).resolve_right hq)
  intro i
  fin_cases i <;> assumption

end LoopSurgery

open LoopSurgery

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]

/-- The endomorphisms `A` read vectors of `ℝ³ × ℝ` as tangent vectors along `b`: they are
bijective, continuous and positive. -/
structure IsTubeReading (oX : Manifold.Orientation (𝓡∂ 4) X) {Z : Type*} [TopologicalSpace Z]
    (b : Z → X) (A : ∀ z, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (b z)) : Prop where
  continuous : Continuous fun p : Z × TubeVector =>
    (⟨b p.1, A p.1 p.2⟩ : TangentBundle (𝓡∂ 4) X)
  bijective : ∀ z, Bijective (A z)
  positive : ∀ z (B : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) (b z))),
    (∀ i, B i = A z (tubeBasis i)) →
      (B.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oX.toFun (b z)

/-- A structure read in a frame. -/
def tubeRead {x : X} (A : TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) x)
    (J : TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x) : TubeVector →L[ℝ] TubeVector :=
  A.inverse.comp (J.comp A)

/-- The structure with given reading in a frame. -/
def tubeWrite {x : X} (A : TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) x)
    (M : TubeVector →L[ℝ] TubeVector) : TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x :=
  A.comp (M.comp A.inverse)

namespace IsTubeReading

variable {oX : Manifold.Orientation (𝓡∂ 4) X} {Z : Type*} [TopologicalSpace Z] {b : Z → X}
  {A : ∀ z, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (b z)} (h : IsTubeReading oX b A)

include h

/-- A reading seen through a continuous map. -/
theorem comp {Z' : Type*} [TopologicalSpace Z'] {g : Z' → Z} (hg : Continuous g) :
    IsTubeReading oX (fun z => b (g z)) fun z => A (g z) :=
  ⟨h.continuous.comp ((hg.comp continuous_fst).prodMk continuous_snd),
    fun z => h.bijective (g z), fun z => h.positive (g z)⟩

/-- The frame at a point as an equivalence. -/
theorem isInvertible (z : Z) : (A z).IsInvertible := by
  have : T2Space (TangentSpace (𝓡∂ 4) (b z)) :=
    inferInstanceAs (T2Space (EuclideanSpace ℝ (Fin 4)))
  exact ⟨(LinearEquiv.ofBijective (A z).toLinearMap (h.bijective z)).toContinuousLinearEquiv, rfl⟩

/-- Coordinates of the vector of a pair. -/
theorem inverse_apply (z : Z) (v : TubeVector) : (A z).inverse (A z v) = v :=
  (h.isInvertible z).inverse_apply_self v

/-- The vector of the coordinates. -/
theorem apply_inverse (z : Z) (v : TangentSpace (𝓡∂ 4) (b z)) : A z ((A z).inverse v) = v :=
  (h.isInvertible z).self_apply_inverse v

/-- The reading of a structure carried back by the frame. -/
theorem apply_tubeRead (z : Z) (J : TangentSpace (𝓡∂ 4) (b z) →L[ℝ] TangentSpace (𝓡∂ 4) (b z))
    (v : TubeVector) : A z (tubeRead (A z) J v) = J (A z v) :=
  h.apply_inverse z _

/-- The written structure on a vector of the frame. -/
theorem tubeWrite_apply (z : Z) (M : TubeVector →L[ℝ] TubeVector) (v : TubeVector) :
    tubeWrite (A z) M (A z v) = A z (M v) := by
  show A z (M ((A z).inverse (A z v))) = _
  rw [h.inverse_apply]

/-- Reading what was written. -/
theorem tubeRead_tubeWrite (z : Z) (M : TubeVector →L[ℝ] TubeVector) :
    tubeRead (A z) (tubeWrite (A z) M) = M :=
  ContinuousLinearMap.ext fun v => (h.bijective z).1 <| by
    rw [h.apply_tubeRead, h.tubeWrite_apply]

/-- Writing what was read. -/
theorem tubeWrite_tubeRead (z : Z)
    (J : TangentSpace (𝓡∂ 4) (b z) →L[ℝ] TangentSpace (𝓡∂ 4) (b z)) :
    tubeWrite (A z) (tubeRead (A z) J) = J :=
  ContinuousLinearMap.ext fun v => by
    show A z (tubeRead (A z) J ((A z).inverse v)) = J v
    rw [h.apply_tubeRead, h.apply_inverse]

/-- A complex structure is read as one. -/
theorem tubeRead_sq (z : Z) {J : TangentSpace (𝓡∂ 4) (b z) →L[ℝ] TangentSpace (𝓡∂ 4) (b z)}
    (hJ : ∀ v, J (J v) = -v) (v : TubeVector) :
    tubeRead (A z) J (tubeRead (A z) J v) = -v :=
  (h.bijective z).1 <| by rw [h.apply_tubeRead, h.apply_tubeRead, hJ, map_neg]

/-- A complex structure is written as one. -/
theorem tubeWrite_sq (z : Z) {M : TubeVector →L[ℝ] TubeVector} (hM : ∀ v, M (M v) = -v)
    (v : TangentSpace (𝓡∂ 4) (b z)) : tubeWrite (A z) M (tubeWrite (A z) M v) = -v := by
  rw [← h.apply_inverse z v, h.tubeWrite_apply, h.tubeWrite_apply, hM, map_neg]

/-- **Coordinates are continuous.** -/
theorem continuousWithinAt_inverse {u : ∀ z, TangentSpace (𝓡∂ 4) (b z)} {s : Set Z} {z₀ : Z}
    (hu : ContinuousWithinAt (fun z => (⟨b z, u z⟩ : TangentBundle (𝓡∂ 4) X)) s z₀) :
    ContinuousWithinAt (fun z => (A z).inverse (u z)) s z₀ := by
  have hb : Continuous b :=
    (FiberBundle.continuous_proj _ _).comp
      (h.continuous.comp (continuous_id.prodMk continuous_const) :
        Continuous fun z => (⟨b z, A z 0⟩ : TangentBundle (𝓡∂ 4) X))
  let C : Z → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := fun z =>
    tangentCoordChange (𝓡∂ 4) (b z) (b z₀) (b z)
  let L : Z → TubeVector →L[ℝ] EuclideanSpace ℝ (Fin 4) := fun z =>
    (C z).comp (A z : TubeVector →L[ℝ] EuclideanSpace ℝ (Fin 4))
  have hL : ContinuousAt L z₀ := continuousAt_clm_apply.2 fun v =>
    ((FiberBundle.continuousAt_totalSpace _ _).1
      (h.continuous.comp (continuous_id.prodMk (continuous_const (y := v)))).continuousAt).2
  have hread : ContinuousWithinAt (fun z => C z (u z)) s z₀ :=
    ((FiberBundle.continuousWithinAt_totalSpace _ _).1 hu).2
  let A₀ : TubeVector →L[ℝ] EuclideanSpace ℝ (Fin 4) := A z₀
  let f₀ : TubeVector →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) := A₀
  let e : TubeVector ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (LinearEquiv.ofBijective f₀ (h.bijective z₀)).toContinuousLinearEquiv
  have hL₀ : L z₀ = e := ContinuousLinearMap.ext fun v =>
    (tangentCoordChange_self (I := 𝓡∂ 4) (x := b z₀) (v := A₀ v) (mem_extChartAt_source _) :)
  have hinv : ContinuousAt (fun z => (L z).inverse) z₀ := by
    refine ContinuousAt.comp (g := ContinuousLinearMap.inverse) ?_ hL
    rw [hL₀]
    exact (contDiffAt_map_inverse (n := 0) e).continuousAt
  have hev : ∀ᶠ z in 𝓝 z₀, (L z).IsInvertible :=
    hL.eventually (ContinuousLinearEquiv.isOpen.mem_nhds ⟨e, hL₀.symm⟩)
  have key : ∀ z, (L z).IsInvertible → (A z).inverse (u z) = (L z).inverse (C z (u z)) := by
    intro z hz
    conv_rhs => rw [← h.apply_inverse z (u z)]
    exact (hz.inverse_apply_self _).symm
  refine (hinv.continuousWithinAt.clm_apply hread).congr_of_eventuallyEq ?_
    (key z₀ hev.self_of_nhds)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hev] with z hz using key z hz

/-- A continuous structure is read continuously. -/
theorem continuousOn_tubeRead
    {J : ∀ z, TangentSpace (𝓡∂ 4) (b z) →L[ℝ] TangentSpace (𝓡∂ 4) (b z)} {s : Set Z}
    (hJ : ∀ v, ContinuousOn (fun z => (⟨b z, J z (A z v)⟩ : TangentBundle (𝓡∂ 4) X)) s) :
    ContinuousOn (fun z => tubeRead (A z) (J z)) s :=
  continuousOn_clm_apply.2 fun v z hz =>
    h.continuousWithinAt_inverse (u := fun z => J z (A z v)) (hJ v z hz)

/-- A continuous field of readings is written continuously. -/
theorem continuousWithinAt_tubeWrite {M : Z → TubeVector →L[ℝ] TubeVector}
    {u : ∀ z, TangentSpace (𝓡∂ 4) (b z)} {s : Set Z} {z₀ : Z}
    (hM : ContinuousWithinAt M s z₀)
    (hu : ContinuousWithinAt (fun z => (⟨b z, u z⟩ : TangentBundle (𝓡∂ 4) X)) s z₀) :
    ContinuousWithinAt
      (fun z => (⟨b z, tubeWrite (A z) (M z) (u z)⟩ : TangentBundle (𝓡∂ 4) X)) s z₀ :=
  h.continuous.continuousAt.comp_continuousWithinAt
    (f := fun z => (z, M z ((A z).inverse (u z))))
    (continuousWithinAt_id.prodMk (hM.clm_apply (h.continuousWithinAt_inverse hu)))

/-- The basis of the frame at a point. -/
theorem exists_basis (z : Z) : ∃ B : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) (b z)),
    (∀ i, B i = A z (tubeBasis i)) ∧
      ∀ v : Fin 4 → TubeVector, B.det (fun i => A z (v i)) = tubeBasis.det v := by
  refine ⟨tubeBasis.map (LinearEquiv.ofBijective (A z).toLinearMap (h.bijective z)),
    fun i => rfl, fun v => ?_⟩
  rw [Basis.det_map]
  congr 1
  funext i
  exact (LinearEquiv.ofBijective (A z).toLinearMap (h.bijective z)).symm_apply_apply (v i)

/-- **Positivity of the reading is inducing the orientation.** -/
theorem isPositiveTubeMap_iff (z : Z)
    {J : TangentSpace (𝓡∂ 4) (b z) →L[ℝ] TangentSpace (𝓡∂ 4) (b z)} (hJ : ∀ v, J (J v) = -v) :
    IsPositiveTubeMap (tubeRead (A z) J) ↔ InducesOrientationAt oX (b z) J := by
  have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 4) (b z)) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)))
  obtain ⟨B, hB, hdet⟩ := h.exists_basis z
  obtain ⟨c, hc1, hc3⟩ := exists_quadruple_basis
    (J := (J : TangentSpace (𝓡∂ 4) (b z) →ₗ[ℝ] _)) finrank_euclideanSpace_fin hJ
  have hpos := h.positive z B hB
  rw [inducesOrientationAt_iff hJ c hc1 hc3, ← hpos, eq_comm,
    Basis.orientation_eq_iff_det_pos, Basis.det_reindex]
  have hquad : ∀ v w, tubeBasis.det ![v, tubeRead (A z) J v, w, tubeRead (A z) J w] =
      B.det c * c.det ![A z v, J (A z v), A z w, J (A z w)] := fun v w => by
    have e1 : B.det c * c.det ![A z v, J (A z v), A z w, J (A z w)] =
        B.det ![A z v, J (A z v), A z w, J (A z w)] := by
      conv_rhs => rw [AlternatingMap.eq_smul_basis_det c B.det]
      rfl
    rw [e1, ← hdet]
    congr 1
    funext i
    fin_cases i <;> simp [h.apply_tubeRead]
  have hc : ∀ v w, 0 ≤ c.det ![v, J v, w, J w] := fun v w => det_quadruple_nonneg hJ c hc1 hc3 v w
  have hne : B.det c ≠ 0 := (B.isUnit_det c).ne_zero
  have hcc : ∀ e : Fin 4 ≃ Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))),
      (c.reindex e : _ → _) ∘ e = c := fun e => funext fun i => by simp
  rw [hcc]
  refine ⟨fun hM => lt_of_le_of_ne ?_ hne.symm, fun hd v w => ?_⟩
  · have h1 := hM ((A z).inverse (c 0)) ((A z).inverse (c 2))
    rw [hquad, h.apply_inverse, h.apply_inverse,
      show (![c 0, J (c 0), c 2, J (c 2)] : Fin 4 → _) = c from funext fun i => by
        fin_cases i <;> simp [hc1, hc3], c.det_self, mul_one] at h1
    exact h1
  · rw [hquad]
    exact mul_nonneg hd.le (hc _ _)

end IsTubeReading

end FurtherProofs.DInvariant.FloerAnalysis

end
