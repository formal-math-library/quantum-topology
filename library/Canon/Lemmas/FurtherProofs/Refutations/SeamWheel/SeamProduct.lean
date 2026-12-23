/-
The product of the forms of a join on a manifold.
-/
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.BoundaryFields
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.JoinSign
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.SeamCoordinates

/-!
# The product of the forms of a join on a manifold

The product of the boundary fields and the edges of a join of three vertices and three boundary
fields is, in coordinates near the seam, the product of the forms of the edges in the half space.
Elsewhere it vanishes.

## Main results

* `FurtherProofs.SeamWheel.IsSeam.wedgeValue_near`: **the product near the seam.**
* `FurtherProofs.SeamWheel.IsSeam.wedgeValue_far`: it vanishes elsewhere.
-/

open BVBFV Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.SeamWheel

variable {Q : PolarisedManifold 3} {G : GaugeData 3 Q.M Q.N} {s t : Q.N} {c c' : ℝ}
  {a b : Q.M → E₄} {v : ConfigurationVector 3 3 3}

theorem contDiff_fieldMap : ContDiff ℝ ∞ fieldMap := contDiff_pi.2 fun k => by
  fin_cases k
  · exact contDiff_boxPlateau (c := ![0, 10 * ((2 : Fin 3) : ℕ), 0, 0]) (a := fun _ => 1)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin (3 + 1))).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin (3 + 1))).contDiff

/-- **The last boundary field in model coordinates.** -/
theorem IsSeam.straightValue_field (h : IsSeam Q G s t c c' a b)
    (hv : v ∈ straightInterior Q (fun _ : Fin 3 => Q.incl s) fun _ : Fin 3 => t)
    (hn : IsNear Q s t a b v) {ε : ℝ} {δ : (y : Q.N) → TangentSpace (𝓡 3) y [⋀^Fin 3]→L[ℝ] ℝ}
    (hδ : ∀ y, δ y = ε • coordinateDet (V := EuclideanSpace ℝ (Fin 3))
      (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) (fun z => fieldMap (b (Q.incl z))) y)) :
    straightValue Q (fun _ : Fin 3 => Q.incl s) (fun _ => t) G v (PointFactor.boundary 2 3 δ) =
      ε • (coordinateDet ((fderiv ℝ fieldMap (configurationPosition (Sum.inr 2)
        (modelPoint Q s t c c' v))).comp (configurationPosition
          (Sum.inr 2)))).compContinuousLinearMap (scaling c c') := by
  have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) (fun z => fieldMap (b (Q.incl z)))
      (straightBoundary Q (fun _ => t) v 2) :=
    (contDiff_fieldMap.contMDiff.comp (h.right.contMDiff.comp Q.smooth_incl)).mdifferentiableAt
      (by simp)
  obtain ⟨L, hL, hLw⟩ : ∃ L : ConfigurationVector 3 3 3 →L[ℝ] (Fin 3 → ℝ),
      HasFDerivAt (fun w => fieldMap (b (pointAt Q s t w (Sum.inr 2)))) L v ∧
        ∀ w, L w = mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) (fun z => fieldMap (b (Q.incl z)))
          (straightBoundary Q (fun _ => t) v 2)
            ((straightTangent Q (fun _ => Q.incl s) (fun _ => t) v w).2 2) :=
    ⟨_, hasMFDerivAt_iff_hasFDerivAt.1 (h1.hasMFDerivAt.comp v
      (hasMFDerivAt_straightBoundary hv.1.1 2)), fun _ => rfl⟩
  have h3 := ((contDiff_fieldMap.differentiable (by simp) (configurationPosition (Sum.inr 2)
    (modelPoint Q s t c c' v))).hasFDerivAt.comp v
      (((configurationPosition (Sum.inr 2)).hasFDerivAt (x := modelPoint Q s t c c' v)).comp v
        hasFDerivAt_modelPoint)).congr_of_eventuallyEq
          ((h.eventually_inr hv (hn.2 2)).mono fun w hw => congrArg fieldMap hw)
  have h4 := hL.unique h3
  rw [← straightValue_eq h.incl_eq hv.1.1]
  refine ContinuousAlternatingMap.ext fun (w : Fin 3 → ConfigurationVector 3 3 3) => ?_
  show δ (straightBoundary Q (fun _ => t) v 2)
    (fun i => (straightTangent Q (fun _ => Q.incl s) (fun _ => t) v (w i)).2 2) = _
  rw [hδ]
  refine congrArg (ε * ·) ?_
  refine congrArg (AngularForm.detForm (Pi.basisFun ℝ (Fin 3))) (funext fun j => ?_)
  exact (hLw (w j)).symm.trans (DFunLike.congr_fun h4 (w j))

/-- The determinant of the scaling. -/
theorem det_scaling_pos (hc : 0 < c) (hc' : 0 < c') :
    0 < LinearMap.det (scaling c c').toLinearMap := by
  have h : (scaling c c').toLinearMap = LinearMap.prodMap (c • LinearMap.id) (c' • LinearMap.id) :=
    rfl
  rw [h, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul, LinearMap.det_id,
    LinearMap.det_id, mul_one, mul_one]
  positivity

/-- **The product of the factors of a join in model coordinates.** -/
theorem IsSeam.wedgeValue_near (h : IsSeam Q G s t c c' a b)
    (hv : v ∈ straightInterior Q (fun _ : Fin 3 => Q.incl s) fun _ : Fin 3 => t)
    (hn : IsNear Q s t a b v) {T : Fin 3 × Fin 2 ≃ Fin 3 ⊕ Fin 3} (hT : ∀ s, T s ≠ Sum.inl s.1)
    {α₀ α₁ : sideForms 3 Q.N G.aPart 0} {δ : sideForms 3 Q.N G.aPart 3} {ε : ℝ}
    (h0 : ∀ y v, α₀.1 y v = slopeBox 0 (b (Q.incl y)))
    (h1 : ∀ y v, α₁.1 y v = slopeBox 1 (b (Q.incl y)))
    (hδ : ∀ y, δ.1 y = ε • coordinateDet (V := EuclideanSpace ℝ (Fin 3))
      (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) (fun z => fieldMap (b (Q.incl z))) y)) :
    wedgeValue (straightList (fun _ => Q.incl s) (fun _ => t) G
        (joinFactors (tripleForms α₀ α₁ δ) T) v) (configurationBasis 3 3 3) =
      ε * LinearMap.det (scaling c c').toLinearMap *
        (slopeBox 0 (horizontalLift 3 ((modelPoint Q s t c c' v).2 0)) *
          slopeBox 1 (horizontalLift 3 ((modelPoint Q s t c c' v).2 1)) *
            wedgeValue (joinForms (modelPoint Q s t c c' v) T) (configurationBasis 3 3 3)) := by
  set P := modelPoint Q s t c c' v
  have e0 : straightValue Q (fun _ : Fin 3 => Q.incl s) (fun _ => t) G v
      (PointFactor.boundary 0 0 α₀.1) ![] = slopeBox 0 (horizontalLift 3 (P.2 0)) := by
    rw [← straightValue_eq h.incl_eq hv.1.1]
    refine (h0 _ _).trans (congrArg _ ?_)
    exact (position_modelPoint_inr h.right hv.1.1 (hn.2 0)).trans (configurationPosition_inr 0 P)
  have e1 : straightValue Q (fun _ : Fin 3 => Q.incl s) (fun _ => t) G v
      (PointFactor.boundary 1 0 α₁.1) ![] = slopeBox 1 (horizontalLift 3 (P.2 1)) := by
    rw [← straightValue_eq h.incl_eq hv.1.1]
    refine (h1 _ _).trans (congrArg _ ?_)
    exact (position_modelPoint_inr h.right hv.1.1 (hn.2 1)).trans (configurationPosition_inr 1 P)
  have e2 := h.straightValue_field hv hn hδ
  have e3 : edgeList.map (fun s' => (⟨3, straightValue Q (fun _ : Fin 3 => Q.incl s) (fun _ => t)
      G v (PointFactor.edge (Sum.inl s'.1) (T s'))⟩ : HomForm (ConfigurationVector 3 3 3))) =
        edgeList.map fun s => ⟨3, (∑ i, edgeForm P s.1 (T s) i).compContinuousLinearMap
          (scaling c c')⟩ :=
    List.map_congr_left fun s' _ => congrArg (Sigma.mk 3)
      (h.straightValue_edge hv hn (hT s').symm)
  have e4 : straightList (fun _ => Q.incl s) (fun _ => t) G
      (joinFactors (tripleForms α₀ α₁ δ) T) v =
      ⟨0, straightValue Q (fun _ : Fin 3 => Q.incl s) (fun _ => t) G v
        (PointFactor.boundary 0 0 α₀.1)⟩ ::
      ⟨0, straightValue Q (fun _ : Fin 3 => Q.incl s) (fun _ => t) G v
        (PointFactor.boundary 1 0 α₁.1)⟩ ::
      ⟨3, straightValue Q (fun _ : Fin 3 => Q.incl s) (fun _ => t) G v
        (PointFactor.boundary 2 3 δ.1)⟩ ::
      edgeList.map (fun s' => ⟨3, straightValue Q (fun _ : Fin 3 => Q.incl s) (fun _ => t) G v
        (PointFactor.edge (Sum.inl s'.1) (T s'))⟩) := rfl
  set X := coordinateDet ((fderiv ℝ fieldMap (configurationPosition (Sum.inr 2) P)).comp
    (configurationPosition (Sum.inr 2) : ConfigurationVector 3 3 3 →L[ℝ] E₄))
  set E := edgeList.map fun s => (⟨3, (∑ i, edgeForm P s.1 (T s) i).compContinuousLinearMap
    (scaling c c')⟩ : HomForm (ConfigurationVector 3 3 3))
  have e5 : ∀ w : Fin 21 → ConfigurationVector 3 3 3,
      wedgeValue (⟨3, ε • X.compContinuousLinearMap (scaling c c')⟩ :: E) w =
        ε * wedgeValue (joinForms P T) (scaling c c' ∘ w) := fun w => by
    refine (wedgeValue_smul [] E ε (X.compContinuousLinearMap (scaling c c')) w).trans
      (congrArg (ε * ·) ?_)
    rw [← wedgeValue_map_comp]
    refine congrArg (wedgeValue · w) ?_
    rw [joinForms, List.map_cons, List.map_map]
    rfl
  obtain ⟨Ω, hΩ⟩ := exists_alternatingMap_eq_wedgeValue (joinForms P T) 21
  have e6 : wedgeValue (joinForms P T) (scaling c c' ∘ configurationBasis 3 3 3) =
      LinearMap.det (scaling c c').toLinearMap *
        wedgeValue (joinForms P T) (configurationBasis 3 3 3) := by
    rw [← hΩ, ← hΩ]
    exact Manifold.alternatingMap_apply_comp_basis (configurationBasis 3 3 3) Ω
      (scaling c c').toLinearMap
  refine (congrArg (wedgeValue · (configurationBasis 3 3 3)) e4).trans
    ((wedgeValue_cons_scalar _ _ _).trans ((congrArg₂ (· * ·) e0 ((wedgeValue_cons_scalar _ _
      _).trans (congrArg₂ (· * ·) e1 ((congrArg₂ (fun C l => wedgeValue ((⟨3, C⟩ :
        HomForm (ConfigurationVector 3 3 3)) :: l) (configurationBasis 3 3 3)) e2 e3).trans
          ((e5 _).trans (congrArg (ε * ·) e6)))))).trans ?_))
  ring

/-- **The product of the factors of a join vanishes** unless all points are near. -/
theorem IsSeam.wedgeValue_far (h : IsSeam Q G s t c c' a b) {q : Fin 3 → ℕ}
    {α : ∀ i, sideForms 3 Q.N G.aPart (q i)}
    (hα : ∀ i y, 1000 ≤ ‖b (Q.incl y)‖ → (α i).1 y = 0)
    {T : Fin 3 × Fin 2 ≃ Fin 3 ⊕ Fin 3} (hT : ∀ s, T s ≠ Sum.inl s.1) {x : Fin 3 → Q.M}
    {y : Fin 3 → Q.N} (hxy : Function.Injective (configurationPoint Q.incl x y))
    (hn : ¬((∀ u, ‖a (x u)‖ < 1000) ∧ ∀ j, ‖b (Q.incl (y j))‖ < 1000)) {N : ℕ}
    (w : Fin N → ConfigurationVector 3 3 3) : wedgeValue ((joinFactors α T).map fun j =>
      (⟨j.degree, j.value G x y⟩ : HomForm (ConfigurationVector 3 3 3))) w = 0 := by
  rcases not_and_or.1 hn with h' | h'
  · push Not at h'
    obtain ⟨u, hu⟩ := h'
    refine wedgeValue_eq_zero_of_mem (q := 3) (List.mem_map.2 ⟨PointFactor.edge (Sum.inl u)
      (T (u, 0)), List.mem_append_right _ (List.mem_map.2
        ⟨(u, 0), (by decide : ∀ s, s ∈ edgeList) (u, 0), rfl⟩), ?_⟩) w
    refine congrArg (Sigma.mk 3) (ContinuousAlternatingMap.ext fun e => ?_)
    have h0 := h.eta_eq_zero (x := (configurationPoint Q.incl x y (Sum.inl u),
      configurationPoint Q.incl x y (T (u, 0)))) (hxy.ne (hT (u, 0)).symm) hu
    rw [← h.incl_eq] at h0
    exact DFunLike.congr_fun h0 _
  · push Not at h'
    obtain ⟨j, hj⟩ := h'
    refine wedgeValue_eq_zero_of_mem (q := q j) (List.mem_map.2 ⟨PointFactor.boundary j (q j)
      (α j).1, List.mem_append_left _ (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩), ?_⟩) w
    refine congrArg (Sigma.mk (q j)) (ContinuousAlternatingMap.ext fun e => ?_)
    exact DFunLike.congr_fun (hα j _ hj) _

end FurtherProofs.SeamWheel

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
