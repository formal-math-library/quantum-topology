/-
Smooth sections of the Verlinde bundle over Teichmüller space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Quantum
import Canon.Lemmas.FurtherTheory.Faithful.FlatSections.Proofs.Exists
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Reduction
import Canon.Lemmas.FurtherTheory.Faithful.Sections.Flat

/-!
# Smooth sections of the Verlinde bundle

Over a smooth family of markings a family of holomorphic sections is smooth as soon as its values
at every point are smooth in the parameters, since the Verlinde bundle has smooth frames.  So the
flat sections of the projectivised bundle can be chosen to be smooth sections of the bundle itself,
Hitchin's operators preserve the bundle, and its rank is constant.

## Main results

* `FurtherNotions.ProjectiveFlatness.isSmoothPlaneFamily_of_mem`: smoothness from that of the values.
* `FurtherNotions.ProjectiveFlatness.finrank_verlindeFibre_eq`: the rank is constant.
* `FurtherNotions.ProjectiveFlatness.preservesVerlindeBundle`: the connection preserves the bundle.
* `FurtherNotions.ProjectiveFlatness.exists_smooth_isFlatSection`: smooth flat sections.
-/

open FlatConnection QuantumRep.SUn FurtherTheory.Faithful
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherNotions.ProjectiveFlatness

variable {g n N : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}
  (hu : Q.IsConnectionForm k u)
  (hJ : ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t m X,
    DifferentiableAt ℝ (fun τ => Q.complexStructure (c τ) (hc.1 τ) m X) t)
  (hfr : HasSmoothFrames Q k)

include hu hJ hfr

/-- A family of holomorphic sections over a smooth family of markings is smooth, with derivatives
that extend to the whole moduli space, if its values at every point are smooth. -/
theorem isSmoothPlaneFamily_of_mem {Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hΓ : IsSmoothMarkingFamily Γ) {S : ℝ × ℝ → IrrTotal Q → ℂ}
    (hS : ∀ p, ContDiff ℝ ∞ fun z => S z p)
    (hSV : ∀ z, S z ∈ Q.verlindeFibre k (Γ z.1 z.2) ((hΓ.1 z.1).1 z.2)) :
    IsSmoothPlaneFamily Q S := by
  have H := isPlaneConnection hu hJ hfr hΓ
  have key : ∀ z₀ : ℝ × ℝ, ∃ S', IsSmoothPlaneFamily Q S' ∧ S =ᶠ[𝓝 z₀] S' := fun z₀ => by
    obtain ⟨ι, _, f, x, m, hf, hfW, hm, hK⟩ := exists_generators H.contDiff H.frames
      (isCompact_closedBall z₀ 1)
    exact ⟨_, H.sum_smul ι (fun i z => ∑ j, m i j z * S z (x j)) f
      (fun i => ContDiff.sum fun j _ => (hm i j).mul (hS (x j))) hf hfW,
      Filter.eventually_of_mem (Metric.closedBall_mem_nhds z₀ one_pos) fun z hz =>
        hK z hz _ (hSV z)⟩
  refine ⟨fun q => ?_, fun z v => ?_⟩
  · obtain ⟨S', hS', he⟩ := key q.1
    exact (hS'.1 q).congr_of_eventuallyEq
      ((continuous_fst.continuousAt.eventually he).mono fun r hr => congrFun hr r.2)
  · obtain ⟨S', hS', he⟩ := key z
    obtain ⟨F, hF, hFS⟩ := hS'.2 z v
    exact ⟨F, hF, fun p => (hFS p).trans (congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ => L v)
      (Filter.EventuallyEq.fderiv_eq (he.mono fun z hz => congrFun hz p)).symm)⟩

/-- **Hitchin's operators give a connection in the Verlinde bundle**: they preserve its smooth
sections. -/
theorem preservesVerlindeBundle : Q.PreservesVerlindeBundle k u := by
  refine ⟨hu.toIsOperatorForm, fun S hS c hc t => ?_⟩
  have hΓ := isSmoothMarkingFamily_const hc
  have h := hS.2.2 _ hΓ
  have h1 : ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × IrrTotal Q => S (c q.1) q.2 :=
    h.comp (((contDiff_id.prodMk (contDiff_const (c := (0 : ℝ)))).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd)
  have h2 : ∀ p, ContDiff ℝ ∞ fun z : ℝ × ℝ => S (c z.1) p := fun p =>
    contMDiff_iff_contDiff.1 (h.comp (contMDiff_id.prodMk (contMDiff_const (c := p))))
  have h3 := isSmoothPlaneFamily_of_mem hu hJ hfr hΓ h2 fun z => hS.1 _ _
  refine sub_operator_mem_verlindeFibre hu hJ hc h1 (fun τ => hS.1 _ _) t ?_
  have h4 := h3.2 (t, 0) (1, 0)
  have e : ∀ p, fderiv ℝ (fun z : ℝ × ℝ => S (c z.1) p) (t, 0) (1, 0) =
      deriv (fun τ => S (c τ) p) t := fun p =>
    (hasDerivAt_slice₁ ((h2 p).differentiable (by simp)) t 0).deriv.symm
  simpa only [e] using h4

/-- The Verlinde spaces of all points of Teichmüller space have the same dimension. -/
theorem finrank_verlindeFibre_eq (C : TeichmullerCoordinates g N)
    {h h' : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    (hh' : IsTeichmullerPoint h') : Module.finrank ℂ (Q.verlindeFibre k h hh) =
      Module.finrank ℂ (Q.verlindeFibre k h' hh') := by
  have key : ∀ {h h'} (hh : IsTeichmullerPoint h) (hh' : IsTeichmullerPoint h'),
      Module.finrank ℂ (Q.verlindeFibre k h hh) ≤ Module.finrank ℂ (Q.verlindeFibre k h' hh') := by
    intro h h' hh hh'
    have e := finrank_verlindeFibre_le hu hJ hfr (C.isTeichmullerPoint_lift (C.coord h))
      (C.isTeichmullerPoint_lift (C.coord h'))
      (C.isSmoothMarkingCurve_line (C.coord h) (C.coord h' - C.coord h)) (by simp) (by simp)
    have hC := fun h h' (e : SameMarkedStructure h h') => complexStructure_congr Q e
    rwa [verlindeFibre_lift hC hh, verlindeFibre_lift hC hh'] at e
  exact le_antisymm (key hh hh') (key hh' hh)

/-- **Flat sections can be chosen smooth**: a smooth section of the Verlinde bundle that is
covariantly constant in the projectivised bundle passes through every non-zero vector. -/
theorem exists_smooth_isFlatSection (C : TeichmullerCoordinates g N)
    (hT : HasSmoothFlatSections Q k u) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {s : IrrTotal Q → ℂ} (hs : s ∈ Q.verlindeFibre k h hh)
    (hne : s ≠ 0) :
    ∃ S, Q.IsSmoothVerlindeSection k S ∧ Q.IsFlatSection k u S ∧ S h = s := by
  have hV : ∀ h hh, Q.verlindeFibre k (C.lift (C.coord h)) (C.isTeichmullerPoint_lift _) =
      Q.verlindeFibre k h hh := fun h hh =>
    verlindeFibre_lift (fun h h' e => complexStructure_congr Q e) hh k
  obtain ⟨T, hTc, hTh, hTs⟩ := hT _ (C.isTeichmullerPoint_lift (C.coord h)) s (by rwa [hV h hh]) hne
  have hc' : ∀ {c}, IsSmoothMarkingCurve c → IsSmoothMarkingCurve fun τ => C.lift (C.coord (c τ)) :=
    fun hc => ⟨fun _ => C.isTeichmullerPoint_lift _, fun x i j =>
      (C.contDiff_lift x i j).comp (C.contDiff_coord hc.1 hc.2)⟩
  have hmem : ∀ h hh, T (C.lift (C.coord h)) ∈ Q.verlindeFibre k h hh := fun h hh =>
    hV h hh ▸ (hTc.1 _ (C.isTeichmullerPoint_lift _)).1
  refine ⟨fun h => T (C.lift (C.coord h)), ⟨hmem,
    fun h h' e => congrArg (fun y => T (C.lift y)) (C.coord_congr h h' e).symm,
    fun Γ hΓ => (isSmoothPlaneFamily_of_mem hu hJ hfr hΓ (S := fun z => T (C.lift (C.coord
      (Γ z.1 z.2)))) (fun p => contDiff_plane_of_curves fun c hc => ?_) fun z => hmem _ _).1⟩,
    ⟨fun h hh => ⟨hmem h hh, (hTc.1 _ (C.isTeichmullerPoint_lift _)).2⟩,
      fun h h' _ _ e => ⟨1, by simp only [one_smul, C.coord_congr h h' e]⟩, fun c hc t => ?_⟩, hTh⟩
  · have h1 : IsSmoothMarkingCurve fun t => Γ (c t).1 (c t).2 :=
      ⟨fun t => (hΓ.1 _).1 _, fun x i j => (hΓ.2.2 x i j).comp hc⟩
    exact contMDiff_iff_contDiff.1 ((hTs _ (hc' h1)).comp
      (contMDiff_id.prodMk (contMDiff_const (c := p))))
  · obtain ⟨a, ha⟩ := hTc.2.2 _ (hc' hc) t
    refine ⟨a, fun p => (ha p).congr_deriv ?_⟩
    rw [hu.congr_marking _ c (hc' hc) hc (fun τ => C.same_lift_coord _ (hc.1 τ)) t _
      (hmem _ (hc.1 t)).1]

end FurtherNotions.ProjectiveFlatness

end
