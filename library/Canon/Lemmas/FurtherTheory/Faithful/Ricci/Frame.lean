/-
Frames of the twisted holomorphic one-forms of a family of local systems.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Connection
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Integral
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Uniqueness

/-!
# Frames of twisted one-forms

A family of unitary representations of the group of a compact surface, with connection forms along
some directions of the parameter space that are holomorphic on the surface, and with a frame of the
twisted holomorphic one-forms.  The frame is read as a family of linear maps to a vector space.

## Main definition

* `FurtherTheory.Faithful.FormFrame`: the data.

## Main results

* `FurtherTheory.Faithful.FormFrame.connBar_moebius`: the connection forms along the conjugate
  directions.
* `FurtherTheory.Faithful.FormFrame.exists_eq_comp`: the frame spans the forms with values in any
  space.
-/

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge
open scoped ContDiff MatrixGroups InnerProduct

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {χ : ℂ → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {κ : Type*}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

omit [NormedSpace ℝ E] in
/-- Conjugation of the directions along the parameters. -/
theorem conjVector_paramVector (ξ : E × E) :
    conjVector (paramVector ξ) = paramVector (conjVector ξ) := by
  simp [conjVector, paramVector]

/-- The members of a family of unitary representations at an element, as linear maps. -/
def repMap (R : E → Γ →* (V ≃ₗᵢ[ℂ] V)) (γ : Γ) (s : E) : V →L[ℂ] V :=
  (R s γ).toContinuousLinearEquiv

variable (ι U κ V W) in
/-- A frame of the twisted holomorphic one-forms of a family of unitary representations over `U`. -/
structure FormFrame where
  /-- The representations. -/
  rep : E → Γ →* (V ≃ₗᵢ[ℂ] V)
  /-- The projection to the coefficients of the forms. -/
  proj : V →L[ℂ] V
  /-- The directions. -/
  vec : κ → E × E
  /-- The connection forms along the directions. -/
  conn : κ → E × ℂ → V →L[ℂ] V
  /-- The frame. -/
  frame : E × ℂ → V →L[ℂ] W
  /-- The potentials of the derivatives of the frame along the conjugate directions. -/
  potential : κ → E × ℂ → V →L[ℂ] W
  isOpen : IsOpen U
  contDiffOn_rep : ∀ γ, ContDiffOn ℝ ∞ (repMap rep γ) U
  contDiffOn_conn : ∀ i, ContDiffOn ℝ ∞ (conn i) (U ×ˢ upperHalfPlaneSet)
  contDiffOn_frame : ContDiffOn ℝ ∞ frame (U ×ˢ upperHalfPlaneSet)
  contDiffOn_potential : ∀ i, ContDiffOn ℝ ∞ (potential i) (U ×ˢ upperHalfPlaneSet)
  dbar_conn : ∀ i, ∀ p ∈ U ×ˢ upperHalfPlaneSet, cderiv (barVector E) (conn i) p = 0
  dbar_frame : ∀ p ∈ U ×ˢ upperHalfPlaneSet, cderiv (barVector E) frame p = 0
  dz_potential : ∀ i, ∀ p ∈ U ×ˢ upperHalfPlaneSet,
    cderiv (conjVector (barVector E)) (potential i) p =
      covForms (paramVector (conjVector (vec i))) frame (fun q => -(conn i q)†) p
  conn_moebius : ∀ i, ∀ s ∈ U, ∀ γ, ∀ z ∈ upperHalfPlaneSet,
    conn i (s, moebius (ι γ) z) ∘L repMap rep γ s =
      cderiv (vec i) (repMap rep γ) s + repMap rep γ s ∘L conn i (s, z)
  frame_moebius : ∀ s ∈ U, ∀ γ, ∀ z ∈ upperHalfPlaneSet,
    deriv (moebius (ι γ)) z • frame (s, moebius (ι γ) z) ∘L repMap rep γ s = frame (s, z)
  potential_moebius : ∀ i, ∀ s ∈ U, ∀ γ, ∀ z ∈ upperHalfPlaneSet,
    potential i (s, moebius (ι γ) z) ∘L repMap rep γ s = potential i (s, z)
  adjoint_proj : proj† = proj
  proj_comp_rep : ∀ s ∈ U, ∀ γ, proj ∘L repMap rep γ s = repMap rep γ s ∘L proj
  proj_comp_conn : ∀ i, ∀ p ∈ U ×ˢ upperHalfPlaneSet, proj ∘L conn i p = conn i p
  conn_comp_proj : ∀ i, ∀ p ∈ U ×ˢ upperHalfPlaneSet, conn i p ∘L proj = conn i p
  frame_comp_proj : ∀ p ∈ U ×ˢ upperHalfPlaneSet, frame p ∘L proj = frame p
  trace_conn : ∀ i, ∀ p ∈ U ×ˢ upperHalfPlaneSet, traceCLM V (conn i p) = 0
  eq_zero_of_comp_frame : ∀ s ∈ U, ∀ c : W →L[ℂ] ℂ,
    (∀ z ∈ upperHalfPlaneSet, c ∘L frame (s, z) = 0) → c = 0
  exists_eq_comp_frame : ∀ s ∈ U, ∀ φ : ℂ → V →L[ℂ] ℂ, DifferentiableOn ℂ φ upperHalfPlaneSet →
    (∀ γ, ∀ z ∈ upperHalfPlaneSet,
      deriv (moebius (ι γ)) z • φ (moebius (ι γ) z) ∘L repMap rep γ s = φ z) →
    (∀ z ∈ upperHalfPlaneSet, φ z ∘L proj = φ z) →
    ∃ c : W →L[ℂ] ℂ, ∀ z ∈ upperHalfPlaneSet, φ z = c ∘L frame (s, z)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The adjoint of a unitary map is its inverse. -/
theorem adjoint_repMap_comp (R : E → Γ →* (V ≃ₗᵢ[ℂ] V)) (γ : Γ) (s : E) :
    (repMap R γ s)† ∘L repMap R γ s = ContinuousLinearMap.id ℂ V := by
  ext v
  simp [repMap]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The adjoint of a unitary map is its inverse. -/
theorem repMap_comp_adjoint (R : E → Γ →* (V ≃ₗᵢ[ℂ] V)) (γ : Γ) (s : E) :
    repMap R γ s ∘L (repMap R γ s)† = ContinuousLinearMap.id ℂ V := by
  ext v
  simp [repMap]

/-- The connection forms along the conjugate directions of a family of unitary maps. -/
theorem neg_adjoint_comp_repMap {R : E → Γ →* (V ≃ₗᵢ[ℂ] V)} {γ : Γ} {s : E} {ξ : E × E}
    {A A' : V →L[ℂ] V} (hR : DifferentiableAt ℝ (repMap R γ) s)
    (h : A' ∘L repMap R γ s = cderiv ξ (repMap R γ) s + repMap R γ s ∘L A) :
    (-A'†) ∘L repMap R γ s =
      cderiv (conjVector ξ) (repMap R γ) s + repMap R γ s ∘L (-A†) := by
  set r := repMap R γ with hr
  have hra : DifferentiableAt ℝ (fun t => (r t)†) s := (adjointReal V V).differentiableAt.comp s hR
  have h0 : cderiv (conjVector ξ) (fun t => (r t)†) s ∘L r s +
      (r s)† ∘L cderiv (conjVector ξ) r s = 0 := by
    rw [← cderiv_comp hra hR]
    simp only [hr, adjoint_repMap_comp]
    exact cderiv_const _
  rw [cderiv_adjoint hR, conjVector_conjVector] at h0
  have h1 := congrArg (fun f => r s ∘L f† ∘L r s) h
  simp only [ContinuousLinearMap.adjoint_comp, map_add, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_assoc] at h1
  rw [eq_neg_of_add_eq_zero_left h0, adjoint_repMap_comp, ← ContinuousLinearMap.comp_assoc,
    repMap_comp_adjoint, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.comp_neg, ← ContinuousLinearMap.comp_assoc, repMap_comp_adjoint,
    ContinuousLinearMap.id_comp] at h1
  simp only [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, h1]
  abel

namespace FormFrame

variable (F : FormFrame ι U κ V W) {s : E} {z : ℂ} {p : E × ℂ}

include F in
/-- The domain of the family is open. -/
theorem isOpen_prod : IsOpen (U ×ˢ upperHalfPlaneSet) :=
  F.isOpen.prod isOpen_upperHalfPlaneSet

/-- The frame is continuous on the surface. -/
theorem continuousOn_frame (hs : s ∈ U) :
    ContinuousOn (fun z => F.frame (s, z)) upperHalfPlaneSet :=
  F.contDiffOn_frame.continuousOn.comp (f := fun z => (s, z)) (by fun_prop) fun _ hz => ⟨hs, hz⟩

/-- The connection forms are holomorphic on the surface. -/
theorem differentiableOn_conn (i : κ) (hs : s ∈ U) :
    DifferentiableOn ℂ (fun z => F.conn i (s, z)) upperHalfPlaneSet := fun z hz => by
  have hd := ((F.contDiffOn_conn i).contDiffAt (F.isOpen_prod.mem_nhds
    (⟨hs, hz⟩ : (s, z) ∈ U ×ˢ upperHalfPlaneSet))).differentiableAt (by simp)
  exact (differentiableAt_of_dzbar_eq_zero (DifferentiableAt.comp (g := F.conn i)
    (f := fun u => (s, u)) z hd (by fun_prop))
    ((cderiv_barVector hd).symm.trans (F.dbar_conn i _ ⟨hs, hz⟩))).differentiableWithinAt

/-- The connection forms along the conjugate directions. -/
def connBar (i : κ) (p : E × ℂ) : V →L[ℂ] V :=
  -(F.conn i p)†

/-- The connection forms along the conjugate directions are smooth. -/
theorem contDiffOn_connBar (i : κ) : ContDiffOn ℝ ∞ (F.connBar i) (U ×ˢ upperHalfPlaneSet) :=
  fun _ hp => (contDiffAt_adjoint ((F.contDiffOn_conn i).contDiffAt
    (F.isOpen_prod.mem_nhds hp))).neg.contDiffWithinAt

/-- The connection forms along the conjugate directions change like those along the directions. -/
theorem connBar_moebius (i : κ) (hs : s ∈ U) (γ : Γ) (hz : z ∈ upperHalfPlaneSet) :
    F.connBar i (s, moebius (ι γ) z) ∘L repMap F.rep γ s =
      cderiv (conjVector (F.vec i)) (repMap F.rep γ) s +
        repMap F.rep γ s ∘L F.connBar i (s, z) :=
  neg_adjoint_comp_repMap (((F.contDiffOn_rep γ).contDiffAt (F.isOpen.mem_nhds hs)).differentiableAt
    (by simp)) (F.conn_moebius i s hs γ z hz)

/-- The covariant derivatives of the frame are twisted one-forms. -/
theorem covForms_moebius {ξ : E × E} {A : E × ℂ → V →L[ℂ] V} (hs : s ∈ U) (γ : Γ)
    (hz : z ∈ upperHalfPlaneSet)
    (hA : A (s, moebius (ι γ) z) ∘L repMap F.rep γ s =
      cderiv ξ (repMap F.rep γ) s + repMap F.rep γ s ∘L A (s, z)) :
    deriv (moebius (ι γ)) z • covForms (paramVector ξ) F.frame A (s, moebius (ι γ) z) ∘L
      repMap F.rep γ s = covForms (paramVector ξ) F.frame A (s, z) := by
  have hd : ∀ w ∈ upperHalfPlaneSet, DifferentiableAt ℝ F.frame (s, w) := fun w hw =>
    (F.contDiffOn_frame.contDiffAt (F.isOpen_prod.mem_nhds ⟨hs, hw⟩)).differentiableAt (by simp)
  have hz' := moebius_mem (ι γ) hz
  have hsl : DifferentiableAt ℝ (fun r => F.frame (r, moebius (ι γ) z)) s :=
    DifferentiableAt.comp (g := F.frame) (f := fun r => (r, moebius (ι γ) z)) s (hd _ hz')
      (by fun_prop)
  have h := cderiv_add_comp_frame (ξ := ξ) (r := repMap F.rep γ)
    (θ' := fun r => deriv (moebius (ι γ)) z • F.frame (r, moebius (ι γ) z))
    (θ := fun r => F.frame (r, z)) (((F.contDiffOn_rep γ).contDiffAt
      (F.isOpen.mem_nhds hs)).differentiableAt (by simp)) (hsl.fun_const_smul _)
    (eventually_of_mem (F.isOpen.mem_nhds hs) fun r hr => by
      rw [ContinuousLinearMap.smul_comp, F.frame_moebius r hr γ z hz]) hA
  rw [covForms, covForms, cderiv_paramVector (hd _ hz), cderiv_paramVector (hd _ hz'), ← h,
    cderiv_const_smul _ hsl, ContinuousLinearMap.smul_comp, ← smul_add,
    ContinuousLinearMap.smul_comp]

/-- The covariant derivatives of the frame are smooth. -/
theorem contDiffOn_covForms (ξ : E × E) {A : E × ℂ → V →L[ℂ] V}
    (hA : ContDiffOn ℝ ∞ A (U ×ˢ upperHalfPlaneSet)) :
    ContDiffOn ℝ ∞ (covForms (paramVector ξ) F.frame A) (U ×ˢ upperHalfPlaneSet) := fun _ hp =>
  have hf := F.contDiffOn_frame.contDiffAt (F.isOpen_prod.mem_nhds hp)
  ((contDiffAt_cderiv hf).add (contDiffAt_clm_comp hf
    (hA.contDiffAt (F.isOpen_prod.mem_nhds hp)))).contDiffWithinAt

/-- The covariant derivatives of the frame along the directions are holomorphic. -/
theorem differentiableOn_covForms (i : κ) (hs : s ∈ U) : DifferentiableOn ℂ
    (fun z => covForms (paramVector (F.vec i)) F.frame (F.conn i) (s, z)) upperHalfPlaneSet := by
  intro z hz
  have hn := F.isOpen_prod.mem_nhds (⟨hs, hz⟩ : (s, z) ∈ U ×ˢ upperHalfPlaneSet)
  have hf := F.contDiffOn_frame.contDiffAt hn
  have hA := (F.contDiffOn_conn i).contDiffAt hn
  have hd := ((F.contDiffOn_covForms (F.vec i) (F.contDiffOn_conn i)).contDiffAt
    hn).differentiableAt (by simp)
  refine (differentiableAt_of_dzbar_eq_zero (hd.comp (g := covForms (paramVector (F.vec i)) F.frame
    (F.conn i)) (f := fun z => (s, z)) z (by fun_prop)) ?_).differentiableWithinAt
  refine (cderiv_barVector hd).symm.trans ?_
  unfold covForms
  rw [cderiv_add ((contDiffAt_cderiv hf).differentiableAt (by simp))
    ((contDiffAt_clm_comp hf hA).differentiableAt (by simp)), cderiv_comm hf,
    cderiv_congr (eventually_of_mem hn F.dbar_frame), cderiv_const,
    cderiv_comp (hf.differentiableAt (by simp)) (hA.differentiableAt (by simp)),
    F.dbar_frame _ ⟨hs, hz⟩, F.dbar_conn i _ ⟨hs, hz⟩]
  simp

/-- The covariant derivatives of the frame along the directions factor through the projection. -/
theorem covForms_comp_proj (i : κ) (hp : p ∈ U ×ˢ upperHalfPlaneSet) :
    covForms (paramVector (F.vec i)) F.frame (F.conn i) p ∘L F.proj =
      covForms (paramVector (F.vec i)) F.frame (F.conn i) p := by
  have hn := F.isOpen_prod.mem_nhds hp
  have hf := (F.contDiffOn_frame.contDiffAt hn).differentiableAt (by simp)
  have e := cderiv_comp (ξ := paramVector (F.vec i)) hf (differentiableAt_const F.proj)
  rw [cderiv_const, ContinuousLinearMap.comp_zero, add_zero,
    cderiv_congr (eventually_of_mem hn F.frame_comp_proj)] at e
  rw [covForms, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc,
    F.conn_comp_proj i p hp, ← e]

/-- **The frame spans the twisted holomorphic one-forms** with values in any space. -/
theorem exists_eq_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FiniteDimensional ℂ X] (hs : s ∈ U) {φ : ℂ → V →L[ℂ] X}
    (hd : DifferentiableOn ℂ φ upperHalfPlaneSet)
    (h : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
      deriv (moebius (ι γ)) z • φ (moebius (ι γ) z) ∘L repMap F.rep γ s = φ z)
    (hP : ∀ z ∈ upperHalfPlaneSet, φ z ∘L F.proj = φ z) :
    ∃ T : W →L[ℂ] X, ∀ z ∈ upperHalfPlaneSet, φ z = T ∘L F.frame (s, z) := by
  have b := Module.finBasis ℂ X
  have hc : ∀ j, ∃ c : W →L[ℂ] ℂ, ∀ z ∈ upperHalfPlaneSet,
      (b.coord j).toContinuousLinearMap ∘L φ z = c ∘L F.frame (s, z) := fun j => by
    refine F.exists_eq_comp_frame s hs _ (fun z hz => ?_) (fun γ z hz => ?_) fun z hz => ?_
    · exact (ContinuousLinearMap.compL ℂ V X ℂ (b.coord
        j).toContinuousLinearMap).differentiableAt.comp_differentiableWithinAt z (hd z hz)
    · rw [← h γ z hz]
      ext v
      simp
    · rw [ContinuousLinearMap.comp_assoc, hP z hz]
  choose c hc using hc
  refine ⟨∑ j, (c j).smulRight (b j), fun z hz => ?_⟩
  ext v
  have e : ∀ j, c j (F.frame (s, z) v) = b.coord j (φ z v) := fun j =>
    (DFunLike.congr_fun (hc j z hz) v).symm
  simp only [ContinuousLinearMap.comp_apply, _root_.sum_apply,
    ContinuousLinearMap.smulRight_apply, e]
  exact (b.sum_repr (φ z v)).symm

end FormFrame

end FurtherTheory.Faithful
