/-
Two manifolds glued along the ends at paired marked points.
-/
import Canon.Lemmas.CassonGordon.Pairing.BallInversion
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Model.EquivariantGluing
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Pairing.CornerEnds
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Gluing at paired points

Two manifolds with marked points indexed by one set and charts at them are glued along the ends
at the points.  In the charts the gluing is the inversion of the punctured ball, so it is smooth,
commutes with actions orthogonal in the charts by the same representations, and carries the
orientation of one to the reversed orientation of the other when the charts agree in orientation.

## Main definitions and results

* `CassonGordon.pairGluing`, `CassonGordon.pairGluing_σ_coord`.
* `CassonGordon.isSmooth_pairGluing`, `CassonGordon.preservesAt_σ_pairGluing`,
  `CassonGordon.isEquivariantGluing_pairGluing`.
-/

open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.CassonGordon

open _root_.CassonGordon
open FurtherProofs.RationalSurgery

variable {Γ₁ Γ₂ P₁ P₂ ι : Type} [CommGroup Γ₁] [CommGroup Γ₂]
  [TopologicalSpace P₁] [T2Space P₁] [MulAction Γ₁ P₁] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) P₁]
  [TopologicalSpace P₂] [T2Space P₂] [MulAction Γ₂ P₂] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) P₂]
  [Finite ι] [Nonempty ι] (C₁ : CornerData Γ₁ P₁ ι) (C₂ : CornerData Γ₂ P₂ ι)

/-- The two complements glued along the ends at the points. -/
def pairGluing : OpenGluing C₁.Punctured C₂.Punctured :=
  glueEnds C₁.isOpenEmbedding_sphereEnd C₂.isOpenEmbedding_sphereEnd

/-- The gluing the other way round is the inverse. -/
theorem pairGluing_τ : (pairGluing C₁ C₂).τ = (pairGluing C₂ C₁).σ := rfl

omit [Nonempty ι] in
/-- A chart at a point which carries an orientation to one of `ℝ⁴` does so on the whole ball. -/
theorem CornerData.preservesAt_chart_coord {Γ P : Type} [CommGroup Γ] [TopologicalSpace P]
    [T2Space P] [MulAction Γ P] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) P]
    [IsManifold (𝓡 4) 1 P] (C : CornerData Γ P ι) {q : ι}
    {oP : Manifold.Orientation (𝓡 4) P}
    {o : Manifold.Orientation (𝓡 4) (EuclideanSpace ℝ (Fin 4))}
    (h : oP.PreservesAt o (C.chart q) (C.centre q)) (v : puncturedBall C.radius) :
    oP.PreservesAt o (C.chart q) ((C.coord q v : C.Punctured) : P) := by
  let Ψ : PartialDiffeomorph (𝓡 4) (𝓡 4) P (EuclideanSpace ℝ (Fin 4)) ∞ :=
    { toPartialEquiv := (C.chart q).toPartialEquiv
      open_source := (C.chart q).open_source
      open_target := (C.chart q).open_target
      contMDiffOn_toFun := C.contMDiffOn_chart q
      contMDiffOn_invFun := C.contMDiffOn_symm q }
  set S := (C.chart q).symm '' closedBall 0 C.radius
  have hS : IsPreconnected S := (convex_closedBall _ _).isPreconnected.image _
    ((C.chart q).continuousOn_symm.mono (C.closedBall_subset q))
  have hsrc : ∀ y ∈ S, y ∈ (C.chart q).source := by
    rintro _ ⟨z, hz, rfl⟩
    exact (C.chart q).map_target (C.closedBall_subset q hz)
  refine h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hS
    (fun y hy => ⟨Ψ, hsrc y hy, fun _ _ => rfl⟩) ⟨0, mem_closedBall_self C.radius_pos.le, ?_⟩
    ⟨v, mem_closedBall_zero_iff.2 (norm_mem_Ioo v).2.le, rfl⟩
  rw [← C.chart_centre q, (C.chart q).left_inv (C.centre_mem q)]

variable {C₁ C₂} (hr : C₂.radius = C₁.radius)

include hr

omit [T2Space P₁] [T2Space P₂] [Finite ι] [Nonempty ι] in
/-- A point inverted in the punctured ball of the other radius. -/
theorem ballInversion_mem' (w : puncturedBall C₁.radius) :
    ballInversion C₁.radius (w : EuclideanSpace ℝ (Fin 4)) ∈ puncturedBall C₂.radius :=
  hr.symm ▸ ballInversion_mem w

/-- The glued points. -/
theorem exists_coord_of_mem (x : C₁.Punctured) (hx : x ∈ (pairGluing C₁ C₂).U) :
    ∃ (q : ι) (w : puncturedBall C₁.radius), C₁.coord q w = x ∧
      (pairGluing C₁ C₂).σ x = C₂.coord q ⟨_, ballInversion_mem' hr w⟩ := by
  obtain ⟨⟨l, t⟩, rfl⟩ := hx
  refine ⟨Sheets.index l, _, rfl, ?_⟩
  rw [pairGluing, glueEnds_σ]
  show C₂.coord _ _ = C₂.coord _ _
  refine congrArg _ (Subtype.ext ?_)
  show (linkBall C₂.radius_pos (Sheets.proj l, - -t) : EuclideanSpace ℝ (Fin 4)) =
    ballInversion C₁.radius (linkBall C₁.radius_pos (Sheets.proj l, -t))
  rw [ballInversion_polarBall, coe_polarBall, coe_polarBall, hr]

/-- The image of a point of the ball at a point. -/
theorem pairGluing_σ_coord (q : ι) (w : puncturedBall C₁.radius) :
    C₁.coord q w ∈ (pairGluing C₁ C₂).U ∧
      (pairGluing C₁ C₂).σ (C₁.coord q w) = C₂.coord q ⟨_, ballInversion_mem' hr w⟩ := by
  obtain ⟨⟨u, t⟩, rfl⟩ := (linkBall C₁.radius_pos).surjective w
  have hmem : C₁.coord q (linkBall C₁.radius_pos (u, t)) ∈ (pairGluing C₁ C₂).U :=
    ⟨(Sheets.mk q u, -t), by rw [C₁.sphereEnd_mk, neg_neg]⟩
  obtain ⟨q', w', e, hσ⟩ := exists_coord_of_mem hr _ hmem
  obtain ⟨rfl, rfl⟩ := C₁.coord_eq_coord_iff.1 e
  exact ⟨hmem, hσ⟩

/-- Near a glued point the gluing is the inversion read in the charts. -/
theorem eventuallyEq_val_σ (q : ι) (w : puncturedBall C₁.radius) :
    (fun y => (((pairGluing C₁ C₂).σ y : C₂.Punctured) : P₂)) =ᶠ[𝓝 (C₁.coord q w)]
      (C₂.chart q).symm ∘ ballInversion C₁.radius ∘ fun y : C₁.Punctured =>
        C₁.chart q (y : P₁) := by
  filter_upwards [(C₁.isOpenEmbedding_coord q).isOpen_range.mem_nhds (mem_range_self w)] with y hy
  obtain ⟨w', rfl⟩ := hy
  rw [(pairGluing_σ_coord hr q w').2]
  simp only [comp_apply, C₁.chart_coord]
  rfl

/-- The gluing map is smooth at a glued point. -/
theorem contMDiffAt_σ_pairGluing (x : C₁.Punctured) (hx : x ∈ (pairGluing C₁ C₂).U) :
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ (pairGluing C₁ C₂).σ x := by
  obtain ⟨q, w, rfl, -⟩ := exists_coord_of_mem hr x hx
  refine (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ?_
  refine ContMDiffAt.congr_of_eventuallyEq ?_ (eventuallyEq_val_σ hr q w)
  have h1 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (fun y : C₁.Punctured => C₁.chart q (y : P₁))
      (C₁.coord q w) :=
    ((C₁.contMDiffOn_chart q).contMDiffAt ((C₁.chart q).open_source.mem_nhds
      (C₁.coord_mem q w))).comp _ contMDiff_subtype_val.contMDiffAt
  have h2 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (ballInversion C₁.radius)
      (C₁.chart q ((C₁.coord q w : C₁.Punctured) : P₁)) := by
    rw [C₁.chart_coord]
    exact (contDiffAt_ballInversion w).contMDiffAt
  have h3 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (C₂.chart q).symm
      (ballInversion C₁.radius (C₁.chart q ((C₁.coord q w : C₁.Punctured) : P₁))) := by
    rw [C₁.chart_coord]
    exact (C₂.contMDiffOn_symm q).contMDiffAt
      ((C₂.chart q).open_target.mem_nhds (C₂.mem_target q ⟨_, ballInversion_mem' hr w⟩))
  exact ContMDiffAt.comp (g := (C₂.chart q).symm) (C₁.coord q w) h3
    (ContMDiffAt.comp (g := ballInversion C₁.radius)
      (f := fun y : C₁.Punctured => C₁.chart q (y : P₁)) (C₁.coord q w) h2 h1)

/-- **The gluing is smooth.** -/
theorem isSmooth_pairGluing : (pairGluing C₁ C₂).IsSmooth (𝓡 4) ∞ :=
  ⟨fun x hx => contMDiffAt_σ_pairGluing hr x hx, fun y hy => by
    rw [pairGluing_τ]
    exact contMDiffAt_σ_pairGluing hr.symm y hy⟩

/-- **The gluing carries an orientation to the reversed one**, if at each point the two charts
carry the orientations to one orientation of `ℝ⁴`. -/
theorem preservesAt_σ_pairGluing [IsManifold (𝓡 4) 1 P₁] [IsManifold (𝓡 4) 1 P₂]
    {o₁ : Manifold.Orientation (𝓡 4) P₁} {o₂ : Manifold.Orientation (𝓡 4) P₂}
    (hor : ∀ q, ∃ oE : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)))),
      o₁.PreservesAt (Orientation.ofModel (𝓡 4) oE) (C₁.chart q) (C₁.centre q) ∧
      o₂.PreservesAt (Orientation.ofModel (𝓡 4) oE) (C₂.chart q) (C₂.centre q))
    (x : C₁.Punctured) (hx : x ∈ (pairGluing C₁ C₂).U) :
    (o₁.restrictOpens C₁.puncture).PreservesAt ((-o₂).restrictOpens C₂.puncture)
      (pairGluing C₁ C₂).σ x := by
  obtain ⟨q, w, rfl, hσ⟩ := exists_coord_of_mem hr x hx
  obtain ⟨oE, hE₁, hE₂⟩ := hor q
  set o := Orientation.ofModel (𝓡 4) oE
  set w' : puncturedBall C₂.radius := ⟨_, ballInversion_mem' hr w⟩
  have h₁ := C₁.preservesAt_chart_coord hE₁ w
  have hd₁ : MDifferentiableAt (𝓡 4) (𝓡 4) (C₁.chart q) ((C₁.coord q w : C₁.Punctured) : P₁) :=
    ((C₁.contMDiffOn_chart q).contMDiffAt ((C₁.chart q).open_source.mem_nhds
      (C₁.coord_mem q w))).mdifferentiableAt (by simp)
  -- the inverse of the second chart
  have hd₂ : MDifferentiableAt (𝓡 4) (𝓡 4) (C₂.chart q).symm (w' : EuclideanSpace ℝ (Fin 4)) :=
    ((C₂.contMDiffOn_symm q).contMDiffAt
      ((C₂.chart q).open_target.mem_nhds (C₂.mem_target q w'))).mdifferentiableAt (by simp)
  have h₂ : o.PreservesAt o₂ (C₂.chart q).symm (w' : EuclideanSpace ℝ (Fin 4)) :=
    Orientation.PreservesAt.of_comp_left (g := C₂.chart q) (C₂.preservesAt_chart_coord hE₂ w')
      ((Orientation.preservesAt_id o _).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((C₂.chart q).open_target.mem_nhds (C₂.mem_target q w'))
          fun z hz => ((C₂.chart q).right_inv hz).symm))
      (((C₂.contMDiffOn_chart q).contMDiffAt ((C₂.chart q).open_source.mem_nhds
        ((C₂.chart q).map_target (C₂.mem_target q w')))).mdifferentiableAt (by simp)) hd₂
  have hval : MDifferentiableAt (𝓡 4) (𝓡 4) (Subtype.val : C₁.Punctured → P₁) (C₁.coord q w) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  -- the composite
  have hf : (o₁.restrictOpens C₁.puncture).PreservesAt o
      (fun y : C₁.Punctured => C₁.chart q (y : P₁)) (C₁.coord q w) :=
    Orientation.PreservesAt.comp (g := C₁.chart q) (f := (Subtype.val : C₁.Punctured → P₁))
      h₁ (Orientation.restrictOpens_preserves o₁ _ _) hd₁ hval
  have hfd : MDifferentiableAt (𝓡 4) (𝓡 4) (fun y : C₁.Punctured => C₁.chart q (y : P₁))
      (C₁.coord q w) := MDifferentiableAt.comp (f := (Subtype.val : C₁.Punctured → P₁)) _ hd₁ hval
  have hjd : MDifferentiableAt (𝓡 4) (𝓡 4) (ballInversion C₁.radius)
      (C₁.chart q ((C₁.coord q w : C₁.Punctured) : P₁)) := by
    rw [C₁.chart_coord]
    exact (contDiffAt_ballInversion w).contMDiffAt.mdifferentiableAt (by simp)
  have hj : o.PreservesAt (-o) (ballInversion C₁.radius)
      (C₁.chart q ((C₁.coord q w : C₁.Punctured) : P₁)) := by
    rw [C₁.chart_coord]
    exact preservesAt_neg_ballInversion oE w
  have hgf : (o₁.restrictOpens C₁.puncture).PreservesAt (-o)
      (ballInversion C₁.radius ∘ fun y : C₁.Punctured => C₁.chart q (y : P₁)) (C₁.coord q w) :=
    Orientation.PreservesAt.comp (g := ballInversion C₁.radius) hj hf hjd hfd
  have hgfd : MDifferentiableAt (𝓡 4) (𝓡 4)
      (ballInversion C₁.radius ∘ fun y : C₁.Punctured => C₁.chart q (y : P₁)) (C₁.coord q w) :=
    MDifferentiableAt.comp (g := ballInversion C₁.radius) _ hjd hfd
  have hw2 : (ballInversion C₁.radius ∘ fun y : C₁.Punctured => C₁.chart q (y : P₁))
      (C₁.coord q w) = (w' : EuclideanSpace ℝ (Fin 4)) :=
    congrArg (ballInversion C₁.radius) (C₁.chart_coord q w)
  have h₂' : (-o).PreservesAt (-o₂) (C₂.chart q).symm
      ((ballInversion C₁.radius ∘ fun y : C₁.Punctured => C₁.chart q (y : P₁)) (C₁.coord q w)) := by
    rw [hw2]
    exact h₂.neg
  have hd₂' : MDifferentiableAt (𝓡 4) (𝓡 4) (C₂.chart q).symm
      ((ballInversion C₁.radius ∘ fun y : C₁.Punctured => C₁.chart q (y : P₁)) (C₁.coord q w)) := by
    rw [hw2]
    exact hd₂
  have hall : (o₁.restrictOpens C₁.puncture).PreservesAt (-o₂)
      (fun y => (((pairGluing C₁ C₂).σ y : C₂.Punctured) : P₂)) (C₁.coord q w) :=
    (Orientation.PreservesAt.comp (g := (C₂.chart q).symm) h₂' hgf
      hd₂' hgfd).congr_of_eventuallyEq (eventuallyEq_val_σ hr q w).symm
  exact Orientation.PreservesAt.of_comp_left (g := (Subtype.val : C₂.Punctured → P₂))
    (Orientation.restrictOpens_preserves (-o₂) _ _) hall
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    ((contMDiffAt_σ_pairGluing hr _ hx).mdifferentiableAt (by simp))

/-- **The gluing commutes with the actions**, if the representations at paired points agree. -/
theorem isEquivariantGluing_pairGluing {G : Type} [CommGroup G] [MulAction G P₁] [MulAction G P₂]
    {R : ι → G →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))}
    (h₁ : C₁.IsCornerAction R) (h₂ : C₂.IsCornerAction R) :
    @IsEquivariantGluing _ _ _ _ G _ h₁.action h₂.action (pairGluing C₁ C₂) := by
  let _ := h₁.action
  let _ := h₂.action
  have key : ∀ (g : G), ∀ x ∈ (pairGluing C₁ C₂).U, g • x ∈ (pairGluing C₁ C₂).U ∧
      (pairGluing C₁ C₂).σ (g • x) = g • (pairGluing C₁ C₂).σ x := by
    intro g x hx
    obtain ⟨q, w, rfl, hσ⟩ := exists_coord_of_mem hr x hx
    have hm : R q g (w : EuclideanSpace ℝ (Fin 4)) ∈ puncturedBall C₁.radius :=
      mem_puncturedBall.2 ⟨(LinearIsometryEquiv.norm_map _ _).trans_lt (norm_mem_Ioo w).2,
        fun e => (mem_puncturedBall.1 w.2).2 ((R q g).map_eq_zero_iff.1 e)⟩
    have e : g • C₁.coord q w = C₁.coord q ⟨_, hm⟩ := Subtype.ext (h₁.smul_coord g q rfl)
    rw [e, (pairGluing_σ_coord hr q _).2, hσ]
    exact ⟨(pairGluing_σ_coord hr q _).1,
      Subtype.ext (h₂.smul_coord g q (ballInversion_map (r := C₁.radius) _ _)).symm⟩
  exact ⟨fun g x hx => (key g x hx).1, fun g x hx => (key g x hx).2⟩

end FurtherProofs.RationalSurgery.CassonGordon
