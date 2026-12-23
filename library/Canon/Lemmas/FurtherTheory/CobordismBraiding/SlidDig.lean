/-
Digging along a tangle whose bottom arcs have been slid about.
-/
import Canon.Lemmas.FurtherTheory.CobordismBraiding.SlidFeet
import Canon.Lemmas.FiniteTypeFoundations.Topology.PresentsUnique
import Canon.Lemmas.StatementNotions.FrontSurgery.DugFrom

/-!
# Digging after a slide of the feet

A tangle whose boundary is parametrised after an isotopy of the bottom square which slides the feet
has the same tubes with other numbers.  What is dug from it is what was dug before, with the handles
of the bottom surface slid about.
-/

open Set Topology FiniteTypeFoundations StatementNotions
open scoped unitInterval

noncomputable section

namespace FurtherTheory.FootSlide

variable {g f f' : ℕ} {Φ : C(I × (ℝ × ℝ), ℝ × ℝ)} {d : Fin f → I → ℝ × ℝ} {e : Fin f ≃ Fin f'}

/-- The tangle `B` with its boundary parametrised after the homeomorphism `γ` and its components
numbered through `e`. -/
def renamedTangle (B : BottomTopTangle g f') (γ : modelSurface 0 0 ≃ₜ modelSurface 0 0)
    (e : ArcIndex g f ≃ ArcIndex g f')
    (h : ∀ a b (w : Metric.closedBall (0 : ℂ) 2), γ (endPoint a b w) = endPoint (e a) b w) :
    BottomTopTangle g f :=
  have := B.compactSpace
  have hm : IsEmbedding (B.param.comp (γ : C(modelSurface 0 0, modelSurface 0 0))) :=
    B.isEmbedding_param.comp γ.isEmbedding
  have hr : range (B.param.comp (γ : C(modelSurface 0 0, modelSurface 0 0))) =
      TopManifold.manifoldBoundary 3 B.carrier :=
    (γ.surjective.range_comp B.param).trans B.range_param
  have ho := exists_preservesBoundaryOrientation B.isTopologicalManifold hm hr ⟨B.orientation⟩
  { carrier := B.carrier
    isTopologicalManifold := B.isTopologicalManifold
    compactSpace := B.compactSpace
    connectedSpace := B.connectedSpace
    orientation := ho.choose
    param := B.param.comp (γ : C(modelSurface 0 0, modelSurface 0 0))
    isEmbedding_param := hm
    range_param := hr
    preservesBoundaryOrientation := ho.choose_spec
    tube := fun a => B.tube (e a)
    isEmbedding_tube := B.isEmbedding_tube.comp
      ((Homeomorph.prodCongr ⟨e, continuous_of_discreteTopology, continuous_of_discreteTopology⟩
        (Homeomorph.refl TubeDomain)).isEmbedding)
    tube_zero := fun a w => (B.tube_zero _ w).trans (congrArg B.param (h a false w).symm)
    tube_one := fun a w => (B.tube_one _ w).trans (congrArg B.param (h a true w).symm)
    tube_notMem := fun a => B.tube_notMem (e a) }

theorem exterior_renamedTangle (B : BottomTopTangle g f') (γ : modelSurface 0 0 ≃ₜ modelSurface 0 0)
    (e : ArcIndex g f ≃ ArcIndex g f')
    (h : ∀ a b (w : Metric.closedBall (0 : ℂ) 2), γ (endPoint a b w) = endPoint (e a) b w) :
    (renamedTangle B γ e h).exterior = B.exterior :=
  congrArg compl (e.surjective.iUnion_comp B.openTube)

/-- The tangle `B` after the slide `h`, made at the bottom while the time `μ` runs. -/
def SlidesFeet.slidTangle (h : SlidesFeet Φ d e) {μ : C(ℝ, I)} (h0 : μ (-1) = 0) (h1 : μ 1 = 1)
    (B : BottomTopTangle g f') : BottomTopTangle g f :=
  renamedTangle B (h.straightenBoundary μ) (renameBottom g e) fun a b w =>
    h.straightenBoundary_endPoint h0 h1 a b (mem_closedBall_zero_iff.1 w.2)

/-- **Digging after a slide** gives what was dug, with the bottom surface slid. -/
theorem SlidesFeet.isDugFrom (h : SlidesFeet Φ d e) {μ : C(ℝ, I)} (h0 : μ (-1) = 0) (h1 : μ 1 = 1)
    {M : Cobordism g f'} {B : BottomTopTangle g f'} (hM : IsDugFrom M B)
    {φ : standardSurface f ≃ₜ standardSurface f}
    (hφ : ∀ q : standardSurface f, (φ q : Space) =
      !₂[(Φ (1, ((q : Space) 0, (q : Space) 1))).1, (Φ (1, ((q : Space) 0, (q : Space) 1))).2,
        (q : Space) 2])
    {N : Cobordism g f} {H : N.carrier ≃ₜ M.carrier} (ht : ∀ x, H (N.top x) = M.top x)
    (hs : ∀ p, H (N.side p) = M.side p)
    (hb : ∀ (x : standardSurface f) (y : standardSurface f'), (y : Space) = φ x →
      H (N.bottom x) = M.bottom y) : IsDugFrom N (h.slidTangle h0 h1 B) := by
  obtain ⟨j, hj, hr, js, jb, jt, jbt, jtt⟩ := hM
  have hff : f = f' := Fin.equiv_iff_eq.1 ⟨e⟩
  have hq2 : ∀ q : standardSurface 0, (q : Space) 2 = 0 := fun q => standardSurface_zero_height q.2
  -- the boundary straightened at the top, on the side and at the bottom
  have side : ∀ p : sideFaces,
      h.straightenBoundary μ (modelSide 0 0 p) = modelSide 0 0 p := fun p => by
    have hc := (mem_modelSurface_zero.1 (modelSide 0 0 p).2).1
    refine Subtype.ext ((h.coe_straightenBoundary μ (q := ⟨_, hc⟩) rfl).trans ?_)
    rw [h.straighten_of_rim μ (q := ⟨_, hc⟩) p.2.1.ge]
  have top : ∀ q : standardSurface 0,
      h.straightenBoundary μ (modelTop 0 0 q) = modelTop 0 0 q := fun q => by
    have hc := (mem_modelSurface_zero.1 (modelTop 0 0 q).2).1
    refine Subtype.ext ((h.coe_straightenBoundary μ (q := ⟨_, hc⟩) rfl).trans ?_)
    rw [h.straighten_of_eq_one μ (q := ⟨_, hc⟩)]
    rw [show (modelTop 0 0 q : Space) 2 = 1 by rw [(coe_modelTop q).2.2, hq2, zero_add], h1]
  have bottom : ∀ q q' : standardSurface 0,
      (q' : Space) = !₂[(Φ (1, ((q : Space) 0, (q : Space) 1))).1,
        (Φ (1, ((q : Space) 0, (q : Space) 1))).2, 0] →
      h.straightenBoundary μ (modelBottom 0 0 q) = modelBottom 0 0 q' := fun q q' hq => by
    have hc := (mem_modelSurface_zero.1 (modelBottom 0 0 q).2).1
    obtain ⟨c0, c1, c2⟩ := coe_modelBottom (g := 0) q
    obtain ⟨c0', c1', c2'⟩ := coe_modelBottom (g := 0) q'
    rw [hq2, zero_sub] at c2 c2'
    refine Subtype.ext ((h.coe_straightenBoundary μ (q := ⟨_, hc⟩) rfl).trans ?_)
    rw [h.straighten_of_eq_zero μ (q := ⟨_, hc⟩) (by rw [c2, h0])]
    refine space_ext ?_ ?_ (c2.trans c2'.symm)
    · rw [c0', hq, c0, c1]
      rfl
    · rw [c1', hq, c0, c1]
      rfl
  -- the bottom surface slid
  have slid : ∀ q : standardSurface f, (φ q : Space) ∈ standardSurface f' := fun q => by
    rw [← hff]
    exact (φ q).2
  refine ⟨j.comp H, hj.comp H.isEmbedding, ?_, fun p => ?_, fun q q' hq => ?_, fun q q' hq => ?_,
    fun i x θ q hq => ?_, fun i x θ q hq => ?_⟩
  · exact (H.surjective.range_comp j).trans (hr.trans (exterior_renamedTangle B _ _ _).symm)
  · exact ((congrArg j (hs p)).trans (js p)).trans (congrArg B.param (side p).symm)
  · have hφq := hφ q
    rw [show (q : Space) 2 = 0 by rw [← hq, hq2]] at hφq
    have hφ0 : (φ q : Space) ∈ standardSurface 0 :=
      square_mem (φ q).2.1 (φ q).2.2.1 (by rw [hφq]; rfl)
    refine ((congrArg j (hb q ⟨_, slid q⟩ rfl)).trans (jb ⟨_, slid q⟩ ⟨_, hφ0⟩ rfl)).trans
      (congrArg B.param (bottom q' ⟨_, hφ0⟩ ?_).symm)
    rw [hq]
    exact hφq
  · exact ((congrArg j (ht q)).trans (jt q q' hq)).trans (congrArg B.param (top q').symm)
  · refine (congrArg j (hb q ⟨_, slid q⟩ rfl)).trans (jbt (e i) x θ ⟨_, slid q⟩ ((hφ q).trans ?_))
    rw [hq, h.translates 1 i _ (handleTubePoint_mem_footRegion i x θ), h.last,
      handleTubePoint_rename e]
    exact space_ext rfl (add_zero _) rfl
  · exact (congrArg j (ht q)).trans (jtt i x θ q hq)

end FurtherTheory.FootSlide

end
