/-
Free pages and the moves of the surface that fix them.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BasedStagesMoved
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StraightEnds
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StronglyAdmissibleCarried
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.StageEdges
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.FlowsOff
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.NearPage
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.PageRelation

/-!
# Moving the surface off a page

A diffeomorphism that fixes a page carries each vertex with this page to a vertex with this page, on
the same generators.  So the page is followed when the surface is moved by flows that rest near it.

## Main results

* `FurtherProofs.ContactClass.HasFreePage.push`: the page of the carried vertex.
* `FurtherProofs.ContactClass.middles_carriedDiagram`: the middles are the same.
* `FurtherProofs.ContactClass.IsPageStage`: a vertex with a free page over a stage.
* `FurtherProofs.ContactClass.FollowsPage.exists_of_family`: isotopies are followed.
* `FurtherProofs.ContactClass.FollowsPage.exists_of_isFlowMovableOff`: flows are followed.
-/

open Set Function FloerAnalysis FloerAnalysis.Contact HeegaardFloer
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {κ : Type*}
  {Q : Set X.carrier} {G : κ → ℂ → X.carrier} {n : FloerVertex X f s} {d : BasedDiffeomorphism X X}

/-- **The page is kept** by a diffeomorphism that fixes it. -/
theorem HasFreePage.push {D : AnalyticDiagram X.orientation} (h : HasFreePage D Q G)
    (hd : ∀ x ∈ closure Q, d.toDiffeomorph x = x) : HasFreePage (carriedDiagram d D) Q G := by
  have hQ : (carriedDiagram d D).inclusion ⁻¹' Q = D.inclusion ⁻¹' Q := by
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have h1 : d.toDiffeomorph (d.toDiffeomorph (D.inclusion x)) =
          d.toDiffeomorph (D.inclusion x) := hd _ (subset_closure hx)
      exact (d.toDiffeomorph.injective h1).subst (motive := fun y => y ∈ Q) hx
    · exact (hd _ (subset_closure hx)).symm.subst (motive := fun y => y ∈ Q) hx
  obtain ⟨a, b, j, F, ha, hb, hj, hF, hP⟩ := h.exists_isPage
  exact
    { subset_range := fun q hq => by
        obtain ⟨x, rfl⟩ := h.subset_range hq
        exact ⟨x, hd _ (subset_closure hq)⟩
      exists_isPage := ⟨a, b, j, F, ha, hb, hj, fun k w hw =>
        (congrArg d.toDiffeomorph (hF k w hw)).trans (hd _ (h.mem_closure k hw)), by
          rw [hQ]
          exact hP⟩
      lower_inter := by rw [hQ]; exact h.lower_inter
      upper_inter := by rw [hQ]; exact h.upper_inter
      isPreconnected_lower := by rw [hQ]; exact h.isPreconnected_lower
      isPreconnected_upper := by rw [hQ]; exact h.isPreconnected_upper
      lower_notSubset := by rw [hQ]; exact h.lower_notSubset
      upper_notSubset := by rw [hQ]; exact h.upper_notSubset
      exists_joinedIn := by rw [hQ]; exact h.exists_joinedIn }

/-- The middles are the same. -/
theorem middles_carriedDiagram {D : AnalyticDiagram X.orientation}
    (hd : ∀ k, d.toDiffeomorph (G k (1 / 2)) = G k (1 / 2)) :
    middles (carriedDiagram d D) G = middles D G := by
  refine Set.ext fun x => forall_congr' fun k => exists_congr fun p => and_congr Iff.rfl ?_
  show d.toDiffeomorph (D.inclusion p) = _ ↔ _
  conv_lhs => rw [← hd k]
  exact d.toDiffeomorph.injective.eq_iff

/-- The basepoint is in the page. -/
theorem HasPage.basepoint_mem {D : AnalyticDiagram X.orientation} (h : HasPage D Q G) :
    D.inclusion D.basepoint ∈ Q :=
  let ⟨_, _, _, _, _, _, _, _, hP⟩ := h.exists_isPage
  hP.basepoint_mem

/-- The vertex `n` has the free page `Q` with the strips `G`, and lies over the strongly admissible
stage `A`. -/
structure IsPageStage (Q : Set X.carrier) (G : κ → ℂ → X.carrier) (n : FloerVertex X f s)
    (A : MOV.Stage X.toClosed) : Prop where
  isOver : A.IsOver n.diagram
  isStronglyAdmissibleFor : A.IsStronglyAdmissibleFor X.orientation s
  hasFreePage : HasFreePage n.diagram Q G

variable {R : FloerVertex X f s → FloerVertex X f s → Prop} {A : MOV.Stage X.toClosed}

/-- **Isotopies that fix the page are followed.** -/
theorem FollowsPage.exists_of_family (hR : FollowsPage Q G R) (h : IsPageStage Q G n A)
    {Ψ : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × X.carrier => Ψ p.1 p.2)
    (h0 : ∀ x, Ψ 0 x = x) (hQ : ∀ t, ∀ x ∈ closure Q, Ψ t x = x) :
    ∃ (n' : FloerVertex X f s) (B : MOV.Stage X.toClosed), IsPageStage Q G n' B ∧
      B.side = Ψ 1 '' A.side ∧ R n n' := by
  obtain ⟨hA, hadm, hn⟩ := h
  obtain ⟨d, hd, hiso, hs⟩ := exists_basedDiffeomorphism_of_family (s := s) hΨ h0 fun t =>
    hQ t _ (subset_closure (n.inclusion_basepoint ▸ hn.basepoint_mem))
  have hfix : ∀ x ∈ closure Q, d.toDiffeomorph x = x := fun x hx => hd ▸ hQ 1 x hx
  have hF : Canon.IsOrientationPreserving X.toClosed.orientation X.toClosed.orientation (Ψ 1) :=
    MOV.isOrientationPreserving_of_family hΨ h0
  have hB : (A.moved (Ψ 1) hF).IsOver (n.push d hs).diagram :=
    hA.push hs (φ := Diffeomorph.refl 𝓘(ℝ, ℂ) A.diagram.Surface ∞)
      ⟨MOV.isOrientationPreservingOn_refl A.diagram, rfl, rfl, image_id _⟩ (by rw [hd]; rfl)
      (by rw [hd]; rfl)
  exact ⟨n.push d hs, A.moved (Ψ 1) hF, ⟨hB,
    (MOV.Stage.isCarried_moved hF (.of_family hΨ h0 fun _ => rfl)).isStronglyAdmissibleFor hadm,
    hn.push hfix⟩, rfl, hR.diffeomorphism hs hiso fun k =>
      hfix _ (hn.mem_closure k (by norm_num [closedStrip]))⟩

/-- **Moves of the surface off the page are followed.** -/
theorem FollowsPage.exists_of_isFlowMovableOff (hR : FollowsPage Q G R) (h : IsPageStage Q G n A)
    {V : Set X.carrier} (hV : HandleCalculus.IsFlowMovableOff 3 (closure Q) A.side V) :
    ∃ (n' : FloerVertex X f s) (B : MOV.Stage X.toClosed), IsPageStage Q G n' B ∧ B.side = V ∧
      R n n' := by
  induction hV with
  | refl => exact ⟨n, A, h, rfl, hR.surface h.hasFreePage h.hasFreePage rfl⟩
  | tail _ hs ih =>
    obtain ⟨n', B, h', rfl, hnn⟩ := ih
    obtain ⟨ψ, Y, hY, hψ, hK, rfl⟩ := hs
    obtain ⟨n'', B', h'', hV, hnn'⟩ := hR.exists_of_family h' (Ψ := hψ.timeDiffeo) hψ.contMDiff
      hψ.map_zero fun t x hx => hψ.eq_self_of_field_eq_zero hY (hK x hx).self_of_nhds t
    exact ⟨n'', B', h'', hV, hR.trans hnn hnn'⟩

end FurtherProofs.ContactClass

end
