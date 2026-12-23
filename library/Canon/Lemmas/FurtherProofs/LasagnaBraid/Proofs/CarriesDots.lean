/-
Maps that carry the dots of the components of a drawn link.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Places
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.Twin

/-!
# Dots along components

A map carries the dot of each component when it carries one piece of each component to a piece
of the same component: with no mark the pieces of a component are joined by passages.  Such maps
compose.

## Main results

* `FurtherProofs.LasagnaBraid.carriesDots_of_forall_exists`: one piece of each component
  suffices.
* `FurtherProofs.LasagnaBraid.CarriesDots.compose`: such maps compose.
-/

noncomputable section

open GlFoam FoamCat FoamCat.DrawingCode Knot
open FloerLinks FloerLinks.Sweep
open scoped Manifold

namespace FurtherProofs.LasagnaBraid

set_option maxSynthPendingDepth 3

variable {N n : ℕ} {L L' L'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {a : SameLink.Drawing L} {b : SameLink.Drawing L'} {c : SameLink.Drawing L''}

/-- **Maps that carry the dots compose.** -/
theorem CarriesDots.compose {d d' : ℤ} {F : GradedChainMap N a.diagram b.diagram d}
    {G : GradedChainMap N b.diagram c.diagram d'} (hF : CarriesDots N a b F)
    (hG : CarriesDots N b c G) : CarriesDots N a c (FoamKom.compose F G) := fun i θ q hq => by
  obtain ⟨θ', q', hq', hc⟩ := hF i θ q hq
  obtain ⟨θ'', q'', hq'', hc'⟩ := hG i θ' q' hq'
  exact ⟨θ'', q'', hq'', hc.compose hc'⟩

/-- A map homotopic to one that carries the dots carries them. -/
theorem CarriesDots.of_isHomotopic {d : ℤ} {F G : GradedChainMap N a.diagram b.diagram d}
    (h : FoamKom.IsHomotopic F G) (hG : CarriesDots N a b G) : CarriesDots N a b F :=
  fun i θ q hq => by
    obtain ⟨θ', q', hq', hc⟩ := hG i θ q hq
    exact ⟨θ', q', hq', hc.of_isHomotopic h⟩

/-- Pieces placed at one point are joined by passages. -/
theorem eqvGen_of_places {α : Type*} {m : α → Fin a.diagram.numCrossings}
    {q q₀ : a.diagram.Piece} {x : ℝ × ℝ} (h : IsPiecePlace a m q x)
    (h₀ : IsPiecePlace a m q₀ x) : Relation.EqvGen (IsPassage m) q q₀ := by
  obtain ⟨e, he, hq, z, hz, hzx⟩ := h
  obtain ⟨g, hg, hq₀, w, hw, hwx⟩ := h₀
  have h := (hzx.trans hwx.symm).map a.chart.symm.continuous
  simp only [Homeomorph.symm_apply_apply, Set.image_image, Set.image_id'] at h
  exact .trans _ _ _ hq (.trans _ _ _ (eqvGen_of_joinedIn he hg hz hw h) (.symm _ _ hq₀))

/-- A placed piece is placed at a point that is not double. -/
theorem not_isDouble_of_place {α : Type*} {m : α → Fin a.diagram.numCrossings}
    {q : a.diagram.Piece} {i : Fin n} {θ : ℝ}
    (h : IsPiecePlace a m q (planeProj (L i θ))) : ¬ IsDouble L (L i θ) := by
  obtain ⟨_, _, _, _, _, hj⟩ := h
  exact (planeProj_mem_image_freeSupport a).1 hj.target_mem

/-- **One piece of each component suffices.** -/
theorem carriesDots_of_forall_exists {d : ℤ} {F : GradedChainMap N a.diagram b.diagram d}
    (h : ∀ i : Fin n, ∃ θ₀ θ₁ q₀ q₁,
      IsPiecePlace a (Fin.elim0 : Fin 0 → Fin a.diagram.numCrossings) q₀ (planeProj (L i θ₀)) ∧
      IsPiecePlace b (Fin.elim0 : Fin 0 → Fin b.diagram.numCrossings) q₁ (planeProj (L' i θ₁)) ∧
      IsCarried F (Fin.elim0 : Fin 0 → Fin a.diagram.numCrossings) Fin.elim0
        (fun _ : Unit => q₀) fun _ => q₁) :
    CarriesDots N a b F := fun i θ q hq => by
  obtain ⟨θ₀, θ₁, q₀, q₁, h₀, h₁, hc⟩ := h i
  refine ⟨θ₁, q₁, h₁, hc.move (fun _ => slidesTo_of_passages a.uncoloured (eqvGen_of_places
    (hq.slide (not_isDouble_of_place hq) (not_isDouble_of_place h₀) fun _ _ y => y.elim0) h₀))
    fun _ => slidesTo_of_agree fun x y hne => ?_⟩
  rw [show x = y from by_contra fun e => hne (Matrix.one_apply_ne e)]

end FurtherProofs.LasagnaBraid

end
