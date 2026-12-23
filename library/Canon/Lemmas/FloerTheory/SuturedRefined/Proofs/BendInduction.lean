/-
A property kept along moves and bends holds on all admissible diagrams.
-/
import Canon.Lemmas.FloerApplications.Sutured.Split.Proofs.OuterMoves

/-!
# Induction along isotopies, slides, diffeomorphisms and bends

Two admissible diagrams of one sutured manifold are joined by isotopies, handleslides,
diffeomorphisms and bends of the lower sides.  So a property that the first three keep, and that
passes from each diagram to some diagram with a bent side and back, holds on all admissible
diagrams once it holds on one.  Only the stabilisations that the bends make are needed.

## Main results

* `FarFloer.Sutured.holds_of_bends`: the induction.
-/

open Set Sutured Sutured.Moves Sutured.EndFlow
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- **The induction.**  A property kept by isotopies, handleslides, diffeomorphisms and by some
diagram at each bend holds on all admissible diagrams once it holds on one. -/
theorem holds_of_bends {Q : BalancedDiagram γ → Prop}
    (hmove : ∀ ⦃D D' : BalancedDiagram γ⦄, D.IsAdmissible → D'.IsAdmissible →
      D.IsIsotopy D' ∨ D.IsHandleslide D' → (Q D ↔ Q D'))
    (hdiff : ∀ ⦃D D' : BalancedDiagram γ⦄, D.IsAdmissible → D'.IsAdmissible →
      D.AreDiffeomorphic D' → (Q D ↔ Q D'))
    (hbend : ∀ {P : Type} [TopologicalSpace P] [T2Space P]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M},
      IsInteriorModel (n := 3) ι → ∀ (X : BalancedDiagram γ), X.IsAdmissible → ∀ {V : Set P},
        Bridge.Stable.IsBend (lowerSide ι X.height) V →
          ∃ Y : BalancedDiagram γ, Y.IsAdmissible ∧ (Q X ↔ Q Y) ∧ lowerSide ι Y.height = V)
    {E : BalancedDiagram γ} (hE : E.IsAdmissible) (h : Q E) {D : BalancedDiagram γ}
    (hD : D.IsAdmissible) : Q D := by
  have carried : ∀ {A B : BalancedDiagram γ}, A.IsAdmissible → A.AreDiffeomorphic B →
      B.IsAdmissible ∧ (Q A ↔ Q B) := fun {A B} hA hAB => by
    obtain ⟨-, e, σ, τ, -, hiso⟩ := hAB.exists_surfaceIso
    have hB := hiso.isAdmissible_iff.2 hA
    exact ⟨hB, hdiff hA hB hAB⟩
  obtain ⟨P, _, _, _, _, ι, hι⟩ := exists_interiorModel M
  have bends : ∀ {A : BalancedDiagram γ}, A.IsAdmissible → ∀ {W : Set P},
      Relation.ReflTransGen Bridge.Stable.IsBend (lowerSide ι A.height) W →
        ∃ B : BalancedDiagram γ, B.IsAdmissible ∧ (Q A ↔ Q B) ∧ lowerSide ι B.height = W := by
    intro A hA W hW
    induction hW with
    | refl => exact ⟨A, hA, Iff.rfl, rfl⟩
    | tail _ hstep ih =>
      obtain ⟨X, hX, hAX, rfl⟩ := ih
      obtain ⟨Y, hY, hXY, hlow⟩ := hbend hι X hX hstep
      exact ⟨Y, hY, hAX.trans hXY, hlow⟩
  obtain ⟨D₁, E₁, g, U, ⟨hd, -⟩, ⟨he, -⟩, -, -, ⟨hg, -⟩, hg', -⟩ := exists_common_germ D E
  obtain ⟨hD₁, hDD₁⟩ := carried hD hd.areDiffeomorphic
  obtain ⟨hE₁, hEE₁⟩ := carried hE he.areDiffeomorphic
  obtain ⟨W, W', hW, hW', hm⟩ := exists_bends_of_eventuallyEq hι D₁ E₁ (hg'.trans hg.symm)
  obtain ⟨X, hX, hDX, rfl⟩ := bends hD₁ hW
  obtain ⟨X', hX', hEX', rfl⟩ := bends hE₁ hW'
  obtain ⟨X₂, hpush, hlow, -⟩ := exists_isCarriedTo_of_isCompactlyMovable hι X hm
  obtain ⟨hX₂, hXX₂⟩ := carried hX hpush.areDiffeomorphic
  -- one surface
  have hr : range X'.inclusion = range X₂.inclusion := by
    rw [range_inclusion_eq_image_frontier hι, range_inclusion_eq_image_frontier hι, hlow]
  obtain ⟨Y, hchain, hrY, σ, τ, hc⟩ := BalancedDiagram.exists_joined_of_range_eq hr
  have hcar : Y.IsCarriedTo X' := ⟨fun _ => Diffeomorph.refl (𝓡∂ 3) M ∞, contMDiff_snd,
    fun _ => rfl, fun _ _ _ => rfl, σ, τ, hrY.symm.trans (image_id _).symm, fun i =>
      ⟨(congrArg range (hc i).1).symm.trans (image_id _).symm,
        (congrArg range (hc i).2).symm.trans (image_id _).symm⟩⟩
  obtain ⟨-, e', σ', τ', -, hsurf⟩ := hcar.areDiffeomorphic.exists_surfaceIso
  have hY : Y.IsAdmissible := hsurf.isAdmissible_iff.1 hX'
  have key : ∀ Z : BalancedDiagram γ, Z.IsAdmissible → Y.IsIsotopy Z → (Q X₂ ↔ Q Z) := by
    clear hc hrY hcar hsurf hY e' σ' τ' σ τ
    induction hchain with
    | refl => exact fun Z hZ hiso => hmove hX₂ hZ (Or.inl hiso)
    | @tail A B _ hstep ih =>
      intro Z hZ hiso
      rcases hstep with hi | hs
      · exact ih Z hZ (hi.trans hiso)
      · obtain ⟨A₁, B₁, h₁, h₂, hA, hB, hm'⟩ := BalancedDiagram.exists_admissible_handleslide hs
        exact ((ih A₁ h₁ hA).trans (hmove h₁ h₂ (Or.inr hm'))).trans
          (hmove h₂ hZ (Or.inl (hB.symm.trans hiso)))
  exact ((((hDD₁.trans hDX).trans hXX₂).trans (key Y hY (.refl Y))).trans
    (hdiff hY hX' hcar.areDiffeomorphic)).2 (hEX'.1 (hEE₁.1 h))

end FarFloer.Sutured

end
