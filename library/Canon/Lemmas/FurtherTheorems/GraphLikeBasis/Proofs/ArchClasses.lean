/-
The states of the graph with a loop round a new hole, in the skein module.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ArchSkein
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.HoleGraph
import Canon.Lemmas.Skein.StripGraph.RestrictStates

/-!
# The states of the graph with a loop round a new hole

In the skein module of the surface less the hole the states of the new graph are states of the old
graph, continued by pictures of curves.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsArchSite.exists_equiv_mk_eq`: the states of the new graph.
* `FurtherTheorems.GraphLikeBasis.IsArchSite.mk_eq_ring`: the states of the new loop.
-/

open scoped Manifold ContDiff
open Set Function Skein TemperleyLiebB

noncomputable section

namespace FurtherTheorems.GraphLikeBasis.IsArchSite

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {nV nE : ℕ} {G : StripGraph F nV nE} {h : Fin nE × Bool} {ρ : F → ℝ}
  {X : ℝ × ℝ → F} (hs : IsArchSite G h ρ X)
include hs

/-- **A state continued by a picture of curves** has the class of a state of the new graph.  The map
`T` turns the diagrams on the edge at the rim as this edge lies in the chart. -/
theorem exists_equiv_mk_eq {n c : ℕ} (hn : n = c + c) :
    ∃ T : Diagram n n ≃ Diagram n n,
      (∀ {δ : ℂ}, (∀ j : ℕ, j < n → IsUnit ((Polynomial.Chebyshev.S ℂ j).eval δ)) → ∀ D,
        (TL.basis ℂ δ n).repr (jonesWenzl ℂ δ n) (T D) =
          (TL.basis ℂ δ n).repr (jonesWenzl ℂ δ n) D) ∧
      ∀ {σ : Fin (nE + 1) → ℕ} {D : ∀ e, Diagram (σ e) (σ e)} (h1 : σ h.1.castSucc = n)
        (h2 : σ (Fin.last nE) = c) {C : Set F} {M : Set (ℝ × ℝ)} {r : Bool → Fin c → ℝ},
        G.IsTangleState (fun e => σ e.castSucc)
          (update (fun e => D e.castSucc) h.1 (Diagram.id _)) C →
        IsArchPicture (archPairing hn (T (h1 ▸ D h.1.castSucc)).1) (h2 ▸ D (Fin.last nE)).1 r M →
        ∀ {C₀ : Set (punctured (X (3, 0)))}, (holeGraph hs).IsTangleState σ D C₀ →
          ∀ (o : Manifold.Orientation (𝓡 2) (punctured (X (3, 0)))) (A : ℂˣ)
            (V₀ V : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (X (3, 0)) × ℝ)),
            (V₀ : Set (punctured (X (3, 0)) × ℝ)) = C₀ ×ˢ Icc (-1) 1 →
            (V : Set (punctured (X (3, 0)) × ℝ)) = (Subtype.val ⁻¹' (C ∪ X '' M)) ×ˢ Icc (-1) 1 →
              SkeinModule.mk (thickenedOrientation o) ℂ A V₀ =
                SkeinModule.mk (thickenedOrientation o) ℂ A V := by
  obtain ⟨τ, hτ1, hτ⟩ := hs.exists_perm_endPoint
  obtain ⟨T, hT, hTc⟩ := exists_equiv_turnEnds h.2 (hτ1.imp (fun h => h n) fun h => h n)
  refine ⟨T.symm, fun hΔ D => ?_, ?_⟩
  · rw [← hTc hΔ, T.apply_symm_apply]
  rintro σ D rfl rfl C M r hC hM C₀ hC₀ o A V₀ V hV₀ hV
  refine hs.mk_eq_of_isArchPicture o ℂ A (Z := Subtype.val '' C₀)
    (by rw [preimage_image_eq _ Subtype.val_injective, hV₀]) hn (fun a => ?_)
    ((StripGraph.isTangleState_restrictOpens_iff _ _ _).1 hC₀) hC (update_self ..)
    (fun e he => update_of_ne he ..) hM (hτ fun e => σ e.castSucc) hV
  rw [← hT, T.apply_symm_apply]

/-- **A ring round the hole** has the class of a state of the new loop. -/
theorem mk_eq_ring {N : Set (ℝ × ℝ)} {r : Bool → Fin 1 → ℝ}
    (hN : IsArchPicture (n := 0) (Sum.map id (Prod.map not id)) Sum.swap r N)
    {D : ∀ e, Diagram ((Pi.single (Fin.last nE) 1 : Fin (nE + 1) → ℕ) e)
      ((Pi.single (Fin.last nE) 1 : Fin (nE + 1) → ℕ) e)} {C₀ : Set (punctured (X (3, 0)))}
    (hC₀ : (holeGraph hs).IsTangleState (Pi.single (Fin.last nE) 1) D C₀)
    (o : Manifold.Orientation (𝓡 2) (punctured (X (3, 0)))) (A : ℂˣ)
    (V₀ V : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (X (3, 0)) × ℝ))
    (hV₀ : (V₀ : Set (punctured (X (3, 0)) × ℝ)) = C₀ ×ˢ Icc (-1) 1)
    (hV : (V : Set (punctured (X (3, 0)) × ℝ)) = (Subtype.val ⁻¹' (X '' N)) ×ˢ Icc (-1) 1) :
    SkeinModule.mk (thickenedOrientation o) ℂ A V₀ =
      SkeinModule.mk (thickenedOrientation o) ℂ A V :=
  hs.mk_eq_of_ring o ℂ A (Z := Subtype.val '' C₀)
    (by rw [preimage_image_eq _ Subtype.val_injective, hV₀])
    ((StripGraph.isTangleState_restrictOpens_iff _ _ _).1 hC₀) hN hV

end FurtherTheorems.GraphLikeBasis.IsArchSite
