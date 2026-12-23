/-
Drawings of a link by diagrams carried onto a drawing of it.
-/
import Canon.FoamCategories.Lasagna.DrawnLink

/-!
# Carried drawings

If each segment of a second diagram is carried, by a second placement, forwards onto a piece of a
segment of a diagram that is drawn on a link, consecutive pieces fitting and crossings lying on
crossings, then the second diagram is drawn on the link by the second placement.

## Main definitions

* `FloerLinks.SameLink.IsCarriedInto`: the condition.

## Main results

* `FloerLinks.SameLink.IsCarriedInto.draws`: the second diagram draws the link.
* `FloerLinks.SameLink.exists_isotopy_trans_symm`: placements moved by an inverse isotopy.
-/

open Set AffineMap GlFoam FoamCat
open scoped Manifold ContDiff

namespace FloerLinks.SameLink

variable {D E : DrawnDiagram} {h k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

/-- The placement `k` carries the segment `e` of `E` forwards onto the piece of the segment `p e`
of `D`, placed by `h`, between the parameters `φ e 0` and `φ e 1`: consecutive pieces fit, every
point of `D` is met and the crossings of `E` lie on those of `D`, over on over. -/
structure IsCarriedInto (D E : DrawnDiagram) (h k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (p : Fin E.numEdges → Fin D.numEdges) (φ : Fin E.numEdges → ℝ → ℝ)
    (σ : Fin D.numCrossings ≃ Fin E.numCrossings) : Prop where
  /-- The parameters move continuously. -/
  continuous : ∀ e, ContinuousOn (φ e) (Icc 0 1)
  /-- The parameters increase. -/
  strictMono : ∀ e, StrictMonoOn (φ e) (Icc 0 1)
  /-- The pieces lie in their segments. -/
  mapsTo : ∀ e, MapsTo (φ e) (Icc 0 1) (Icc 0 1)
  /-- The placement of a point. -/
  apply_eq : ∀ e, ∀ s ∈ Icc (0 : ℝ) 1, k (lineMap (E.tail e) (E.head e) s) =
    h (lineMap (D.tail (p e)) (D.head (p e)) (φ e s))
  /-- Consecutive pieces continue one another. -/
  fits : ∀ e e', E.tail e' = E.head e → p e' = p e ∧ φ e' 0 = φ e 1 ∨
    D.tail (p e') = D.head (p e) ∧ φ e 1 = 1 ∧ φ e' 0 = 0
  /-- Every point of the first diagram is met. -/
  covers : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∃ e, ∃ r ∈ Icc (0 : ℝ) 1, p e = a ∧ φ e r = s
  /-- The over segment of a crossing lies in that of its crossing. -/
  over : ∀ c, p (E.overEdge (σ c)) = D.overEdge c
  /-- The under segment of a crossing lies in that of its crossing. -/
  under : ∀ c, p (E.underEdge (σ c)) = D.underEdge c

/-- A diagram carried into a drawing is drawn on the same link. -/
theorem IsCarriedInto.draws {p : Fin E.numEdges → Fin D.numEdges} {φ : Fin E.numEdges → ℝ → ℝ}
    {σ : Fin D.numCrossings ≃ Fin E.numCrossings} (hc : IsCarriedInto D E h k p φ σ) {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hk : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = k x) (hD : Draws D L h) : Draws E L k := by
  obtain ⟨-, hP, comp, u, hu, hjoin, hall, hcross⟩ := hD
  refine ⟨hk, hP, fun e => comp (p e), fun e s => u (p e) (φ e s), fun e => ⟨?_, ?_, ?_⟩, ?_, ?_,
    ?_⟩
  · exact (hu (p e)).1.comp (hc.continuous e) (hc.mapsTo e)
  · exact (hu (p e)).2.1.comp (hc.strictMono e) (hc.mapsTo e)
  · intro s hs
    rw [hc.apply_eq e s hs]
    exact (hu (p e)).2.2 _ (hc.mapsTo e hs)
  · intro e e' he
    rcases hc.fits e e' he with ⟨hp, hφ⟩ | ⟨hp, h1, h0⟩
    · show L (comp (p e')) (u (p e') (φ e' 0)) = L (comp (p e)) (u (p e) (φ e 1))
      rw [hp, hφ]
    · show L (comp (p e')) (u (p e') (φ e' 0)) = L (comp (p e)) (u (p e) (φ e 1))
      rw [h1, h0]
      exact hjoin _ _ hp
  · intro i θ
    obtain ⟨a, s, hs, he⟩ := hall i θ
    obtain ⟨e, r, hr, hpe, hφ⟩ := hc.covers a s hs
    refine ⟨e, r, hr, ?_⟩
    show L i θ = L (comp (p e)) (u (p e) (φ e r))
    rw [hpe, hφ]
    exact he
  · intro c s hs s' hs' he
    obtain ⟨c, rfl⟩ := σ.surjective c
    have h1 := congrArg k he
    rw [hc.apply_eq _ s hs, hc.apply_eq _ s' hs', hc.over, hc.under] at h1
    have h2 := hcross c _ (hc.mapsTo _ hs) _ (hc.mapsTo _ hs') (h.injective h1)
    show L (comp (p (E.underEdge (σ c)))) (u (p (E.underEdge (σ c))) (φ _ s')) 2 <
      L (comp (p (E.overEdge (σ c)))) (u (p (E.overEdge (σ c))) (φ _ s)) 2
    rw [hc.over, hc.under]
    exact h2

/-- A placement isotopic to the identity, after the inverse of the end of an isotopy, is isotopic
to the identity. -/
theorem exists_isotopy_trans_symm (hh : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = h x)
    (θ : PlaneIsotopy) :
    ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = (θ.toFun 1).symm.trans h x := by
  obtain ⟨φ, hφ⟩ := hh
  refine ⟨⟨fun t => (θ.toFun 1).symm.trans ((θ.toFun (1 - t)).trans (φ.toFun t)), ?_,
    fun x => ?_⟩, fun x => ?_⟩
  · show Continuous fun q : ℝ × (ℝ × ℝ) => φ.1 q.1 (θ.1 (1 - q.1) ((θ.toFun 1).symm q.2))
    exact φ.2.1.comp (continuous_fst.prodMk (θ.2.1.comp
      ((continuous_const.sub continuous_fst).prodMk
        ((θ.toFun 1).symm.continuous.comp continuous_snd))))
  · show φ.1 0 (θ.1 (1 - 0) ((θ.toFun 1).symm x)) = x
    rw [φ.2.2, sub_zero]
    exact (θ.toFun 1).apply_symm_apply x
  · show φ.toFun 1 (θ.1 (1 - 1) ((θ.toFun 1).symm x)) = h ((θ.toFun 1).symm x)
    rw [sub_self, θ.2.2, hφ]

end FloerLinks.SameLink
