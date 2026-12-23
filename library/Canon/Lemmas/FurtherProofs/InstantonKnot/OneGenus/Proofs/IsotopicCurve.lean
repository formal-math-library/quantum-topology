/-
Circles on a surface are isotopic to smooth curves.
-/
import Canon.Bridge.Proofs.Surface.CurveSmoothing
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Surface.TypeCompact
import Canon.Surface.ClosedOriented

/-!
# Circles on a surface are isotopic to smooth curves

An embedded circle on a closed surface is carried to a smooth curve by an isotopy of the surface.
The curve may be moved off finitely many points.

## Main results

* `FurtherProofs.InstantonKnot.exists_isotopy_smooth_curve`: the isotopy.
-/

open Set Function Topology
open scoped Manifold ContDiff
open Canon (SimpleClosedCurve)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- A circle on a surface is isotopic to a smooth curve off finitely many points. -/
theorem exists_isotopy_smooth_curve {g : ℕ} (s : Surface.ClosedOriented S g) {P : Set S}
    (hP : P.Finite) {c : C(Circle, S)} (hc : Injective c) (hcu : range c ≠ univ) :
    ∃ (h : S ≃ₜ S) (G : (ContinuousMap.id S).Homotopy (h : C(S, S)))
      (γ : SimpleClosedCurve (𝓡 2) S), (∀ t, Bijective fun p => G (t, p)) ∧
        h '' range c = γ.range ∧ Disjoint γ.range P := by
  have := s.isOfType.t2Space
  have := s.isOfType.compactSpace
  have := s.isOfType.connectedSpace
  have := hP.to_subtype
  have hU : IsOpen (range c)ᶜ := (isCompact_range c.continuous).isClosed.isOpen_compl
  obtain ⟨x, hx⟩ := nonempty_compl.2 hcu
  have : Nontrivial S := ⟨x, c 1, fun h => hx (h ▸ mem_range_self 1)⟩
  have hi : Infinite ((range c)ᶜ : Set S) := (infinite_of_mem_nhds x (hU.mem_nhds hx)).to_subtype
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat P
  -- move the circle off the points
  obtain ⟨φ, hφ, -, hφi⟩ := Manifold.exists_diffeomorph_forall_apply_eq (I := 𝓡 2) (M := S)
    (by simp) (fun _ => BoundarylessManifold.isInteriorPoint)
    (x := fun p : P => (Infinite.natEmbedding ((range c)ᶜ : Set S) (f p) : S)) (y := Subtype.val)
    (Subtype.val_injective.comp ((Infinite.natEmbedding _).injective.comp hf)) Subtype.val_injective
  have hd : Disjoint (φ '' range c) P := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hzP
    rw [← φ.injective (hφ ⟨_, hzP⟩)] at hz
    exact (Infinite.natEmbedding ((range c)ᶜ : Set S) (f ⟨_, hzP⟩)).2 hz
  -- make it smooth
  have hφc : Continuous (φ ∘ c) := φ.continuous.comp c.continuous
  obtain ⟨γ, F, hF, hF0, hFP, hF1⟩ := Surface.exists_isotopy_image_eq_smooth hP.isClosed
    ⟨φ ∘ c, (hφc.isClosedEmbedding (φ.injective.comp hc)).isEmbedding, range_comp φ c⟩ hd
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1⟩ := hφi.exists_family
  have h1 : ContinuousMap.HomotopicWith (ContinuousMap.id S) (φ.toHomeomorph : C(S, S))
      fun k => Bijective k :=
    ⟨⟨⟨⟨fun p => Ψ p.1 p.2, hΨ.continuous.comp ((continuous_subtype_val.comp
      continuous_fst).prodMk continuous_snd)⟩, fun x => by simp [hΨ0], fun x => by simp [hΨ1]⟩,
        fun t => (Ψ t).bijective⟩⟩
  have h2 : ContinuousMap.HomotopicWith (φ.toHomeomorph : C(S, S))
      ((φ.toHomeomorph.trans (F 1) : S ≃ₜ S) : C(S, S)) fun k => Bijective k :=
    ⟨⟨⟨⟨fun p => F p.1 (φ p.2), hF.comp (continuous_fst.prodMk
      (φ.continuous.comp continuous_snd))⟩, fun x => by simp [hF0], fun _ => rfl⟩,
      fun t => (F t).bijective.comp φ.bijective⟩⟩
  obtain ⟨G⟩ := h1.trans h2
  refine ⟨φ.toHomeomorph.trans (F 1), G.toHomotopy, γ, G.prop, ?_, ?_⟩
  · rw [← hF1, ← image_comp]
    rfl
  · rw [← hF1]
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hzP
    rw [(F 1).injective (hFP 1 _ hzP)] at hzP
    exact disjoint_left.1 hd hz hzP

end FurtherProofs.InstantonKnot
