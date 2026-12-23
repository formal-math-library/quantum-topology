/-
A homeomorphism of a closed oriented surface is isotopic to a diffeomorphism that fixes given
points.
-/
import Canon.Bridge.Proofs.Surface.ToHomeoMod
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Surface.TypeCompact
import Canon.Surface.ClosedOriented

/-!
# Homeomorphisms of surfaces as diffeomorphisms

An orientation-preserving homeomorphism of a closed oriented surface is isotopic to a
diffeomorphism, and finitely many points are moved back by a diffeomorphism isotopic to the
identity.

## Main results

* `FurtherProofs.InstantonKnot.exists_diffeomorph_isotopic`: the statement.
-/

open scoped Manifold ContDiff
open Set Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- A homeomorphism of a closed oriented surface that keeps the orientation is isotopic to a
diffeomorphism that does not move the points of a given finite set. -/
theorem exists_diffeomorph_isotopic {g : ℕ} (s : Surface.ClosedOriented S g) {φ : S ≃ₜ S}
    (hφ : s.orientation.HomeomorphPreserves s.orientation φ) {P : Set S} (hP : P.Finite) :
    ∃ f : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S, s.orientation.Preserves s.orientation f ∧ (∀ p ∈ P, f p = p) ∧
      ∃ H : C(unitInterval × S, S), (∀ p, H (0, p) = φ p) ∧ (∀ p, H (1, p) = f p) ∧
        ∀ t, Function.Bijective fun p => H (t, p) := by
  have := s.isOfType.t2Space
  have := s.isOfType.compactSpace
  have := s.isOfType.connectedSpace
  have := hP.to_subtype
  obtain ⟨d, hd, hiso⟩ := Surface.exists_mem_diffeoGroup_isotopicThrough s.orientation
    (Surface.mem_homeoGroup_empty hφ)
  let f₀ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S :=
    { toEquiv := d.toEquiv
      contMDiff_toFun := hd.1.1.1
      contMDiff_invFun := hd.1.1.2.1 }
  obtain ⟨h, hh, ho, hi⟩ := Manifold.exists_diffeomorph_forall_apply_eq (I := 𝓡 2) (M := S)
    (by simp) (fun x => BoundarylessManifold.isInteriorPoint) (x := fun p : P => f₀ p)
    (y := Subtype.val) (f₀.injective.comp Subtype.val_injective) Subtype.val_injective
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1⟩ := hi.exists_family
  refine ⟨f₀.trans h, hd.1.1.2.2.diffeomorph_trans (ho _), fun p hp => hh ⟨p, hp⟩, ?_⟩
  have h₁ : ContinuousMap.HomotopicWith (φ : C(S, S)) (f₀.toHomeomorph : C(S, S))
      fun k => Function.Bijective k := by
    obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 hiso
    exact ⟨⟨⟨F, h0, h1⟩, fun t => by
      obtain ⟨k, -, hk⟩ := hF t
      have hb := k.bijective
      rwa [show (k : S → S) = fun x => F (t, x) from funext hk] at hb⟩⟩
  have h₂ : ContinuousMap.HomotopicWith (f₀.toHomeomorph : C(S, S))
      ((f₀.trans h).toHomeomorph : C(S, S)) fun k => Function.Bijective k := by
    refine ⟨⟨⟨⟨fun q => Ψ q.1 (f₀ q.2), hΨ.continuous.comp ((continuous_subtype_val.comp
      continuous_fst).prodMk (f₀.continuous.comp continuous_snd))⟩, fun x => ?_, fun x => ?_⟩,
      fun t => (Ψ t).bijective.comp f₀.bijective⟩⟩
    · exact (congrArg (fun t : ℝ => Ψ t (f₀ x)) Set.Icc.coe_zero).trans (hΨ0 _)
    · exact (congrArg (fun t : ℝ => Ψ t (f₀ x)) Set.Icc.coe_one).trans (hΨ1 _)
  obtain ⟨H⟩ := h₁.trans h₂
  exact ⟨H.toContinuousMap, H.apply_zero, H.apply_one, H.prop⟩

end FurtherProofs.InstantonKnot
