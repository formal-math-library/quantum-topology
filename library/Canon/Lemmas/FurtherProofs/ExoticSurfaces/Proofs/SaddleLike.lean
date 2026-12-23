/-
Cobordisms that are one saddle and products.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.FramedPresentations
import Canon.Knot.BallSurface.Proofs.BottomMeeting
import Canon.Knot.BallSurface.Proofs.StackEuler
import Canon.Lemmas.FloerApplications.HaydenSundberg.ReverseHessian
import Canon.Lemmas.Lasagna.GlTwo.TrackFacts

/-!
# Cobordisms with one saddle

One saddle beside products is a cobordism without deaths, of Euler characteristic `-1`, all of whose
components meet the bottom.  Tracks before and after such a cobordism, seen backwards, give one
again.

## Main definition

* `FurtherProofs.ExoticSurfaces.IsSaddleLike`.

## Main results

* `FurtherProofs.ExoticSurfaces.exists_isTrack_of_isotopicB`;
* `FurtherProofs.ExoticSurfaces.IsSaddleLike.reverse_stack_tracks`.
-/

noncomputable section

open AlgebraicTopology FarFloer.HaydenSundberg Knot Lasagna.GlTwo
open scoped Manifold

namespace FurtherProofs.ExoticSurfaces

variable {n₀ n₁ n₂ n₃ : ℕ} {L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁} {L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂}
  {L₃ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₃}

/-- A cobordism without deaths, of Euler characteristic `-1`, all of whose components meet the
bottom, like one saddle beside products. -/
structure IsSaddleLike (S : LinkCobordism L₀ L₁) : Prop where
  hasPosHessian : S.HasPosHessian
  meetsBottom : ∀ p : S.surface, ∃ q ∈ connectedComponent p, q.1.2 = 0
  eulerCharacteristic_eq : eulerCharacteristic S.surface = -1

/-- The components of a track meet the bottom. -/
theorem exists_snd_eq_zero_of_isTrack {S : LinkCobordism L₀ L₁} (h : S.IsTrack) :
    ∀ p : S.surface, ∃ q ∈ connectedComponent p, q.1.2 = 0 :=
  let ⟨_, f, hf⟩ := h
  exists_snd_eq_zero_of_levels f.toFun f.contDiff_apply fun t _ x => hf.2 t x

/-- The components of a reversed track meet the bottom. -/
theorem exists_snd_eq_zero_of_reverse_isTrack {S : LinkCobordism L₀ L₁} (h : S.IsTrack) :
    ∀ p : S.reverse.surface, ∃ q ∈ connectedComponent p, q.1.2 = 0 :=
  let ⟨_, f, hf⟩ := h
  exists_snd_eq_zero_of_levels (fun t => f.toFun (1 - t)) (fun i => (f.contDiff_apply i).comp
    (((contDiff_const (c := (1 : ℝ))).sub contDiff_fst).prodMk contDiff_snd))
    fun t _ x => (S.mem_reverse_carrier x t).trans (hf.2 _ x)

/-- The components of a reversed stack meet the bottom if those of the reverses do. -/
theorem exists_snd_eq_zero_of_reverse_stack {S : LinkCobordism L₀ L₁} {T : LinkCobordism L₁ L₂}
    (hS : ∀ p : S.reverse.surface, ∃ q ∈ connectedComponent p, q.1.2 = 0)
    (hT : ∀ p : T.reverse.surface, ∃ q ∈ connectedComponent p, q.1.2 = 0) :
    ∀ p : (S.stack T).reverse.surface, ∃ q ∈ connectedComponent p, q.1.2 = 0 := by
  have e : (S.stack T).reverse.surface = (T.reverse.stack S.reverse).surface :=
    congrArg (· ∩ _) (reverse_stack_carrier S T)
  rw [e]
  exact exists_snd_eq_zero_of_stack hT hS

/-- Links that are isotopic up to the order of their components are joined by a track. -/
theorem exists_isTrack_of_isotopicB (σ : Fin n₀ ≃ Fin n₁)
    (h : L₀.IsotopicB (L₁.sublink σ.toEmbedding)) : ∃ S : LinkCobordism L₀ L₁, S.IsTrack :=
  have ⟨f, _⟩ := h.exists_isotopy
  ⟨f.track σ fun _ _ => rfl, _, f, f.isTrackOf_track _ _⟩

/-- A saddle seen backwards between two tracks is one. -/
theorem IsSaddleLike.reverse_stack_tracks {P : LinkCobordism L₀ L₁} {S : LinkCobordism L₁ L₂}
    {Q : LinkCobordism L₂ L₃} (hS : IsSaddleLike S.reverse) (hP : P.IsTrack) (hQ : Q.IsTrack) :
    IsSaddleLike (P.stack (S.stack Q)).reverse := by
  have h₁ := exists_snd_eq_zero_of_reverse_isTrack hP
  have h₂ := exists_snd_eq_zero_of_reverse_isTrack hQ
  obtain ⟨_, _, hf⟩ := hP
  obtain ⟨_, _, hg⟩ := hQ
  refine ⟨hasPosHessian_reverse_stack hf.hasPosHessian_reverse
    (hasPosHessian_reverse_stack hS.hasPosHessian hg.hasPosHessian_reverse),
    exists_snd_eq_zero_of_reverse_stack h₁
      (exists_snd_eq_zero_of_reverse_stack hS.meetsBottom h₂), ?_⟩
  rw [eulerCharacteristic_reverse_surface, LinkCobordism.eulerCharacteristic_surface_stack,
    LinkCobordism.eulerCharacteristic_surface_stack, eulerCharacteristic_track hf,
    eulerCharacteristic_track hg, ← eulerCharacteristic_reverse_surface S,
    hS.eulerCharacteristic_eq]
  norm_num

end FurtherProofs.ExoticSurfaces

end
