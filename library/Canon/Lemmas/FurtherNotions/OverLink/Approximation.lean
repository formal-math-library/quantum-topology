/-
Smooth maps near a continuous map from a framed manifold.
-/
import Canon.Lemmas.FurtherNotions.OverLink.Placement
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.TietzeExtension

/-!
# Smooth approximation on framed manifolds

A continuous map from a framed manifold to `ℝ^n` is uniformly near a smooth one.
-/

open Topology Set HigherBord FactorizationHomology
open scoped ContDiff Manifold

noncomputable section

namespace FurtherNotions

variable {n : ℕ}

/-- A submanifold is locally closed. -/
theorem isLocallyClosed_of_isSubmanifold {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {S : Set E} (hS : IsSubmanifold k S) : IsLocallyClosed S := by
  refine ((isLocallyClosed_tfae S).out 0 3).2 fun x hx => ?_
  obtain ⟨c, F, -, hF, -, U, hU, hxU, hSU⟩ := hS x hx
  refine ⟨U, hxU, hU, fun y hy => (hSU.symm.subset ⟨?_, hy.1⟩).1⟩
  refine closure_minimal (t := F ⁻¹' {0}) ?_ (isClosed_singleton.preimage hF.continuous)
    (hU.inter_closure hy)
  exact fun z hz => (hSU.subset hz.symm).1

/-- A continuous map on a submanifold is uniformly near the restriction of a map that is smooth near
the submanifold. -/
theorem exists_contDiffOn_dist_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} {S : Set E} (hS : IsSubmanifold k S) (φ : C(S, Fin n → ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : Set E) (F : E → Fin n → ℝ), IsOpen W ∧ S ⊆ W ∧ ContDiffOn ℝ ∞ F W ∧
      ∀ x : S, dist (F x) (φ x) < ε := by
  classical
  let W : TopologicalSpace.Opens E :=
    ⟨coborder S, (isLocallyClosed_of_isSubmanifold hS).isOpen_coborder⟩
  have hSW : S ⊆ W := subset_coborder
  have := FiniteDimensional.proper_real E
  have := W.2.locallyCompactSpace
  let S' : Set W := Subtype.val ⁻¹' S
  obtain ⟨Φ, hΦ⟩ := ContinuousMap.exists_restrict_eq (s := S') isClosed_preimage_val_coborder
    (φ.comp ⟨fun w => ⟨w.1.1, w.2⟩, by fun_prop⟩)
  obtain ⟨f, hf, -⟩ := Φ.continuous.exists_contMDiff_approx 𝓘(ℝ, E) ⊤ (ε := fun _ => ε)
    continuous_const fun _ => hε
  let F : E → Fin n → ℝ := fun x => if h : x ∈ W then f ⟨x, h⟩ else 0
  have hF : ∀ w : W, F w = f w := fun w => dif_pos w.2
  refine ⟨W, F, W.2, hSW, fun x hx => ?_, fun x => ?_⟩
  · refine (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : W))).1 ?_)
      ).contDiffWithinAt
    exact (f.contMDiff.contMDiffAt).congr_of_eventuallyEq (.of_forall hF)
  · have h := DFunLike.congr_fun hΦ (⟨⟨x, hSW x.2⟩, x.2⟩ : S')
    have h' := hf ⟨x, hSW x.2⟩
    rwa [← hF, show Φ ⟨x, hSW x.2⟩ = φ x from h] at h'

/-- A continuous map from a framed manifold to `ℝ^n` is uniformly near a smooth one. -/
theorem exists_isSmoothMap_dist_lt (M : FramedManifold n) (φ : C(M.support, Fin n → ℝ)) {ε : ℝ}
    (hε : 0 < ε) : ∃ φ' : M.support → Fin n → ℝ,
      IsSmoothMap (Sum.inr M : Piece n) φ' ∧ ∀ p, dist (φ' p) (φ p) < ε := by
  obtain ⟨r, S, ψ, hS, hψ, hG⟩ := M.isFramingGraph
  have hS' : ∀ x : S, toInf r n x ∈ M.support := fun x =>
    ⟨toInf r n (0 : tangentSpace S x.1), ψ x 0, hG ▸ ⟨x, 0, rfl⟩⟩
  have hM : ∀ p : M.support, ∃ x : S, (p : Inf n) = toInf r n x := by
    rintro ⟨y, u, v, h⟩
    rw [hG] at h
    obtain ⟨x, w, hx⟩ := h
    exact ⟨x, congrArg Prod.fst hx⟩
  obtain ⟨W, F, hW, hSW, hF, hFφ⟩ := exists_contDiffOn_dist_lt hS
    (φ.comp ⟨fun x => ⟨toInf r n x, hS' x⟩,
      ((continuous_toInf r n).comp continuous_subtype_val).subtype_mk _⟩) hε
  refine ⟨fun p => F (Placement.cut r n p), fun s U f g hU hf hg => ?_, fun p => ?_⟩
  · have hfg : ∀ y : U, Placement.cut r n (g y) = padCLM s r n (f y) := fun y =>
      (congrArg (Placement.cut r n) (hg y)).trans (Placement.cut_toInf _)
    refine ⟨fun y => F (padCLM s r n (f y)), hF.comp ((padCLM s r n).contDiff.comp_contDiffOn hf)
      fun y hy => ?_, fun y => congrArg F (hfg y)⟩
    obtain ⟨x, hx⟩ := hM (g ⟨y, hy⟩)
    have h := hfg ⟨y, hy⟩
    rw [hx, Placement.cut_toInf_self] at h
    exact h ▸ hSW x.2
  · obtain ⟨x, hx⟩ := hM p
    obtain rfl : p = ⟨toInf r n x, hS' x⟩ := Subtype.ext hx
    exact (congrArg (fun z => dist (F z) _) (Placement.cut_toInf_self x.1)).trans_lt (hFφ x)

end FurtherNotions
