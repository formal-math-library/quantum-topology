/-
The complex functions of a Hopf link near a web, adapted to the orbifold of the web.
-/
import Canon.Lemmas.FurtherProofs.WebHomology.AdaptedHopf

/-!
# The functions of a Hopf link in a ball

A Hopf link is added to a web in a ball off the web.  Its two circles are the zeros of two complex
functions, but the square roots of these functions need not be smooth on the orbifold of the larger
web.  Near the circles the functions are changed, so that they become Hopf functions for the
orbifold.

## Main result

* `FurtherProofs.WebHomology.IsBifold.exists_hopfMap`: the changed functions.
-/

open scoped Manifold ContDiff
open Set Metric
open TopologicalSpace (Opens)

namespace FurtherProofs.WebHomology

open Orbifold TightWeb
open InstantonWeb (hopfLink)

variable {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace Space N]
  [IsManifold (𝓡 3) ∞ N] [OrbifoldSpace (𝓡 3) N] {K V : Set N}

/-- **The functions of a Hopf link in a ball.** -/
theorem IsBifold.exists_hopfMap {o : Manifold.Orientation (𝓡 3) N}
    {φ : OpenPartialHomeomorph N Space} (hφ : IsHopfBall o K φ) (hV : V ⊆ K)
    (h : IsBifold (K ∪ φ.symm '' hopfLink 1) V) :
    ∃ ψ, IsHopfMap (𝓡 3) ψ ∧ IsHopfSpace (𝓡 3) ψ ∧ IsNearHopf φ ψ ∧
      ∀ x : unitPart φ, 1 / 2 ≤ ‖φ x‖ → ψ x = hopfFunctions (φ x) := by
  let O : Opens N := ⟨φ.source, φ.open_source⟩
  have hP : unitPart φ ≤ O := fun x hx => hx.1
  have hO := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 3) (n := ∞) O
  have hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun x : O => φ x := fun x =>
    .comp (𝓡 3) Space (hO x) ⟨⟨φ.toPartialEquiv, φ.open_source, φ.open_target, hφ.contMDiffOn,
      hφ.contMDiffOn_symm⟩, x.2, fun _ _ => rfl⟩
  have hb {x} (hx : x ∈ hopfLink 1) : x ∈ ball (0 : Space) (1 / 2) :=
    mem_ball_zero_iff.2 (norm_lt_of_mem_hopfLink hx)
  have hb' : ball (0 : Space) (1 / 2) ⊆ closedBall 0 1 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  have hd (x) (hx : x ∈ unitPart φ) : x ∉ K := hφ.disjoint.notMem_of_mem_left
    ⟨φ x, ball_subset_closedBall hx.2, φ.left_inv hx.1⟩
  have hc {k : Space → ℂ} (hk : Continuous k) (h0 : ∀ x, k x = 0 → x ∈ hopfLink 1) :
      IsCompact {x | x ∈ O ∧ k (φ x) = 0} := by
    have h1 : {x | k x = 0} ⊆ closedBall 0 1 := fun x hx => hb' (hb (h0 x hx))
    convert ((isCompact_closedBall (0 : Space) 1).of_isClosed_subset
      (isClosed_singleton.preimage hk) h1).image_of_continuousOn
      (φ.continuousOn_symm.mono (h1.trans hφ.closedBall_subset)) using 1
    ext x
    refine ⟨fun hx => ⟨φ x, hx.2, φ.left_inv hx.1⟩, ?_⟩
    rintro ⟨u, hu, rfl⟩
    have h2 := hφ.closedBall_subset (h1 hu)
    exact ⟨φ.map_target h2, (congrArg k (φ.right_inv h2)).trans hu⟩
  have hK (x) (hx : x ∈ unitPart φ) : x ∈ K ∪ φ.symm '' hopfLink 1 ↔ φ x ∈ hopfLink 1 := by
    refine ⟨fun h1 => ?_, fun h1 => .inr ⟨φ x, h1, φ.left_inv hx.1⟩⟩
    obtain ⟨u, hu, rfl⟩ := h1.resolve_left (hd x hx)
    rwa [φ.right_inv (hφ.closedBall_subset (hb' (hb hu)))]
  have hH := isHopfMap_hopfFunctions.contMDiff.continuous
  obtain ⟨g, hg, hg', hgC, hgf⟩ := h.exists_isHopfSpace_of_le hP (f := hopfFunctions ∘ φ)
    (C := (φ.source ∩ φ ⁻¹' ball 0 (1 / 2))ᶜ) (isHopfMap_hopfFunctions.comp hl)
    (hc (continuous_fst.comp hH) fun x hx => mem_hopfLink_iff.2 (.inl hx))
    (hc (continuous_snd.comp hH) fun x hx => mem_hopfLink_iff.2 (.inr hx))
    (fun x hx h1 => ⟨hx, ball_subset_ball (by norm_num) (hb (mem_hopfLink_iff.2 h1))⟩)
    (fun x hx => (hK x hx).trans mem_hopfLink_iff) (fun x hx h1 => hd x hx (hV h1))
    (φ.isOpen_inter_preimage isOpen_ball).isClosed_compl
    fun x hx hx' => not_or.1 fun h1 => hx ⟨hx', hb (mem_hopfLink_iff.2 h1)⟩
  refine ⟨fun x => g x, hg.comp (j := Opens.inclusion hP) fun x => ?_, hg',
    ⟨fun x => (hgf x x.2.1).1, fun x => (hgf x x.2.1).2⟩, fun x hx => hgC x fun h1 =>
      (mem_ball_zero_iff.1 h1.2).not_ge hx⟩
  exact .of_comp_left (continuous_inclusion hP).continuousAt (hO _)
    (Manifold.isLocalDiffeomorph_subtype_val (unitPart φ) x)

end FurtherProofs.WebHomology
