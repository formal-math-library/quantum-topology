/-
Room for the circles off the windows of a frame.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.Frame
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.Stability

/-!
# Room off the windows

Circles that follow a frame are moved so that they follow it still: by diffeomorphisms that rest on
a closed set about the frame, which leaves room for the circles, and by small ones that fix the
connected set of the frame.

## Main definitions

* `FurtherProofs.ContactClass.LeavesRoom Z Ψ a C`: the closed set `C` leaves room for the curves
  in `a`.
* `FurtherProofs.ContactClass.FollowsFreely Z Ψ ζ a`: the curves in `a` follow the frame and have
  room.

## Main results

* `FurtherProofs.ContactClass.Follows.eventually`: small moves.
* `FurtherProofs.ContactClass.LeavesRoom.eventually`: the closed set is moved as well.
-/

open Set Filter Function Metric Topology
open Complex (I)
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

variable {S : Type*} [TopologicalSpace S] {κ : Type*} {Z B B' C : Set S}
  {Ψ : κ → OpenPartialHomeomorph S ℂ} {ζ : ℂ} {a : Set (Set S)}

/-- The closed set `C` about the connected set `Z` and the windows `Ψ j` of a frame *leaves room*
for the curves in `a`: they do not disconnect the rest of the surface, none of them stays in `C`,
and `Z` comes to the edge of `C`. -/
structure LeavesRoom (Z : Set S) (Ψ : κ → OpenPartialHomeomorph S ℂ) (a : Set (Set S))
    (C : Set S) : Prop where
  isClosed : IsClosed C
  subset : Z ⊆ C
  image_subset : ∀ j, (Ψ j).symm '' closedBall 0 (99 / 100) ⊆ interior C
  isPreconnected : IsPreconnected (C ∪ ⋃₀ a)ᶜ
  notSubset : ∀ c ∈ a, ¬c ⊆ C
  nonempty : (Z ∩ closure Cᶜ).Nonempty

/-- The curves in `a` follow the frame in the direction `ζ` and have room off its windows. -/
structure FollowsFreely (Z : Set S) (Ψ : κ → OpenPartialHomeomorph S ℂ) (ζ : ℂ)
    (a : Set (Set S)) : Prop extends Follows Z Ψ ζ (⋃₀ a) where
  exists_leavesRoom : ∃ C, LeavesRoom Z Ψ a C

/-- Whether a set follows a frame is seen near the frame. -/
theorem Follows.congr (h : Follows Z Ψ ζ B) (hζ : ‖ζ‖ = 1) (hZ : Z ⊆ C)
    (hΨ : ∀ j, (Ψ j).symm '' closedBall 0 (99 / 100) ⊆ C) (hB : ∀ p ∈ C, p ∈ B' ↔ p ∈ B) :
    Follows Z Ψ ζ B' := by
  refine ⟨disjoint_left.2 fun z hz hz' => disjoint_left.1 h.disjoint hz ((hB z (hZ hz)).1 hz'),
    fun j => ?_⟩
  obtain ⟨r, g, h1, h2, hg⟩ := h.exists_isGraphOn j
  refine ⟨r, g, h1, h2, hg.contDiffAt, hg.abs_lt, fun x hx y hy => ?_⟩
  rw [hB _ (hΨ j ⟨_, ?_, rfl⟩), hg.mem_iff x hx y hy]
  rw [mem_closedBall_zero_iff, norm_mul, hζ, one_mul, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
    Complex.sq_norm, Complex.normSq_add_mul_I]
  have h3 := sq_le_sq' hx.1 hx.2
  have h4 := sq_le_sq' hy.1 hy.2
  nlinarith

section Small

variable [ChartedSpace ℂ S] [Finite κ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : E → S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}

/-- **Small moves** that fix the connected set of a frame keep the sets that follow it. -/
theorem Follows.eventually (h : Follows Z Ψ ζ B) (hζ : ‖ζ‖ = 1) (hΨ : ∀ j, IsWindow (Ψ j))
    (he : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) 1 fun p : E × S => (e p.1).symm p.2)
    (h0 : ∀ z, e 0 z = z) (hZ : ∀ τ, ∀ z ∈ Z, e τ z = z) :
    ∀ᶠ τ in 𝓝 (0 : E), Follows Z Ψ ζ (e τ '' B) := by
  have hj : ∀ j, ∀ᶠ τ in 𝓝 (0 : E),
      ∃ r g, 1 / 2 < r ∧ r ≤ 7 / 10 ∧ IsGraphOn (Ψ j) ζ r (e τ '' B) g := fun j => by
    obtain ⟨r, g, h1, h2, hg⟩ := h.exists_isGraphOn j
    obtain ⟨r', h3, h4⟩ := exists_between h1
    filter_upwards [hg.eventually_exists (hΨ j) hζ (by linarith) h4 h2 he h0] with τ ⟨g', hg'⟩
    exact ⟨r', g', h3, h4.le.trans h2, hg'⟩
  filter_upwards [eventually_all.2 hj] with τ hτ
  refine ⟨disjoint_left.2 ?_, hτ⟩
  rintro _ hz ⟨x, hx, rfl⟩
  have h1 : e τ x = x := (e τ).injective (hZ τ _ hz)
  rw [h1] at hz
  exact disjoint_left.1 h.disjoint hz hx

end Small

/-- A homeomorphism that fixes the connected set and keeps the windows in the closed set. -/
theorem LeavesRoom.map (h : LeavesRoom Z Ψ a C) (e : S ≃ₜ S) (hZ : ∀ z ∈ Z, e z = z)
    (hΨ : ∀ j, (Ψ j).symm '' closedBall 0 (99 / 100) ⊆ interior (e '' C)) :
    LeavesRoom Z Ψ (image e '' a) (e '' C) where
  isClosed := e.isClosed_image.2 h.isClosed
  subset z hz := ⟨z, h.subset hz, hZ z hz⟩
  image_subset := hΨ
  isPreconnected := by
    rw [← image_sUnion, ← image_union, ← image_compl_eq e.bijective]
    exact h.isPreconnected.image _ e.continuous.continuousOn
  notSubset := by
    rintro _ ⟨c, hc, rfl⟩ h'
    exact h.notSubset c hc ((image_subset_image_iff e.injective).1 h')
  nonempty := by
    obtain ⟨z, hz, hz'⟩ := h.nonempty
    refine ⟨z, hz, ?_⟩
    rw [← image_compl_eq e.bijective, ← e.image_closure]
    exact ⟨z, hz', hZ z hz⟩

/-- **Small moves** that fix the connected set of a frame carry the closed set with the circles. -/
theorem LeavesRoom.eventually [ChartedSpace ℂ S] [Finite κ] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (h : LeavesRoom Z Ψ a C) (hΨ : ∀ j, IsWindow (Ψ j))
    {e : E → S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S} (he : Continuous fun p : E × S => (e p.1).symm p.2)
    (h0 : ∀ z, e 0 z = z) (hZ : ∀ τ, ∀ z ∈ Z, e τ z = z) :
    ∀ᶠ τ in 𝓝 (0 : E), LeavesRoom Z Ψ (image (e τ) '' a) (e τ '' C) := by
  have hj : ∀ j, ∀ᶠ τ in 𝓝 (0 : E), ∀ p ∈ (Ψ j).symm '' closedBall 0 (99 / 100),
      (e τ).symm p ∈ interior C := fun j => by
    have hsub : closedBall (0 : ℂ) (99 / 100) ⊆ (Ψ j).target := by
      rw [(hΨ j).target_eq]
      exact closedBall_subset_ball (by norm_num)
    refine ((isCompact_closedBall _ _).image_of_continuousOn
      ((Ψ j).continuousOn_symm.mono hsub)).eventually_forall_of_forall_eventually fun p hp => ?_
    have hp0 : (e 0).symm p = p := (e 0).injective (((e 0).apply_symm_apply p).trans (h0 p).symm)
    exact he.continuousAt.eventually_mem
      (isOpen_interior.mem_nhds (by simpa only [hp0] using h.image_subset j hp))
  filter_upwards [eventually_all.2 hj] with τ hτ
  refine h.map (e τ).toHomeomorph (hZ τ) fun j p hp => ?_
  rw [← Homeomorph.image_interior]
  exact ⟨_, hτ j p hp, (e τ).apply_symm_apply p⟩

end FurtherProofs.ContactClass
