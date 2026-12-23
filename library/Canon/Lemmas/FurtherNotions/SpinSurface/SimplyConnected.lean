/-
The 2-handlebody of a link is simply connected.
-/
import Canon.Kirby.TwoHandlebody
import Canon.Lemmas.Kirby.ExoticTrace.TraceTopology.Basic

/-!
# The 2-handlebody of a link is simply connected

A handle `D² × D²` attached along `S¹ × D²` keeps a space simply connected, so the ball with one
handle for each component of a link is simply connected.

## Main results

* `FurtherNotions.SpinSurface.simplyConnectedSpace_of_handle`: attaching one handle.
* `FurtherNotions.SpinSurface.simplyConnectedSpace`: the 2-handlebody of a tube is simply connected.
-/

open scoped Manifold ContDiff
open Metric Set Function Kirby

noncomputable section

namespace FurtherNotions.SpinSurface

/-- A Hausdorff space made of a simply connected closed set `A` and a handle `D² × D²` which meets
it in `S¹ × D²` is simply connected. -/
theorem simplyConnectedSpace_of_handle {X : Type} [TopologicalSpace X] [T2Space X] {A : Set X}
    (hA : IsClosed A) [SimplyConnectedSpace A] {e : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 → X}
    (he : Continuous e) (hinj : Injective e) (hcov : ∀ x, x ∈ A ∨ ∃ p, e p = x)
    (hbd : ∀ p, e p ∈ A ↔ ‖(p.1 : ℂ)‖ = 1) : SimplyConnectedSpace X := by
  have := (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  obtain ⟨U, V, hU, hV, hUV, ⟨eU⟩, ⟨eV⟩, ⟨eI⟩⟩ := AlgebraicTopology.exists_open_cover_of_handles
    (m := 1) hA (fun _ => e) (fun _ => he) (fun i j p q h => ⟨Subsingleton.elim i j, hinj h⟩)
    (fun x => (hcov x).imp_right fun ⟨p, h⟩ => ⟨0, p, h⟩) (fun _ => hbd)
  have : ContractibleSpace V :=
    ((Homeomorph.uniqueProd (Fin 1) _).symm.trans eV).symm.contractibleSpace
  have : PathConnectedSpace (Ioo (0 : ℝ) 1) := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Ioo (0 : ℝ) 1).isPathConnected ⟨1 / 2, by norm_num⟩)
  have : PathConnectedSpace ↥(U ∩ V) :=
    ((Homeomorph.uniqueProd (Fin 1) _).symm.trans eI).surjective.pathConnectedSpace
      ((Homeomorph.uniqueProd (Fin 1) _).symm.trans eI).continuous
  exact SimplyConnectedSpace.of_isOpen_union hU hV hUV eU.symm.simplyConnectedSpace
    (show SimplyConnectedSpace _ from inferInstance)
    (isPathConnected_iff_pathConnectedSpace.2 inferInstance)

variable {m : ℕ}

/-- The ball with handles attached along a tube of a link is simply connected. -/
theorem simplyConnectedSpace_trace
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube K) :
    SimplyConnectedSpace (Trace (attachingMap T)) := by
  set t := attachingMap T
  have hc : ∀ i, Continuous (t i) := continuous_attachingMap T
  have := Trace.t2Space t hc
  let B : Finset (Fin m) → Set (Trace t) := fun s =>
    range (Trace.ball t) ∪ ⋃ i ∈ s, range (Trace.handle t i)
  have hB : ∀ s, IsClosed (B s) := fun s =>
    (Trace.isClosedEmbedding_ball t hc).isClosed_range.union
      (s.finite_toSet.isClosed_biUnion fun i _ =>
        (isCompact_range (Trace.continuous_handle t i)).isClosed)
  have key : ∀ s, SimplyConnectedSpace (B s) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1).contractibleSpace
        ⟨0, mem_closedBall_self zero_le_one⟩
      have : ContractibleSpace (B ∅) :=
        ((Trace.isClosedEmbedding_ball t hc).isEmbedding.toHomeomorph.trans
          (Homeomorph.setCongr (by simp [B]))).symm.contractibleSpace
      infer_instance
    | @insert j s hj ih =>
      have hsub : B s ⊆ B (insert j s) := union_subset_union_right _
        (biUnion_subset_biUnion_left fun i hi => Finset.mem_insert_of_mem hi)
      have hmem : ∀ p, Trace.handle t j p ∈ B (insert j s) := fun p =>
        Or.inr (mem_biUnion (Finset.mem_insert_self j s) (mem_range_self p))
      have : SimplyConnectedSpace ((↑) ⁻¹' B s : Set (B (insert j s))) := by
        let f : ((↑) ⁻¹' B s : Set (B (insert j s))) ≃ₜ B s :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun y => ⟨⟨y.1, hsub y.2⟩, y.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            continuous_toFun := by fun_prop
            continuous_invFun := by fun_prop }
        exact f.toHomotopyEquiv.simplyConnectedSpace
      refine simplyConnectedSpace_of_handle ((hB s).preimage continuous_subtype_val)
        (e := fun p => ⟨Trace.handle t j p, hmem p⟩)
        ((Trace.continuous_handle t j).subtype_mk _)
        (fun p q h => (Trace.handle_injective t (attachingMap_injective T)
          (congrArg Subtype.val h)).2) ?_ fun p => ⟨?_, fun h => ?_⟩
      · rintro ⟨x, hx | hx⟩
        · exact Or.inl (Or.inl hx)
        · obtain ⟨i, hi, p, rfl⟩ := mem_iUnion₂.1 hx
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact Or.inr ⟨p, rfl⟩
          · exact Or.inl (Or.inr (mem_biUnion hi (mem_range_self p)))
      · rintro (⟨x, hx⟩ | h)
        · exact ((Trace.ball_eq_handle_iff t).1 hx).1
        · obtain ⟨i, hi, q, hq⟩ := mem_iUnion₂.1 h
          exact (hj ((Trace.handle_injective t (attachingMap_injective T) hq).1 ▸ hi)).elim
      · exact Or.inl ⟨_, (Trace.ball_eq_handle_iff t).2 ⟨h, rfl⟩⟩
  have := key Finset.univ
  have huniv : B Finset.univ = univ := eq_univ_of_forall fun x =>
    (Trace.exists_ball_or_handle t x).imp id fun ⟨i, q, h⟩ =>
      mem_biUnion (Finset.mem_univ i) ⟨q, h⟩
  exact ((Homeomorph.setCongr huniv).trans
    (Homeomorph.Set.univ _)).symm.toHomotopyEquiv.simplyConnectedSpace

/-- **The 2-handlebody of a link is simply connected.** -/
theorem simplyConnectedSpace {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [IsManifold I 1 W] {oW : Manifold.Orientation I W}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube K}
    {φ : Trace (attachingMap T) ≃ₜ W} {b : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}
    (_ : IsTwoHandlebodyData oW T φ b η) : SimplyConnectedSpace W := by
  have := simplyConnectedSpace_trace T
  exact φ.symm.toHomotopyEquiv.simplyConnectedSpace

end FurtherNotions.SpinSurface

end
