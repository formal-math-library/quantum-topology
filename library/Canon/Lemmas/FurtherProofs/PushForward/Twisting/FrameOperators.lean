/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPullback
import Canon.Lemmas.KTheory.TwistingLifts
import Canon.Lemmas.Topology.AngleCocycle.Basic

/-!
# The operators of a twisting in local frames

Over the members of a cover a twisting with an action has frames.  They differ by unitary
operators, and so do the frame moved by a group element and the frame at the point moved by it.
These operators obey the laws of a bundle with an action up to phases; products of several of
them, pulled back along equivariant maps, do so again.

## Main definitions

* `FurtherProofs.PushForward.FrameOperators`: the operators, with their laws.
* `FurtherProofs.PushForward.FrameOperators.family`: products along equivariant maps.

## Main results

* `FurtherProofs.PushForward.exists_frameOperators`: those of a twisting.
-/

open Set KTheory AngleCocycle
open scoped Topology

noncomputable section

namespace FurtherProofs.PushForward

/-- **The operators of a twisting in local frames** over the members `A a` of a cover: those between
two frames, and those between a frame moved by the group and the frame at the point moved. -/
structure FrameOperators (G K : Type) [Group G] [TopologicalSpace G] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {X κ : Type} [TopologicalSpace X] [MulAction G X]
    (A : κ → Set X) where
  /-- The operators between two frames. -/
  trans : κ → κ → X → unitary (K →L[ℂ] K)
  /-- They are strongly continuous. -/
  strong_trans : ∀ a b, IsStrongOn (trans a b) (A a ∩ A b)
  /-- The phases of their law. -/
  cocycle : κ → κ → κ → X → UnitAddCircle
  /-- Their law. -/
  trans_trans : ∀ a b d, ∀ x ∈ A a ∩ A b ∩ A d,
    trans a b x * trans b d x = phase (cocycle a b d x) * trans a d x
  /-- The operators by which the group moves the frames. -/
  move : κ → κ → G → X → unitary (K →L[ℂ] K)
  /-- They are strongly continuous up to phases. -/
  exists_lift : ∀ a b (z : G × X), z.2 ∈ A a → z.1 • z.2 ∈ A b → ∃ O, IsOpen O ∧ z ∈ O ∧
    ∃ r, IsStrongOn r O ∧ ∀ y ∈ O, ∃ e, move a b y.1 y.2 = phase e * r y
  /-- They are compatible with the change of frames. -/
  move_trans : ∀ a a' b b' g x, x ∈ A a → x ∈ A a' → g • x ∈ A b → g • x ∈ A b' →
    ∃ e, move a b g x * trans a a' x = phase e * (trans b b' (g • x) * move a' b' g x)
  /-- They are those of an action. -/
  move_move : ∀ a b d g h x, x ∈ A a → h • x ∈ A b → g • h • x ∈ A d →
    ∃ e, move b d g (h • x) * move a b h x = phase e * move a d (g * h) x

namespace FrameOperators

variable {G K X X' κ κ' J : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] [CompleteSpace K] [TopologicalSpace X] [MulAction G X]
  [TopologicalSpace X'] [MulAction G X'] {A : κ → Set X}

/-- The phases form a cocycle. -/
theorem isCocycle₂ [Nontrivial K] (D : FrameOperators G K A) : IsCocycle₂ A D.cocycle := by
  refine ⟨fun a b d => continuousOn_phase (((D.strong_trans a b).mono inter_subset_left).mul
    ((D.strong_trans b d).mono fun x hx => ⟨hx.1.2, hx.2⟩))
    ((D.strong_trans a d).mono fun x hx => ⟨hx.1.1, hx.2⟩) (D.trans_trans a b d),
    fun a b d e x hx => ?_⟩
  obtain ⟨⟨⟨ha, hb⟩, hd⟩, he⟩ := hx
  have h := mul_assoc (D.trans a b x) (D.trans b d x) (D.trans d e x)
  rw [D.trans_trans a b d x ⟨⟨ha, hb⟩, hd⟩, mul_assoc, D.trans_trans a d e x ⟨⟨ha, hd⟩, he⟩,
    D.trans_trans b d e x ⟨⟨hb, hd⟩, he⟩, mul_phase_mul (D.trans a b x),
    D.trans_trans a b e x ⟨⟨ha, hb⟩, he⟩, ← mul_assoc, ← phase_add, ← mul_assoc, ← phase_add] at h
  have h' := phase_mul_inj h
  linear_combination (norm := abel) -h'

/-- **Products along equivariant maps** of the operators of a twisting. -/
def family [Fintype J] (D : FrameOperators G K A)
    (θ : (J → unitary (K →L[ℂ] K)) →* unitary (K →L[ℂ] K))
    (hθ : ∀ (e : J → UnitAddCircle) u, θ (fun i => phase (e i) * u i) = phase (∑ i, e i) * θ u)
    (hθ' : ∀ {Y : Type} [TopologicalSpace Y] (u : J → Y → unitary (K →L[ℂ] K)) (s : Set Y),
        (∀ i, IsStrongOn (u i) s) → IsStrongOn (fun y => θ fun i => u i y) s)
    (f : J → EquivariantMap G X' X) {A' : κ' → Set X'} (π : κ' → J → κ)
    (h : ∀ k, ∀ x ∈ A' k, ∀ j, (f j).1 x ∈ A (π k j)) : FrameOperators G K A' where
  trans a b x := θ fun j => D.trans (π a j) (π b j) ((f j).1 x)
  strong_trans a b := hθ' (fun j x => D.trans (π a j) (π b j) ((f j).1 x)) _ fun j =>
    (D.strong_trans _ _).comp (f j).1.continuous.continuousOn fun x hx =>
      ⟨h a x hx.1 j, h b x hx.2 j⟩
  cocycle a b d x := ∑ j, D.cocycle (π a j) (π b j) (π d j) ((f j).1 x)
  trans_trans a b d x hx := by
    rw [← hθ, ← map_mul]
    exact congrArg θ (funext fun j => D.trans_trans _ _ _ _
      ⟨⟨h a x hx.1.1 j, h b x hx.1.2 j⟩, h d x hx.2 j⟩)
  move a b g x := θ fun j => D.move (π a j) (π b j) g ((f j).1 x)
  exists_lift a b z ha hb := by
    choose O hO hz r hr hr' using fun j => D.exists_lift (π a j) (π b j) (z.1, (f j).1 z.2)
      (h a _ ha j) (by
        change z.1 • (f j).1 z.2 ∈ _
        rw [← (f j).2]
        exact h b _ hb j)
    have hc : ∀ j, Continuous fun y : G × X' => (y.1, (f j).1 y.2) := fun j =>
      continuous_fst.prodMk ((f j).1.continuous.comp continuous_snd)
    refine ⟨⋂ j, (fun y : G × X' => (y.1, (f j).1 y.2)) ⁻¹' O j,
      isOpen_iInter_of_finite fun j => (hO j).preimage (hc j), mem_iInter.2 hz,
      fun y => θ fun j => r j (y.1, (f j).1 y.2),
      hθ' (fun j (y : G × X') => r j (y.1, (f j).1 y.2)) _ fun j =>
        (hr j).comp (hc j).continuousOn fun y hy => mem_iInter.1 hy j, fun y hy => ?_⟩
    choose e he using fun j => hr' j (y.1, (f j).1 y.2) (mem_iInter.1 hy j)
    exact ⟨∑ j, e j, (congrArg θ (funext he)).trans (hθ _ _)⟩
  move_trans a a' b b' g x ha ha' hb hb' := by
    have hg : ∀ k, g • x ∈ A' k → ∀ j, g • (f j).1 x ∈ A (π k j) := fun k hk j => by
      rw [← (f j).2]
      exact h k _ hk j
    choose e he using fun j => D.move_trans (π a j) (π a' j) (π b j) (π b' j) g ((f j).1 x)
      (h a x ha j) (h a' x ha' j) (hg b hb j) (hg b' hb' j)
    refine ⟨∑ j, e j, ?_⟩
    rw [← map_mul, ← map_mul, ← hθ]
    refine congrArg θ (funext fun j => (he j).trans ?_)
    rw [← (f j).2]
    rfl
  move_move a b d g k x ha hb hd := by
    choose e he using fun j => D.move_move (π a j) (π b j) (π d j) g k ((f j).1 x) (h a x ha j)
      (by rw [← (f j).2]; exact h b _ hb j) (by rw [← (f j).2, ← (f j).2]; exact h d _ hd j)
    refine ⟨∑ j, e j, ?_⟩
    rw [← map_mul, ← hθ]
    refine congrArg θ (funext fun j => Eq.trans ?_ (he j))
    rw [← (f j).2]
    rfl

end FrameOperators

variable {G K X P : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace P] [MulAction G P]

/-- **The operators of a twisting** in the frames of a finite atlas. -/
theorem exists_frameOperators [CompactSpace X] [T2Space X] [TopologicalSpace.MetrizableSpace X]
    (τ : CompactOperatorBundle G X K P) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set X) (σ : ι → X → P) (D : FrameOperators G K U),
      (∀ i, IsOpen (U i)) ∧ (∀ x, ∃ i, x ∈ U i) ∧ (∀ i, ContinuousOn (σ i) (U i)) ∧
      (∀ i, ∀ x ∈ U i, τ.proj (σ i x) = x) ∧
      ∀ i j g, ∀ x ∈ U i, g • x ∈ U j → τ.act (σ j (g • x)) (D.move i j g x) = g • σ i x := by
  classical
  obtain ⟨ι, _, U, sc, u, hU, hUcov, hsc, hscp, hu, hu'⟩ := τ.exists_atlas
  have hc : ∀ i j k x, ∃ e : UnitAddCircle, x ∈ U i ∩ U j ∩ U k →
      u i j x * u j k x = phase e * u i k x := by
    intro i j k x
    by_cases hx : x ∈ U i ∩ U j ∩ U k
    · refine (τ.exists_phase_of_act_eq (p := sc i x) ?_).imp fun e h _ => h
      rw [← τ.act_mul, hu' i j x hx.1, hu' j k x ⟨hx.1.2, hx.2⟩, hu' i k x ⟨hx.1.1, hx.2⟩]
    · exact ⟨0, fun h => absurd h hx⟩
  choose c hc using hc
  have hω : ∀ i j (g : G) (x : X), ∃ r : unitary (K →L[ℂ] K), x ∈ U i → g • x ∈ U j →
      τ.act (sc j (g • x)) r = g • sc i x := by
    intro i j g x
    by_cases h : x ∈ U i ∧ g • x ∈ U j
    · refine (τ.exists_act_eq _ (g • sc i x) ?_).imp fun r hr _ _ => hr
      rw [hscp j _ h.2, τ.proj_smul, hscp i x h.1]
    · exact ⟨1, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ h⟩
  choose ω hω using hω
  refine ⟨ι, inferInstance, U, sc, ⟨u, hu, c, fun i j k x => hc i j k x, ω, fun i j z hi hj => ?_,
    fun i i' j j' g x hi hi' hj hj' => ?_, fun i j k g h x hi hj hk => ?_⟩, hU, hUcov, hsc, hscp,
    fun i j g x hi hj => hω i j g x hi hj⟩
  · let s : Set (G × X) := {y | y.2 ∈ U i ∧ y.1 • y.2 ∈ U j}
    obtain ⟨O, hO, hzO, hOs, r, hr, hr'⟩ := τ.exists_act_lift_near
      (f := fun y : G × X => y.1 • sc i y.2) (g := fun y => sc j (y.1 • y.2)) (s := s)
      (((hU i).preimage continuous_snd).inter ((hU j).preimage continuous_smul))
      (τ.continuous_smul.comp_continuousOn (continuousOn_fst.prodMk
        ((hsc i).comp continuousOn_snd fun y hy => hy.1)))
      ((hsc j).comp continuous_smul.continuousOn fun y hy => hy.2)
      (fun y hy => by rw [τ.proj_smul, hscp i _ hy.1, hscp j _ hy.2]) (y₀ := z) ⟨hi, hj⟩
    exact ⟨O, hO, hzO, r, hr, fun y hy => τ.exists_phase_of_act_eq
      ((hω i j y.1 y.2 (hOs hy).1 (hOs hy).2).trans (hr' y hy).symm)⟩
  · refine τ.exists_phase_of_act_eq (p := sc j (g • x)) ?_
    rw [← τ.act_mul, ← τ.act_mul, hω i j g x hi hj, ← τ.smul_act, hu' i i' x ⟨hi, hi'⟩,
      hu' j j' _ ⟨hj, hj'⟩, hω i' j' g x hi' hj']
  · refine τ.exists_phase_of_act_eq (p := sc k (g • h • x)) ?_
    rw [← τ.act_mul, hω j k g _ hj hk, ← τ.smul_act, hω i j h x hi hj]
    have := hω i k (g * h) x hi (by rwa [mul_smul])
    rw [mul_smul, mul_smul] at this
    exact this.symm

end FurtherProofs.PushForward
