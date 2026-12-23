/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Morita.FrameActions
import Canon.Lemmas.KTheory.Morita.LocalBimoduleFrames
import Canon.Lemmas.KTheory.Morita.PartitionUnitary
import Canon.Lemmas.KTheory.TwistingLifts
import Mathlib.Topology.PartitionOfUnity

/-!
# The unitary operators of the frames of a Morita bimodule

A Morita bimodule over a compact space has finitely many continuous families of frames over the
members of an open cover.  A partition of unity glues them: every frame gives a unitary operator of
a large Hilbert space, on which the unitary groups of both fibres act, and this operator turns as
the frame does.

## Main definitions

* `KTheory.CompactOperatorBundle.MoritaBimodule.Atlas`: the local families with their weights.
* `KTheory.CompactOperatorBundle.MoritaBimodule.Atlas.field`: the operator of a frame.

## Main results

* `KTheory.CompactOperatorBundle.MoritaBimodule.Atlas.field_turned`: how it turns.
* `KTheory.CompactOperatorBundle.MoritaBimodule.Atlas.isStrongOn_field`: its continuity.
-/

noncomputable section

open MulOpposite ContinuousLinearMap Set Filter
open scoped Topology

namespace KTheory.CompactOperatorBundle.MoritaBimodule

variable {G X H₁ H₂ P₁ P₂ : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [CompleteSpace H₁] [Nontrivial H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [CompleteSpace H₂] [Nontrivial H₂] [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂]
  [MulAction G P₂] {σ : CompactOperatorBundle G X H₁ P₁} {τ : CompactOperatorBundle G X H₂ P₂}
  {E : MoritaBimodule σ τ}

variable (E) in
/-- Finitely many continuous families of frames over the members of an open cover, with a partition
of unity. -/
structure Atlas where
  /-- The number of families. -/
  size : ℕ
  /-- The members of the cover. -/
  chart : Fin size → Set X
  /-- The frames of the first bundle. -/
  fst : Fin size → X → P₁
  /-- The frames of the second bundle. -/
  snd : Fin size → X → P₂
  /-- The frames of the bimodule. -/
  frame : Fin size → X → E.Carrier →ₗ[ℂ] H₂ →L[ℂ] H₁
  /-- The weights. -/
  weight : X → stdSimplex ℝ (Fin size)
  /-- The cover is open. -/
  isOpen_chart : ∀ i, IsOpen (chart i)
  /-- The first frames are continuous. -/
  continuousOn_fst : ∀ i, ContinuousOn (fst i) (chart i)
  /-- The second frames are continuous. -/
  continuousOn_snd : ∀ i, ContinuousOn (snd i) (chart i)
  /-- The frames of the bimodule are continuous. -/
  continuousOn_frame : ∀ i e v, ContinuousOn (fun x => frame i x e v) (chart i)
  /-- The first frame over a point lies over it. -/
  proj_fst : ∀ i, ∀ x ∈ chart i, σ.proj (fst i x) = x
  /-- They are frames of the bimodule. -/
  isFrame : ∀ i, ∀ x ∈ chart i, E.IsFrame (fst i x) (snd i x) (frame i x)
  /-- The weights are continuous. -/
  continuous_weight : Continuous weight
  /-- The weights are zero off the cover. -/
  mem_chart : ∀ i x, (weight x).1 i ≠ 0 → x ∈ chart i

variable (E) in
/-- **A bimodule over a compact space has an atlas.** -/
theorem nonempty_atlas [CompactSpace X] [T2Space X] : Nonempty E.Atlas := by
  choose U p q t hU hx hp hq ht hf using E.exists_isFrame_near
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU fun x _ => mem_iUnion.2 ⟨x, hx x⟩
  let c : Fin s.card → X := fun i => (s.equivFin.symm i).1
  obtain ⟨f, hf₁, hf₂, hf₃, -⟩ := exists_continuous_sum_one_of_isOpen_isCompact
    (s := fun i => U (c i)) (fun i => hU _) isCompact_univ fun x _ => by
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hs (mem_univ x))
      exact mem_iUnion.2 ⟨s.equivFin ⟨y, hy⟩, by simpa [c] using hxy⟩
  refine ⟨{
    size := s.card
    chart := fun i => U (c i)
    fst := fun i => p (c i)
    snd := fun i => q (c i)
    frame := fun i => t (c i)
    weight := fun x => ⟨fun i => f i x, fun i => (hf₃ i x).1, by
      simpa using hf₂ (mem_univ x)⟩
    isOpen_chart := fun i => hU _
    continuousOn_fst := fun i => hp _
    continuousOn_snd := fun i => hq _
    continuousOn_frame := fun i => ht _
    proj_fst := fun i x h => (hf _ x h).1
    isFrame := fun i x h => (hf _ x h).2
    continuous_weight := Continuous.subtype_mk (continuous_pi fun i => (f i).continuous) _
    mem_chart := fun i x h => hf₁ i (subset_tsupport _ h) }⟩

/-- Turning twice. -/
theorem turned_turned (u u' : unitary (H₁ →L[ℂ] H₁)) (v v' : unitary (H₂ →L[ℂ] H₂))
    (t : E.Carrier →ₗ[ℂ] H₂ →L[ℂ] H₁) :
    turned u' v' (turned u v t) = turned (u * u') (v * v') t := by
  refine LinearMap.ext fun x => ContinuousLinearMap.ext fun w => ?_
  change (star u' : H₁ →L[ℂ] H₁) ((star u : H₁ →L[ℂ] H₁) (t x ((v : H₂ →L[ℂ] H₂)
    ((v' : H₂ →L[ℂ] H₂) w)))) = ((star (u * u') : unitary (H₁ →L[ℂ] H₁)) : H₁ →L[ℂ] H₁) (t x
      ((v : H₂ →L[ℂ] H₂) ((v' : H₂ →L[ℂ] H₂) w)))
  rw [star_mul]
  rfl

/-- Turning by phases. -/
theorem turned_phase (a b : UnitAddCircle) (u : unitary (H₁ →L[ℂ] H₁)) (v : unitary (H₂ →L[ℂ] H₂))
    (t : E.Carrier →ₗ[ℂ] H₂ →L[ℂ] H₁) : turned (phase a * u) (phase b * v) t =
      (AddCircle.toCircle (b - a) : ℂ) • turned u v t := by
  refine LinearMap.ext fun x => ContinuousLinearMap.ext fun w => ?_
  have hc : (AddCircle.toCircle (b - a) : ℂ) =
      star (AddCircle.toCircle a : ℂ) * AddCircle.toCircle b := by
    rw [sub_eq_neg_add, AddCircle.toCircle_add, AddCircle.toCircle_neg, Circle.coe_mul,
      Circle.coe_inv_eq_conj]
    rfl
  change star ((phase a * u : unitary (H₁ →L[ℂ] H₁)) : H₁ →L[ℂ] H₁) (t x
    (((phase b * v : unitary (H₂ →L[ℂ] H₂)) : H₂ →L[ℂ] H₂) w)) = (AddCircle.toCircle (b - a) : ℂ) •
      star (u : H₁ →L[ℂ] H₁) (t x ((v : H₂ →L[ℂ] H₂) w))
  rw [coe_phase_mul, coe_phase_mul, hc, star_smul, smul_apply, smul_apply, map_smul, map_smul,
    smul_smul]

/-- **Two frames of a bimodule over one point** differ by unitary operators. -/
theorem IsFrame.exists_turned_eq [CompactSpace X] [T2Space X] {p p' : P₁} {q q' : P₂}
    {t t' : E.Carrier →ₗ[ℂ] H₂ →L[ℂ] H₁} (h : E.IsFrame p q t) (h' : E.IsFrame p' q' t')
    (hp : σ.proj p = σ.proj p') : ∃ u v, σ.act p u = p' ∧ τ.act q v = q' ∧ turned u v t = t' := by
  obtain ⟨u, rfl⟩ := σ.exists_act_eq p p' hp
  obtain ⟨v, rfl⟩ := τ.exists_act_eq q q' (h.proj_eq.symm.trans (hp.trans h'.proj_eq))
  obtain ⟨c, hc, rfl⟩ := (h.turn u v).exists_eq_smul h'
  obtain ⟨a, rfl⟩ := exists_toCircle_eq hc
  refine ⟨u, phase a * v, rfl, τ.act_phase_mul _ _ _, ?_⟩
  have := turned_phase 0 a u v t
  rwa [phase_zero, one_mul, sub_zero] at this

/-- The operators are unique up to a common phase. -/
theorem IsFrame.exists_phase_of_turned_eq [CompactSpace X] [T2Space X] {p : P₁} {q : P₂}
    {t : E.Carrier →ₗ[ℂ] H₂ →L[ℂ] H₁} (h : E.IsFrame p q t) {u u' : unitary (H₁ →L[ℂ] H₁)}
    {v v' : unitary (H₂ →L[ℂ] H₂)} (hu : σ.act p u = σ.act p u') (hv : τ.act q v = τ.act q v')
    (ht : turned u v t = turned u' v' t) : ∃ a, u = phase a * u' ∧ v = phase a * v' := by
  obtain ⟨a, rfl⟩ := σ.exists_phase_of_act_eq hu
  obtain ⟨b, rfl⟩ := τ.exists_phase_of_act_eq hv
  obtain ⟨e, he⟩ := (h.turn u' v').exists_ne_zero
  rw [turned_phase] at ht
  have h1 : (AddCircle.toCircle (b - a) : ℂ) = 1 := by
    have := congrArg (fun t : E.Carrier →ₗ[ℂ] H₂ →L[ℂ] H₁ => t e) ht
    refine smul_left_injective ℂ he ?_
    simpa using this
  have h2 : b - a = 0 := AddCircle.injective_toCircle one_ne_zero (Subtype.ext (by
    rw [h1, AddCircle.toCircle_zero, Circle.coe_one]))
  exact ⟨a, rfl, by rw [sub_eq_zero.1 h2]⟩

namespace Atlas

variable (A : E.Atlas) {K₀ K : Type} [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀]
  [CompleteSpace K₀] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (L₁ : unitary (H₁ →L[ℂ] H₁) →* unitary (K₀ →L[ℂ] K₀))
  (L₂ : unitary (H₂ →L[ℂ] H₂) →* unitary (K₀ →L[ℂ] K₀)) (S : Slicing K₀ K)

open Classical in
/-- The operator of a frame by its coordinates in one of the local families. -/
def localOp (i : Fin A.size) (p : P₁) (q : P₂) (t : E.Carrier →ₗ[ℂ] H₂ →L[ℂ] H₁) :
    unitary (K₀ →L[ℂ] K₀) :=
  if h : ∃ u v, σ.act (A.fst i (σ.proj p)) u = p ∧ τ.act (A.snd i (σ.proj p)) v = q ∧
    turned u v (A.frame i (σ.proj p)) = t
  then star (L₁ h.choose) * L₂ h.choose_spec.choose else 1

/-- **The operator of a frame.** -/
def field (p : P₁) (q : P₂) (t : E.Carrier →ₗ[ℂ] H₂ →L[ℂ] H₁) : unitary (K →L[ℂ] K) :=
  S.glue (A.weight (σ.proj p)) fun i => A.localOp L₁ L₂ i p q t

variable {L₁ L₂} (h₁ : ∀ a u, L₁ (phase a * u) = phase a * L₁ u)
  (h₂ : ∀ a u, L₂ (phase a * u) = phase a * L₂ u)

include h₁ h₂ in
/-- The local operator in terms of any coordinates. -/
theorem localOp_eq [CompactSpace X] [T2Space X] {i : Fin A.size} {x : X} (hx : x ∈ A.chart i)
    (u : unitary (H₁ →L[ℂ] H₁)) (v : unitary (H₂ →L[ℂ] H₂)) :
    A.localOp L₁ L₂ i (σ.act (A.fst i x) u) (τ.act (A.snd i x) v) (turned u v (A.frame i x)) =
      star (L₁ u) * L₂ v := by
  have hp : σ.proj (σ.act (A.fst i x) u) = x := by rw [σ.proj_act, A.proj_fst i x hx]
  have h : ∃ u' v', σ.act (A.fst i (σ.proj (σ.act (A.fst i x) u))) u' = σ.act (A.fst i x) u ∧
      τ.act (A.snd i (σ.proj (σ.act (A.fst i x) u))) v' = τ.act (A.snd i x) v ∧
      turned u' v' (A.frame i (σ.proj (σ.act (A.fst i x) u))) = turned u v (A.frame i x) :=
    ⟨u, v, by rw [hp], by rw [hp], by rw [hp]⟩
  rw [localOp, dif_pos h]
  obtain ⟨hu, hv, ht⟩ := h.choose_spec.choose_spec
  generalize h.choose_spec.choose = v' at hv ht ⊢
  generalize h.choose = u' at hu ht ⊢
  rw [hp] at hu hv ht
  obtain ⟨a, ha, hb⟩ := (A.isFrame i x hx).exists_phase_of_turned_eq hu hv ht
  rw [ha, hb, h₁, h₂, star_mul, mul_assoc, ← mul_assoc (star (phase a)), Unitary.star_mul_self,
    one_mul]

include h₁ h₂ in
/-- **The operator turns as the frame does.** -/
theorem field_turned [CompactSpace X] [T2Space X] {p : P₁} {q : P₂}
    {t : E.Carrier →ₗ[ℂ] H₂ →L[ℂ] H₁} (h : E.IsFrame p q t) (u : unitary (H₁ →L[ℂ] H₁))
    (v : unitary (H₂ →L[ℂ] H₂)) : A.field L₁ L₂ S (σ.act p u) (τ.act q v) (turned u v t) =
      star (S.leftUnitary (L₁ u)) * A.field L₁ L₂ S p q t * S.leftUnitary (L₂ v) := by
  rw [field, field, σ.proj_act, S.star_leftUnitary, S.leftUnitary_eq_glue (A.weight (σ.proj p)),
    S.leftUnitary_eq_glue (A.weight (σ.proj p)), S.glue_mul, S.glue_mul]
  refine S.glue_congr fun i hi => ?_
  have hx := A.mem_chart i _ hi
  obtain ⟨u₀, v₀, hu, hv, ht⟩ := (A.isFrame i _ hx).exists_turned_eq h (A.proj_fst i _ hx)
  have e₁ := A.localOp_eq h₁ h₂ hx u₀ v₀
  have e₂ := A.localOp_eq h₁ h₂ hx (u₀ * u) (v₀ * v)
  rw [hu, hv, ht] at e₁
  rw [← σ.act_mul, ← τ.act_mul, ← turned_turned, hu, hv, ht] at e₂
  rw [e₁, e₂, map_mul, map_mul, star_mul]
  simp only [mul_assoc]

include h₁ h₂ in
/-- **The operators of a continuous family of frames are strongly continuous.** -/
theorem isStrongOn_field [CompactSpace X] [T2Space X]
    (hs₁ : ∀ {Y : Type} [TopologicalSpace Y] (u : Y → unitary (H₁ →L[ℂ] H₁)) (s : Set Y),
      IsStrongOn u s → IsStrongOn (fun y => L₁ (u y)) s)
    (hs₂ : ∀ {Y : Type} [TopologicalSpace Y] (u : Y → unitary (H₂ →L[ℂ] H₂)) (s : Set Y),
      IsStrongOn u s → IsStrongOn (fun y => L₂ (u y)) s)
    {Y : Type} [TopologicalSpace Y] {s : Set Y} (hs : IsOpen s) {p : Y → P₁} {q : Y → P₂}
    {t : Y → E.Carrier →ₗ[ℂ] H₂ →L[ℂ] H₁} (hp : ContinuousOn p s) (hq : ContinuousOn q s)
    (ht : ∀ e v, ContinuousOn (fun y => t y e v) s) (hf : ∀ y ∈ s, E.IsFrame (p y) (q y) (t y)) :
    IsStrongOn (fun y => A.field L₁ L₂ S (p y) (q y) (t y)) s := by
  have hx : ContinuousOn (fun y => σ.proj (p y)) s := σ.continuous_proj.comp_continuousOn hp
  refine S.isStrongOn_glue (A.continuous_weight.comp_continuousOn hx) fun i v y₀ hy₀ => ?_
  have hO := hx.isOpen_inter_preimage hs (A.isOpen_chart i)
  have hy₀' : y₀ ∈ s ∩ (fun y => σ.proj (p y)) ⁻¹' A.chart i := ⟨hy₀.1, A.mem_chart i _ hy₀.2⟩
  refine ContinuousAt.continuousWithinAt ?_
  have hxO := hx.mono (inter_subset_left (t := (fun y => σ.proj (p y)) ⁻¹' A.chart i))
  obtain ⟨O₁, hO₁, hy₁, hOs, u, hu, hu'⟩ := σ.exists_act_lift_near hO (hp.mono inter_subset_left)
    ((A.continuousOn_fst i).comp hxO fun y hy => hy.2)
    (fun y hy => (A.proj_fst i _ hy.2).symm) hy₀'
  obtain ⟨O₂, hO₂, hy₂, -, w, hw, hw'⟩ := τ.exists_act_lift_near hO (hq.mono inter_subset_left)
    ((A.continuousOn_snd i).comp hxO fun y hy => hy.2)
    (fun y hy => by
      rw [← (hf y hy.1).proj_eq]
      exact ((A.isFrame i _ hy.2).proj_eq.symm.trans (A.proj_fst i _ hy.2)).symm) hy₀'
  have hU : IsOpen (O₁ ∩ O₂) := hO₁.inter hO₂
  have hyU : y₀ ∈ O₁ ∩ O₂ := ⟨hy₁, hy₂⟩
  let T : Y → E.Carrier →ₗ[ℂ] H₂ →L[ℂ] H₁ := fun y => turned (u y) (w y) (A.frame i (σ.proj (p y)))
  have hT : ∀ y ∈ O₁ ∩ O₂, E.IsFrame (p y) (q y) (T y) := fun y hy => by
    have h := (A.isFrame i _ (hOs hy.1).2).turn (u y) (w y)
    rwa [show σ.act (A.fst i (σ.proj (p y))) (u y) = p y from hu' y hy.1,
      show τ.act (A.snd i (σ.proj (p y))) (w y) = q y from hw' y hy.2] at h
  -- the two frames differ by a phase
  have hθ : ∀ y, ∃ θ : UnitAddCircle, y ∈ O₁ ∩ O₂ → t y = (AddCircle.toCircle θ : ℂ) • T y :=
    fun y => by
      by_cases hy : y ∈ O₁ ∩ O₂
      · obtain ⟨c, hc, h⟩ := (hT y hy).exists_eq_smul (hf y (hOs hy.1).1)
        obtain ⟨θ, rfl⟩ := exists_toCircle_eq hc
        exact ⟨θ, fun _ => h⟩
      · exact ⟨0, fun h => absurd h hy⟩
  choose θ hθ using hθ
  -- it is continuous
  have hTc : ∀ e a, ContinuousOn (fun y => T y e a) (O₁ ∩ O₂) := fun e a =>
    (hu.mono inter_subset_left).star.continuousOn_apply (continuousOn_frame_apply
      (fun y hy => A.isFrame i _ (hOs hy.1).2) (fun e v => ((A.continuousOn_frame i e v).comp hxO
        fun y hy => hy.2).mono fun y hy => hOs hy.1) continuousOn_const
          ((hw a).mono inter_subset_right))
  have hc : ContinuousAt (fun y => (AddCircle.toCircle (θ y) : ℂ)) y₀ := by
    obtain ⟨e, he⟩ := (hT y₀ hyU).exists_ne_zero
    obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 he
    have h₁ : ContinuousAt (fun y => inner ℂ (T y₀ e a) (T y e a)) y₀ :=
      continuousAt_const.inner ((hTc e a).continuousAt (hU.mem_nhds hyU))
    have h₂ : ContinuousAt (fun y => inner ℂ (T y₀ e a) (t y e a)) y₀ :=
      continuousAt_const.inner ((ht e a).continuousAt (hs.mem_nhds hy₀.1))
    have h₀ : inner ℂ (T y₀ e a) (T y₀ e a) ≠ 0 := fun h => ha (inner_self_eq_zero.1 h)
    refine (h₂.div h₁ h₀).congr ?_
    filter_upwards [hU.mem_nhds hyU, h₁.eventually_ne h₀] with y hy hne
    change inner ℂ (T y₀ e a) (t y e a) / inner ℂ (T y₀ e a) (T y e a) = _
    rw [hθ y hy, LinearMap.smul_apply, smul_apply, inner_smul_right, mul_div_cancel_right₀ _ hne]
  have hF := ((hs₁ _ _ (hu.mono inter_subset_left)).star.mul
    (hs₂ _ _ (hw.mono inter_subset_right)) v).continuousAt (hU.mem_nhds hyU)
  refine (hc.smul hF).congr ?_
  filter_upwards [hU.mem_nhds hyU] with y hy
  have e := A.localOp_eq h₁ h₂ (hOs hy.1).2 (u y) (phase (θ y) * w y)
  have e' := turned_phase 0 (θ y) (u y) (w y) (A.frame i (σ.proj (p y)))
  rw [phase_zero, one_mul, sub_zero] at e'
  rw [τ.act_phase_mul, e', ← hθ y hy,
    show σ.act (A.fst i (σ.proj (p y))) (u y) = p y from hu' y hy.1,
    show τ.act (A.snd i (σ.proj (p y))) (w y) = q y from hw' y hy.2] at e
  rw [e, h₂, mul_phase_mul, coe_phase_mul, smul_apply]
  rfl

end Atlas

end KTheory.CompactOperatorBundle.MoritaBimodule
