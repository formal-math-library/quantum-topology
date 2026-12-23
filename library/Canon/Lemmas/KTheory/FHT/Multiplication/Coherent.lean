/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.TwoSided
import Canon.Lemmas.Topology.AngleCocycle.Average
import Canon.Lemmas.Topology.AngleCocycle.Basic

/-!
# An action defined up to phases lifts

Let two-sided maps `Γ` glue copies of a unitary group over the members of a cover of a space `X`
with an action of a compact group `G`, and let the action lift to two-sided maps that are
compatible and multiplicative up to phases.  If `G × X` has trivial line bundles and `X` is
simply connected with a fixed point, the lift can be chosen compatible and multiplicative.

## Main results

* `KTheory.exists_coherent_action`.
-/

open Set AngleCocycle
open scoped Topology

noncomputable section

namespace KTheory

variable {G X H κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SimplyConnectedSpace G] [LocallyPathConnectedSpace G] [TopologicalSpace X]
  [CompactSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H]

/-- **A lift of an action up to phases gives one exactly.** -/
theorem exists_coherent_action (hline : HasTrivialLineBundles (G × X)) {x₀ : X}
    (hx₀ : ∀ g : G, g • x₀ = x₀) {A : κ → Set X} (hA : ∀ a, IsOpen (A a))
    (hAcov : ∀ x, ∃ a, x ∈ A a) {Γ : κ → κ → X → unitary (H →L[ℂ] H) → unitary (H →L[ℂ] H)}
    (hΓ : ∀ a b, IsTwoSidedOn (Γ a b) (A a ∩ A b))
    (hΓc : ∀ a b d, ∀ x ∈ A a ∩ A b ∩ A d, ∀ N, Γ b d x (Γ a b x N) = Γ a d x N)
    {Φ : κ → κ → G × X → unitary (H →L[ℂ] H) → unitary (H →L[ℂ] H)}
    (hΦ : ∀ a b, ∀ z : G × X, z.2 ∈ A a → z.1 • z.2 ∈ A b → ∃ O, IsOpen O ∧ z ∈ O ∧
      (∀ y ∈ O, y.2 ∈ A a ∧ y.1 • y.2 ∈ A b) ∧ ∃ F, IsTwoSidedOn F O ∧
        ∀ y ∈ O, ∃ θ, ∀ N, Φ a b y N = phase θ * F y N)
    (hcompat : ∀ a a' b b' g x, x ∈ A a → x ∈ A a' → g • x ∈ A b → g • x ∈ A b' →
      ∃ θ, ∀ N, Γ b b' (g • x) (Φ a b (g, x) N) = phase θ * Φ a' b' (g, x) (Γ a a' x N))
    (hcomp : ∀ a b d g h x, x ∈ A a → h • x ∈ A b → g • h • x ∈ A d →
      ∃ θ, ∀ N, Φ b d (g, h • x) (Φ a b (h, x) N) = phase θ * Φ a d (g * h, x) N) :
    ∃ Ψ : κ → κ → G × X → unitary (H →L[ℂ] H) → unitary (H →L[ℂ] H),
      (∀ a b, IsTwoSidedOn (Ψ a b) {z | z.2 ∈ A a ∧ z.1 • z.2 ∈ A b}) ∧
      (∀ a a' b b' g x, x ∈ A a → x ∈ A a' → g • x ∈ A b → g • x ∈ A b' →
        ∀ N, Γ b b' (g • x) (Ψ a b (g, x) N) = Ψ a' b' (g, x) (Γ a a' x N)) ∧
      (∀ a b d g h x, x ∈ A a → h • x ∈ A b → g • h • x ∈ A d →
        ∀ N, Ψ b d (g, h • x) (Ψ a b (h, x) N) = Ψ a d (g * h, x) N) ∧
      ∀ a b g x, x ∈ A a → g • x ∈ A b →
        ∃ θ, ∀ N, Ψ a b (g, x) N = phase θ * Φ a b (g, x) N := by
  classical
  have hid : ∀ a, ∀ x ∈ A a, ∀ N, Γ a a x N = N := fun a x hx N =>
    (hΓ a a).injective ⟨hx, hx⟩ (hΓc a a a x ⟨⟨hx, hx⟩, hx⟩ N)
  have hinv : ∀ a b, ∀ x ∈ A a ∩ A b, ∀ N, Γ b a x (Γ a b x N) = N := fun a b x hx N => by
    rw [hΓc a b a x ⟨hx, hx.1⟩, hid a x hx.1]
  choose idx hidx using hAcov
  choose O hO hzO hOS F hF hFΦ using fun z : G × X =>
    hΦ (idx z.2) (idx (z.1 • z.2)) z (hidx _) (hidx _)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hO
    fun z _ => mem_iUnion.2 ⟨z, hzO z⟩
  let ai : t → κ := fun p => idx p.1.2
  let bi : t → κ := fun p => idx (p.1.1 • p.1.2)
  choose φ hφ using fun (p : t) (y : O p.1) => hFΦ p.1 y.1 y.2
  have hz : ∀ (p q : t) (y : G × X), ∃ θ, y ∈ O p.1 ∩ O q.1 → ∀ N,
      F q.1 y N = phase θ * Γ (bi p) (bi q) (y.1 • y.2) (F p.1 y (Γ (ai q) (ai p) y.2 N)) := by
    intro p q y
    by_cases hy : y ∈ O p.1 ∩ O q.1
    · obtain ⟨θ₁, h₁⟩ := hFΦ p.1 y hy.1
      obtain ⟨θ₂, h₂⟩ := hFΦ q.1 y hy.2
      obtain ⟨θ₃, h₃⟩ := hcompat (ai p) (ai q) (bi p) (bi q) y.1 y.2 (hOS _ y hy.1).1
        (hOS _ y hy.2).1 (hOS _ y hy.1).2 (hOS _ y hy.2).2
      refine ⟨θ₁ - θ₂ - θ₃, fun _ N => ?_⟩
      have h := h₃ (Γ (ai q) (ai p) y.2 N)
      rw [hinv _ _ _ ⟨(hOS _ y hy.2).1, (hOS _ y hy.1).1⟩, h₁, h₂,
        (hΓ _ _).map_phase_mul ⟨(hOS _ y hy.1).2, (hOS _ y hy.2).2⟩, ← mul_assoc, ← phase_add] at h
      rw [show θ₁ - θ₂ - θ₃ = -(θ₃ + θ₂) + θ₁ by abel, phase_add, mul_assoc, h, ← mul_assoc,
        ← phase_add, neg_add_cancel, phase_zero, one_mul]
    · exact ⟨0, fun h => absurd h hy⟩
  choose z hz using hz
  have hside : ∀ (p : t) (a b : κ), IsTwoSidedOn
      (fun y N => Γ (bi p) b (y.1 • y.2) (F p.1 y (Γ a (ai p) y.2 N)))
      (O p.1 ∩ {y | y.2 ∈ A a ∧ y.1 • y.2 ∈ A b}) := fun p a b =>
    ((hΓ _ _).comp_param (g := fun y : G × X => y.1 • y.2) continuous_smul.continuousOn
      fun y hy => ⟨(hOS _ y hy.1).2, hy.2.2⟩).comp
    (((hF p.1).mono inter_subset_left).comp ((hΓ _ _).comp_param
      (g := fun y : G × X => y.2) continuous_snd.continuousOn
      fun y hy => ⟨hy.2.1, (hOS _ y hy.1).1⟩))
  have hzc : IsCocycle₁ (fun p : t => O p.1) z := by
    refine ⟨fun p q => ?_, fun p q r y hy => ?_⟩
    · refine ((hside p (ai q) (bi q)).mono fun y hy => ?_).continuousOn_phase
        ((hF q.1).mono inter_subset_right) fun y hy => hz p q y hy 1
      exact ⟨hy.1, hOS _ y hy.2⟩
    · obtain ⟨⟨hp, hq⟩, hr⟩ := hy
      have h₁ := hz p q y ⟨hp, hq⟩ (Γ (ai r) (ai q) y.2 1)
      have h₂ := hz q r y ⟨hq, hr⟩ 1
      rw [h₁, (hΓ _ _).map_phase_mul ⟨(hOS _ y hq).2, (hOS _ y hr).2⟩,
        hΓc _ _ _ _ ⟨⟨(hOS _ y hp).2, (hOS _ y hq).2⟩, (hOS _ y hr).2⟩,
        hΓc _ _ _ _ ⟨⟨(hOS _ y hr).1, (hOS _ y hq).1⟩, (hOS _ y hp).1⟩,
        hz p r y ⟨hp, hr⟩ 1, ← mul_assoc, ← phase_add] at h₂
      rw [add_comm]
      exact (phase_mul_inj h₂).symm
  obtain ⟨f, hf, hfz⟩ := hline t (fun p => O p.1) (fun p => hO _) (fun y => by
    obtain ⟨p, hp, hy⟩ := mem_iUnion₂.1 (ht (mem_univ y))
    exact ⟨⟨p, hp⟩, hy⟩) z hzc
  have hpk : ∀ y : G × X, ∃ p : t, y ∈ O p.1 := fun y => by
    obtain ⟨p, hp, hy⟩ := mem_iUnion₂.1 (ht (mem_univ y))
    exact ⟨⟨p, hp⟩, hy⟩
  choose pk hpk using hpk
  let Q : t → κ → κ → G × X → unitary (H →L[ℂ] H) → unitary (H →L[ℂ] H) := fun p a b y N =>
    phase (-f p y) * Γ (bi p) b (y.1 • y.2) (F p.1 y (Γ a (ai p) y.2 N))
  let Ψ₀ : κ → κ → G × X → unitary (H →L[ℂ] H) → unitary (H →L[ℂ] H) := fun a b y =>
    Q (pk y) a b y
  have hindep : ∀ a b p y, y.2 ∈ A a → y.1 • y.2 ∈ A b → y ∈ O p.1 →
      ∀ N, Ψ₀ a b y N = Q p a b y N := by
    intro a b p y ha hb hp N
    have hq := hpk y
    simp only [Ψ₀, Q]
    rw [hz p (pk y) y ⟨hp, hq⟩, (hΓ _ _).map_phase_mul ⟨(hOS _ y hq).2, hb⟩,
      hΓc _ _ _ _ ⟨⟨(hOS _ y hp).2, (hOS _ y hq).2⟩, hb⟩,
      hΓc _ _ _ _ ⟨⟨ha, (hOS _ y hq).1⟩, (hOS _ y hp).1⟩, hfz p (pk y) y ⟨hp, hq⟩,
      ← mul_assoc, ← phase_add, show -f (pk y) y + (f (pk y) y - f p y) = -f p y by abel]
  have hΨs : ∀ a b, IsTwoSidedOn (Ψ₀ a b) {y | y.2 ∈ A a ∧ y.1 • y.2 ∈ A b} := fun a b =>
    isTwoSidedOn_of_nhds fun y hy => ⟨O (pk y).1, hO _, hpk y,
      ((hside (pk y) a b).phase_mul ((hf (pk y)).neg.mono inter_subset_left)).congr
        fun w hw N => hindep a b (pk y) w hw.2.1 hw.2.2 hw.1 N⟩
  have hΨc : ∀ a a' b b' g x, x ∈ A a → x ∈ A a' → g • x ∈ A b → g • x ∈ A b' →
      ∀ N, Γ b b' (g • x) (Ψ₀ a b (g, x) N) = Ψ₀ a' b' (g, x) (Γ a a' x N) := by
    intro a a' b b' g x ha ha' hb hb' N
    have hp := hpk (g, x)
    simp only [Ψ₀, Q]
    rw [(hΓ _ _).map_phase_mul ⟨hb, hb'⟩, hΓc _ _ _ _ ⟨⟨(hOS _ _ hp).2, hb⟩, hb'⟩,
      hΓc _ _ _ _ ⟨⟨ha, ha'⟩, (hOS _ _ hp).1⟩]
  have hΨΦ : ∀ a b g x, x ∈ A a → g • x ∈ A b →
      ∃ θ, ∀ N, Ψ₀ a b (g, x) N = phase θ * Φ a b (g, x) N := by
    intro a b g x ha hb
    have hp := hpk (g, x)
    obtain ⟨θ₁, h₁⟩ := hFΦ _ _ hp
    obtain ⟨θ₂, h₂⟩ := hcompat (ai (pk (g, x))) a (bi (pk (g, x))) b g x (hOS _ _ hp).1 ha
      (hOS _ _ hp).2 hb
    refine ⟨-f (pk (g, x)) (g, x) + (-θ₁ + θ₂), fun N => ?_⟩
    have h := h₂ (Γ a (ai (pk (g, x))) x N)
    rw [hinv _ _ _ ⟨ha, (hOS _ _ hp).1⟩, h₁,
      (hΓ _ _).map_phase_mul ⟨(hOS _ _ hp).2, hb⟩] at h
    simp only [Ψ₀, Q]
    rw [phase_add, phase_add (-θ₁), mul_assoc, mul_assoc, ← h, ← mul_assoc (phase (-θ₁)),
      ← phase_add, neg_add_cancel, phase_zero, one_mul]
  clear_value Ψ₀
  have hpc : ∀ a b d g h x, x ∈ A a → h • x ∈ A b → g • h • x ∈ A d →
      ∃ θ, ∀ N, Ψ₀ b d (g, h • x) (Ψ₀ a b (h, x) N) = phase θ * Ψ₀ a d (g * h, x) N := by
    intro a b d g h x ha hb hd
    obtain ⟨θ₁, h₁⟩ := hΨΦ a b h x ha hb
    obtain ⟨θ₂, h₂⟩ := hΨΦ b d g (h • x) hb hd
    obtain ⟨θ₃, h₃⟩ := hΨΦ a d (g * h) x ha (by rwa [mul_smul])
    obtain ⟨θ₄, h₄⟩ := hcomp a b d g h x ha hb hd
    refine ⟨θ₁ + θ₂ + θ₄ - θ₃, fun N => ?_⟩
    rw [h₁, (hΨs b d).map_phase_mul ⟨hb, hd⟩, h₂, h₄, h₃, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      ← phase_add, ← phase_add, ← phase_add, sub_add_cancel]
  choose c hc using fun g h x => hpc (idx x) (idx (h • x)) (idx (g • h • x)) g h x (hidx _)
    (hidx _) (hidx _)
  have hcall : ∀ a b d g h x, x ∈ A a → h • x ∈ A b → g • h • x ∈ A d →
      ∀ N, Ψ₀ b d (g, h • x) (Ψ₀ a b (h, x) N) = phase (c g h x) * Ψ₀ a d (g * h, x) N := by
    intro a b d g h x ha hb hd N
    have hd' : (g * h) • x ∈ A d := by rwa [mul_smul]
    have hd₀ : (g * h) • x ∈ A (idx (g • h • x)) := by rw [mul_smul]; exact hidx _
    have e₁ : Ψ₀ a b (h, x) N =
        Γ (idx (h • x)) b (h • x) (Ψ₀ (idx x) (idx (h • x)) (h, x) (Γ a (idx x) x N)) := by
      rw [hΨc (idx x) a (idx (h • x)) b h x (hidx _) ha (hidx _) hb, hinv _ _ _ ⟨ha, hidx _⟩]
    have e₂ : Ψ₀ a d (g * h, x) N = Γ (idx (g • h • x)) d ((g * h) • x)
        (Ψ₀ (idx x) (idx (g • h • x)) (g * h, x) (Γ a (idx x) x N)) := by
      rw [hΨc (idx x) a (idx (g • h • x)) d (g * h) x (hidx _) ha hd₀ hd',
        hinv _ _ _ ⟨ha, hidx _⟩]
    rw [e₁, ← hΨc (idx (h • x)) b (idx (g • h • x)) d g (h • x) (hidx _) hb (hidx _) hd, hc,
      (hΓ _ _).map_phase_mul ⟨hidx _, hd⟩, e₂, mul_smul]
  have hcc : Continuous fun q : G × G × X => c q.1 q.2.1 q.2.2 := by
    refine continuous_iff_continuousAt.2 fun q₀ => ?_
    obtain ⟨g, h, x⟩ := q₀
    let S : Set (G × G × X) := {q | q.2.2 ∈ A (idx x) ∧ q.2.1 • q.2.2 ∈ A (idx (h • x)) ∧
      q.1 • q.2.1 • q.2.2 ∈ A (idx (g • h • x))}
    have hS : IsOpen S := ((hA _).preimage (by fun_prop)).inter
      (((hA _).preimage (by fun_prop)).inter ((hA _).preimage (by fun_prop)))
    have hF₁ := ((hΨs (idx (h • x)) (idx (g • h • x))).comp_param
      (g := fun q : G × G × X => (q.1, q.2.1 • q.2.2)) (r := S) (by fun_prop)
      fun q hq => ⟨hq.2.1, hq.2.2⟩).comp ((hΨs (idx x) (idx (h • x))).comp_param
      (g := fun q : G × G × X => (q.2.1, q.2.2)) (r := S) (by fun_prop)
      fun q hq => ⟨hq.1, hq.2.1⟩)
    have hF₂ := (hΨs (idx x) (idx (g • h • x))).comp_param
      (g := fun q : G × G × X => (q.1 * q.2.1, q.2.2)) (r := S) (by fun_prop)
      fun q hq => ⟨hq.1, show (q.1 * q.2.1) • q.2.2 ∈ _ by rw [mul_smul]; exact hq.2.2⟩
    exact (hF₂.continuousOn_phase hF₁ (θ := fun q => c q.1 q.2.1 q.2.2)
      fun q hq => hcall _ _ _ _ _ _ hq.1 hq.2.1 hq.2.2 1).continuousAt
      (hS.mem_nhds ⟨hidx _, hidx _, hidx _⟩)
  borelize G
  obtain ⟨s, hs, hsc⟩ := exists_coboundary_action hx₀ hcc fun g h k x => by
    have e₁ := hcall (idx x) (idx (k • x)) (idx (h • k • x)) h k x (hidx _) (hidx _) (hidx _) 1
    have e₂ := hcall (idx x) (idx (h • k • x)) (idx (g • h • k • x)) g (h * k) x (hidx _)
      (by rw [mul_smul]; exact hidx _) (by rw [mul_smul]; exact hidx _) 1
    have e₃ := hcall (idx (k • x)) (idx (h • k • x)) (idx (g • h • k • x)) g h (k • x) (hidx _)
      (hidx _) (hidx _) (Ψ₀ (idx x) (idx (k • x)) (k, x) 1)
    have e₄ := hcall (idx x) (idx (k • x)) (idx (g • h • k • x)) (g * h) k x (hidx _) (hidx _)
      (by rw [mul_smul]; exact hidx _) 1
    rw [e₁, (hΨs _ _).map_phase_mul (x := (g, h • k • x)) ⟨hidx _, hidx _⟩] at e₃
    simp only [mul_smul] at e₂ e₄
    rw [e₂, e₄, ← mul_assoc, ← phase_add, ← mul_assoc (phase (c g h (k • x))), ← phase_add,
      mul_assoc g h k] at e₃
    have h := phase_mul_inj e₃
    linear_combination (norm := abel) h
  refine ⟨fun a b y N => phase (-s y.1 y.2) * Ψ₀ a b y N, fun a b =>
    (hΨs a b).phase_mul hs.neg.continuousOn, fun a a' b b' g x ha ha' hb hb' N => ?_,
    fun a b d g h x ha hb hd N => ?_, fun a b g x ha hb => ?_⟩
  · rw [(hΓ _ _).map_phase_mul ⟨hb, hb'⟩, hΨc a a' b b' g x ha ha' hb hb']
  · dsimp only
    rw [(hΨs b d).map_phase_mul (x := (g, h • x)) ⟨hb, hd⟩, hcall a b d g h x ha hb hd, ← mul_assoc, ← mul_assoc,
      ← phase_add, ← phase_add, hsc]
    congr 2
    abel
  · obtain ⟨θ, hθ⟩ := hΨΦ a b g x ha hb
    exact ⟨-s g x + θ, fun N => by simp only [hθ, phase_add, mul_assoc]⟩

end KTheory
