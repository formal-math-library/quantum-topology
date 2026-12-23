/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Topology.AngleCocycle.Group.Multiplicator
import Canon.Lemmas.Topology.AngleCocycle.Group.LineBundles
import Canon.Lemmas.Topology.AngleCocycle.ProductTwo

/-!
# Cocycles in degree two on a simply connected group are multiplicative

The pullback of a cocycle in degree two along the multiplication differs from the sum of the
pullbacks along the projections by a coboundary of a refined cover: it is one on both axes, and
so on all slices.

## Main results

* `AngleCocycle.exists_multiplicative_primitive`.
-/

open Set Filter Topology

noncomputable section

namespace AngleCocycle

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SimplyConnectedSpace G] [LocallyPathConnectedSpace G]

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SimplyConnectedSpace G]
  [LocallyPathConnectedSpace G] in
/-- The values of a cocycle at a point form a coboundary of any cover indexed over the members at
that point. -/
theorem isTrivial₂_value {ι ι' Y : Type} [TopologicalSpace Y] {U : ι → Set G} {U' : ι' → Set Y}
    {c : ι → ι → ι → G → UnitAddCircle} (hc : IsCocycle₂ U c) {x₀ : G} {j₀ : ι} (hj₀ : x₀ ∈ U j₀)
    (π : ι' → ι) (hπ : ∀ a, (U' a).Nonempty → x₀ ∈ U (π a)) :
    IsTrivial₂ U' fun a b d _ => c (π a) (π b) (π d) x₀ := by
  refine ⟨fun a b _ => c j₀ (π a) (π b) x₀, fun a b => continuousOn_const, fun a b d y hy => ?_⟩
  have h := hc.2 j₀ (π a) (π b) (π d) x₀
    ⟨⟨⟨hj₀, hπ a ⟨y, hy.1.1⟩⟩, hπ b ⟨y, hy.1.2⟩⟩, hπ d ⟨y, hy.2⟩⟩
  dsimp only
  rw [← sub_eq_zero]
  linear_combination (norm := abel) h

/-- **The multiplicative primitive of a cocycle in degree two.** -/
theorem exists_multiplicative_primitive {ι : Type} [Fintype ι] {U : ι → Set G}
    (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    {c : ι → ι → ι → G → UnitAddCircle} (hc : IsCocycle₂ U c) :
    ∃ (κ : Type) (_ : Fintype κ) (A : κ → Set (G × G)) (π : κ → ι × ι × ι)
      (β : κ → κ → G × G → UnitAddCircle), (∀ q, IsOpen (A q)) ∧ (∀ p, ∃ q, p ∈ A q) ∧
      (∀ q, A q ⊆ pairMember U (π q)) ∧ (∀ q r, ContinuousOn (β q r) (A q ∩ A r)) ∧
      ∀ q r s, ∀ p ∈ A q ∩ A r ∩ A s,
        β q r p + β r s p + (c (π q).1 (π r).1 (π s).1 p.1 +
          c (π q).2.1 (π r).2.1 (π s).2.1 p.2 -
          c (π q).2.2 (π r).2.2 (π s).2.2 (p.1 * p.2)) = β q s p := by
  classical
  obtain ⟨j₀, hj₀⟩ := hcov 1
  let W : ι × ι × ι → Set (G × G) := pairMember U
  have hW : ∀ a, IsOpen (W a) := isOpen_pairMember hU
  have hWcov : ∀ p, ∃ a, p ∈ W a := fun p => by
    obtain ⟨i, hi⟩ := hcov p.1
    obtain ⟨j, hj⟩ := hcov p.2
    obtain ⟨k, hk⟩ := hcov (p.1 * p.2)
    exact ⟨(i, j, k), hi, hj, hk⟩
  let T : ι × ι × ι → ι × ι × ι → ι × ι × ι → G × G → UnitAddCircle := fun a b d p =>
    c a.1 b.1 d.1 p.1 + c a.2.1 b.2.1 d.2.1 p.2 - c a.2.2 b.2.2 d.2.2 (p.1 * p.2)
  have h₁ := hc.restrict (j := (Prod.fst : G × G → G)) (U' := W) (π := fun a => a.1)
    continuous_fst fun a p hp => hp.1
  have h₂ := hc.restrict (j := (Prod.snd : G × G → G)) (U' := W) (π := fun a => a.2.1)
    continuous_snd fun a p hp => hp.2.1
  have h₃ := hc.restrict (j := fun p : G × G => p.1 * p.2) (U' := W) (π := fun a => a.2.2)
    continuous_mul fun a p hp => hp.2.2
  have hT : IsCocycle₂ W T := by
    refine ⟨fun a b d => ((h₁.1 a b d).add (h₂.1 a b d)).sub (h₃.1 a b d), fun a b d e p hp => ?_⟩
    have e₁ := h₁.2 a b d e p hp
    have e₂ := h₂.2 a b d e p hp
    have e₃ := h₃.2 a b d e p hp
    simp only [T] at *
    linear_combination (norm := abel) e₁ + e₂ - e₃
  have hline : IsTrivial₂ (fun a => (fun y => ((1 : G), y)) ⁻¹' W a)
      fun a b d y => T a b d (1, y) := by
    obtain ⟨f, hf, hfc⟩ := isTrivial₂_sub_refine hc (j := id)
      (U' := fun a : ι × ι × ι => (fun y => ((1 : G), y)) ⁻¹' W a) (π := fun a => a.2.1)
      (π' := fun a => a.2.2) continuous_id (fun a y hy => hy.2.1) fun a y hy => by
        have h := hy.2.2
        rwa [one_mul] at h
    obtain ⟨g, hg, hgc⟩ := isTrivial₂_value (U' := fun a : ι × ι × ι =>
      (fun y => ((1 : G), y)) ⁻¹' W a) hc hj₀ (fun a => a.1) fun a ⟨y, hy⟩ => hy.1
    refine ⟨fun a b y => f a b y + g a b y, fun a b => (hf a b).add (hg a b),
      fun a b d y hy => ?_⟩
    have e₁ := hfc a b d y hy
    have e₂ := hgc a b d y hy
    simp only [T, id_eq, one_mul] at e₁ e₂ ⊢
    linear_combination (norm := abel) e₁ + e₂
  have hslice : IsTrivialRefined₂ (fun a => (fun x => (x, (1 : G))) ⁻¹' W a)
      fun a b d x => T a b d (x, 1) := by
    obtain ⟨f, hf, hfc⟩ := isTrivial₂_sub_refine hc (j := id)
      (U' := fun a : ι × ι × ι => (fun x => (x, (1 : G))) ⁻¹' W a) (π := fun a => a.1)
      (π' := fun a => a.2.2) continuous_id (fun a x hx => hx.1) fun a x hx => by
        have h := hx.2.2
        rwa [mul_one] at h
    obtain ⟨g, hg, hgc⟩ := isTrivial₂_value (U' := fun a : ι × ι × ι =>
      (fun x => (x, (1 : G))) ⁻¹' W a) hc hj₀ (fun a => a.2.1) fun a ⟨x, hx⟩ => hx.2.1
    refine ⟨_, inferInstance, fun a => (fun x => (x, (1 : G))) ⁻¹' W a, id,
      fun a => (hW a).preimage (by fun_prop), fun x => hWcov (x, 1), fun a => subset_rfl,
      fun a b x => f a b x + g a b x, fun a b => (hf a b).add (hg a b), fun a b d x hx => ?_⟩
    have e₁ := hfc a b d x hx
    have e₂ := hgc a b d x hx
    simp only [T, id_eq, mul_one] at e₁ e₂ ⊢
    linear_combination (norm := abel) e₁ + e₂
  obtain ⟨κ, hκ, A, π, hA, hAcov, hAW, f, hf, hfc⟩ := isTrivialRefined₂_product hW hWcov hT
    (fun v => isTrivialRefined₂_slice hW hWcov hT hslice v) hasTrivialLineBundles_group 1 hline
  refine ⟨κ, hκ, A, π, fun q r p => -f q r p, hA, hAcov, hAW, fun q r => (hf q r).neg,
    fun q r s p hp => ?_⟩
  have e := hfc q r s p hp
  simp only [T] at e ⊢
  rw [e]
  abel

end AngleCocycle
