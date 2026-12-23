/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.TwistingLifts
import Canon.Lemmas.Topology.AngleCocycle.Basic

/-!
# Intertwiners of two families of frames

Let a group `K` of changes of frame act along the fibres of a space `Q` over `Z`, and let two maps
from `Q` to the frames of a twisting lie over the same map and be equivariant for two
representations of `K`.  Locally the two maps differ by strongly continuous unitary operators; the
phases that are left form a cocycle on `Z`.  If `Z` has trivial line bundles, the operators can be
chosen on all of `Q`, compatibly with the changes of frame.

## Main definitions

* `FurtherNotions.MultiplicationIso.FrameSpace`: spaces with changes of frame.
* `FurtherNotions.MultiplicationIso.FrameSpace.ofTwisting`, `FrameSpace.prod`: the frames of a
  twisting, and products.

## Main results

* `FurtherNotions.MultiplicationIso.FrameSpace.exists_intertwiner`: the global family of operators.
-/

open Set AngleCocycle KTheory
open scoped Topology

noncomputable section

namespace FurtherNotions.MultiplicationIso

/-- A space `Q` over `Z` with local sections and a group `K` of changes of frame, which acts
transitively on the fibres: two continuous families of points over the same points of `Z` differ
locally by a family of changes of frame that is continuous in a given sense. -/
structure FrameSpace (Q Z K : Type) [TopologicalSpace Q] [TopologicalSpace Z] [Group K] where
  /-- The projection. -/
  proj : Q → Z
  /-- The projection is continuous. -/
  continuous_proj : Continuous proj
  /-- The change of frame. -/
  act : Q → K → Q
  /-- The unit changes nothing. -/
  act_one : ∀ q, act q 1 = q
  /-- The changes of frame compose. -/
  act_mul : ∀ q k k', act (act q k) k' = act q (k * k')
  /-- They keep the fibres. -/
  proj_act : ∀ q k, proj (act q k) = proj q
  /-- There are local sections. -/
  exists_section : ∀ z, ∃ V, IsOpen V ∧ z ∈ V ∧ ∃ σ : Z → Q, ContinuousOn σ V ∧
    ∀ y ∈ V, proj (σ y) = y
  /-- Continuous families of changes of frame. -/
  IsContinuousFamily : ∀ {Y : Type} [TopologicalSpace Y], (Y → K) → Set Y → Prop
  /-- A smaller set. -/
  mono : ∀ {Y : Type} [TopologicalSpace Y] {k : Y → K} {s t : Set Y}, IsContinuousFamily k s →
    t ⊆ s → IsContinuousFamily k t
  /-- Families over the same points differ locally by continuous changes of frame. -/
  exists_lift : ∀ {Y : Type} [TopologicalSpace Y] {a b : Y → Q} {s : Set Y}, IsOpen s →
    ContinuousOn a s → ContinuousOn b s → (∀ y ∈ s, proj (a y) = proj (b y)) → ∀ y₀ ∈ s,
    ∃ O, IsOpen O ∧ y₀ ∈ O ∧ O ⊆ s ∧ ∃ k : Y → K, IsContinuousFamily k O ∧
      ∀ y ∈ O, act (b y) (k y) = a y

namespace FrameSpace

variable {G X H P Q Z K Q' Z' K' : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q]
  [TopologicalSpace Z] [Group K] [TopologicalSpace Q'] [TopologicalSpace Z'] [Group K']

/-- The frames of a twisting, with strongly continuous families of unitary operators. -/
def ofTwisting [Nontrivial H] (τ : CompactOperatorBundle G X H P) :
    FrameSpace P X (unitary (H →L[ℂ] H)) where
  proj := τ.proj
  continuous_proj := τ.continuous_proj
  act := τ.act
  act_one := τ.act_one
  act_mul := τ.act_mul
  proj_act := τ.proj_act
  exists_section := τ.exists_section
  IsContinuousFamily := IsStrongOn
  mono h ht := h.mono ht
  exists_lift hs ha hb h _ hy := τ.exists_act_lift_near hs ha hb h hy

/-- The product of two spaces with changes of frame. -/
def prod (F : FrameSpace Q Z K) (F' : FrameSpace Q' Z' K') :
    FrameSpace (Q × Q') (Z × Z') (K × K') where
  proj q := (F.proj q.1, F'.proj q.2)
  continuous_proj := (F.continuous_proj.comp continuous_fst).prodMk
    (F'.continuous_proj.comp continuous_snd)
  act q k := (F.act q.1 k.1, F'.act q.2 k.2)
  act_one q := Prod.ext (F.act_one q.1) (F'.act_one q.2)
  act_mul q k k' := Prod.ext (F.act_mul q.1 k.1 k'.1) (F'.act_mul q.2 k.2 k'.2)
  proj_act q k := Prod.ext (F.proj_act q.1 k.1) (F'.proj_act q.2 k.2)
  exists_section z := by
    obtain ⟨V, hV, hz, σ, hσ, hσp⟩ := F.exists_section z.1
    obtain ⟨V', hV', hz', σ', hσ', hσp'⟩ := F'.exists_section z.2
    exact ⟨V ×ˢ V', hV.prod hV', ⟨hz, hz'⟩, fun y => (σ y.1, σ' y.2), (hσ.comp continuousOn_fst
      fun y hy => hy.1).prodMk (hσ'.comp continuousOn_snd fun y hy => hy.2),
      fun y hy => Prod.ext (hσp _ hy.1) (hσp' _ hy.2)⟩
  IsContinuousFamily k s := F.IsContinuousFamily (fun y => (k y).1) s ∧
    F'.IsContinuousFamily (fun y => (k y).2) s
  mono h ht := ⟨F.mono h.1 ht, F'.mono h.2 ht⟩
  exists_lift hs ha hb h y hy := by
    obtain ⟨O, hO, hyO, hOs, k, hk, hk'⟩ := F.exists_lift hs ha.fst hb.fst
      (fun y hy => congrArg Prod.fst (h y hy)) y hy
    obtain ⟨O', hO', hyO', -, l, hl, hl'⟩ := F'.exists_lift hs ha.snd hb.snd
      (fun y hy => congrArg Prod.snd (h y hy)) y hy
    exact ⟨O ∩ O', hO.inter hO', ⟨hyO, hyO'⟩, fun y hy => hOs hy.1, fun y => (k y, l y),
      ⟨F.mono hk inter_subset_left, F'.mono hl inter_subset_right⟩,
      fun y hy => Prod.ext (hk' y hy.1) (hl' y hy.2)⟩

variable (F : FrameSpace Q Z K)

/-- Points of one fibre differ by a change of frame. -/
theorem exists_act_eq {q q' : Q} (h : F.proj q = F.proj q') : ∃ k, F.act q' k = q := by
  obtain ⟨O, -, hO, -, k, -, hk⟩ := F.exists_lift (Y := Unit) (a := fun _ => q) (b := fun _ => q')
    isOpen_univ continuousOn_const continuousOn_const (fun _ _ => h) () trivial
  exact ⟨k (), hk () hO⟩

/-- Two representations of the changes of frame that are equal to one phase on each stabiliser and
strongly continuous on continuous families. -/
structure IsCompatible (L R : K →* unitary (H →L[ℂ] H)) : Prop where
  /-- On stabilisers both are the same phase. -/
  exists_phase : ∀ q k, F.act q k = q → ∃ θ, L k = phase θ ∧ R k = phase θ
  /-- The first representation is continuous on families. -/
  left : ∀ {Y : Type} [TopologicalSpace Y] {k : Y → K} {s : Set Y}, F.IsContinuousFamily k s →
    IsStrongOn (fun y => L (k y)) s
  /-- The second representation is continuous on families. -/
  right : ∀ {Y : Type} [TopologicalSpace Y] {k : Y → K} {s : Set Y}, F.IsContinuousFamily k s →
    IsStrongOn (fun y => R (k y)) s

variable {F} {L R : K →* unitary (H →L[ℂ] H)} (hF : F.IsCompatible L R)
include hF

/-- A two-sided multiplication by the two representations depends only on the change of frame. -/
theorem IsCompatible.star_mul_mul_eq {q : Q} {k k' : K} (h : F.act q k = F.act q k')
    (N : unitary (H →L[ℂ] H)) : star (L k) * N * R k = star (L k') * N * R k' := by
  obtain ⟨θ, hl, hr⟩ := hF.exists_phase q (k * k'⁻¹) (by
    rw [← F.act_mul, h, F.act_mul, mul_inv_cancel, F.act_one])
  have hl' : L k = phase θ * L k' := by
    rw [← hl, ← map_mul, inv_mul_cancel_right]
  have hr' : R k = phase θ * R k' := by
    rw [← hr, ← map_mul, inv_mul_cancel_right]
  have hs : star (phase θ : unitary (H →L[ℂ] H)) * phase θ = 1 := Unitary.star_mul_self _
  calc star (L k) * N * R k = star (L k') * (star (phase θ) * (N * (phase θ * R k'))) := by
        rw [hl', hr', star_mul]
        simp only [mul_assoc]
    _ = star (L k') * N * R k' := by
        rw [mul_phase_mul, ← mul_assoc (star (phase θ)), hs, one_mul, mul_assoc]

/-- **The global family of intertwiners.** -/
theorem exists_intertwiner [Nontrivial H] [CompactSpace Z] (hline : HasTrivialLineBundles Z)
    (τ : CompactOperatorBundle G X H P) {f g : Q → P} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ q, τ.proj (f q) = τ.proj (g q)) (hfa : ∀ q k, f (F.act q k) = τ.act (f q) (L k))
    (hga : ∀ q k, g (F.act q k) = τ.act (g q) (R k)) :
    ∃ W : Q → unitary (H →L[ℂ] H), IsStrongOn W univ ∧ (∀ q, τ.act (f q) (W q) = g q) ∧
      ∀ q k, W (F.act q k) = star (L k) * W q * R k := by
  classical
  choose V hV hzV σ hσ hσp using F.exists_section
  choose O hO hzO hOV w hw hwf₀ using fun z => τ.exists_act_lift_near (hV z)
    (hg.comp_continuousOn (hσ z)) (hf.comp_continuousOn (hσ z)) (fun y _ => (hfg _).symm) (hzV z)
  have hwf : ∀ z, ∀ y ∈ O z, τ.act (f (σ z y)) (w z y) = g (σ z y) := hwf₀
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hO fun z _ => mem_iUnion.2 ⟨z, hzO z⟩
  have hσO : ∀ z, ∀ y ∈ O z, F.proj (σ z y) = y := fun z y hy => hσp z y (hOV z hy)
  have hmove : ∀ (c d : t) (y : Z), ∃ k, y ∈ O c ∩ O d → F.act (σ c y) k = σ d y := by
    intro c d y
    by_cases hy : y ∈ O c ∩ O d
    · exact (F.exists_act_eq (by rw [hσO d y hy.2, hσO c y hy.1])).imp fun k hk _ => hk
    · exact ⟨1, fun h => absurd h hy⟩
  choose k hk using hmove
  have hex : ∀ (c d : t) (y : Z), ∃ θ, y ∈ O c ∩ O d →
      star (L (k c d y)) * w c y * R (k c d y) = phase θ * w d y := by
    intro c d y
    by_cases hy : y ∈ O c ∩ O d
    · refine (τ.exists_phase_of_act_eq (p := f (σ d y)) ?_).imp fun θ h _ => h
      rw [hwf d y hy.2]
      nth_rewrite 1 [← hk c d y hy]
      rw [hfa, τ.act_mul, mul_assoc, ← mul_assoc, Unitary.mul_star_self, one_mul, ← τ.act_mul,
        hwf c y hy.1, ← hga, hk c d y hy]
    · exact ⟨0, fun h => absurd h hy⟩
  choose z hz using hex
  have hzk : ∀ (c d : t) (y : Z), y ∈ O c ∩ O d → ∀ k', F.act (σ c y) k' = σ d y →
      star (L k') * w c y * R k' = phase (z c d y) * w d y := fun c d y hy k' hk' => by
    rw [← hz c d y hy, hF.star_mul_mul_eq (hk'.trans (hk c d y hy).symm)]
  have hzc : IsCocycle₁ (fun c : t => O c) z := by
    refine ⟨fun c d y hy => ?_, fun c d e y hy => ?_⟩
    · obtain ⟨A, hA, hyA, hAO, k', hk', hk''⟩ := F.exists_lift ((hO c).inter (hO d))
        ((hσ d).mono fun y hy => hOV d hy.2) ((hσ c).mono fun y hy => hOV c hy.1)
        (fun y hy => by rw [hσO d y hy.2, hσO c y hy.1]) y hy
      have h := continuousOn_phase (((hF.left hk').star.mul
        ((hw c).mono fun y hy => (hAO hy).1)).mul (hF.right hk'))
        ((hw d).mono fun y hy => (hAO hy).2)
        (fun y hy => hzk c d y (hAO hy) (k' y) (hk'' y hy))
      exact (h.continuousAt (hA.mem_nhds hyA)).continuousWithinAt
    · obtain ⟨⟨hc, hd⟩, he⟩ := hy
      have h := hzk c e y ⟨hc, he⟩ (k c d y * k d e y) (by
        rw [← F.act_mul, hk c d y ⟨hc, hd⟩, hk d e y ⟨hd, he⟩])
      have h' : star (L (k c d y * k d e y)) * w c y * R (k c d y * k d e y) =
          phase (z c d y + z d e y) * w e y := by
        calc _ = star (L (k d e y)) * (star (L (k c d y)) * w c y * R (k c d y)) *
              R (k d e y) := by
              rw [map_mul, map_mul, star_mul]
              simp only [mul_assoc]
          _ = _ := by
              rw [hz c d y ⟨hc, hd⟩, mul_phase_mul, mul_assoc (phase _), hz d e y ⟨hd, he⟩,
                ← mul_assoc, ← phase_add]
      exact phase_mul_inj (h'.symm.trans h)
  obtain ⟨h, hh, hhz⟩ := hline t (fun c => O c) (fun c => hO c) (fun y => by
    obtain ⟨c, hc, hy⟩ := mem_iUnion₂.1 (ht (mem_univ y))
    exact ⟨⟨c, hc⟩, hy⟩) z hzc
  have hex : ∀ q, ∃ (c : t) (k : K), F.proj q ∈ O c ∧ F.act (σ c (F.proj q)) k = q := by
    intro q
    obtain ⟨c, hc, hy⟩ := mem_iUnion₂.1 (ht (mem_univ (F.proj q)))
    obtain ⟨k, hk⟩ := F.exists_act_eq (q := q) (q' := σ c (F.proj q)) (hσO c _ hy).symm
    exact ⟨⟨c, hc⟩, k, hy, hk⟩
  choose c₀ k₀ hc₀ hk₀ using hex
  let N : t → Z → unitary (H →L[ℂ] H) := fun c y => phase (h c y) * w c y
  let W : Q → unitary (H →L[ℂ] H) := fun q => star (L (k₀ q)) * N (c₀ q) (F.proj q) * R (k₀ q)
  have hW : ∀ q c k, F.proj q ∈ O c.1 → F.act (σ c.1 (F.proj q)) k = q →
      W q = star (L k) * N c (F.proj q) * R k := by
    intro q c k' hq hk'
    have hy : F.proj q ∈ O (c₀ q) ∩ O c := ⟨hc₀ q, hq⟩
    have e : F.act (σ (c₀ q) (F.proj q)) (k₀ q) =
        F.act (σ (c₀ q) (F.proj q)) (k (c₀ q) c (F.proj q) * k') := by
      rw [hk₀, ← F.act_mul, hk _ _ _ hy, hk']
    calc W q = star (L (k (c₀ q) c (F.proj q) * k')) * N (c₀ q) (F.proj q) *
          R (k (c₀ q) c (F.proj q) * k') := hF.star_mul_mul_eq e _
      _ = star (L k') * (phase (h (c₀ q) (F.proj q)) * (star (L (k (c₀ q) c (F.proj q))) *
          w (c₀ q) (F.proj q) * R (k (c₀ q) c (F.proj q)))) * R k' := by
          rw [map_mul, map_mul, star_mul]
          simp only [N, mul_assoc]
          rw [mul_phase_mul (star (L (k (c₀ q) c (F.proj q))))]
      _ = _ := by
          rw [hz _ _ _ hy, ← mul_assoc (phase _), ← phase_add, hhz _ _ _ hy, add_sub_cancel]
  refine ⟨W, fun v => continuousOn_univ.2 (continuous_iff_continuousAt.2 fun q₀ => ?_),
    fun q => ?_, fun q k' => ?_⟩
  · obtain ⟨A, hA, hqA, hAO, k', hk', hk''⟩ := F.exists_lift (a := id)
      (b := fun q => σ (c₀ q₀) (F.proj q)) (s := F.proj ⁻¹' O (c₀ q₀))
      ((hO _).preimage F.continuous_proj) continuousOn_id
      ((hσ _).comp F.continuous_proj.continuousOn fun q hq => hOV _ hq)
      (fun q hq => (hσO _ _ hq).symm) q₀ (hc₀ q₀)
    have hs : IsStrongOn W A := (((hF.left hk').star.mul (((hw _).phase_mul (hh _)).comp
      F.continuous_proj.continuousOn fun q hq => hAO hq)).mul (hF.right hk')).congr fun q hq =>
        hW q (c₀ q₀) (k' q) (hAO hq) (hk'' q hq)
    exact (hs v).continuousAt (hA.mem_nhds hqA)
  · have hq := hk₀ q
    have e : τ.act (f (σ (c₀ q) (F.proj q))) (L (k₀ q)) = f q := by rw [← hfa, hq]
    rw [← e, τ.act_mul]
    simp only [W, N, mul_assoc]
    rw [← mul_assoc (L (k₀ q)), Unitary.mul_star_self, one_mul, τ.act_phase_mul, ← τ.act_mul,
      hwf _ _ (hc₀ q), ← hga, hq]
  · have hp : F.proj (F.act q k') = F.proj q := F.proj_act q k'
    rw [hW (F.act q k') (c₀ q) (k₀ q * k') (by rw [hp]; exact hc₀ q)
      (by rw [hp, ← F.act_mul, hk₀]), hp, map_mul, map_mul, star_mul]
    simp only [W, mul_assoc]

end FrameSpace

end FurtherNotions.MultiplicationIso
