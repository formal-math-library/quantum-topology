/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Sections.Pieces
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Nested convex cells

Let the base of a twisting have invariant coordinates that identify it with `ι → ℝ`.  If extension
by zero between nested centred open cubes is bijective in every such system of coordinates, then
it is bijective between nested nonempty bounded open convex sets: rescaling the rays from a point
of the smaller set makes the homothetic copies of either set into centred cubes, and the two sets
lie between such copies.

## Main definitions

* `KTheory.CompactOperatorBundle.coordPart`: the part over a set of coordinates.
* `KTheory.CompactOperatorBundle.IsPushBijective`: extension by zero between two parts is
  bijective in every degree.

## Main results

* `KTheory.CompactOperatorBundle.isPushBijective_of_convex`: nested convex cells.
-/

open Topology Metric Bornology

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X H P ι : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P]

/-- The invariant part over a set of values of invariant coordinates. -/
def coordPart (c : X → ι → ℝ) (hG : ∀ (g : G) x, c (g • x) = c x) (s : Set (ι → ℝ)) :
    SubMulAction G X where
  carrier := c ⁻¹' s
  smul_mem' g x hx := by rwa [Set.mem_preimage, hG]

omit [TopologicalSpace G] [TopologicalSpace X] [ContinuousSMul G X] in
/-- Membership of a part over a set of coordinates. -/
theorem mem_coordPart {c : X → ι → ℝ} {hG : ∀ (g : G) x, c (g • x) = c x} {s : Set (ι → ℝ)}
    {x : X} : x ∈ coordPart c hG s ↔ c x ∈ s :=
  Iff.rfl

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space X] (τ : CompactOperatorBundle G X H P)

/-- Extension by zero from an open part to a part that contains it is bijective in every
degree. -/
def IsPushBijective (A B : SubMulAction G X) : Prop :=
  ∀ (j : ℕ) (h : (A : Set X) ⊆ B) (ho : IsOpenEmbedding (Set.inclusion h)),
    Function.Bijective (τ.isBundleMap_id.pushK h ho j)

variable {τ} {A B C : SubMulAction G X}

/-- Extensions between open parts in a row compose. -/
theorem pushK_inclusion_pushK (hAB : (A : Set X) ⊆ B) (hBC : (B : Set X) ⊆ C)
    (hA : IsOpen (A : Set X)) (hB : IsOpen (B : Set X)) (j : ℕ) (x : τ.PartK A j) :
    τ.isBundleMap_id.pushK hBC (IsOpenEmbedding.inclusion hBC (hB.preimage continuous_subtype_val))
        j (τ.isBundleMap_id.pushK hAB
          (IsOpenEmbedding.inclusion hAB (hA.preimage continuous_subtype_val)) j x) =
      τ.isBundleMap_id.pushK (hAB.trans hBC)
        (IsOpenEmbedding.inclusion (hAB.trans hBC) (hA.preimage continuous_subtype_val)) j x :=
  τ.isBundleMap_id.pushK_pushK τ.isBundleMap_id hBC _ hAB _
    (IsOpenEmbedding.inclusion (hAB.trans hBC) (hA.preimage continuous_subtype_val)) j x

/-- **Open parts that are interlaced by two bijective extensions.** -/
theorem isPushBijective_of_interlaced {A' B' : SubMulAction G X} (hAB : (A : Set X) ⊆ B)
    (hA' : (A' : Set X) ⊆ A) (hB' : (B : Set X) ⊆ B') (hAo : IsOpen (A : Set X))
    (hA'o : IsOpen (A' : Set X)) (hBo : IsOpen (B : Set X)) (h₁ : τ.IsPushBijective A' B)
    (h₂ : τ.IsPushBijective A B') : τ.IsPushBijective A B := fun j h ho => by
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · refine (h₂ j (hAB.trans hB')
      (IsOpenEmbedding.inclusion _ (hAo.preimage continuous_subtype_val))).1 ?_
    rw [← pushK_inclusion_pushK hAB hB' hAo hBo j x, ← pushK_inclusion_pushK hAB hB' hAo hBo j y]
    exact congrArg _ hxy
  · obtain ⟨w, rfl⟩ := (h₁ j (hA'.trans hAB)
      (IsOpenEmbedding.inclusion _ (hA'o.preimage continuous_subtype_val))).2 z
    exact ⟨_, pushK_inclusion_pushK hA' hAB hA'o hAo j w⟩

variable [Fintype ι]

section Rescale

variable (e : X ≃ₜ (ι → ℝ)) (hG : ∀ (g : G) x, e (g • x) = e x)

variable (τ) in
/-- Extension by zero between nested centred cubes is bijective in every system of invariant
coordinates. -/
def HasCubeExcision : Prop :=
  ∀ (c : X ≃ₜ (ι → ℝ)) (hc : ∀ (g : G) x, c (g • x) = c x) (r R : ℝ), 0 < r → r ≤ R →
    τ.IsPushBijective (coordPart c hc (ball 0 r)) (coordPart c hc (ball 0 R))

variable {e} {u : Set (ι → ℝ)}

include hG in
/-- Homothetic copies of a convex cell about an interior point are nested bijectively. -/
theorem isPushBijective_gauge (hτ : τ.HasCubeExcision (ι := ι)) (hu : Convex ℝ u)
    (huo : IsOpen u) (h0 : (0 : ι → ℝ) ∈ u) (hub : Bornology.IsBounded u) (p : ι → ℝ) {r R : ℝ}
    (hr : 0 < r) (hR : r ≤ R) :
    τ.IsPushBijective (coordPart e hG {v | gauge u (v - p) < r})
      (coordPart e hG {v | gauge u (v - p) < R}) := by
  have h₁ : u ∈ 𝓝 (0 : ι → ℝ) := huo.mem_nhds h0
  have h₂ : ball (0 : ι → ℝ) 1 ∈ 𝓝 0 := ball_mem_nhds _ one_pos
  have hbb := NormedSpace.isVonNBounded_ball ℝ (ι → ℝ) (1 : ℝ)
  let c : X ≃ₜ (ι → ℝ) := (e.trans (Homeomorph.addRight (-p))).trans
    (gaugeRescaleHomeomorph u (ball 0 1) hu h₁ (NormedSpace.isVonNBounded_of_isBounded ℝ hub)
      (convex_ball 0 1) h₂ hbb)
  have hc : ∀ (g : G) x, c (g • x) = c x := fun g x => by simp [c, hG]
  have key : ∀ r', coordPart c hc (ball 0 r') = coordPart e hG {v | gauge u (v - p) < r'} :=
    fun r' => SetLike.ext fun x => by
      simp only [mem_coordPart, mem_ball_zero_iff, Set.mem_ofPred_eq]
      rw [show ‖c x‖ = gauge u (e x - p) by
        rw [← gauge_unit_ball, sub_eq_add_neg]
        exact gauge_gaugeRescale u (absorbent_nhds_zero h₂) hbb _]
  rw [← key r, ← key R]
  exact hτ c hc r R hr hR

include hG in
/-- **Extension by zero between nested nonempty bounded open convex cells is bijective.** -/
theorem isPushBijective_of_convex (hτ : τ.HasCubeExcision (ι := ι)) {s t : Set (ι → ℝ)}
    (hs : Convex ℝ s) (hso : IsOpen s) (hsn : s.Nonempty) (ht : Convex ℝ t) (hto : IsOpen t)
    (htb : Bornology.IsBounded t) (hst : s ⊆ t) :
    τ.IsPushBijective (coordPart e hG s) (coordPart e hG t) := by
  obtain ⟨p, hp⟩ := hsn
  obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 hso p hp
  obtain ⟨M₀, hM₀⟩ := htb.subset_closedBall p
  set M := max M₀ δ with hM
  have hMt : t ⊆ closedBall p M := hM₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  -- the translates to the origin
  set s₀ : Set (ι → ℝ) := (fun v => v + p) ⁻¹' s with hs₀
  set t₀ : Set (ι → ℝ) := (fun v => v + p) ⁻¹' t with ht₀
  have hs₀c : Convex ℝ s₀ := hs.translate_preimage_left p
  have ht₀c : Convex ℝ t₀ := ht.translate_preimage_left p
  have hs₀o : IsOpen s₀ := hso.preimage (continuous_id.add continuous_const)
  have ht₀o : IsOpen t₀ := hto.preimage (continuous_id.add continuous_const)
  have h0s : (0 : ι → ℝ) ∈ s₀ := by simpa [hs₀] using hp
  have h0t : (0 : ι → ℝ) ∈ t₀ := by simpa [ht₀] using hst hp
  have hballs : ball (0 : ι → ℝ) δ ⊆ s₀ := fun v hv =>
    hδs (by simpa [dist_eq_norm] using mem_ball_zero_iff.1 hv)
  have hballt : t₀ ⊆ closedBall 0 M := fun v hv => by
    simpa [mem_closedBall_zero_iff, dist_eq_norm] using hMt hv
  have hs₀b : Bornology.IsBounded s₀ :=
    isBounded_closedBall.subset fun v hv => hballt (show v ∈ t₀ from hst hv)
  have ht₀b : Bornology.IsBounded t₀ := isBounded_closedBall.subset hballt
  have hMpos : 0 < M := lt_max_of_lt_right hδ
  have keys : ∀ {u : Set (ι → ℝ)}, Convex ℝ u → IsOpen u → (0 : ι → ℝ) ∈ u →
      {v | gauge u (v - p) < 1} = (fun v => v - p) ⁻¹' u := fun hu huo h0 => by
    conv_rhs => rw [← setOfPred_gauge_lt_one_eq_self_of_isOpen hu h0 huo]
    rfl
  have hopen : ∀ {u : Set (ι → ℝ)}, Convex ℝ u → IsOpen u → (0 : ι → ℝ) ∈ u → ∀ r : ℝ,
      IsOpen (coordPart e hG {v | gauge u (v - p) < r} : Set X) := fun hu huo h0 r =>
    (isOpen_lt ((continuous_gauge hu (huo.mem_nhds h0)).comp (continuous_sub_right p))
      continuous_const).preimage e.continuous
  have es : {v | gauge s₀ (v - p) < 1} = s := by rw [keys hs₀c hs₀o h0s]; ext; simp [hs₀]
  have et : {v | gauge t₀ (v - p) < 1} = t := by rw [keys ht₀c ht₀o h0t]; ext; simp [ht₀]
  have hlow : {v | gauge t₀ (v - p) < δ / M} ⊆ s := fun v hv => by
    have h₁ := le_gauge_of_subset_closedBall (absorbent_nhds_zero (ht₀o.mem_nhds h0t)) hMpos.le
      hballt (x := v - p)
    have h₂ : ‖v - p‖ < δ := by
      have := lt_of_le_of_lt h₁ hv
      rwa [div_lt_div_iff_of_pos_right hMpos] at this
    exact hδs (by rwa [mem_ball, dist_eq_norm])
  have hhigh : t ⊆ {v | gauge s₀ (v - p) < M / δ + 1} := fun v hv => by
    have h₁ : ‖v - p‖ ≤ M := by simpa [dist_eq_norm] using hMt hv
    have h₂ := mul_gauge_le_norm (x := v - p) hballs
    show gauge s₀ (v - p) < M / δ + 1
    have h₃ : gauge s₀ (v - p) ≤ M / δ := by rw [le_div_iff₀ hδ]; linarith
    linarith
  have b₁ : τ.IsPushBijective (coordPart e hG {v | gauge t₀ (v - p) < δ / M})
      (coordPart e hG t) := by
    have := isPushBijective_gauge hG hτ ht₀c ht₀o h0t ht₀b p (r := δ / M) (R := 1)
      (div_pos hδ hMpos) ((div_le_one hMpos).2 (le_max_right _ _))
    rwa [et] at this
  have b₂ : τ.IsPushBijective (coordPart e hG s)
      (coordPart e hG {v | gauge s₀ (v - p) < M / δ + 1}) := by
    have := isPushBijective_gauge hG hτ hs₀c hs₀o h0s hs₀b p (r := 1) (R := M / δ + 1) one_pos
      (le_add_of_nonneg_left (div_nonneg hMpos.le hδ.le))
    rwa [es] at this
  exact isPushBijective_of_interlaced (fun x hx => hst hx) (fun x hx => hlow hx)
    (fun x hx => hhigh hx) (hso.preimage e.continuous) (hopen ht₀c ht₀o h0t _)
    (hto.preimage e.continuous) b₁ b₂

end Rescale

end KTheory.CompactOperatorBundle
