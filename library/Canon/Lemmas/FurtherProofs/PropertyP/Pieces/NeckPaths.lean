/-
Paths of a twisted space pushed out of a neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Space
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CylinderMap

/-!
# Paths outside a neck

A neck of a twisted space is the product of the line with a compact slice.  A path which misses the
slice at the time zero can be pushed out of any bounded part of the neck.  So if from every point
off that slice one gets to large times on the ends of the space without crossing the slice, one gets
there outside a long part of the neck as well.

## Main results

* `FurtherProofs.PropertyP.joinedIn_compl_image_abs_le`: paths pushed out of a part of the neck.
* `FurtherProofs.PropertyP.TwistedSpace.exists_joinedIn_compl`: ways to the ends which avoid it.
-/

open scoped Manifold ContDiff
open Set Manifold Function Topology

noncomputable section

namespace FurtherProofs.PropertyP

/-- A path which misses the slice at the time zero can be pushed out of the times in `[-r, r]`. -/
theorem joinedIn_compl_image_abs_le {M X : Type*} [TopologicalSpace M] [CompactSpace M]
    [TopologicalSpace X] [T2Space X] {Ψ : ℝ × M → X} (h : IsOpenEmbedding Ψ) {r : ℝ} {x y : X}
    (hx : x ∉ Ψ '' {p | |p.1| ≤ r}) (hy : y ∉ Ψ '' {p | |p.1| ≤ r})
    (hxy : JoinedIn (Ψ '' {p | p.1 = 0})ᶜ x y) : JoinedIn (Ψ '' {p | |p.1| ≤ r})ᶜ x y := by
  have h1 : ∀ z ∉ Ψ '' {p | |p.1| ≤ r}, ∃ s > r, z ∉ Ψ '' {p | |p.1| < s} := fun z hz => by
    by_cases hz' : z ∈ range Ψ
    · obtain ⟨p, rfl⟩ := hz'
      refine ⟨|p.1|, not_le.1 fun h2 => hz ⟨p, h2, rfl⟩, fun ⟨q, (h2 : |q.1| < |p.1|), h3⟩ => ?_⟩
      exact h2.ne (by rw [h.injective h3])
    · exact ⟨r + 1, lt_add_one r, fun ⟨p, _, h2⟩ => hz' ⟨p, h2⟩⟩
  obtain ⟨a, ha, hxa⟩ := h1 x hx
  obtain ⟨b, hb, hyb⟩ := h1 y hy
  obtain ⟨s, hs, hsa, hsb⟩ : ∃ s > r, s ≤ a ∧ s ≤ b :=
    ⟨min a b, lt_min ha hb, min_le_left _ _, min_le_right _ _⟩
  -- the times of the neck are pushed away from zero
  let f : ℝ → ℝ := fun t => t * max 1 (s / |t|)
  have hf : ∀ t ≠ 0, |f t| = max |t| s := fun t ht => by
    have h2 : 0 < |t| := abs_pos.2 ht
    rw [abs_mul, abs_of_pos (lt_max_of_lt_left one_pos), mul_max_of_nonneg _ _ h2.le, mul_one,
      mul_div_cancel₀ _ h2.ne']
  have hf' : ∀ t, s ≤ |t| → f t = t := fun t ht => by
    simp [f, max_eq_left (div_le_one_of_le₀ ht (abs_nonneg t))]
  let ρ : X → X := extend Ψ (fun p => Ψ (f p.1, p.2)) id
  have hρ : ∀ p, ρ (Ψ p) = Ψ (f p.1, p.2) := h.injective.extend_apply _ _
  have hρ' : ∀ z ∉ Ψ '' {p | |p.1| < s}, ρ z = z := fun z hz => by
    by_cases hz' : ∃ p, Ψ p = z
    · obtain ⟨p, rfl⟩ := hz'
      rw [hρ, hf' _ (not_lt.1 fun h2 => hz ⟨p, h2, rfl⟩)]
    · exact extend_apply' _ _ _ hz'
  have hc : ContinuousOn ρ (Ψ '' {p | p.1 = 0})ᶜ := fun z hz => by
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hz' : z ∈ range Ψ
    · obtain ⟨p, rfl⟩ := hz'
      have hp : p.1 ≠ 0 := fun h2 => hz ⟨p, h2, rfl⟩
      have h2 : ContinuousAt (fun p : ℝ × M => (f p.1, p.2)) p :=
        (continuousAt_fst.mul (continuousAt_const.max (continuousAt_const.div
          continuousAt_fst.abs (abs_ne_zero.2 hp)))).prodMk continuousAt_snd
      exact h.continuousAt_iff.1
        ((h.continuous.continuousAt.comp h2).congr (.of_forall fun q => (hρ q).symm))
    · have h2 : {p : ℝ × M | |p.1| ≤ s} = Icc (-s) s ×ˢ univ := by
        ext p
        simp [abs_le]
      have h3 : IsClosed (Ψ '' {p | |p.1| ≤ s}) :=
        h2 ▸ ((isCompact_Icc.prod isCompact_univ).image h.continuous).isClosed
      refine continuousAt_id.congr ?_
      filter_upwards [h3.isOpen_compl.mem_nhds fun ⟨p, _, h4⟩ => hz' ⟨p, h4⟩] with w hw
      exact (hρ' w fun ⟨p, (hp : |p.1| < s), h4⟩ => hw ⟨p, hp.le, h4⟩).symm
  have h2 := hxy.map_continuousOn hc
  rw [hρ' x fun ⟨p, (hp : |p.1| < s), h3⟩ => hxa ⟨p, hp.trans_le hsa, h3⟩,
    hρ' y fun ⟨p, (hp : |p.1| < s), h3⟩ => hyb ⟨p, hp.trans_le hsb, h3⟩] at h2
  refine h2.mono ?_
  rintro _ ⟨z, hz, rfl⟩ ⟨p, hp, h3⟩
  by_cases hz' : ∃ q, Ψ q = z
  · obtain ⟨q, rfl⟩ := hz'
    rw [hρ] at h3
    have h4 : |p.1| = max |q.1| s :=
      (congrArg (|·.1|) (h.injective h3)).trans (hf _ fun h5 => hz ⟨q, h5, rfl⟩)
    exact (hs.trans_le (h4 ▸ le_max_right _ _)).not_ge hp
  · rw [show ρ z = z from extend_apply' _ _ _ hz'] at h3
    exact hz' ⟨p, h3⟩

/-- If from every point off the slice of a neck at the time zero one gets to large times on the ends
without crossing that slice, one gets there outside each bounded part of the neck. -/
theorem TwistedSpace.exists_joinedIn_compl {M E' H' : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [BoundarylessManifold J M]
    [CompactSpace M] [MulAction (Fin 2 → ℤˣ) M] {X : TwistedSpace} {Ψ : ℝ × M → X}
    (h : IsCylinderMap (𝓡 4) J (Fin 2 → ℤˣ) univ Ψ)
    (h0 : ∀ x ∉ Ψ '' {p | p.1 = 0}, ∀ t, ∃ y, t < X.time y ∧ JoinedIn (Ψ '' {p | p.1 = 0})ᶜ x y)
    (r : ℝ) : ∀ x ∉ Ψ '' {p | |p.1| ≤ r}, ∀ t, ∃ y, t < X.time y ∧
      JoinedIn (Ψ '' {p | |p.1| ≤ r})ᶜ x y := by
  intro x hx t
  have hΨ : IsOpenEmbedding Ψ :=
    (IsLocalDiffeomorph.isLocalHomeomorph fun p =>
      h.isLocalDiffeomorphAt isOpen_univ p (mem_univ p.1)).isOpenEmbedding_of_injective
        fun p p' => h.injOn (mem_univ p.1) (mem_univ p'.1)
  by_cases hx0 : x ∈ Ψ '' {p | p.1 = 0}
  · obtain ⟨p, hp, rfl⟩ := hx0
    have h1 : Ψ '' {p | |p.1| ≤ r} = ∅ := image_eq_empty.2 <| eq_empty_of_forall_notMem
      fun q (hq : |q.1| ≤ r) => hx ⟨p, (abs_eq_zero.2 hp).trans_le ((abs_nonneg _).trans hq), rfl⟩
    obtain ⟨y, hy, hpy⟩ := h0 (Ψ (1, p.2)) (fun ⟨q, (hq : q.1 = 0), h2⟩ =>
      zero_ne_one (hq.symm.trans (congrArg Prod.fst (hΨ.injective h2)))) t
    have h2 : Joined p (1, p.2) := (PathConnectedSpace.joined p.1 1).prod (Joined.refl p.2)
    refine ⟨y, hy, ?_⟩
    rw [h1, compl_empty, joinedIn_univ]
    exact (h2.map hΨ.continuous).trans hpy.joined
  · have h1 : {p : ℝ × M | |p.1| ≤ r} = Icc (-r) r ×ˢ univ := by
      ext p
      simp [abs_le]
    obtain ⟨c, hc⟩ := ((h1 ▸ isCompact_Icc.prod isCompact_univ :
      IsCompact {p : ℝ × M | |p.1| ≤ r}).image hΨ.continuous).bddAbove_image
        X.isEndSystem.contMDiff.continuous.continuousOn
    obtain ⟨y, hy, hxy⟩ := h0 x hx0 (max t c)
    exact ⟨y, (le_max_left t c).trans_lt hy, joinedIn_compl_image_abs_le hΨ hx
      (fun h2 => ((le_max_right t c).trans_lt hy).not_ge (hc ⟨y, h2, rfl⟩)) hxy⟩

end FurtherProofs.PropertyP
