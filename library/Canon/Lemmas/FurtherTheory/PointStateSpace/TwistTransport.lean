/-
A ribbon twist transported into a gluing along the bicollar of the seam.
-/
import Canon.Lemmas.CGP.GluingExists.Seam
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.ImplantTransport
import Canon.Lemmas.Manifold.Orientation.SupportedDiffeomorph
import Canon.Lemmas.FurtherTheory.PointStateSpace.RibbonTwist

/-!
# A twist at a turnback

Let two bordisms be glued along a surface, let a closed part `L` of the first one meet a flat
rectangle over an interval of the surface in an isolated piece, and let a part `K` of the second
one run straight into the collar over that interval.  Then `K` and `K` twisted by a full turn
below the interval are interchangeable: a diffeomorphism of the glued manifold which preserves
orientation carries the union of `L` and `K` onto the union of `L` and the twisted `K`.

## Main results

* `FurtherTheory.exists_diffeomorph_image_union_eq`: this statement.
-/

open scoped Manifold ContDiff Topology
open BordismB Set Function

noncomputable section

namespace FurtherTheory

open RibbonTwist

variable {A S C : ClosedOrientedManifold 2} {W₁ : BordismB A S} {W₂ : BordismB S C}
  {X : BordismB A C} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- The coordinates of a gluing near a chart of the seam: the height and the chart. -/
def seamCoords (j₁ : W₁.carrier → X.carrier) (j₂ : W₂.carrier → X.carrier)
    (χ : ℝ × ℝ → S.carrier) (q : ℝ × ℝ × ℝ) : X.carrier :=
  bicollar W₁ W₂ j₁ j₂ (q.1, χ q.2)

/-- The coordinates near the seam are injective. -/
theorem injective_seamCoords (h : IsGluing W₁ W₂ X j₁ j₂) {χ : ℝ × ℝ → S.carrier}
    (hχ : Injective χ) : Injective (seamCoords j₁ j₂ χ) := fun q q' hq => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj (h.injective_bicollar hq)
  exact Prod.ext h1 (hχ h2)

/-- The coordinates near the seam are a local diffeomorphism. -/
theorem isLocalDiffeomorph_seamCoords (h : IsGluing W₁ W₂ X j₁ j₂) {χ : ℝ × ℝ → S.carrier}
    (hχ : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ χ) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (seamCoords j₁ j₂ χ) := by
  have hi : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (id : ℝ → ℝ) :=
    (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
  have hp := hi.prodMap hχ
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact fun q => (hp q).comp (K := 𝓡∂ (2 + 1)) (P := X.carrier) (h.isLocalDiffeomorph_bicollar _)

/-- The rectangle of depth `δ` over the segment `[-r₀, r₀]` of a chart. -/
def seamRectangle (W : BordismB A S) (χ : ℝ × ℝ → S.carrier) (r₀ δ : ℝ) : Set W.carrier :=
  (fun q : ℝ × ℝ => W.outCollar (Manifold.halfLineMk q.1, χ (q.2, 0))) ''
    (Icc 0 δ ×ˢ Icc (-r₀) r₀)

/-- A closed set which is isolated in the rectangle meets a thin box around the rectangle in the
rectangle alone. -/
theorem exists_margin {χ : ℝ × ℝ → S.carrier}
    (hχ : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ χ) {r₀ δ : ℝ} (hr : 0 ≤ r₀)
    (hδ : 0 ≤ δ)
    {L : Set W₁.carrier} (hL : IsCompact L) {U : Set W₁.carrier} (hU : IsOpen U)
    (hLU : L ∩ U = L ∩ seamRectangle W₁ χ r₀ δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℝ × ℝ × ℝ, q.1 ≤ 0 → -δ - ε < q.1 → |q.2.1| < r₀ + ε → |q.2.2| < ε →
      W₁.outCollar (Manifold.halfLineMk (-q.1), χ q.2) ∈ L →
      W₁.outCollar (Manifold.halfLineMk (-q.1), χ q.2) ∈ seamRectangle W₁ χ r₀ δ := by
  set Ψ : ℝ × ℝ × ℝ → W₁.carrier :=
    fun q => W₁.outCollar (Manifold.halfLineMk (-q.1), χ q.2)
  have hΨ : Continuous Ψ :=
    W₁.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
      ((Manifold.continuous_halfLineMk.comp continuous_fst.neg).prodMk
        (hχ.contMDiff.continuous.comp continuous_snd))
  have hO : IsOpen (Ψ ⁻¹' (L \ U)ᶜ) := (hL.diff hU).isClosed.isOpen_compl.preimage hΨ
  have hR : Icc (-δ) 0 ×ˢ (Icc (-r₀) r₀ ×ˢ {(0 : ℝ)}) ⊆ Ψ ⁻¹' (L \ U)ᶜ := by
    rintro ⟨s, x, y⟩ ⟨hs, hx, rfl⟩ ⟨hmem, hnU⟩
    exact hnU (hLU.symm.subset ⟨hmem, (-s, x), ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, hx⟩,
      rfl⟩).2
  obtain ⟨ε, hε, hth⟩ :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)).exists_thickening_subset_open
      hO hR
  refine ⟨ε, hε, fun q h0 h1 hx hy hmem => (hLU.subset ⟨hmem, ?_⟩).2⟩
  by_contra hnU
  refine hth (Metric.mem_thickening_iff.2 ⟨(max q.1 (-δ), max (-r₀) (min q.2.1 r₀), 0), ?_, ?_⟩)
    ⟨hmem, hnU⟩
  · exact ⟨⟨le_max_right _ _, max_le h0 (by linarith)⟩,
      ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩, rfl⟩
  · obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, Real.dist_eq, Real.dist_eq,
      Real.dist_eq]
    refine ⟨abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩, by simpa using hy⟩
    · rcases max_cases q.1 (-δ) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
    · linarith [le_max_left q.1 (-δ)]
    · have h' : max (-r₀) (min q.2.1 r₀) < q.2.1 + ε :=
        max_lt (by linarith) (lt_of_le_of_lt (min_le_left _ _) (by linarith))
      linarith
    · have h' : q.2.1 - ε < max (-r₀) (min q.2.1 r₀) :=
        lt_max_of_lt_right (lt_min (by linarith) (by linarith))
      linarith

/-- **A twist at a turnback.**  A closed part `L` of the first piece of a gluing which meets the
rectangle over the segment in an isolated piece does not feel a full twist of straight strands
`K` of the second piece below the segment: an orientation-preserving diffeomorphism of the glued
manifold carries the union with `K` onto the union with the twisted strands. -/
theorem exists_diffeomorph_image_union_eq (h : IsGluing W₁ W₂ X j₁ j₂)
    {χ : ℝ × ℝ → S.carrier} (hχi : Injective χ)
    (hχ : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ χ) {r₀ δ : ℝ} (hr : 0 < r₀) (hr1 : r₀ < 1)
    (hδ : 0 ≤ δ) {L : Set W₁.carrier} (hL : IsCompact L) {U : Set W₁.carrier} (hU : IsOpen U)
    (hLU : L ∩ U = L ∩ seamRectangle W₁ χ r₀ δ) {K : Set W₂.carrier} (Γ : W₂.carrier → W₂.carrier)
    (hK : ∀ h ∈ Icc (0 : ℝ) (1 / 128), ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
      W₂.inCollar (Manifold.halfLineMk h, χ (x, y)) ∈ K → y = 0 ∧ |x| ≤ r₀)
    (hΓ : ∀ h ∈ Icc (0 : ℝ) (1 / 128), ∀ x : ℝ, |x| ≤ r₀ →
      Γ (W₂.inCollar (Manifold.halfLineMk h, χ (x, 0))) =
        W₂.inCollar (Manifold.halfLineMk h,
          χ (x * Real.cos (2 * Real.pi * turn h), -(x * Real.sin (2 * Real.pi * turn h)))))
    (hΓ' : ∀ k ∈ K, (∀ h ∈ Icc (0 : ℝ) (1 / 128), ∀ x : ℝ, |x| ≤ r₀ →
      k ≠ W₂.inCollar (Manifold.halfLineMk h, χ (x, 0))) → Γ k = k) :
    ∃ g : X.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X.carrier,
      X.orientation.Preserves X.orientation g ∧
        g '' (j₁ '' L ∪ j₂ '' K) = j₁ '' L ∪ j₂ '' (Γ '' K) := by
  obtain ⟨ε, hε, hmargin⟩ := exists_margin hχ hr.le hδ hL hU hLU
  set m : ℝ := min ε (1 - r₀) / 2 with hmdef
  have hm : 0 < m := half_pos (lt_min hε (by linarith))
  have hm1 : 2 * m ≤ ε := by have := min_le_left ε (1 - r₀); linarith
  have hm2 : 2 * m ≤ 1 - r₀ := by have := min_le_right ε (1 - r₀); linarith
  set ν : ℝ := (r₀ + m) / r₀ with hνdef
  have hν : 1 < ν := by rw [hνdef, one_lt_div hr]; linarith
  have hνr₀ : ν * r₀ = r₀ + m := div_mul_cancel₀ _ hr.ne'
  let T : Shape :=
    { α := r₀, β := min r₀ (m / ν), δ := δ, η := m, ν := ν, α_pos := hr,
      β_pos := lt_min hr (div_pos hm (by linarith)), δ_nonneg := hδ, η_pos := hm,
      one_lt_ν := hν }
  obtain ⟨Θ, hΘoff, hΘfix, hΘturn⟩ := exists_diffeomorph T
  set Φ := seamCoords j₁ j₂ χ with hΦ
  have hΦi : Injective Φ := injective_seamCoords h hχi
  have hΦd := isLocalDiffeomorph_seamCoords h hχ
  obtain ⟨g, hg, hgoff⟩ :=
    Manifold.exists_diffeomorph_comp_eq hΦi hΦd T.isCompact_box Θ hΘoff
  have hbox : ∀ {x}, x ∉ Φ '' T.box → g x = x := fun {x} hx => by
    by_cases hr : x ∈ range Φ
    · obtain ⟨q, rfl⟩ := hr
      rw [hg, hΘoff q fun hq => hx ⟨q, hq, rfl⟩]
    · exact hgoff x hr
  have hw1 : ∀ s, T.width s * ν ≤ 1 := fun s => by
    have h0 := Real.smoothTransition.nonneg (256 * s)
    have h1 := Real.smoothTransition.le_one (256 * s)
    have hb : T.β ≤ r₀ := min_le_left _ _
    have hw : T.width s ≤ r₀ := by
      show T.β + (r₀ - T.β) * _ ≤ r₀
      nlinarith
    nlinarith
  have hw0 : ∀ s ≤ (0 : ℝ), T.width s * ν ≤ m := fun s hs => by
    have hw : T.width s = T.β := by
      rw [Shape.width, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]
    have hb : T.β ≤ m / ν := min_le_right _ _
    rw [hw]
    exact (le_div_iff₀ (by linarith)).1 hb
  -- the points of the first piece are fixed
  have hfix : ∀ w ∈ L, g (j₁ w) = j₁ w := by
    intro w hw
    by_cases hwb : j₁ w ∈ Φ '' T.box
    swap
    · exact hbox hwb
    obtain ⟨⟨s, x, y⟩, ⟨⟨hs1, hs2⟩, hx, hy⟩, hq⟩ := hwb
    have hs : s ≤ 0 := (h.bicollar_mem_range_left_iff (s, χ (x, y))).1 ⟨w, hq.symm⟩
    have hwe : W₁.outCollar (Manifold.halfLineMk (-s), χ (x, y)) = w :=
      h.injective_left ((bicollar_of_nonpos hs _).symm.trans hq)
    change -δ - m ≤ s at hs1
    change x ∈ Icc (-(ν * r₀)) (ν * r₀) at hx
    change |y| ≤ ν * T.width s at hy
    rw [hνr₀] at hx
    have hmem := hmargin (s, x, y) hs (by linarith)
      (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (by linarith [hw0 s hs, mul_comm ν (T.width s)]) (by rw [hwe]; exact hw)
    obtain ⟨⟨u, x'⟩, ⟨hu, hx'⟩, he⟩ := hmem
    obtain ⟨h1, h2⟩ := Prod.mk.inj (W₁.injective_outCollar he)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hχi h2)
    have h3 := congrArg Manifold.halfLineCoord h1
    rw [Manifold.halfLineCoord_mk_of_nonneg hu.1,
      Manifold.halfLineCoord_mk_of_nonneg (by linarith)] at h3
    rw [← hq, hg, hΘfix s x' (by linarith [hu.2, h3]) hs (abs_le.2 hx')]
  -- the points of the second piece are twisted
  have hturn : ∀ k ∈ K, g (j₂ k) = j₂ (Γ k) := by
    intro k hk
    by_cases hin : ∃ s ∈ Icc (0 : ℝ) (1 / 128), ∃ x : ℝ, |x| ≤ r₀ ∧
        k = W₂.inCollar (Manifold.halfLineMk s, χ (x, 0))
    · obtain ⟨s, hs, x, hx, rfl⟩ := hin
      rw [hΓ s hs x hx, ← h.bicollar_of_nonneg hs.1, ← h.bicollar_of_nonneg hs.1]
      exact (hg (s, x, 0)).trans (congrArg Φ (hΘturn s x hs.1 hx))
    · have hne : ∀ s ∈ Icc (0 : ℝ) (1 / 128), ∀ x : ℝ, |x| ≤ r₀ →
          k ≠ W₂.inCollar (Manifold.halfLineMk s, χ (x, 0)) := fun s hs x hx he =>
        hin ⟨s, hs, x, hx, he⟩
      rw [hΓ' k hk hne]
      refine hbox ?_
      rintro ⟨⟨s, x, y⟩, ⟨⟨-, hs2⟩, hx, hy⟩, hq⟩
      have hs : 0 ≤ s := (h.bicollar_mem_range_right_iff (s, χ (x, y))).1 ⟨k, hq.symm⟩
      have hke : W₂.inCollar (Manifold.halfLineMk s, χ (x, y)) = k :=
        h.injective_right ((h.bicollar_of_nonneg hs _).symm.trans hq)
      change x ∈ Icc (-(ν * r₀)) (ν * r₀) at hx
      change |y| ≤ ν * T.width s at hy
      rw [hνr₀] at hx
      obtain ⟨rfl, hxr₀⟩ := hK s ⟨hs, hs2⟩ x y (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        (hy.trans (by rw [mul_comm]; exact hw1 s)) (hke ▸ hk)
      exact hne s ⟨hs, hs2⟩ x hxr₀ hke.symm
  refine ⟨g, ?_, ?_⟩
  · have hc : IsClosed (Φ '' T.box) :=
      (T.isCompact_box.image hΦd.contMDiff.continuous).isClosed
    have hout : ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ∉ T.box := fun hq => by
      have h1 : (1 : ℝ) ≤ 1 / 128 := hq.1.2
      linarith
    exact X.orientation.preserves_diffeomorph_of_eq_off (by simp) g
      (isPreconnected_range hΦd.contMDiff.continuous) hc (image_subset_range _ _)
      (fun x hx => hbox hx) (x₀ := Φ (1, 0, 0)) ⟨_, rfl⟩ (fun ⟨q, hq, he⟩ => hout (hΦi he ▸ hq))
  · rw [image_union, image_image, image_image, image_image]
    exact congrArg₂ (· ∪ ·) (image_congr hfix) (image_congr hturn)

end FurtherTheory
