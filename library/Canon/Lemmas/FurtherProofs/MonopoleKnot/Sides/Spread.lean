/-
Maps of the auxiliary surface on a closure that is glued by the identity on a part of the surface.
-/
import Canon.Lemmas.GaugeAnalysis.Closure.Loop
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Turn
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Maps of the auxiliary surface on a closure

If a closure is glued by the identity on a part `Q` of the auxiliary surface, then it contains the
product of `Q` with a circle.  So a map of the surface that is `1` off a compact part of `Q` is a
map of the closure, which does not depend on the circle.

## Main definitions

* `MonopoleKnot.Sides.spread`: the map of the closure.

## Main results

* `MonopoleKnot.Sides.exists_chart`: charts about the points over `Q`.
* `MonopoleKnot.Sides.contMDiff_spread`: the map is smooth.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff Real
open Sutured (SuturedManifold)
open Complex (exp I)
open GaugeAnalysis.Closure

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

attribute [local instance] Sutured.boundaryCharts Sutured.isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {g : ℕ} {d : Discs g γ.numAnnuli} {K : BoundaryCollar M}
  {B : Bulk K γ d} {E : EndSurface γ 1 γ.rPlus d} {E' : EndSurface γ (-1) γ.rMinus d}
  {h : E.S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.S} {Q C : Set (Surface.standard g)} {f : Surface.standard g → ℂ}

variable (S : Seam B E E' h)

/-- The map `f` over the part `Q` of the surface, and `1` elsewhere. -/
def spread (Q : Set (Surface.standard g)) (f : Surface.standard g → ℂ) : S.Y → ℂ :=
  extend (fun w : Q ×ˢ Icc (0 : ℝ) π => S.cap w) (fun w => f w.1.1) fun _ => 1

variable (hQ : ∀ q ∈ Q, h (E.kB q) = E'.kB q) (hb : Q ⊆ d.body)

include hQ in
/-- A point over `Q` is on the seam or in the product piece. -/
theorem cap_cases {q : Surface.standard g} (hq : q ∈ Q) {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    S.cap (q, θ) = S.jS (0, E.kB q) ∨ θ ∈ Ioo 0 π := by
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hθ with rfl | rfl | h
  · exact Or.inl (S.cap_zero q)
  · exact Or.inl (by rw [S.cap_pi, ← hQ q hq, h.symm_apply_apply])
  · exact Or.inr h

include hQ hb in
/-- The points over `Q` are in the band and in the product piece. -/
theorem cap_mem_outer {q : Surface.standard g} (hq : q ∈ Q) {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    S.cap (q, θ) ∈ outer S := by
  rcases cap_cases S hQ hq hθ with h1 | h1
  · exact Or.inl ⟨_, mem_bandOpens.2 (by simp [Real.pi_pos]), h1.symm⟩
  · exact Or.inr ⟨_, ⟨d.body_subset_punctured (hb hq), h1⟩, (S.cap_of_mem h1).symm⟩

include hQ hb in
/-- Points of the closure over `Q` are over one point of the surface. -/
theorem eq_of_cap_eq {q q' : Surface.standard g} (hq : q ∈ Q) (hq' : q' ∈ Q) {θ θ' : ℝ}
    (hθ : θ ∈ Icc 0 π) (hθ' : θ' ∈ Icc 0 π) (e : S.cap (q, θ) = S.cap (q', θ')) : q = q' := by
  have hp := d.body_subset_punctured (hb hq)
  have hp' := d.body_subset_punctured (hb hq')
  rcases cap_cases S hQ hq hθ with h1 | h1 <;> rcases cap_cases S hQ hq' hθ' with h2 | h2
  · exact E.injOn_kB hp hp' (S.jS_zero_injective (h1.symm.trans (e.trans h2)))
  · exact absurd (h1.symm.trans (e.trans (S.cap_of_mem h2))) (S.jS_zero_ne _ _)
  · exact absurd (h2.symm.trans (e.symm.trans (S.cap_of_mem h1))) (S.jS_zero_ne _ _)
  · exact (Prod.mk.inj (B.injOn_jB ⟨hp, h1⟩ ⟨hp', h2⟩ (S.isOpenEmbedding_jW.injective
      ((S.cap_of_mem h1).symm.trans (e.trans (S.cap_of_mem h2)))))).1

include hQ hb in
/-- The value at a point over `Q`. -/
theorem spread_cap {q : Surface.standard g} (hq : q ∈ Q) {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    spread S Q f (S.cap (q, θ)) = f q :=
  FactorsThrough.extend_apply (f := fun w : Q ×ˢ Icc (0 : ℝ) π => S.cap w)
    (fun a b e => congrArg f (eq_of_cap_eq S hQ hb a.2.1 b.2.1 a.2.2 b.2.2 e)) _ ⟨(q, θ), hq, hθ⟩

/-- The value at the other points. -/
theorem spread_of_notMem {y : S.Y} (hy : y ∉ S.cap '' (Q ×ˢ Icc 0 π)) : spread S Q f y = 1 :=
  extend_apply' _ _ _ fun ⟨w, e⟩ => hy ⟨w, w.2, e⟩

/-- The values have norm one. -/
theorem norm_spread (hf : ∀ q, ‖f q‖ = 1) (y : S.Y) : ‖spread S Q f y‖ = 1 := by
  rw [spread, extend]
  split_ifs
  exacts [hf _, norm_one]

include hQ hb in
/-- Charts about the points over `Q`. -/
theorem exists_chart (hQo : IsOpen Q) {q : Surface.standard g} (hq : q ∈ Q) {θ : ℝ}
    (hθ : θ ∈ Icc 0 π) : ∃ (φ : Surface.standard g × ℝ → S.Y) (τ : ℝ),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ φ (q, τ) ∧ φ (q, τ) = S.cap (q, θ) ∧
        ∀ᶠ w in 𝓝 (q, τ), (w.1 ∈ Q ∧ ∃ t ∈ Icc 0 π, S.cap (w.1, t) = φ w) ∧
          turn S (φ w) = exp ((-2 * w.2 : ℝ) * I) := by
  have hp : ∀ {q}, q ∈ Q → q ∈ d.punctured := fun hq => d.body_subset_punctured (hb hq)
  rcases cap_cases S hQ hq hθ with h1 | h1
  · refine ⟨fun w => S.jS (-w.2, E.kB w.1), 0, ?_, by simp only [h1, neg_zero], ?_⟩
    · refine ((Diffeomorph.prodComm (𝓡 2) 𝓘(ℝ, ℝ) _ ℝ ∞).isLocalDiffeomorph (q, (0 : ℝ))).comp _ _
        ((((ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toDiffeomorph.isLocalDiffeomorph 0).prodMap
          (E.isLocalDiffeomorphAt_kB q (hp hq))).comp _ _ (S.isLocalDiffeomorphAt_jS _ ?_))
      exact mem_bandOpens.2 (by simp [Real.pi_pos])
    · filter_upwards [(hQo.prod isOpen_Ioo).mem_nhds
        (show (q, (0 : ℝ)) ∈ Q ×ˢ Ioo (-(π / 2)) (π / 2) from
          ⟨hq, neg_lt_zero.2 (div_pos Real.pi_pos zero_lt_two), div_pos Real.pi_pos zero_lt_two⟩)]
              with w hw
      refine ⟨⟨hw.1, _, Ico_subset_Icc_self (toIcoMod_mem_Ico' Real.pi_pos w.2),
        S.cap_toIcoMod_of_abs_lt (hQ _ hw.1) (hp hw.1) (abs_lt.2 hw.2)⟩, ?_⟩
      rw [turn_jS S (mem_bandOpens.2 ⟨neg_lt_neg hw.2.2, neg_lt.2 hw.2.1⟩)]
      congr 3
      ring
  · refine ⟨fun w => S.jW (B.jB w), θ, (B.isLocalDiffeomorphAt_jB _ ⟨hp hq, h1⟩).comp _ _
      (S.isLocalDiffeomorph_jW _), (S.cap_of_mem h1).symm, ?_⟩
    filter_upwards [(hQo.prod isOpen_Ioo).mem_nhds (show (q, θ) ∈ Q ×ˢ Ioo 0 π from ⟨hq, h1⟩)]
      with w hw
    exact ⟨⟨hw.1, w.2, Ioo_subset_Icc_self hw.2, S.cap_of_mem hw.2⟩, turn_jB S ⟨hp hw.1, hw.2⟩⟩

variable (hC : IsCompact C) (hCQ : C ⊆ Q) (hf : ∀ q ∉ C, f q = 1)

include hQ hb hC hCQ hf in
/-- Away from the points over `C` the map is `1`. -/
theorem eventually_spread_eq_one {y : S.Y} (hy : y ∉ S.cap '' (C ×ˢ Icc 0 π)) :
    ∀ᶠ z in 𝓝 y, spread S Q f z = 1 := by
  have h1 : IsClosed (S.cap '' (C ×ˢ Icc 0 π)) :=
    ((hC.prod isCompact_Icc).image_of_continuousOn (S.continuousOn_cap.mono
      (prod_mono_left fun q hq => d.body_subset_punctured (hb (hCQ hq))))).isClosed
  filter_upwards [h1.isOpen_compl.mem_nhds hy] with z hz
  by_cases h2 : z ∈ S.cap '' (Q ×ˢ Icc 0 π)
  · obtain ⟨⟨q, θ⟩, ⟨hq, hθ⟩, rfl⟩ := h2
    rw [spread_cap S hQ hb hq hθ]
    exact hf q fun h3 => hz ⟨_, ⟨h3, hθ⟩, rfl⟩
  · exact spread_of_notMem S h2

include hQ hb hC hCQ hf in
/-- The map is smooth. -/
theorem contMDiff_spread (hQo : IsOpen Q) (hfs : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (spread S Q f) := fun y => by
  by_cases hy : y ∈ S.cap '' (C ×ˢ Icc 0 π)
  · obtain ⟨⟨q, θ⟩, ⟨hq, hθ⟩, rfl⟩ := hy
    obtain ⟨φ, τ, hφ, h1, h2⟩ := exists_chart S hQ hb hQo (hCQ hq) hθ
    rw [← h1]
    refine hφ.contMDiffAt_comp_iff.1 ((hfs.comp contMDiff_fst _).congr_of_eventuallyEq ?_)
    filter_upwards [h2] with w hw
    obtain ⟨⟨hwq, t, ht, e⟩, -⟩ := hw
    rw [comp_apply, ← e, spread_cap S hQ hb hwq ht]
    rfl
  · exact (contMDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq
      (eventually_spread_eq_one S hQ hb hC hCQ hf hy)

end FurtherProofs.MonopoleKnot.Sides
