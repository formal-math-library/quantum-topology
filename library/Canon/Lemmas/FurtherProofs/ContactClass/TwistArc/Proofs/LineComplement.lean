/-
The middle line of a strip across an annulus does not separate.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.ConnectedOff
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.PolarStrip
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.Proofs.PageOpen

/-!
# The complement of a line across an annulus

A strip that crosses the core of an annulus once has a middle line that does not separate, since
the core joins its two sides.

## Main results

* `FurtherProofs.ContactClass.isPreconnected_sdiff_line`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {π : M → ℂ} {T : Knot.Tube L}

/-- **The middle line of a strip across an annulus does not separate.**  In a connected part `X` of
the page lies the inside of the strip `F`, which meets the core of the annulus `A` only in the
middle.  Then `X` stays connected without the middle line. -/
theorem isPreconnected_sdiff_line {o : Manifold.Orientation (𝓡 3) M}
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    {A : ℂ → M} (hA : IsTwistAnnulus o L π A) {X : Set M} (hX : IsPreconnected X)
    (hXp : X ⊆ openPage L π) (hAX : ∀ z : ℂ, ‖z‖ = 3 / 2 → A z ∈ X) {F : ℝ × ℝ → M}
    (hFc : ContinuousOn F (Icc 0 1 ×ˢ Icc (-1) 1)) (hFi : InjOn F (Icc 0 1 ×ˢ Icc (-1) 1))
    (hFs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ F (Ioo 0 1 ×ˢ Ioo (-1) 1))
    (hFd : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) F p))
    (hFX : MapsTo F (Ioo 0 1 ×ˢ Ioo (-1) 1) X) (h0 : F (0, 0) ∉ X) (h1 : F (1, 0) ∉ X)
    {e : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hmid : ∀ u : ℝ, F (1 / 2, u) = polarStrip A 0 3 e (1 / 2, u))
    (hFA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 3 / 2 → F (s, 0) = A z → s = 1 / 2) :
    IsPreconnected (X \ F '' (Icc 0 1 ×ˢ {0})) := by
  have hline : Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ⊆ Icc 0 1 ×ˢ Icc (-1) 1 :=
    prod_mono subset_rfl (by norm_num)
  have hO : IsOpen (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) := isOpen_Ioo.prod isOpen_Ioo
  have hC : IsClosed (F '' (Icc 0 1 ×ˢ {0})) :=
    ((isCompact_Icc.prod isCompact_singleton).image_of_continuousOn (hFc.mono hline)).isClosed
  obtain ⟨W, hW, hFW⟩ := exists_isOpen_image_eq o hsm hπ hO hFs hFd (hFX.mono_right hXp)
  have hbox : Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆ Icc 0 1 ×ˢ Icc (-1) 1 :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  -- the two sides of the line and the core between them
  let S : Set ℝ → Set M := fun I => F '' (Ioo 0 1 ×ˢ I)
  let R : Set M := (fun θ : ℝ => polarStrip A 0 3 1 (1 / 2, θ)) '' Ioo 0 (2 * Real.pi)
  have hS : ∀ a b : ℝ, -1 ≤ a → b ≤ 1 → IsPreconnected (S (Ioo a b)) := fun a b ha hb =>
    ((convex_Ioo (0 : ℝ) 1).prod (convex_Ioo a b)).isPreconnected.image F
      (hFc.mono (prod_mono Ioo_subset_Icc_self
        ((Ioo_subset_Ioo ha hb).trans Ioo_subset_Icc_self)))
  have hrad : ∀ θ : ℝ, 0 + 3 * ((1 / 2, θ) : ℝ × ℝ).1 ∈ Ioo (1 / 2 : ℝ) 3 := fun θ => by norm_num
  have hR : IsPreconnected R := by
    refine isPreconnected_Ioo.image _ fun θ _ => ?_
    exact ((hA.contMDiffAt_polarStrip (hrad θ)).continuousAt.comp
      (f := fun θ : ℝ => ((1 / 2, θ) : ℝ × ℝ)) (by fun_prop)).continuousWithinAt
  have hSX : ∀ a b : ℝ, -1 ≤ a → b ≤ 1 → (0 : ℝ) ∉ Ioo a b →
      S (Ioo a b) ⊆ X \ F '' (Icc 0 1 ×ˢ {0}) := by
    rintro a b ha hb h0 _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
    have hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := ⟨hp1, Ioo_subset_Ioo ha hb hp2⟩
    refine ⟨hFX hp, ?_⟩
    rintro ⟨q, hq, hqp⟩
    have h2 : q = p := hFi (hline hq) (hbox hp) hqp
    exact h0 (by rwa [← show q.2 = 0 from hq.2, h2])
  have hRX : R ⊆ X \ F '' (Icc 0 1 ×ˢ {0}) := by
    rintro _ ⟨θ, hθ, rfl⟩
    have hz : ‖((0 + 3 * (1 / 2) : ℝ) : ℂ) * Complex.exp ((1 * θ : ℝ) * Complex.I)‖ = 3 / 2 := by
      rw [norm_mul_exp (by norm_num)]
      norm_num
    refine ⟨hAX _ hz, ?_⟩
    rintro ⟨⟨s, u⟩, ⟨hs, hu⟩, hF⟩
    obtain rfl : u = 0 := hu
    obtain rfl := hFA s hs _ hz hF
    have h2 : polarStrip A 0 3 1 (1 / 2, 0) = polarStrip A 0 3 1 (1 / 2, θ) :=
      (polarStrip_congr rfl (by simp)).trans ((hmid 0).symm.trans hF)
    have h3 := hA.eq_of_polarStrip_eq (by norm_num) one_ne_zero (hrad 0) (hrad θ) (by
      rw [one_mul, zero_sub, abs_neg, abs_of_pos hθ.1]
      exact hθ.2) h2
    exact hθ.1.ne (Prod.ext_iff.1 h3).2
  refine isPreconnected_sdiff_of_sides (T := S (Ioo (-1) 0) ∪ (R ∪ S (Ioo 0 1))) hX hC hW ?_ ?_
    (union_subset (hSX _ _ le_rfl (by norm_num) (by simp)) (union_subset hRX
      (hSX _ _ (by norm_num) le_rfl (by simp)))) ?_
  · rintro _ ⟨hx, ⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
    obtain rfl : u = 0 := hu
    have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hs.1 fun h => h0 (h ▸ hx),
      lt_of_le_of_ne hs.2 fun h => h1 (h ▸ hx)⟩
    exact (hFW.le ⟨(s, 0), ⟨hs', by norm_num⟩, rfl⟩).1
  · have hπ2 := Real.two_le_pi
    refine (hS _ _ le_rfl (by norm_num)).union' ?_ (hR.union' ?_ (hS _ _ (by norm_num) le_rfl))
    · refine ⟨F (1 / 2, -(1 / 2)), ⟨_, ⟨by norm_num, by norm_num⟩, rfl⟩, Or.inl
        ⟨2 * Real.pi - e / 2, ⟨by linarith, by linarith⟩, ?_⟩⟩
      rw [hmid]
      refine congrArg (fun w => A (_ * w)) (Complex.exp_eq_exp_iff_exists_int.2 ⟨1, ?_⟩)
      push_cast
      ring
    · refine ⟨F (1 / 2, 1 / 2), ⟨e / 2, ⟨by linarith, by linarith⟩, ?_⟩,
        ⟨_, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
      rw [hmid]
      exact polarStrip_congr rfl (by ring)
  · rintro x ⟨⟨hx, hxW⟩, hxC⟩
    obtain ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩ := hFW.ge ⟨hxW, hXp hx⟩
    rcases lt_trichotomy u 0 with h | rfl | h
    · exact Or.inl ⟨_, ⟨hs, hu.1, h⟩, rfl⟩
    · exact absurd ⟨(s, 0), ⟨Ioo_subset_Icc_self hs, rfl⟩, rfl⟩ hxC
    · exact Or.inr (Or.inr ⟨_, ⟨hs, h, hu.2⟩, rfl⟩)

end FurtherProofs.ContactClass

end
