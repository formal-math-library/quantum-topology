/-
Legendrian loops at a point of a page are moved near this page while its skeleton rests.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.GeneralPosition.LoopPosition
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.LoopRays
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.MovedStrips
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.PushResting
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.SlabDisc
import Canon.Lemmas.FurtherProofs.ContactClass.Slabs.GenericSystem

/-!
# Legendrian loops near a page, the skeleton at rest

Some of the dual loops of a second open book run through the whole skeleton of a page of a first
one.  A contact isotopy that fixes them carries the other loops near this page, where they are in
general position over the disc with bands.

## Main results

* `FurtherProofs.ContactClass.IsBookPage.exists_isGenericSystem_rest`: the loops near the page.
-/

open Set Function Filter Topology ContactClass Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {w : M}
  {n n' d : ℕ} {L : Knot.Link (𝓡 3) M n} {L' : Knot.Link (𝓡 3) M n'} {T : Knot.Tube L}
  {π π' : M → ℂ} {κ : Type} {F : κ → ℝ × ℝ → M} {g : κ → ℝ → M}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  [Nonempty P] {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y] {H : ℝ → M → M} {j : P → M}
  {B : BandedPlane e Y} {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}

/-- **Dual loops are moved near a page**, and those that run through its skeleton rest. -/
theorem IsBookPage.exists_isGenericSystem_rest [Finite κ] (h : IsBookPage o π T H j B lam φ) {C : ℝ}
    (hα : IsContactForm o α) (hα' : IsSupportingOpenBook.IsAdapted o L π α)
    (hpos : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 →
      0 < α (T i p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ))])
    (hrot : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → Manifold.extDeriv (𝓡 3) α (T i p)
      ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ)),
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((0 : ℝ), Complex.I * p.2)] = 0)
    (hW : B.IsSlabChart lam α C
      {x | x ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧ -1 / 2 < (π x).im}
      (fun x => seamAngle (-Complex.I) (π x)) (pageCoord π H j φ (-Complex.I)))
    (hskel : ∀ p, φ p ∈ B.skeleton → j p ∉ T.closedTube) (hw : ∃ p, j p = w ∧ φ p = B.disc 0)
    (hg : IsDualLoops π' L' F w g) (hgα : ∀ k, IsLegendrianCurve α (g k)) {S : Set κ}
    (hS : ∀ k ∈ S, ∀ u ∈ Icc (0 : ℝ) 1, ∃ p, j p = g k u ∧ φ p ∈ B.skeleton)
    (hS' : ∀ p, φ p ∈ B.skeleton → j p = w ∨ ∃ k ∈ S, ∃ u ∈ Icc (0 : ℝ) 1, g k u = j p) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsContactIsotopy α ψ ∧ (∀ t, ψ t w = w) ∧
      (∀ k ∈ S, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, ψ t (g k u) = g k u) ∧
      (∀ k ∉ S, ∀ u ∈ Icc (0 : ℝ) 1, ψ 1 (g k u) ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧
        |seamAngle (-1) (π (ψ 1 (g k u)))| < 1 / 4) ∧
      ∃ η > 0, IsGenericSystem B lam C η (fun (k : ↥Sᶜ) u => pageCoord π H j φ (-1) (ψ 1 (g k u)))
        (fun k u => seamAngle (-1) (π (ψ 1 (g k u)))) 0 1 := by
  have hc : (0 : ℝ) ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) := by norm_num
  have hu : Complex.exp (-(0 : ℝ) * Complex.I) = 1 := by simp
  obtain ⟨N, hNW, hN, hNε, η, hη, hηN⟩ := h.exists_slab hW hc (by norm_num : (0 : ℝ) < 1 / 4)
  have hpage := fun x => (h.mem_of_mul_bookFunction_eq hc x).1
  rw [hu] at hηN hpage
  -- the slab chart with the seam `-1`
  have hW' := h.isSlabChart_turn hW hc
  have hH0 : H 0 = id := funext h.turn_zero
  rw [hH0, Manifold.pullback_id'] at hW'
  have hNW' : N ⊆ {x | x ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧
      |seamAngle (-1) (π x)| < 1 / 4} := fun x hx => by
    have h1 := notMem_binding (hNW hx).1
    have h2 := hNε x hx
    rw [sub_zero] at h2
    have h3 := Real.pi_gt_three
    have h4 := h.pageCoord_turn h1 (c := 0)
      (neg_exp_seamAngle (c := -Complex.I) (by simp) (h.isOpenBook.1 x h1).2.1)
      ⟨by linarith [(abs_lt.1 h2).1], by linarith [(abs_lt.1 h2).2]⟩
      ⟨by linarith [(abs_lt.1 h2).1], by linarith [(abs_lt.1 h2).2]⟩
    exact ⟨(hNW hx).1, by rwa [h4.1]⟩
  -- the skeleton in the page
  obtain ⟨p₀, hp₀, hp₀'⟩ := hw
  have h0 : φ p₀ ∈ B.skeleton := Or.inl ⟨0, ⟨by simp, Or.inl rfl⟩, hp₀'.symm⟩
  set A : Set M := insert w (⋃ k ∈ S, g k '' Icc 0 1)
  have hA : IsCompact A := ((toFinite S).isCompact_biUnion fun k _ =>
    isCompact_Icc.image (hg.contMDiff k).continuous).insert w
  have hAφ : ∀ x ∈ A, ∃ p, j p = x ∧ φ p ∈ B.skeleton := by
    rintro x (rfl | hx)
    · exact ⟨p₀, hp₀, h0⟩
    · obtain ⟨k, hk, u, hu, rfl⟩ := mem_iUnion₂.1 hx
      exact hS k hk u hu
  have hAπ : ∀ x ∈ A, x ∉ T.closedTube ∧ π x = -1 := fun x hx => by
    obtain ⟨p, rfl, hp⟩ := hAφ x hx
    have h1 := hskel p hp
    refine ⟨h1, (h.range_page.subset ⟨p, rfl⟩).resolve_left fun h2 => h1 ?_⟩
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 h2
    exact mem_iUnion.2 ⟨i, (t, 0), by simp, (T.core i t).trans ht⟩
  have hAq : ∀ x ∈ A, pageCoord π H j φ (-1) x ∈ B.skeleton := fun x hx => by
    obtain ⟨p, hp, hps⟩ := hAφ x hx
    rwa [h.pageCoord_eq (p := p) (by simp [seamAngle, (hAπ x hx).2, h.turn_zero, hp])]
  have hwA : w ∈ A := mem_insert w _
  have hwq : pageCoord π H j φ (-1) w = B.disc 0 := by
    rw [← hp₀']
    exact h.pageCoord_eq (by simp [seamAngle, (hAπ w hwA).2, h.turn_zero, hp₀])
  have hAb : ∀ x ∈ A, bookFunction π T x = -1 := fun x hx =>
    (bookFunction_of_notMem h.angle_tube (hAπ x hx).1).trans (hAπ x hx).2
  have hgA : ∀ k ∈ S, ∀ u ∈ Icc (0 : ℝ) 1, g k u ∈ A := fun k hk u hu =>
    Or.inr (mem_biUnion hk ⟨u, hu, rfl⟩)
  -- the push
  obtain ⟨Φ, hΦ, hΦA, hΦη⟩ := hW.exists_push_resting h.isLiouville h.isOpenBook hα hα'
    h.preservesOrientation h.angle_tube hpos hrot norm_one (fun x hx => (hpage x hx).1)
    (fun x hx => h.im_mul_dC_bookFunction (hpage x hx).1 norm_one hx) (fun x hx => (hpage x hx).2)
    hgα (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hη hA fun x hx => by
      rw [one_mul, hAb x hx]
  have hΦA : ∀ x ∈ A, ∀ t, Φ t x = x := fun x hx => hΦA.self_of_nhdsSet x hx
  have hg' := hg.mapDiffeo (Φ 1)
  rw [hΦA w hwA] at hg'
  have hgα' : ∀ k, IsLegendrianCurve α (Φ 1 ∘ g k) := fun k => (hgα k).comp (hΦ.exists_pos 1)
  have hw1 : Φ 1 w = w := hΦA w hwA 1
  have hgw : ∀ k (u : ℝ), u = 0 ∨ u = 1 → Φ 1 (g k u) = w := by
    rintro k u (rfl | rfl)
    exacts [(congrArg (Φ 1) (hg.apply_zero k)).trans hw1,
      (congrArg (Φ 1) (hg.apply_one k)).trans hw1]
  have hgA' : ∀ k ∉ S, ∀ u ∈ Ioo (0 : ℝ) 1, Φ 1 (g k u) ∉ A := fun k hk u hu hx => by
    rcases (Φ 1).injective (hΦA _ hx 1) ▸ hx with h1 | h1
    · exact hu.1.ne' (hg.eq_of_eq k k u hu 0 (by simp) (h1.trans (hg.apply_zero k).symm)).2
    · obtain ⟨k', hk', u', hu', h2⟩ := mem_iUnion₂.1 h1
      exact hk ((hg.eq_of_eq k k' u hu u' hu' h2.symm).1 ▸ hk')
  have hgN : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, Φ 1 (g k u) ∈ N := fun k u hu => hηN _ (hΦη k u hu)
  -- general position
  obtain ⟨Θ, hΘ, hΘA, hΘg⟩ := h.isLiouville.exists_isContactIsotopy_loops hW' hα hN hNW'
    (γ := fun k : ↥Sᶜ => Φ 1 ∘ g k) (fun k => hgα' k) (fun k u hu => hgN k u hu) hwq
    (fun k u hu => ⟨fun h1 => by_contra fun h2 => hgA' k k.2 u
      ⟨hu.1.lt_of_ne' fun h3 => h2 (Or.inl h3), hu.2.lt_of_ne fun h3 => h2 (Or.inr h3)⟩
      (mem_of_eq_of_mem h1 hwA), hgw k u⟩)
    (fun k u hu => IsBookPage.mfderiv_ne_smul_ray h hα hW' ⟨p₀, hp₀, hp₀'⟩
      (hNW' (hηN w (by simpa [hAb w hwA] using hη))).1 hg' hgα'
      (S := S) (fun p hp => (hS' p hp).imp_right fun ⟨k, hk, u, hu, h1⟩ => ⟨k, hk, u, hu,
        (hΦA _ (hgA k hk u hu) 1).trans h1⟩) k.2 hu) hA.isClosed (Eventually.of_forall hAq)
    fun k u hu => hgA' k k.2 u hu
  have hΨA : ∀ x ∈ A, ∀ t, Θ t (Φ t x) = x := fun x hx t =>
    (congrArg (Θ t) (hΦA x hx t)).trans (hΘA x hx t)
  have hΨ := hΦ.trans hΘ
  refine ⟨fun t => (Φ t).trans (Θ t), hΨ, hΨA w hwA, fun k hk u hu => hΨA _ (hgA k hk u hu),
    fun k hk u hu => hNW' ((hΘg ⟨k, hk⟩).2.1 u hu), exists_isGenericSystem hW' h.isLiouville hα
      (γ := fun k : ↥Sᶜ => (Φ 1).trans (Θ 1) ∘ g k) (fun k => (hgα k).comp (hΨ.exists_pos 1))
      (fun k u hu => hNW' ((hΘg k).2.1 u hu)) (fun k k' u hu v hv he => ?_)
      (fun k u hu => (hΘg k).2.2.1 u hu) fun k u hu h1 => ?_⟩
  · exact (hg.eq_or_ne_smul ((Φ 1).trans (Θ 1)) hu hv he).imp_left fun h2 =>
      ⟨Subtype.ext h2.1, h2.2⟩
  · by_cases h2 : u = 0 ∨ u = 1
    · refine Or.inr ((congrArg (fun x => pageCoord π H j φ (-1) (Θ 1 x)) (hgw k u h2)).trans ?_)
      rw [hΘA w hwA, hwq]
    · exact Or.inl ((hΘg k).2.2.2 u ⟨hu.1.lt_of_ne' fun h3 => h2 (Or.inl h3),
        hu.2.lt_of_ne fun h3 => h2 (Or.inr h3)⟩ h1)

end FurtherProofs.ContactClass
