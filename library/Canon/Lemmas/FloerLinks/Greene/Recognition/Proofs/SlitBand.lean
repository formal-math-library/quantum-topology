/-
A cut body in the coordinates of a band of its surface, slit along a fibre.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.CylinderCut
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.SeamLiftExists
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# The cut cylinder over a slit band

Let a body be cut along curves of its surface into a ball, and let a band of the surface cross one
of the curves in a fibre and avoid the others.  Slit along that fibre the band is a disc with two
ends identified.  It lifts to the sphere of the ball, which becomes a cylinder over it.

## Main results

* `FloerLinks.Greene.exists_isCylinderCut_of_band`: the cylinder.
-/

open Set Metric Topology BorderedFloer.Gluing
open scoped Real unitInterval

noncomputable section

namespace FloerLinks.Greene

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The rectangle of one period of the band. -/
abbrev BandRect : Set (ℝ × ℝ) := Icc (0 : ℝ) (2 * π) ×ˢ Icc (-1 : ℝ) 1

/-- Some homeomorphism of the plane carries the disc onto the rectangle and its rim to the
boundary of the rectangle. -/
theorem exists_homeomorph_bandRect :
    ∃ h : E2 ≃ₜ ℝ × ℝ, (∀ x, h x ∈ BandRect ↔ x ∈ closedBall 0 1) ∧
      ∀ x, h x ∈ frontier BandRect ↔ x ∈ sphere 0 1 := by
  let L : E2 ≃L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  let s : Set E2 := L.toHomeomorph ⁻¹' BandRect
  have hs : IsCompact s :=
    L.toHomeomorph.isCompact_preimage.2 (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨h, -, hc, hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (s := s) (((convex_Icc _ _).prod (convex_Icc _ _)).linear_preimage L.toLinearMap)
    (by
      rw [← L.toHomeomorph.preimage_interior, interior_prod_eq, interior_Icc, interior_Icc]
      exact (Nonempty.prod (nonempty_Ioo.2 Real.two_pi_pos)
        (nonempty_Ioo.2 (by norm_num))).preimage L.toHomeomorph.surjective)
    hs.isBounded
  rw [hs.isClosed.closure_eq] at hc
  refine ⟨h.symm.trans L.toHomeomorph, fun x => ?_, fun x => ?_⟩
  · rw [← hc, h.image_eq_preimage_symm]
    rfl
  · rw [← hf, h.image_eq_preimage_symm, ← L.toHomeomorph.preimage_frontier]
    rfl

/-- Two parameters in one period that differ by periods are equal or are the two ends. -/
theorem eq_or_ends_of_sub_eq {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) (2 * π)) (ht : t ∈ Icc (0 : ℝ) (2 * π))
    {m : ℤ} (h : s - t = m * (2 * π)) :
    s = t ∨ ∃ b : Bool, s = (if b then 2 * π else 0) ∧ t = if !b then 2 * π else 0 := by
  have h1 : -1 ≤ (m : ℝ) := by nlinarith [hs.1, ht.2, Real.two_pi_pos]
  have h2 : (m : ℝ) ≤ 1 := by nlinarith [hs.2, ht.1, Real.two_pi_pos]
  have h1' : -1 ≤ m := by exact_mod_cast h1
  have h2' : m ≤ 1 := by exact_mod_cast h2
  interval_cases m <;> push_cast at h
  · exact Or.inr ⟨false, by simp; linarith [hs.1, ht.2], by simp; linarith [hs.1, ht.2]⟩
  · exact Or.inl (by simpa [sub_eq_zero] using h)
  · exact Or.inr ⟨true, by simp; linarith [hs.2, ht.1], by simp; linarith [hs.2, ht.1]⟩

variable {Y K : Type*} [TopologicalSpace Y] [T2Space Y] [Finite K] {H F : Set Y}
  {c : K ⊕ Unit → Set Y} {a : ℝ → ℝ → Y} {G : E3 → Y} {δ : (K ⊕ Unit) × Bool → E2 → E3}

/-- **The cut cylinder over a slit band.** -/
theorem exists_isCylinderCut_of_band (hG : IsBallCut H F c G δ)
    (hac : Continuous fun p : ℝ × ℝ => a p.1 p.2) (haper : ∀ t x, a (t + 2 * π) x = a t x)
    (hainj : ∀ {s t x y}, a s x = a t y → x = y ∧ ∃ m : ℤ, s - t = m * (2 * π))
    (haF : ∀ t x, a t x ∈ F)
    (hopen : ∀ t x : ℝ, |x| < 1 →
      (fun p : ℝ × ℝ => a p.1 p.2) '' (univ ×ˢ Icc (-1) 1) ∈ 𝓝[F] a t x)
    (hmiss : ∀ k t x, |x| ≤ 1 → a t x ∉ c (.inl k))
    (hcross : ∀ t x : ℝ, |x| ≤ 1 → (a t x ∈ c (.inr ()) ↔ ∃ m : ℤ, t = m * (2 * π))) :
    ∃ (χ : closedBall (0 : E2) 1 ≃ₜ BandRect) (κ : E2 → Y) (edge : Unit × Bool → ℝ → E2)
      (Γ : Canon.planeDisc × I → Y)
      (P : (K ⊕ Unit) × Bool → closedBall (0 : E2) 1 → Canon.planeDisc × I)
      (β : Unit × Bool → Bool) (ω' : Unit → unitSquare ≃ₜ closedBall (0 : E2) 1),
      (∀ z : closedBall (0 : E2) 1, κ z = a (χ z).1.1 (χ z).1.2) ∧
      (∀ z : closedBall (0 : E2) 1, ‖(z : E2)‖ = 1 ↔
        (χ z).1.1 = 0 ∨ (χ z).1.1 = 2 * π ∨ |(χ z).1.2| = 1) ∧
      (∀ (b : Bool) (u : ℝ) (r : BandRect), u ∈ Icc (0 : ℝ) 1 →
        (r : ℝ × ℝ) = (if b then 2 * π else 0, 2 * u - 1) → edge ((), b) u = χ.symm r) ∧
      IsCylinderCut H F c κ edge Γ P β ω' := by
  obtain ⟨h, hR, hRf⟩ := exists_homeomorph_bandRect
  set χ : closedBall (0 : E2) 1 ≃ₜ BandRect := h.subtype fun x => (hR x).symm
  set κ : E2 → Y := fun x => a (h x).1 (h x).2
  set edge : Unit × Bool → ℝ → E2 := fun p u =>
    h.symm (if p.2 then 2 * π else 0, 2 * u - 1)
  have hv : ∀ u ∈ Icc (0 : ℝ) 1, 2 * u - 1 ∈ Icc (-1 : ℝ) 1 := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hedge : ∀ p u, h (edge p u) = (if p.2 then 2 * π else 0, 2 * u - 1) := fun p u =>
    h.apply_symm_apply _
  have hκ : IsSeamDisc κ edge :=
    { continuousOn_map := (hac.comp h.continuous).continuousOn
      continuousOn_edge := fun p => (h.symm.continuous.comp (by fun_prop)).continuousOn
      mapsTo_edge := fun p u hu => by
        rw [← hRf, hedge, frontier_prod_eq, frontier_Icc Real.two_pi_pos.le]
        refine Or.inr ⟨?_, subset_closure (hv u hu)⟩
        cases p.2 <;> simp
      edge_injective := fun {p q u v} _ _ he' => by
        have h' := congrArg h he'
        simp only [hedge, Prod.mk.injEq] at h'
        refine ⟨Prod.ext rfl ?_, by linarith [h'.2]⟩
        have h1 := h'.1
        revert h1
        cases p.2 <;> cases q.2 <;> simp [Real.pi_ne_zero]
      apply_edge := fun s u _ => by
        simp [κ, hedge, ← haper 0]
      eq_or_of_apply_eq := fun {x y} hx hy hxy => by
        have hxm := (hR x).2 hx
        have hym := (hR y).2 hy
        obtain ⟨h2, m, hm⟩ := hainj hxy
        rcases eq_or_ends_of_sub_eq hxm.1 hym.1 hm with h1 | ⟨b, hb, hb'⟩
        · exact Or.inl (h.injective (Prod.ext h1 h2))
        · refine Or.inr ⟨(), b, ((h x).2 + 1) / 2,
            ⟨by linarith [hxm.2.1], by linarith [hxm.2.2]⟩, h.injective ?_, h.injective ?_⟩
          · rw [hedge]
            exact Prod.ext hb (by ring)
          · rw [hedge]
            exact Prod.ext hb' (by rw [← h2]; ring) }
  have hmem : ∀ p, ∀ u ∈ Icc (0 : ℝ) 1, κ (edge p u) ∈ c (.inr p.1) := fun p u hu => by
    change a _ _ ∈ _
    rw [hedge]
    refine (hcross _ _ (abs_le.2 (hv u hu))).2 ⟨if p.2 then 1 else 0, ?_⟩
    cases p.2 <;> simp
  have hex : ∀ x ∈ closedBall (0 : E2) 1, ∀ i, κ x ∈ c i →
      ∃ p : Unit × Bool, i = .inr p.1 ∧ ∃ u ∈ Icc (0 : ℝ) 1, x = edge p u := by
    intro x hx i hi
    have hxm := (hR x).2 hx
    rcases i with i | i
    · exact absurd hi (hmiss i _ _ (abs_le.2 hxm.2))
    · obtain ⟨m, hm⟩ := (hcross _ _ (abs_le.2 hxm.2)).1 hi
      have hb : ∃ b : Bool, (h x).1 = if b then 2 * π else 0 := by
        rcases eq_or_ends_of_sub_eq hxm.1 (left_mem_Icc.2 Real.two_pi_pos.le)
          (m := m) (by linarith) with h1 | ⟨b, hb, -⟩
        exacts [⟨false, h1⟩, ⟨b, hb⟩]
      obtain ⟨b, hb⟩ := hb
      refine ⟨((), b), rfl, ((h x).2 + 1) / 2,
        ⟨by linarith [hxm.2.1], by linarith [hxm.2.2]⟩, h.injective ?_⟩
      rw [hedge]
      exact Prod.ext hb (by ring)
  have hnhds : ∀ s, ∀ u ∈ Ioo (0 : ℝ) 1,
      κ '' closedBall 0 1 ∈ 𝓝[F] κ (edge (s, true) u) := by
    intro s u hu
    refine Filter.mem_of_superset (hopen _ _ ?_) ?_
    · rw [hedge]
      exact abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · rintro _ ⟨⟨t, v⟩, ⟨-, hv⟩, rfl⟩
      have hper : Function.Periodic (fun t => a t v) (2 * π) := fun t => haper t v
      obtain ⟨t', ht', hta⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos t
      refine ⟨h.symm (t', v), (hR _).1 ?_, ?_⟩
      · rw [h.apply_symm_apply]
        exact ⟨Ico_subset_Icc_self ht', hv⟩
      · simp [κ, hta]
  obtain ⟨l, hl⟩ := hκ.exists_isSeamLift hG (fun x _ => haF _ _) hmem hex hnhds
  obtain ⟨Γ, P, β, ω', hcyl⟩ := hl.exists_isCylinderCut hκ hG
  refine ⟨χ, κ, edge, Γ, P, β, ω', fun z => rfl, fun z => ?_, fun b u r _ hr => by
    change h.symm _ = h.symm _
    rw [hr], hcyl⟩
  have hz := (hR z).2 z.2
  rw [← mem_sphere_zero_iff_norm, ← hRf, frontier_prod_eq, frontier_Icc Real.two_pi_pos.le,
    frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1), closure_Icc, closure_Icc]
  have : (χ z).1 = h z := rfl
  simp only [this, mem_union, mem_prod, mem_insert_iff, mem_singleton_iff, abs_eq zero_le_one]
  have h1 := hz.1
  have h2 := hz.2
  tauto

end FloerLinks.Greene

end
