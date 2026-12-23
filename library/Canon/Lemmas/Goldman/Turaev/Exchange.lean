/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Goldman.Diagram.Exchange
import Canon.Lemmas.Goldman.Turaev.Switch

/-!
# Exchanging two oriented curves

Of two curves of a diagram let the first be above the second at all their common points in a
framed oriented link `L` and below it at all of them in `L'`.  In the framed HOMFLYPT skein
`L - L'` is `z` times a sum over the common points, and an additive function that takes on links
the product of the values of the projected components sends this sum to the signed sum of the
values of the products of the two loops at the common points.

## Main results

* `Goldman.IsDiagram.exists_oriented_exchange`: the difference of the two links.
-/

open Set Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Goldman

open Skein Homfly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold J ∞ F]
  {γ : Fin 2 → ℝ → F} {R : Type*} [CommRing R] {a' z δ : R} {o : Manifold.Orientation J F}

/-- **Exchanging two oriented curves.**  The difference of the link with the first curve above at
all common points and the link with it below is `z` times an element whose value is the signed
sum of the values of the products of the two loops. -/
theorem IsDiagram.exists_oriented_exchange (h : IsDiagram J γ) (hE : finrank ℝ E = 2) (N : ℕ)
    (Ψ : FramedSkein (thickenedOrientation o) a' z δ →+ LoopAlgebra F)
    (hΨ : ∀ (m : ℕ) (b : Fin m → ℝ × ℝ → F × ℝ) (hb : IsBandFamily (J.prod 𝓘(ℝ, ℝ)) b),
      Ψ (FramedSkein.mk (thickenedOrientation o) a' z δ b hb) = projectedClasses N hb)
    {V : ℝ × ℝ → LoopAlgebra F}
    (hV : ∀ p : ℝ × ℝ, ∀ heq : γ 0 p.1 = γ 1 p.2, V p =
      (if 0 < crossSign o (γ 0 p.1) (pathVelocity J (γ 0) p.1) (pathVelocity J (γ 1) p.2)
        then (1 : ℤ) else -1) •
        loopValue N (freeClassOf ((h.curveLoop 0 p.1 rfl).trans (h.curveLoop 1 p.2 heq.symm))))
    {g g' : Fin 2 → ℝ → ℝ} (hg : IsHeights γ g) (hg' : IsHeights γ g')
    (habove : ∀ t t', γ 0 t = γ 1 t' → g 1 t' < g 0 t)
    (hbelow : ∀ t t', γ 0 t = γ 1 t' → g' 0 t < g' 1 t')
    (hself : ∀ i t t', γ i t = γ i t' → ¬ SameParam i t i t' → g i t < g i t' → g' i t < g' i t')
    {r r' : ℝ} (hr : IsGap γ g r) (hr' : IsGap γ g' r') :
    ∃ c : FramedSkein (thickenedOrientation o) a' z δ,
      FramedSkein.mk (thickenedOrientation o) a' z δ _
            (isBandFamily_liftBands h hg.contDiff hg.periodic hr) -
          FramedSkein.mk (thickenedOrientation o) a' z δ _
            (isBandFamily_liftBands h hg'.contDiff hg'.periodic hr') = z • c ∧
      Ψ c = ∑ p ∈ h.mixedPoints, V p := by
  classical
  have h01 : ∀ {s s' : ℝ}, ¬ SameParam (0 : Fin 2) s 1 s' := fun hs => by
    simpa using congrArg Fin.val hs.1
  have hper : ∀ {g : Fin 2 → ℝ → ℝ}, IsHeights γ g → ∀ i s, g i (Int.fract s) = g i s := by
    intro g hg i s
    rw [← Int.self_sub_floor]
    simpa using (hg.periodic i).sub_int_mul_eq (x := s) ⌊s⌋
  -- heights ordered as `g` outside a set `T` of common points
  suffices key : ∀ T ⊆ h.mixedPoints, ∀ (f : Fin 2 → ℝ → ℝ) (hf : IsHeights γ f),
      (∀ p ∈ h.mixedPoints, (p ∈ T → f 0 p.1 < f 1 p.2) ∧ (p ∉ T → f 1 p.2 < f 0 p.1)) →
      (∀ i t t', γ i t = γ i t' → ¬ SameParam i t i t' → g i t < g i t' → f i t < f i t') →
      ∀ (ρ : ℝ) (hρ : IsGap γ f ρ), ∃ c : FramedSkein (thickenedOrientation o) a' z δ,
        FramedSkein.mk (thickenedOrientation o) a' z δ _
              (isBandFamily_liftBands h hg.contDiff hg.periodic hr) -
            FramedSkein.mk (thickenedOrientation o) a' z δ _
              (isBandFamily_liftBands h hf.contDiff hf.periodic hρ) = z • c ∧
        Ψ c = ∑ p ∈ T, V p by
    exact key h.mixedPoints Finset.Subset.rfl g' hg'
      (fun p hp => ⟨fun _ => hbelow _ _ (h.mem_mixedPoints.1 hp).2, fun hn => absurd hp hn⟩)
      hself r' hr'
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ f hf hord hselff ρ hρ
    refine ⟨0, ?_, by simp⟩
    have hsame : SameOrder γ g f := by
      intro i t j t' heq hne hlt
      fin_cases i <;> fin_cases j
      · exact hselff 0 t t' heq hne hlt
      · exact absurd hlt (habove t t' heq).not_gt
      · have := (hord _ (h.fract_mem_mixedPoints heq.symm)).2 (Finset.notMem_empty _)
        rwa [hper hf, hper hf] at this
      · exact hselff 1 t t' heq hne hlt
    obtain ⟨B, h1, h2, h3, h4⟩ := exists_liftFamily h hg hf hr hρ hsame
    have hiso : OrientedLinkClass.mk _ (isBandFamily_liftBands h hg.contDiff hg.periodic hr) =
        OrientedLinkClass.mk _ (isBandFamily_liftBands h hf.contDiff hf.periodic hρ) :=
      Quotient.sound (Relation.EqvGen.rel _ _ ⟨B, Equiv.refl _, fun _ => 1, h1, h2,
        fun _ => abs_one, h3, fun i s t => by simp [h4]⟩)
    rw [smul_zero, sub_eq_zero]
    exact FramedSkein.mk_congr _ a' z δ hiso
  | insert p T hpT ih =>
    intro hsub f hf hord hselff ρ hρ
    have hpS : p ∈ h.mixedPoints := hsub (Finset.mem_insert_self p T)
    obtain ⟨-, hpe⟩ := h.mem_mixedPoints.1 hpS
    obtain ⟨a₀, ha₀, hchart⟩ := h.exists_crossingChart o hE hpe h01
    obtain ⟨Γ, hΓ⟩ := hchart a₀ ha₀ le_rfl
    set σ := crossSign o (γ 0 p.1) (pathVelocity J (γ 0) p.1) (pathVelocity J (γ 1) p.2) with hσ
    set f' := crossHeights (crossWindows (0 : Fin 2) p.1 1 p.2 σ a₀) f 1 with hf'def
    have hf' : IsHeights γ f' := hΓ.isHeights_cross h hf one_ne_zero
    have hp' : f' 1 p.2 < f' 0 p.1 := by
      rcases hΓ.crossHeights_meeting h f 1 hpe h01 with ⟨-, -, hn, -⟩ | ⟨-, -, e1, e2⟩ |
        ⟨hs, -⟩
      · exact absurd (SameParam.refl 0 p.1) hn
      · rw [hf'def, e1, e2]; norm_num
      · exact absurd hs.symm h01
    have hkeep : ∀ i t j t', γ i t = γ j t' → ¬ SameParam i t j t' → ¬ SameParam 0 p.1 i t →
        ¬ SameParam 1 p.2 i t → f' i t = f i t ∧ f' j t' = f j t' := by
      intro i t j t' heq hne hn hn'
      rcases hΓ.crossHeights_meeting h f 1 heq hne with ⟨e1, e2, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩
      · exact ⟨e1, e2⟩
      · exact absurd hs hn
      · exact absurd hs hn'
    obtain ⟨ρ', hρ'⟩ := hf'.exists_isGap h
    obtain ⟨c, hc, hcv⟩ := ih (fun q hq => hsub (Finset.mem_insert_of_mem hq)) f' hf'
      (fun q hq => by
        rcases eq_or_ne q p with rfl | hqp
        · exact ⟨fun hqT => absurd hqT hpT, fun _ => hp'⟩
        · obtain ⟨e1, e2⟩ := hkeep 0 q.1 1 q.2 (h.mem_mixedPoints.1 hq).2 h01
            (fun hs => hqp (h.mixedPoints_ext hpS hq (Or.inl hs)).symm) (fun hs => h01 hs.symm)
          rw [e1, e2]
          exact ⟨fun hqT => (hord q hq).1 (Finset.mem_insert_of_mem hqT),
            fun hqT => (hord q hq).2 (by simp [hqT, hqp])⟩)
      (fun i t t' heq hne hlt => by
        rcases hΓ.crossHeights_meeting h f 1 heq hne with ⟨e1, e2, -⟩ | ⟨hs, hs', -⟩ | ⟨hs, hs', -⟩
        · rw [hf'def, e1, e2]
          exact hselff i t t' heq hne hlt
        · exact absurd (hs.1.trans hs'.1.symm) (by decide)
        · exact absurd (hs.1.trans hs'.1.symm) (by decide))
      ρ' hρ'
    obtain ⟨m, bz, hz, hdiff, hval⟩ := hΓ.exists_oriented_switch a' z δ h Fin.zero_ne_one hpe hf'
      hf hp' ((hord p hpS).1 (Finset.mem_insert_self p T))
      (fun i t j t' heq hne hn hn' hlt => by
        obtain ⟨e1, e2⟩ := hkeep i t j t' heq hne hn hn'
        rwa [e1, e2] at hlt) hρ' hρ
    refine ⟨(if 0 < σ then (1 : ℤ) else -1) • FramedSkein.mk (thickenedOrientation o) a' z δ bz hz +
      c, ?_, ?_⟩
    · rw [smul_add, smul_comm, ← hdiff, ← hc]
      abel
    · rw [map_add, map_zsmul, hΨ, hval, hcv, Finset.sum_insert hpT, hV p hpe, hσ]

end Goldman
