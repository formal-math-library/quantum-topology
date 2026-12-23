/-
A circle that crosses one circle of a system once does not separate the complement of the system.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.BandDualCircle
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Plumbing
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.LensSqueeze

/-!
# The complement of a system and a circle across it

Let a closed set and a circle together not separate a surface.  A second circle that misses the
set and crosses the first one once, transversally, does not separate what is left: near the two
circles the complement of both is an annulus.

## Main results

* `FurtherProofs.ContactClass.isPreconnected_compl_union_crossing`: the complement is connected.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Function HeegaardFloer FloerAnalysis FloerTheory.AbsoluteGrading

noncomputable section

namespace FurtherProofs.ContactClass

/-- The open square near its edges is connected. -/
theorem isPreconnected_square_inter_cross {ε : ℝ} (hε : 0 < ε) :
    IsPreconnected ((Ioo 0 (2 * π) ×ˢ Ioo 0 (2 * π)) ∩ cross ε) := by
  have hπ := Real.pi_gt_three
  obtain ⟨t, ht, htε⟩ : ∃ t ∈ Ioo 0 (2 * π), |Real.sin (t / 2)| < ε := by
    refine ⟨min ε 1, ⟨lt_min hε one_pos, (min_le_right _ _).trans_lt (by linarith)⟩, ?_⟩
    have h0 : 0 < min ε 1 := lt_min hε one_pos
    refine Real.abs_sin_le_abs.trans_lt ?_
    rw [abs_of_pos (by positivity)]
    linarith [min_le_left ε 1]
  refine isPreconnected_of_forall (t, t) fun p ⟨⟨hp₁, hp₂⟩, hp⟩ => ?_
  rcases hp with hp | hp
  · refine ⟨{p.1} ×ˢ Ioo 0 (2 * π) ∪ Ioo 0 (2 * π) ×ˢ {t}, ?_, Or.inr ⟨ht, rfl⟩, Or.inl ⟨rfl, hp₂⟩,
      (isPreconnected_singleton.prod isPreconnected_Ioo).union (p.1, t) ⟨rfl, ht⟩ ⟨hp₁, rfl⟩
        (isPreconnected_Ioo.prod isPreconnected_singleton)⟩
    rintro ⟨x, y⟩ (⟨rfl, hy⟩ | ⟨hx, rfl⟩)
    exacts [⟨⟨hp₁, hy⟩, Or.inl hp⟩, ⟨⟨hx, ht⟩, Or.inr htε⟩]
  · refine ⟨Ioo 0 (2 * π) ×ˢ {p.2} ∪ {t} ×ˢ Ioo 0 (2 * π), ?_, Or.inr ⟨rfl, ht⟩, Or.inl ⟨hp₁, rfl⟩,
      (isPreconnected_Ioo.prod isPreconnected_singleton).union (t, p.2) ⟨ht, rfl⟩ ⟨rfl, hp₂⟩
        (isPreconnected_singleton.prod isPreconnected_Ioo)⟩
    rintro ⟨x, y⟩ (⟨hx, rfl⟩ | ⟨rfl, hy⟩)
    exacts [⟨⟨hx, hp₂⟩, Or.inr hp⟩, ⟨⟨ht, hy⟩, Or.inl htε⟩]

/-- **A circle across another does not separate more.**  When the closed set `A` and the circle `b`
do not separate the surface and `c` misses `A` and crosses `b` once, the three do not. -/
theorem isPreconnected_compl_union_crossing {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] {b c : Circle → S}
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b)
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hbc : (range b ∩ range c).ncard = 1)
    (htr : ∀ u v, b u = c v → (conj (velocity b u) * velocity c v).im ≠ 0)
    {A : Set S} (hA : IsClosed A) (hbA : Disjoint (range b) A) (hcA : Disjoint (range c) A)
    (hconn : IsPreconnected (A ∪ range b)ᶜ) : IsPreconnected (A ∪ (range b ∪ range c))ᶜ := by
  obtain ⟨x, hx⟩ := ncard_eq_one.1 hbc
  obtain ⟨Ψ, ε, hε, hper, hloc, hΨA, hinj, hΨb, hΨc⟩ := exists_plumbing hb hc hx htr hA hbA hcA
  have hbcl : IsClosed (range b) := (isCompact_range hb.isEmbedding.continuous).isClosed
  have hccl : IsClosed (range c) := (isCompact_range hc.isEmbedding.continuous).isClosed
  have hline : ∀ u : ℝ, (u, (0 : ℝ)) ∈ cross ε ∧ ((0 : ℝ), u) ∈ cross ε := fun u =>
    ⟨Or.inr (by simpa using hε), Or.inl (by simpa using hε)⟩
  -- the two circles are the lattice lines
  have hmb : ∀ p ∈ cross ε, Ψ p ∈ range b → ∃ n : ℤ, p.2 = n * (2 * π) := fun p hp h => by
    rw [hΨb] at h
    obtain ⟨u, hu⟩ := h
    obtain ⟨m, n, hmn⟩ := hinj _ (hline u).1 p hp hu
    exact ⟨n, by simpa using congrArg Prod.snd hmn⟩
  have hmc : ∀ p ∈ cross ε, Ψ p ∈ range c → ∃ n : ℤ, p.1 = n * (2 * π) := fun p hp h => by
    rw [hΨc] at h
    obtain ⟨u, hu⟩ := h
    obtain ⟨m, n, hmn⟩ := hinj _ (hline u).2 p hp hu
    exact ⟨m, by simpa using congrArg Prod.fst hmn⟩
  have hcross : IsOpen (cross ε) :=
    (isOpen_lt (f := fun p : ℝ × ℝ => |Real.sin (p.1 / 2)|) (by fun_prop) continuous_const).union
      (isOpen_lt (f := fun p : ℝ × ℝ => |Real.sin (p.2 / 2)|) (by fun_prop) continuous_const)
  have hopen : IsOpen (Ψ '' cross ε) :=
    Manifold.isOpen_image_of_isLocalDiffeomorphAt hcross hloc
  refine isPreconnected_of_union_isOpen (Q := Ψ '' cross ε ∩ (range b)ᶜ) hconn
    (hA.union (hbcl.union hccl)).isOpen_compl (hopen.inter hbcl.isOpen_compl) ?_ ?_
  · refine Subset.antisymm (fun y hy => ?_) (union_subset (fun y hy h => hy ?_) ?_)
    · by_cases hyc : y ∈ range c
      · rw [hΨc] at hyc
        obtain ⟨u, rfl⟩ := hyc
        exact Or.inr ⟨mem_image_of_mem _ (hline u).2, fun h => hy (Or.inr h)⟩
      · exact Or.inl fun h => h.elim (fun h => hy (Or.inl h)) fun h =>
          h.elim (fun h => hy (Or.inr h)) hyc
    · exact h.imp_right Or.inl
    · rintro _ ⟨⟨p, hp, rfl⟩, hpb⟩ h
      exact h.elim (hΨA p hp) hpb
  -- near the circles what is left is an annulus
  suffices e : (A ∪ (range b ∪ range c))ᶜ ∩ (Ψ '' cross ε ∩ (range b)ᶜ) =
      Ψ '' ((Ioo 0 (2 * π) ×ˢ Ioo 0 (2 * π)) ∩ cross ε) by
    rw [e]
    exact (isPreconnected_square_inter_cross hε).image _ fun p hp =>
      (hloc p hp.2).contMDiffAt.continuousAt.continuousWithinAt
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨hy, ⟨p, hp, rfl⟩, -⟩
    obtain ⟨m, hm⟩ := exists_turn_mem p.1
    obtain ⟨n, hn⟩ := exists_turn_mem p.2
    have hv : IsLatticeVector ((m : ℝ) * (2 * π), (n : ℝ) * (2 * π)) := ⟨m, n, rfl⟩
    rw [← hper p _ hv] at hy ⊢
    refine mem_image_of_mem _ ⟨⟨⟨lt_of_le_of_ne hm.1 fun h => hy (Or.inr (Or.inr ?_)), hm.2⟩,
      lt_of_le_of_ne hn.1 fun h => hy (Or.inr (Or.inl ?_)), hn.2⟩, (mem_cross_iff_add hv p).2 hp⟩
    · rw [hΨc]
      exact ⟨p.2 + n * (2 * π), congrArg Ψ (Prod.ext h rfl)⟩
    · rw [hΨb]
      exact ⟨p.1 + m * (2 * π), congrArg Ψ (Prod.ext rfl h)⟩
  · rintro _ ⟨p, ⟨⟨hp₁, hp₂⟩, hp⟩, rfl⟩
    have hno : ∀ {x : ℝ}, x ∈ Ioo 0 (2 * π) → ∀ n : ℤ, x ≠ n * (2 * π) := by
      rintro x ⟨h1, h2⟩ n rfl
      have h0 : (0 : ℝ) < n := by nlinarith [Real.two_pi_pos]
      have h1 : (n : ℝ) < 1 := by nlinarith [Real.two_pi_pos]
      norm_cast at h0 h1
      omega
    have hb' : Ψ p ∉ range b := fun h => (hmb p hp h).elim fun n => hno hp₂ n
    refine ⟨fun h => ?_, mem_image_of_mem _ hp, hb'⟩
    rcases h with h | h | h
    exacts [hΨA p hp h, hb' h, (hmc p hp h).elim fun n => hno hp₁ n]

end FurtherProofs.ContactClass

end
