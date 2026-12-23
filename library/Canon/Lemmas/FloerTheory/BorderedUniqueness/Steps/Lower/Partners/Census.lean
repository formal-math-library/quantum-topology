/-
The census of a band sum and the change across its band.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Partners.Strands

/-!
# The census of a band sum

The slid circle passes the row of height `δ / 2` of the rectangle at two times.  The window
between them holds the part on the side of the copy.  A function that is constant off closed sets
that meet the row only on the slid circle changes from the left end of the row to the right one
by the change of its jumps at these times.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.IsBandSum.exists_census`: times, census and change.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.HS
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

/-- An angle has a representative in any turn. -/
theorem exists_angle_in_turn (a t : ℝ) :
    ∃ t' ∈ Ico a (a + 2 * π), Circle.exp t' = Circle.exp t := by
  obtain ⟨t', ht', he⟩ :=
    (show Periodic Circle.exp (2 * π) from Circle.periodic_exp).exists_mem_Ico Real.two_pi_pos t a
  exact ⟨t', ht', he.symm⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {K B : Set S} {G : Fin d → ℝ × ℝ → S} {s j : Fin d} {ψ : ℝ × ℝ → S} {u₀ w₀ δ ε η : ℝ}
  {c : Fin d → Circle → S}

/-- **The census of a band sum.**  Two times of the slid circle on the row of height `δ / 2`, off
which it is on the old side or on the side of the copy: their window counts the copy and not the
cores, and across the row the change is that of the jumps at the times. -/
theorem IsBandSum.exists_census (hc : IsBandSum G s j ψ u₀ w₀ ε η c)
    (h : IsBandPath G B s j ψ u₀ w₀ δ) (hG : Isotopy.IsBandFamily K G)
    (hcf : IsCurveFamily c) (hε : ε ≤ δ / 4) (hη : η ≤ δ) :
    ∃ θ₁ θ₂ : ℝ,
      (∀ θ ∈ ({θ₁, θ₂} : Set ℝ), ∃ x, |x| ≤ ε ∧ c s (Circle.exp θ) = ψ (x, δ / 2)) ∧
      (∀ t u, c s (Circle.exp t) = G s (u, 0) → windowCount θ₁ θ₂ t = 0) ∧
      (∀ t u, c s (Circle.exp t) = G j (u, η) → windowCount θ₁ θ₂ t = 1) ∧
      ∀ C C' : Set S, IsClosed C → IsClosed C' → C ⊆ range (c s) ∪ C' →
        (∀ x, |x| ≤ δ / 2 → ψ (x, δ / 2) ∉ C') →
        ∀ f : S → ℤ, (∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, f v = f u) →
        ∀ m k : ℤ, HasJump f (c s) θ₂ m → HasJump f (c s) θ₁ k →
          f (ψ (δ / 2, δ / 2)) - f (ψ (-(δ / 2), δ / 2)) = m - k := by
  have : T2Space S := RiemannSurface.toT2Space
  obtain ⟨g, hgc, -, -, hg, hgd, hr⟩ := hc.range_slid
  obtain ⟨hε0, hη0⟩ := hc.pos
  have hδ := h.pos
  have hδ' := h.lt
  set y₀ := δ / 2 with hy₀
  have hy₀η : y₀ ≤ 1 - η := by linarith
  have hmid : y₀ ∈ Icc 0 (1 - η) := ⟨by linarith, hy₀η⟩
  set g₀ := g y₀ with hg₀
  obtain ⟨hg0, hgε⟩ : 0 < g₀ ∧ g₀ ≤ ε := hg _ hmid
  -- the two closed halves
  set core := (fun u => G s (u, 0)) '' Icc (u₀ + ε) (u₀ + 2 * π - ε) with hcore
  set copy := (fun u => G j (u, η)) '' Icc (w₀ + ε) (w₀ + 2 * π - ε) with hcopy
  set str : Set ℝ → Set S := fun I =>
    (fun y => ψ (g y, y)) '' I ∪ (fun y => ψ (-g y, y)) '' I with hstr
  set Lo := core ∪ str (Icc 0 y₀) with hLo
  set Hi := copy ∪ str (Icc y₀ (1 - η)) with hHi
  have hrange : range (c s) = Lo ∪ Hi := by
    have hsplit : Icc 0 (1 - η) = Icc 0 y₀ ∪ Icc y₀ (1 - η) :=
      (Icc_union_Icc_eq_Icc (by linarith) hy₀η).symm
    rw [hr, hLo, hHi, hsplit, image_union, image_union]
    simp only [hstr]
    ac_rfl
  have hRect : ∀ y ∈ Icc 0 (1 - η), ∀ x, |x| ≤ g y →
      ((x, y) : ℝ × ℝ) ∈ Icc (-δ) δ ×ˢ Icc (0 : ℝ) 1 := fun y hy x hx =>
    ⟨abs_le.1 (hx.trans ((hg y hy).2.trans (by linarith))), hy.1, hy.2.trans (by linarith)⟩
  have hstrc : ∀ I : Set ℝ, IsCompact I → I ⊆ Icc 0 (1 - η) → IsClosed (str I) := by
    intro I hI hsub
    refine IsClosed.union ?_ ?_
    all_goals
      refine (hI.image_of_continuousOn fun y hy => ?_).isClosed
      refine ContinuousAt.comp_continuousWithinAt (g := ψ)
        (h.continuousAt (hRect y (hsub hy) _ (by simp [abs_of_pos (hg y (hsub hy)).1]))) ?_
    · exact ((hgc y (hsub hy)).mono hsub).prodMk continuousWithinAt_id
    · exact (((hgc y (hsub hy)).mono hsub).neg).prodMk continuousWithinAt_id
  have hband : ∀ k t, Continuous fun u => G k (u, t) := fun k t =>
    (hG.isBand k).contMDiff.continuous.comp (by fun_prop)
  have hLoc : IsClosed Lo := ((isCompact_Icc.image (hband s 0)).isClosed).union
    (hstrc _ isCompact_Icc (Icc_subset_Icc le_rfl hy₀η))
  have hHic : IsClosed Hi := ((isCompact_Icc.image (hband j η)).isClosed).union
    (hstrc _ isCompact_Icc (Icc_subset_Icc (by linarith) le_rfl))
  set P : Set S := {ψ (g₀, y₀), ψ (-g₀, y₀)} with hP
  have hstrx : ∀ {I : Set ℝ} {z : S}, z ∈ str I →
      ∃ y ∈ I, ∃ x, |x| = |g y| ∧ z = ψ (x, y) := by
    rintro I z (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    exacts [⟨y, hy, _, rfl, rfl⟩, ⟨y, hy, _, abs_neg _, rfl⟩]
  have hηδ : |η| ≤ δ := by rwa [abs_of_pos hη0]
  have hjs : ∀ u v : ℝ, G s (u, 0) ≠ G j (v, η) := fun u v he =>
    h.ne (hG.eq_of_apply_eq s j _ _ (by simp)
      (show |((v, η) : ℝ × ℝ).2| < 1 by dsimp only; linarith) he)
  have hnotHi : ∀ u, G s (u, 0) ∉ Hi := by
    rintro u (⟨v, -, he⟩ | hs')
    · exact hjs u v he.symm
    · obtain ⟨y, hy, x, hx, he⟩ := hstrx hs'
      have hy' : y ∈ Icc 0 (1 - η) := ⟨by linarith [hy.1], hy.2⟩
      rw [abs_of_pos (hg y hy').1] at hx
      exact h.apply_ne_core hG (abs_le.2 (hRect y hy' x hx.le).1)
        ⟨by linarith [hy.1], by linarith [hy.2]⟩ s u he.symm
  have hnotLo : ∀ u, G j (u, η) ∉ Lo := by
    rintro u (⟨v, -, he⟩ | hs')
    · exact hjs v u he
    · obtain ⟨y, hy, x, hx, he⟩ := hstrx hs'
      have hy' : y ∈ Icc 0 (1 - η) := ⟨hy.1, hy.2.trans hy₀η⟩
      rw [abs_of_pos (hg y hy').1] at hx
      have hR := hRect y hy' x hx.le
      rcases h.band_of_apply_eq hG (abs_le.2 hR.1) hR.2 (p := (u, η)) hηδ he.symm with
        ⟨-, hk, -⟩ | ⟨hy3, -⟩
      · exact h.ne hk.symm
      · linarith [hy.2]
  have hinter : ∀ z ∈ Lo, z ∈ Hi → z ∈ P := by
    rintro z (⟨u, -, rfl⟩ | hl) hh
    · exact absurd hh (hnotHi u)
    rcases hh with ⟨u, -, rfl⟩ | hh
    · exact absurd (Or.inr hl) (hnotLo u)
    obtain ⟨y, hy, x, hx, rfl⟩ := hstrx hl
    obtain ⟨y', hy', x', hx', he⟩ := hstrx hh
    have hy1 : y ∈ Icc 0 (1 - η) := ⟨hy.1, hy.2.trans hy₀η⟩
    have hy2 : y' ∈ Icc 0 (1 - η) := ⟨by linarith [hy'.1], hy'.2⟩
    rw [abs_of_pos (hg y hy1).1] at hx
    rw [abs_of_pos (hg y' hy2).1] at hx'
    obtain ⟨-, rfl⟩ := Prod.mk.injEq .. ▸
      h.injOn (hRect y hy1 x hx.le) (hRect y' hy2 x' hx'.le) he
    obtain rfl : y = y₀ := le_antisymm hy.2 hy'.1
    rcases eq_or_eq_neg_of_abs_eq hx with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  -- the angles
  have hP' : P ⊆ range (c s) := by
    rw [hrange]
    rintro z (rfl | rfl)
    · exact Or.inl (Or.inr (Or.inl ⟨y₀, ⟨by linarith, le_rfl⟩, rfl⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨y₀, ⟨by linarith, le_rfl⟩, rfl⟩))
  have hang : ∀ z ∈ range (c s), ∃ t, c s (Circle.exp t) = z := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    exact ⟨t, rfl⟩
  have hcoreMem : G s (u₀ + π, 0) ∈ Lo :=
    Or.inl ⟨_, ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩, rfl⟩
  have hcopyMem : G j (w₀ + π, η) ∈ Hi :=
    Or.inl ⟨_, ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩, rfl⟩
  obtain ⟨a₀, ha₀⟩ := hang _ (hrange.symm ▸ Or.inl hcoreMem : G s (u₀ + π, 0) ∈ range (c s))
  have hPcore : ∀ z ∈ P, z ≠ G s (u₀ + π, 0) := by
    rintro z (rfl | rfl) <;>
      exact h.apply_ne_core hG (by simp only [abs_neg, abs_of_pos hg0]; linarith)
        ⟨by linarith, by linarith⟩ s _
  have hturn : ∀ z ∈ P, ∃ t ∈ Ioo a₀ (a₀ + 2 * π), c s (Circle.exp t) = z := by
    intro z hz
    obtain ⟨t, ht⟩ := hang z (hP' hz)
    obtain ⟨t', ht', he⟩ := exists_angle_in_turn a₀ t
    refine ⟨t', ⟨ht'.1.lt_of_ne fun e => hPcore z hz ?_, ht'.2⟩, by rw [he, ht]⟩
    rw [← ht, ← he, ← e, ha₀]
  obtain ⟨α, hα, hαP⟩ := hturn (ψ (g₀, y₀)) (Or.inl rfl)
  obtain ⟨β, hβ, hβP⟩ := hturn (ψ (-g₀, y₀)) (Or.inr rfl)
  have hne : α ≠ β := fun e => by
    have := h.injOn (hRect y₀ hmid g₀ (abs_of_pos hg0).le)
      (hRect y₀ hmid (-g₀) (by rw [abs_neg]; exact (abs_of_pos hg0).le))
      (hαP.symm.trans ((congrArg (fun t => c s (Circle.exp t)) e).trans hβP))
    linarith [congrArg Prod.fst this]
  set θ₁ := min α β
  set θ₂ := max α β
  have h12 : θ₁ < θ₂ := min_lt_max.2 hne
  have h1 : a₀ < θ₁ := lt_min hα.1 hβ.1
  have h2 : θ₂ < a₀ + 2 * π := max_lt hα.2 hβ.2
  -- off the two times the circle is on one side
  have honly : ∀ t ∈ Ioo θ₁ (θ₁ + 2 * π), t ≠ θ₂ → c s (Circle.exp t) ∉ P := by
    intro t ht hne2 hz
    have key : ∀ t' ∈ Ico θ₁ (θ₁ + 2 * π), c s (Circle.exp t) = c s (Circle.exp t') → t = t' := by
      intro t' ht' he
      obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 (hcf.injective s he)
      have h1 : (i : ℝ) * (2 * π) < (1 : ℤ) * (2 * π) := by push_cast; linarith [ht.2, ht'.1]
      have h2 : ((-1 : ℤ) : ℝ) * (2 * π) < (i : ℝ) * (2 * π) := by
        push_cast; linarith [ht.1, ht'.2]
      have h1' := Int.cast_lt.1 (lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le)
      have h2' := Int.cast_lt.1 (lt_of_mul_lt_mul_right h2 Real.two_pi_pos.le)
      obtain rfl : i = 0 := by omega
      simpa using hi
    have hab : ∀ t' ∈ ({α, β} : Set ℝ), t' = θ₁ ∨ t' = θ₂ := by
      rintro t' ((e : t' = α) | (e : t' = β)) <;> rcases le_total α β with hle | hle <;>
        simp [θ₁, θ₂, e, hle]
    have hmem : θ₁ ∈ Ico θ₁ (θ₁ + 2 * π) ∧ θ₂ ∈ Ico θ₁ (θ₁ + 2 * π) :=
      ⟨⟨le_rfl, by linarith [Real.two_pi_pos]⟩, h12.le, by linarith⟩
    obtain ⟨t', ht', he⟩ : ∃ t' ∈ ({α, β} : Set ℝ), c s (Circle.exp t) = c s (Circle.exp t') := by
      rcases hz with e | e
      exacts [⟨α, Or.inl rfl, e.trans hαP.symm⟩, ⟨β, Or.inr rfl, e.trans hβP.symm⟩]
    rcases hab t' ht' with rfl | rfl
    · exact ht.1.ne' (key _ hmem.1 he)
    · exact hne2 (key _ hmem.2 he)
  have hcont : Continuous fun t => c s (Circle.exp t) := (hcf.contMDiff s).continuous
  have hside : ∀ I : Set ℝ, IsPreconnected I → I ⊆ Ioo θ₁ (θ₁ + 2 * π) → θ₂ ∉ I →
      (∀ t ∈ I, c s (Circle.exp t) ∈ Lo ∧ c s (Circle.exp t) ∉ Hi) ∨
        ∀ t ∈ I, c s (Circle.exp t) ∈ Hi ∧ c s (Circle.exp t) ∉ Lo := by
    intro I hI hsub h2I
    have hcov : ∀ t, c s (Circle.exp t) ∈ Lo ∨ c s (Circle.exp t) ∈ Hi := fun t =>
      (hrange ▸ mem_range_self (f := c s) _ : c s (Circle.exp t) ∈ Lo ∪ Hi)
    have hdis : ∀ t ∈ I, ¬(c s (Circle.exp t) ∈ Lo ∧ c s (Circle.exp t) ∈ Hi) := fun t ht hb =>
      honly t (hsub ht) (fun e => h2I (e ▸ ht)) (hinter _ hb.1 hb.2)
    rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hI) _ _ (hLoc.preimage hcont)
        (hHic.preimage hcont) (fun t _ => hcov t)
        (eq_empty_iff_forall_notMem.2 fun t ht => hdis t ht.1 ht.2) with hl | hh
    · exact Or.inl fun t ht => ⟨hl ht, fun hb => hdis t ht ⟨hl ht, hb⟩⟩
    · exact Or.inr fun t ht => ⟨hh ht, fun hb => hdis t ht ⟨hb, hh ht⟩⟩
  have hlow : ∀ t ∈ Ioo θ₂ (θ₁ + 2 * π), c s (Circle.exp t) ∈ Lo ∧ c s (Circle.exp t) ∉ Hi := by
    refine (hside _ isPreconnected_Ioo (Ioo_subset_Ioo h12.le le_rfl) fun h' =>
      lt_irrefl _ h'.1).resolve_right fun hh => ?_
    have := hh (a₀ + 2 * π) ⟨h2, by linarith⟩
    rw [Circle.periodic_exp, ha₀] at this
    exact this.2 hcoreMem
  have hhigh : ∀ t ∈ Ioo θ₁ θ₂, c s (Circle.exp t) ∈ Hi ∧ c s (Circle.exp t) ∉ Lo := by
    refine (hside _ isPreconnected_Ioo (Ioo_subset_Ioo le_rfl (by linarith)) fun h' =>
      lt_irrefl _ h'.2).resolve_left fun hl => ?_
    obtain ⟨t, ht⟩ := hang _ (hrange.symm ▸ Or.inr hcopyMem : G j (w₀ + π, η) ∈ range (c s))
    obtain ⟨t', ht', he⟩ := exists_angle_in_turn θ₁ t
    have hv : c s (Circle.exp t') = G j (w₀ + π, η) := by rw [he, ht]
    have hcm := hnotLo (w₀ + π)
    rw [← hv] at hcm
    rcases lt_trichotomy t' θ₂ with hlt | rfl | hgt
    · rcases ht'.1.lt_or_eq with h' | rfl
      · exact hcm (hl t' ⟨h', hlt⟩).1
      · refine hcm ?_
        rcases min_choice α β with e | e <;> rw [show θ₁ = min α β from rfl, e]
        · rw [hαP]; exact Or.inr (Or.inl ⟨y₀, ⟨by linarith, le_rfl⟩, rfl⟩)
        · rw [hβP]; exact Or.inr (Or.inr ⟨y₀, ⟨by linarith, le_rfl⟩, rfl⟩)
    · refine hcm ?_
      rcases max_choice α β with e | e <;> rw [show θ₂ = max α β from rfl, e]
      · rw [hαP]; exact Or.inr (Or.inl ⟨y₀, ⟨by linarith, le_rfl⟩, rfl⟩)
      · rw [hβP]; exact Or.inr (Or.inr ⟨y₀, ⟨by linarith, le_rfl⟩, rfl⟩)
    · exact hcm (hlow t' ⟨hgt, ht'.2⟩).1
  have htimes : ∀ θ ∈ ({θ₁, θ₂} : Set ℝ),
      ∃ x, (x = g₀ ∨ x = -g₀) ∧ c s (Circle.exp θ) = ψ (x, y₀) := by
    rintro θ ((hθ : θ = θ₁) | (hθ : θ = θ₂)) <;> rw [hθ]
    · rcases min_choice α β with e | e <;> rw [show θ₁ = min α β from rfl, e]
      exacts [⟨g₀, Or.inl rfl, hαP⟩, ⟨-g₀, Or.inr rfl, hβP⟩]
    · rcases max_choice α β with e | e <;> rw [show θ₂ = max α β from rfl, e]
      exacts [⟨g₀, Or.inl rfl, hαP⟩, ⟨-g₀, Or.inr rfl, hβP⟩]
  have hxabs : ∀ {x : ℝ}, x = g₀ ∨ x = -g₀ → |x| = g₀ := by
    rintro x (rfl | rfl) <;> simp [abs_of_pos hg0]
  refine ⟨θ₁, θ₂, fun θ hθ => ?_, fun t u he => ?_, fun t u he => ?_, ?_⟩
  · obtain ⟨x, hx, he⟩ := htimes θ hθ
    exact ⟨x, (hxabs hx).le.trans hgε, he⟩
  · obtain ⟨t', ht', hex⟩ := exists_angle_in_turn θ₁ t
    rw [← windowCount_eq_of_exp_eq hex]
    rw [← hex] at he
    refine windowCount_eq_zero h12.le ⟨le_of_not_gt fun hlt => ?_, ht'.2⟩
    rcases ht'.1.lt_or_eq with h' | rfl
    · exact hnotHi u (he ▸ (hhigh t' ⟨h', hlt⟩).1)
    · obtain ⟨x, hx, e⟩ := htimes θ₁ (Or.inl rfl)
      exact h.apply_ne_core hG (by rw [hxabs hx]; linarith) ⟨by linarith, by linarith⟩ s u
        (e.symm.trans he)
  · obtain ⟨t', ht', hex⟩ := exists_angle_in_turn θ₁ t
    rw [← windowCount_eq_of_exp_eq hex]
    rw [← hex] at he
    refine windowCount_eq_one (by linarith) ⟨ht'.1, lt_of_not_ge fun hge => ?_⟩
    rcases hge.lt_or_eq with h' | rfl
    · exact hnotLo u (he ▸ (hlow t' ⟨h', ht'.2⟩).1)
    · obtain ⟨x, hx, e⟩ := htimes θ₂ (Or.inr rfl)
      rcases h.band_of_apply_eq hG (x := x) (y := y₀) (by rw [hxabs hx]; linarith)
        ⟨by linarith, by linarith⟩ (p := (u, η)) hηδ (e.symm.trans he) with
        ⟨-, hk, -⟩ | ⟨hy3, -⟩
      · exact h.ne hk.symm
      · linarith
  -- the change across the row
  intro C C' hC hC' hCC' hrow f hf m k hm hk
  have hψG : ∀ x, |x| ≤ δ → ψ (x, y₀) = G s (u₀ + x, y₀) := fun x hx =>
    h.apply_start x y₀ hx (by rw [abs_of_pos (half_pos hδ)]; linarith)
  have hoff : ∀ x, |x| ≤ δ / 2 → |x| ≠ g₀ → ψ (x, y₀) ∉ C := by
    intro x hx hxg hmem
    rcases hCC' hmem with hs' | hs'
    · rcases hc.eq_or_eq_neg h hG (by linarith) hη hg hr (by linarith)
        ⟨half_pos hδ, by linarith⟩ hs' with e | e <;> exact hxg (hxabs (by tauto))
    · exact hrow x hx hs'
  set r := g₀ / 2 with hrdef
  have cross : ∀ θ ∈ ({θ₁, θ₂} : Set ℝ), ∀ x, (x = g₀ ∨ x = -g₀) →
      c s (Circle.exp θ) = ψ (x, y₀) → ∀ l, HasJump f (c s) θ l →
      (θ = θ₁ → f (ψ (x + r, y₀)) - f (ψ (x - r, y₀)) = -l) ∧
        (θ = θ₂ → f (ψ (x + r, y₀)) - f (ψ (x - r, y₀)) = l) := by
    intro θ hθ x hx hcx l hl
    obtain ⟨q, v, hq, hqθ, hv, hev⟩ := hc.exists_strandCoordinates h hG hcf hε hη hg hgd hr hx hcx
    have hY : HasDerivAt (fun t => (q t).2) v.2 θ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt θ hq
    have hHiY : ∀ᶠ t in 𝓝 θ, c s (Circle.exp t) ∈ Hi → (q θ).2 ≤ (q t).2 := by
      filter_upwards [hev] with t ⟨ht, hx1, hy1⟩ hmem
      have hy1' : |(q t).2| ≤ δ := by rw [abs_of_pos hy1.1]; exact hy1.2
      have hψt : ψ ((q t).1 - u₀, (q t).2) = c s (Circle.exp t) := by
        rw [h.apply_start _ _ hx1 hy1', add_sub_cancel, ht]
      rcases hmem with ⟨u, -, he⟩ | hs'
      · exact absurd (hG.eq_of_apply_eq j s (u, η) (q t)
          (show |η| < 1 by linarith) (by linarith) (he.trans ht)) (fun e => h.ne e.symm)
      · obtain ⟨y, hy, x', hx', he⟩ := hstrx hs'
        have hy' : y ∈ Icc 0 (1 - η) := ⟨by linarith [hy.1], hy.2⟩
        rw [abs_of_pos (hg y hy').1] at hx'
        have e := congrArg Prod.snd (h.injOn (mk_mem_prod (abs_le.1 hx1)
          ⟨hy1.1.le, by linarith [hy1.2]⟩) (hRect y hy' x' hx'.le) (hψt.trans he))
        rw [hqθ]
        exact hy.1.trans (le_of_eq e.symm)
    have hxr : ∀ t ∈ Icc (-r) r, |x + t| ≤ δ / 2 ∧ (t ≠ 0 → |x + t| ≠ g₀) := by
      intro t ht
      obtain ⟨t1, t2⟩ := ht
      rcases hx with rfl | rfl
      · rw [abs_of_pos (show 0 < g₀ + t by linarith)]
        exact ⟨by linarith, fun h0 e => h0 (by linarith)⟩
      · rw [abs_of_neg (show -g₀ + t < 0 by linarith)]
        exact ⟨by linarith, fun h0 e => h0 (by linarith)⟩
    obtain ⟨hp', hn'⟩ := sub_eq_of_band_row (hG.isBand s) (h.positive s) hC hf (hcf.injective s)
      (hcf.contMDiff s) (hcf.velocity_ne_zero s) hq (hev.mono fun t ht => ht.1)
      (by rw [hqθ]; show |y₀| < 1; rw [abs_of_pos (half_pos hδ)]; linarith) hl
      (by
        filter_upwards [hC'.isOpen_compl.mem_nhds
          (hcx ▸ hrow x (by rw [hxabs hx]; linarith) : c s (Circle.exp θ) ∉ C')] with z hz hzC
        exact (hCC' hzC).resolve_right hz)
      (r := r) (by positivity)
      (fun t ht h0 => by
        rw [hqθ, add_assoc, ← hψG _ ((hxr t ht).1.trans (by linarith))]
        exact hoff _ (hxr t ht).1 ((hxr t ht).2 h0))
    have e1 : G s ((q θ).1 + r, (q θ).2) = ψ (x + r, y₀) := by
      rw [hqθ, hψG _ ((hxr r ⟨by linarith, le_rfl⟩).1.trans (by linarith)), add_assoc]
    have e2 : G s ((q θ).1 - r, (q θ).2) = ψ (x - r, y₀) := by
      rw [hqθ, sub_eq_add_neg x, hψG _ ((hxr (-r) ⟨le_rfl, by linarith⟩).1.trans (by linarith)),
        sub_eq_add_neg, add_assoc]
    rw [e1, e2] at hp' hn'
    refine ⟨fun e => hp' (lt_of_le_of_ne ?_ hv.symm), fun e => hn' (lt_of_le_of_ne ?_ hv)⟩
    · subst e
      exact nonneg_of_eventually_le hY (Filter.Eventually.mp (nhdsWithin_le_nhds hHiY)
        (mem_of_superset (Ioo_mem_nhdsGT h12) fun t ht hH => hH (hhigh t ht).1))
    · subst e
      exact nonpos_of_eventually_le hY (Filter.Eventually.mp (nhdsWithin_le_nhds hHiY)
        (mem_of_superset (Ioo_mem_nhdsLT h12) fun t ht hH => hH (hhigh t ht).1))
  have part : ∀ p q : ℝ, p ≤ q → (∀ x ∈ Icc p q, |x| ≤ δ / 2 ∧ |x| ≠ g₀) →
      f (ψ (q, y₀)) = f (ψ (p, y₀)) := by
    intro p q hpq hpart
    have hcont' : ContinuousOn (fun x => ψ (x, y₀)) (Icc p q) := fun x hx =>
      ((h.continuousAt ⟨abs_le.1 ((hpart x hx).1.trans (by linarith)), by linarith,
        by linarith⟩).comp (f := fun x => ((x, y₀) : ℝ × ℝ)) (by fun_prop)).continuousWithinAt
    refine hf _ (hoff _ (hpart p (left_mem_Icc.2 hpq)).1 (hpart p (left_mem_Icc.2 hpq)).2) _ ?_
    exact (isPreconnected_Icc.image _ hcont').subset_connectedComponentIn
      (mem_image_of_mem _ (left_mem_Icc.2 hpq))
      (by rintro _ ⟨x, hx, rfl⟩; exact hoff x (hpart x hx).1 (hpart x hx).2)
      (mem_image_of_mem _ (right_mem_Icc.2 hpq))
  have p1 := part (g₀ + r) (δ / 2) (by linarith) fun x hx => by
    rw [abs_of_pos (by linarith [hx.1] : 0 < x)]
    exact ⟨hx.2, by linarith [hx.1]⟩
  have p2 := part (-g₀ + r) (g₀ - r) (by linarith) fun x hx => by
    have : |x| < g₀ := abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact ⟨by linarith, this.ne⟩
  have p3 := part (-(δ / 2)) (-g₀ - r) (by linarith) fun x hx => by
    rw [abs_of_neg (by linarith [hx.2] : x < 0)]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  -- one strand goes up and one goes down
  have hsum : f (ψ (g₀ + r, y₀)) - f (ψ (g₀ - r, y₀)) +
      (f (ψ (-g₀ + r, y₀)) - f (ψ (-g₀ - r, y₀))) = m - k := by
    rcases le_total α β with hle | hle
    · rw [(cross θ₁ (Or.inl rfl) g₀ (Or.inl rfl)
          (by rw [show θ₁ = α from min_eq_left hle]; exact hαP) _ hk).1 rfl,
        (cross θ₂ (Or.inr rfl) (-g₀) (Or.inr rfl)
          (by rw [show θ₂ = β from max_eq_right hle]; exact hβP) _ hm).2 rfl]
      ring
    · rw [(cross θ₂ (Or.inr rfl) g₀ (Or.inl rfl)
          (by rw [show θ₂ = α from max_eq_left hle]; exact hαP) _ hm).2 rfl,
        (cross θ₁ (Or.inl rfl) (-g₀) (Or.inr rfl)
          (by rw [show θ₁ = β from min_eq_right hle]; exact hβP) _ hk).1 rfl]
      ring
  linarith

end FloerTheory.BorderedUniqueness.Lower

end
