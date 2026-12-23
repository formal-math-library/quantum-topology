/-
The order in which the ribbons of a picture run along a core.
-/
import Canon.Lemmas.FurtherNotions.KirbyRoute.OtherFoot
import Canon.Lemmas.FurtherNotions.KirbyRoute.Shown
import Canon.Lemmas.RibbonGraph.LegDirection

/-!
# The order of the ribbons on a core

In the picture of a family of bands, a core is cut into several ribbons.  They are run one after the
other.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.Shows.exists_rank`: where a core is cut in two, one
  ribbon ends, and the next one starts.
-/

open Set Function RibbonGraphB CategoryTheory

noncomputable section

namespace FurtherNotions.RelativeHandlebody.OneHandlebody

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C}
  {s t n : ℕ} {V : OneHandlebody s t} {ρ : AttachingMap → Bool → ℝ}
  {g : Fin n → ℝ × ℝ → V.region.Front} {X : Set (ℝ × ℝ × ℝ)} {D : Diagram A B}

/-- Every point of a core has a parameter between `x` and `x + 1`. -/
theorem IsStraight.exists_mem_Ico (hg : V.IsStraight ρ g) {i : Fin n} {z : ℝ × ℝ × ℝ}
    (h : z ∈ V.coreSet g i) (x : ℝ) : ∃ y ∈ Ico x (x + 1), z ∈ V.corePoint g i y := by
  obtain ⟨y, p, hp, rfl⟩ := h
  have h1 : Periodic (fun y => g i (y, 0)) 1 := fun y => hg.isBandGerm.2.1 i y 0
  obtain ⟨y', hy', h2⟩ := h1.exists_mem_Ico one_pos y x
  exact ⟨y', hy', p, by rwa [← h2], rfl⟩

/-- A point of the cube lies at one point of a core at most. -/
theorem IsStraight.eq_of_mem_corePoint (hg : V.IsStraight ρ g) {i : Fin n} {z : ℝ × ℝ × ℝ}
    {x y y' : ℝ} (hy : y ∈ Ico x (x + 1)) (hy' : y' ∈ Ico x (x + 1)) (h : z ∈ V.corePoint g i y)
    (h' : z ∈ V.corePoint g i y') : y = y' := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨q, hq, hqp⟩ := h'
  obtain rfl := V.injective_toCube hqp
  obtain ⟨-, m, h1⟩ := hg.isBandGerm.2.2.2.1 _ _ _ _ (hp.2.symm.trans hq.2)
  have h2 : (m : ℝ) < 1 := by linarith [hy.1, hy'.2]
  have h3 : (-1 : ℝ) < m := by linarith [hy.2, hy'.1]
  have h4 : m < 1 := by exact_mod_cast h2
  have h5 : -1 < m := by exact_mod_cast h3
  obtain rfl : m = 0 := by omega
  simpa using h1.symm

/-- The values of a monotone parameter at the ends of an interval. -/
theorem exists_eq_of_mem_uIcc {τ : ℝ → ℝ} {I : Set ℝ} (hI : Ioo 0 1 ⊆ I) {d e : Bool}
    (h1 : ContinuousOn τ I) (h2 : StrictMonoOn (fun σ => outward d * τ σ) I) (he : level e ∈ I) :
    (e = d ∧ τ (1 / 2) < τ (level e) ∨ e = !d ∧ τ (level e) < τ (1 / 2)) ∧
      ∀ z ∈ uIcc (τ (1 / 2)) (τ (level e)), z ≠ τ (level e) → ∃ σ ∈ Ioo (0 : ℝ) 1, τ σ = z := by
  have hhalf : (1 / 2 : ℝ) ∈ I := hI ⟨by norm_num, by norm_num⟩
  have h3 : uIcc (1 / 2) (level e) \ {level e} ⊆ Ioo (0 : ℝ) 1 := by
    rintro σ ⟨hσ, hσ'⟩
    rw [mem_singleton_iff] at hσ'
    cases e
    · rw [level, if_neg (by simp), uIcc_of_ge (by norm_num)] at hσ
      exact ⟨hσ.1.lt_of_ne (Ne.symm hσ'), by linarith [hσ.2]⟩
    · rw [level, if_pos rfl, uIcc_of_le (by norm_num)] at hσ
      exact ⟨by linarith [hσ.1], hσ.2.lt_of_ne hσ'⟩
  refine ⟨?_, fun z hz hze => ?_⟩
  · have h4 : level e < 1 / 2 ∧ e = false ∨ 1 / 2 < level e ∧ e = true := by
      cases e <;> norm_num [level]
    rcases h4 with ⟨h4, rfl⟩ | ⟨h4, rfl⟩
    · have h5 := h2 he hhalf h4
      cases d <;> simp [outward] at h5 ⊢ <;> simpa using h5
    · have h5 := h2 hhalf he h4
      cases d <;> simp [outward] at h5 ⊢ <;> simpa using h5
  · have h5 : uIcc (1 / 2) (level e) ⊆ I := fun σ hσ => by
      by_cases h : σ = level e
      · rwa [h]
      · exact hI (h3 ⟨hσ, h⟩)
    obtain ⟨σ, hσ, rfl⟩ := intermediate_value_uIcc (h1.mono h5) hz
    exact ⟨σ, h3 ⟨hσ, fun h => hze (by rw [h])⟩, rfl⟩

namespace Shows

/-- The inner points of the ribbons on a core are points of the region outside the cut. -/
theorem exists_mem_cut (hD : V.Shows ρ g X D) (hg : V.IsStraight ρ g) {i : Fin n}
    {r : Fin D.graph.ribbons} {σ y : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (h : D.strand r σ ∈ V.corePoint g i y) :
    ∃ p ∈ V.cut ρ, p ∈ V.region.trace {g i (y, 0)} ∧ toCube V.height p = D.strand r σ := by
  have hσ' := Ioo_subset_Icc_self hσ
  obtain ⟨p, hp, hpσ⟩ := h
  obtain ⟨q, w, ν, hq, h1, -⟩ := hD.exists_isPicturePoint r σ hσ'
  obtain rfl : q = p := V.injective_toCube (h1.trans hpσ.symm)
  refine ⟨q, mem_cut.2 ⟨hp.1.1, fun φ hφ e v hv => ?_⟩, hp, hpσ⟩
  refine lt_of_le_of_ne (not_lt.1 fun h2 => (hq.isFrame hg.isCut
    (V.mem_region_carrier.1 hp.1.1)).2 φ hφ e ⟨v, mem_ball_zero_iff.2 h2, hv⟩) fun h2 => ?_
  subst hv
  obtain ⟨top, x, hx, rfl⟩ := hg.exists_couponSquare_eq hφ h2.symm hp
  obtain ⟨c, hc⟩ := hD.exists_plaque_eq φ hφ e
  have hq := Diagram.mem_unitSquare_level hx top
  obtain ⟨e', -, -, rfl, -⟩ := D.strand_plaque r c σ _ hσ' hq (hpσ.symm.trans (hc hq).symm)
  cases e' <;> simp [level] at hσ

/-- The ribbons that pass a point of a core in their interior are equal. -/
theorem eq_of_mem_corePoint (hD : V.Shows ρ g X D) (hg : V.IsStraight ρ g) {i : Fin n}
    {r r' : Fin D.graph.ribbons} {σ σ' y : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) (hσ' : σ' ∈ Ioo (0 : ℝ) 1)
    (h : D.strand r σ ∈ V.corePoint g i y) (h' : D.strand r' σ' ∈ V.corePoint g i y) :
    r = r' := by
  obtain ⟨p, hp, hp', h1⟩ := hD.exists_mem_cut hg hσ h
  obtain ⟨q, hq, hq', h2⟩ := hD.exists_mem_cut hg hσ' h'
  have h3 := eq_of_rel_of_mem_cut hg.isCut hp hq (Region.rel_of_mem_trace hp' hq')
  exact (D.strand_injective r r' σ σ' (Ioo_subset_Icc_self hσ) (Ioo_subset_Icc_self hσ')
    (by rw [← h1, ← h2, h3])).1

/-- **The order of the ribbons on a core.**  Where a core is cut in two, one ribbon ends, and the
next one starts. -/
theorem exists_rank (hD : V.Shows ρ g X D) (hg : V.IsStraight ρ g) {i : Fin n} {x : ℝ}
    (h0 : ∀ r, ∀ σ ∈ Ioo (0 : ℝ) 1, D.strand r σ ∉ V.corePoint g i x) :
    ∃ rank : Fin D.graph.ribbons → ℝ, ∀ b b' : Fin D.graph.ribbons × Bool, b ≠ b' →
      D.strand b.1 '' Icc 0 1 ⊆ V.coreSet g i → D.strand b'.1 '' Icc 0 1 ⊆ V.coreSet g i →
      ∀ y ∈ Ioo x (x + 1), D.strand b.1 (level b.2) ∈ V.corePoint g i y →
      D.strand b'.1 (level b'.2) ∈ V.corePoint g i y →
      b.2 = D.graph.dir b.1 ∧ b'.2 = !D.graph.dir b'.1 ∧ rank b.1 < rank b'.1 ∨
        b.2 = !D.graph.dir b.1 ∧ b'.2 = D.graph.dir b'.1 ∧ rank b'.1 < rank b.1 := by
  have h1 : ∀ r, ∃ τ : ℝ → ℝ, D.strand r '' Icc 0 1 ⊆ V.coreSet g i →
      (∀ σ ∈ V.paramSet g i x (D.strand r), τ σ ∈ Ioo x (x + 1) ∧
        D.strand r σ ∈ V.corePoint g i (τ σ)) ∧
      ContinuousOn τ (V.paramSet g i x (D.strand r)) ∧
      StrictMonoOn (fun σ => outward (D.graph.dir r) * τ σ) (V.paramSet g i x (D.strand r)) := by
    intro r
    by_cases hr : D.strand r '' Icc 0 1 ⊆ V.coreSet g i
    · obtain ⟨τ, h⟩ := hD.exists_parameter hg hr (h0 r)
      exact ⟨τ, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose τ hτ using h1
  have hI : ∀ r, Ioo 0 1 ⊆ V.paramSet g i x (D.strand r) := fun r σ hσ =>
    ⟨Ioo_subset_Icc_self hσ, h0 r σ hσ⟩
  have key : ∀ b : Fin D.graph.ribbons × Bool, D.strand b.1 '' Icc 0 1 ⊆ V.coreSet g i →
      ∀ y ∈ Ioo x (x + 1), D.strand b.1 (level b.2) ∈ V.corePoint g i y →
      (b.2 = D.graph.dir b.1 ∧ τ b.1 (1 / 2) < y ∨ b.2 = !D.graph.dir b.1 ∧ y < τ b.1 (1 / 2)) ∧
        ∀ z ∈ uIcc (τ b.1 (1 / 2)) y, z ≠ y →
          ∃ σ ∈ Ioo (0 : ℝ) 1, D.strand b.1 σ ∈ V.corePoint g i z := by
    rintro ⟨r, e⟩ hr y hy h
    obtain ⟨h1, h2, h3⟩ := hτ r hr
    have he : level e ∈ V.paramSet g i x (D.strand r) := ⟨Diagram.level_mem e, fun h4 =>
      hy.1.ne (hg.eq_of_mem_corePoint ⟨le_rfl, by linarith⟩ (Ioo_subset_Ico_self hy) h4 h)⟩
    obtain rfl : τ r (level e) = y := hg.eq_of_mem_corePoint (Ioo_subset_Ico_self (h1 _ he).1)
      (Ioo_subset_Ico_self hy) (h1 _ he).2 h
    obtain ⟨h4, h5⟩ := exists_eq_of_mem_uIcc (hI r) h2 h3 he
    refine ⟨h4, fun z hz hze => ?_⟩
    obtain ⟨σ, hσ, rfl⟩ := h5 z hz hze
    exact ⟨σ, hσ, (h1 σ (hI r hσ)).2⟩
  refine ⟨fun r => τ r (1 / 2), fun b b' hb h2 h3 y hy h4 h5 => ?_⟩
  obtain ⟨h6, h7⟩ := key b h2 y hy h4
  obtain ⟨h8, h9⟩ := key b' h3 y hy h5
  have h10 : ∀ z, z ≠ y → z ∈ uIcc (τ b.1 (1 / 2)) y → z ∈ uIcc (τ b'.1 (1 / 2)) y →
      b.1 = b'.1 := fun z hz hz1 hz2 => by
    obtain ⟨σ, hσ, h11⟩ := h7 z hz1 hz
    obtain ⟨σ', hσ', h12⟩ := h9 z hz2 hz
    exact hD.eq_of_mem_corePoint hg hσ hσ' h11 h12
  rcases h6 with ⟨h6, h11⟩ | ⟨h6, h11⟩ <;> rcases h8 with ⟨h8, h12⟩ | ⟨h8, h12⟩
  · have h13 := h10 (max (τ b.1 (1 / 2)) (τ b'.1 (1 / 2))) (max_lt h11 h12).ne
      (by rw [uIcc_of_le h11.le]; exact ⟨le_max_left _ _, (max_lt h11 h12).le⟩)
      (by rw [uIcc_of_le h12.le]; exact ⟨le_max_right _ _, (max_lt h11 h12).le⟩)
    exact absurd (Prod.ext h13 (by rw [h6, h8, h13])) hb
  · exact Or.inl ⟨h6, h8, h11.trans h12⟩
  · exact Or.inr ⟨h6, h8, h12.trans h11⟩
  · have h13 := h10 (min (τ b.1 (1 / 2)) (τ b'.1 (1 / 2))) (lt_min h11 h12).ne'
      (by rw [uIcc_of_ge h11.le]; exact ⟨(lt_min h11 h12).le, min_le_left _ _⟩)
      (by rw [uIcc_of_ge h12.le]; exact ⟨(lt_min h11 h12).le, min_le_right _ _⟩)
    exact absurd (Prod.ext h13 (by rw [h6, h8, h13])) hb

end Shows

end FurtherNotions.RelativeHandlebody.OneHandlebody

end
