/-
The degrees of limits of discs of a cobordism with two positive punctures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.OnePuncture
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.CobordismLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.DoubleDegrees
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.ChainDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.StarSides

/-!
# Degrees of limits of discs with two positive punctures

Discs of a cobordism with two positive punctures, both of lowest degree, and one parameter have
limits of at most two levels, or chains of three discs.  The degrees tell the levels of the discs
in the limit and their numbers.

## Main results

* `KnotContact.Cobordism.IsGenericProduct.broken_eq_or`: limits of two levels.
* `KnotContact.Cobordism.IsGenericProduct.chain_levels`: chains.
-/

open Set

noncomputable section

namespace KnotContact.Cobordism.IsGenericProduct

open Compactness

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} {f : Phase → ℝ} {κ R : ℝ}
  {M₁ : CountData K₁ p₁ (LinkChord K₁ p₁)} {M₀ : CountData K₀ p₀ (LinkChord K₀ p₀)}
  {τ : M₁.coordinates.FramedChord → M₀.coordinates.FramedChord}
  {cocap₁ : LinkChord K₁ p₁ → EndOperator} {cocap₀ : LinkChord K₀ p₀ → EndOperator}
  {k : ℕ} {T : ℕ → Target} {b : ℕ → Fin k → ℝ} {u : ℕ → ℂ → Phase} {a a' : LinkChord K₁ p₁}
  {c : Chord (conormalCone K₀ ∪ fibreCone p₀) × Bool ⊕
    Chord (conormalCone K₁ ∪ fibreCone p₁) × Bool}
  {e : Fin k → Chord (conormalCone K₀ ∪ fibreCone p₀) × Bool ⊕
    Chord (conormalCone K₁ ∪ fibreCone p₁) × Bool} {i₀ : Fin k}

/-- The sorts of lower discs. -/
theorem levels_lower (h : C.IsGenericProduct M₁ M₀ τ cocap₁ cocap₀)
    (hs : C.IsProductSetting M₁ M₀ τ cocap₁ cocap₀ f κ R)
    (s : StarLimit (cobordismTargets C f κ) (conormalCone K₀ ∪ fibreCone p₀) R
      (cobordismCylinders C κ) T b u c e)
    (hu : ∀ n, HasSides (cobordismCylinders C κ) (conormalCone K₀) (fibreCone p₀) (b n) e i₀ (u n))
    {i : Fin s.arity} (hi : i ∈ s.broken) :
    ((s.lowerTarget i).IsSame ⟨J₀, fun x => ‖x.2‖⁻¹⟩ ∧
        (∀ j, s.source j = i → e j ∉ range Sum.inr) ∨
      s.chord i ∈ range Sum.inr ∧ ∀ j, s.source j = i → e j ∈ range Sum.inr) ∧
        ∑ j with s.source j = i, cylinderDegree (e j) < cylinderDegree (s.chord i) ∨
      ((∃ r > 0, (s.lowerTarget i).IsSame (Target.scale ⟨C.acs, f⟩ r)) ∧
        (s.chord i ∈ range Sum.inr ↔ 0 < (cobordismCylinders C κ).action (s.chord i))) ∧
          ∑ j with s.source j = i, cylinderDegree (e j) ≤ cylinderDegree (s.chord i) := by
  have hS := hs.isFramedSetting.toIsSetting
  obtain ⟨m, σ, hw, hm, hσ⟩ := s.exists_equiv hi
  have h1 := h.levels hs (s.isEndDisc_lower i hi).1 hw
    ((s.pos_or_hasSides_lower (isLagrangianCone_conormalCone K₀) (isLagrangianCone_fibreCone p₀) hu
      hS hi).imp (fun h => ⟨h.1, fun j => h.2 _⟩) fun ⟨j, hj⟩ => ⟨_, hj.comp_equiv σ⟩) hm
  rw [hσ] at h1
  obtain ⟨h2, ⟨-, h3⟩, h4⟩ | ⟨-, ⟨h2, h3⟩, h4⟩ | ⟨h2, ⟨h3, -⟩, h4⟩ := h1
  · exact .inl ⟨.inl ⟨h2, fun j hj => by simpa using h3 (σ.symm ⟨j, hj⟩)⟩, h4⟩
  · exact .inl ⟨.inr ⟨h2, fun j hj => by simpa using h3 (σ.symm ⟨j, hj⟩)⟩, h4⟩
  · exact .inr ⟨⟨h2, h3⟩, h4⟩

/-- **Limits of discs with two positive punctures and one parameter** do not break at the second
positive puncture.  If the upper disc is one of the cobordism, at most one disc hangs, a rigid one
of the lower end.  If it lies in the upper end, rigid discs of the cobordism hang at all its
negative punctures. -/
theorem broken_eq_or (h : C.IsGenericProduct M₁ M₀ τ cocap₁ cocap₀)
    (hs : C.IsProductSetting M₁ M₀ τ cocap₁ cocap₀ f κ R)
    (s : StarLimit (cobordismTargets C f κ) (conormalCone K₀ ∪ fibreCone p₀) R
      (cobordismCylinders C κ) T b u (.inr (M₁.cylinder a)) e)
    (hu : ∀ n, HasSides (cobordismCylinders C κ) (conormalCone K₀) (fibreCone p₀) (b n) e i₀ (u n))
    (ha : a.IsToKnot) (ha₀ : a.degree = 0) (ha' : a'.degree = 1)
    (hi₀ : e i₀ = .inr (flipCylinder (M₁.cylinder a'))) (he : ∀ i ≠ i₀, e i ∉ range Sum.inr)
    (hr : 0 ≤ ∑ i, cylinderDegree (e i) + 1) :
    s.source i₀ ∉ s.broken ∧
    ((∃ r > 0, s.target.IsSame (Target.scale ⟨C.acs, f⟩ r)) ∧
        (∀ i ≠ s.source i₀, s.chord i ∉ range Sum.inr) ∧ (s.broken = ∅ ∨
          ∃ i ≠ s.source i₀, s.broken = {i} ∧ (s.lowerTarget i).IsSame ⟨J₀, fun x => ‖x.2‖⁻¹⟩ ∧
            0 = ∑ i, cylinderDegree (s.chord i) ∧
            cylinderDegree (s.chord i) = ∑ j with s.source j = i, cylinderDegree (e j) + 1) ∨
      s.target.IsSame (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ) ∧
        s.broken = {i | i ≠ s.source i₀} ∧ (∀ i, s.chord i ∈ range Sum.inr) ∧
          0 = ∑ i, cylinderDegree (s.chord i) + 1 ∧ ∀ i ≠ s.source i₀,
            (∃ r > 0, (s.lowerTarget i).IsSame (Target.scale ⟨C.acs, f⟩ r)) ∧
              cylinderDegree (s.chord i) = ∑ j with s.source j = i, cylinderDegree (e j)) := by
  have hS := hs.isFramedSetting.toIsSetting
  have hL₀ := isLagrangianCone_conormalCone K₀
  have hL₁ := isLagrangianCone_fibreCone p₀
  have hdeg : cylinderDegree (K₀ := K₀) (p₀ := p₀) (.inr (M₁.cylinder a)) = 0 :=
    (h.upper_product.linkDegree_cylinder a).trans (congrArg _ ha₀)
  have hpos {i} (hi : i ≠ s.source i₀) := s.action_chord_pos_of_ne hu hS hi
  have hne {j} (hj : s.source j ≠ s.source i₀) : e j ∉ range Sum.inr :=
    he j fun h => hj (h ▸ rfl)
  have hlow {i} (hi : i ∈ s.broken) := h.levels_lower hs s hu hi
  have hle (i) :
      0 ≤ cylinderDegree (s.chord i) - ∑ j with s.source j = i, cylinderDegree (e j) := by
    by_cases hi : i ∈ s.broken
    · exact sub_nonneg.2 ((hlow hi).elim (fun h => h.2.le) And.right)
    · exact (sub_eq_zero.2 (s.sum_eq_of_notMem cylinderDegree hi).symm).ge
  have hsum : ∑ i, (cylinderDegree (s.chord i) - ∑ j with s.source j = i, cylinderDegree (e j)) =
      ∑ i, cylinderDegree (s.chord i) - ∑ j, cylinderDegree (e j) := by
    rw [Finset.sum_sub_distrib, Finset.sum_fiberwise]
  have htop := h.levels hs s.mem_target s.isEndDisc (s.pos_or_hasSides hL₀ hL₁ hu hS) s.action_lt
  rw [hdeg] at htop
  obtain ⟨-, ⟨h1, -⟩, -⟩ | ⟨h1, ⟨-, h2⟩, h3⟩ | ⟨h1, ⟨-, h2⟩, h3⟩ := htop
  · exact absurd ⟨_, rfl⟩ h1
  · -- the upper disc is in the upper end
    have h4 (i) : cylinderDegree (s.chord i) - ∑ j with s.source j = i, cylinderDegree (e j) = 0 :=
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => hle i).1
        (le_antisymm (by linarith) (Finset.sum_nonneg fun i _ => hle i))) i (Finset.mem_univ i)
    have h5 {i} (hi : i ∈ s.broken) :=
      (hlow hi).resolve_left fun h => by linarith [h4 i, h.2]
    have h6 : s.source i₀ ∉ s.broken := fun h6 => by
      obtain ⟨hm, h7⟩ := h.eq_of_isToKnot hs s.mem_target ha ha₀ s.isEndDisc fun i => ⟨h2 i, by
        by_cases hi : i = s.source i₀
        · exact hi ▸ (h5 h6).1.2.1 (h2 _)
        · exact hpos hi⟩
      exact (s.action_lt hm).ne h7
    have h7 {i} (hi : i ≠ s.source i₀) : i ∈ s.broken := by
      by_contra h7
      obtain ⟨j, rfl, -⟩ := s.tendstoStar.existsUnique i h7
      exact hne hi (s.chord_source j h7 ▸ h2 _)
    refine ⟨h6, .inr ⟨h1, Subset.antisymm (fun i hi h8 => h6 (h8 ▸ hi)) fun i hi => h7 hi, h2, ?_,
      fun i hi => ⟨(h5 (h7 hi)).1.1, sub_eq_zero.1 (h4 i)⟩⟩⟩
    rw [Finset.sum_congr rfl fun i _ => h4 i, Finset.sum_const_zero] at hsum
    omega
  · -- the upper disc is one of the cobordism
    have h4 {i} (hi : i ≠ s.source i₀) : s.chord i ∉ range Sum.inr := fun h4 =>
      ((h2 i).1 h4).not_gt (hpos hi)
    have h5 : s.source i₀ ∉ s.broken := fun h5 => by
      obtain ⟨⟨-, h6⟩ | ⟨h6, h7⟩, -⟩ | ⟨⟨-, h6⟩, -⟩ := hlow h5
      · exact h6 i₀ rfl (hi₀ ▸ ⟨_, rfl⟩)
      · obtain ⟨m, σ, hw, hm, -⟩ := s.exists_equiv h5
        have h8 := (h2 _).1 h6
        obtain ⟨j, hj⟩ := (s.pos_or_hasSides_lower hL₀ hL₁ hu hS h5).resolve_left fun h =>
          h.1.not_gt h8
        have h9 : (j : Fin k) = i₀ := by
          by_contra h9
          exact ((hu 0).action_pos _ h9).not_gt hj.action_neg
        obtain ⟨h10, h11⟩ := h.eq_of_hasSides hs (s.isEndDisc_lower _ h5).1 ha' hw
          (hj.comp_equiv σ) h8 h6 (fun l => h7 _ (σ l).2) (by simp [h9, hi₀])
        exact (hm h10).ne h11
      · exact (hS.action_ne_zero (s.chord (s.source i₀))).lt_or_gt.elim
          (fun h7 => h7.not_gt (h6.1 ((h2 _).2 h7))) fun h7 => h7.not_gt ((h2 _).1 (h6.2 h7))
    have h6 {i} (hi : i ∈ s.broken) : (s.lowerTarget i).IsSame ⟨J₀, fun x => ‖x.2‖⁻¹⟩ ∧
        ∑ j with s.source j = i, cylinderDegree (e j) < cylinderDegree (s.chord i) := by
      have h7 : i ≠ s.source i₀ := fun h7 => h5 (h7 ▸ hi)
      obtain ⟨⟨h8, -⟩ | ⟨h8, -⟩, h9⟩ | ⟨⟨-, h8⟩, -⟩ := hlow hi
      · exact ⟨h8, h9⟩
      · exact absurd h8 (h4 h7)
      · exact absurd (h8.2 (hpos h7)) (h4 h7)
    refine ⟨h5, .inl ⟨h1, fun i hi => h4 hi, s.broken.eq_empty_or_nonempty.imp_right fun ⟨i, hi⟩ =>
      ⟨i, fun h7 => h5 (h7 ▸ hi), ?_⟩⟩⟩
    have h7 : ∀ i' ∈ s.broken, i' = i := fun i' hi' => by
      by_contra h7
      have h8 := Finset.add_le_sum (fun i _ => hle i) (Finset.mem_univ i) (Finset.mem_univ i')
        (Ne.symm h7)
      linarith [h6 hi, h6 hi']
    have h8 := s.sum_sub_sum cylinderDegree h7
    have h9 := (h6 hi).2
    exact ⟨Subset.antisymm h7 (singleton_subset_iff.2 hi), (h6 hi).1, by omega, by omega⟩

/-- The sum over the punctures of a disc of a chain. -/
private theorem sum_level {m q : ℕ} {lev : Fin k → Fin (m + 1)} {l : Fin (m + 1)}
    (σ : Fin q ≃o {j // lev j = l}) (d : Fin k → ℤ) : ∑ i, d (σ i) = ∑ j with lev j = l, d j := by
  rw [Finset.sum_subtype _ (p := fun j => lev j = l) (by simp), ← σ.toEquiv.sum_comp]
  rfl

/-- **Chains of discs with two positive punctures and one parameter** consist of rigid discs: one of
the cobordism for each positive puncture, and between them one of the lower end with two positive
punctures. -/
theorem chain_levels (h : C.IsGenericProduct M₁ M₀ τ cocap₁ cocap₀)
    (hs : C.IsProductSetting M₁ M₀ τ cocap₁ cocap₀ f κ R) {b' : ℕ → ℝ} {e : Fin k → LinkChord K₀ p₀}
    (hu : ∀ n, IsDoubleDisc K₀ p₀ (T n) (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ)
      (b n) (b' n) (.inr (M₁.cylinder a)) (fun i => .inl (M₀.cylinder (e i)))
        (Sum.map flipCylinder flipCylinder (.inr (M₁.cylinder a'))) (u n))
    (s : ChainLimit (cobordismTargets C f κ) (conormalCone K₀ ∪ fibreCone p₀) R
      (cobordismCylinders C κ) 2 T (fun n => (Fin.snoc (b n) (b' n) : Fin (k + 1) → ℝ)) u
        (.inr (M₁.cylinder a)) (Fin.snoc (fun i => .inl (M₀.cylinder (e i)))
          (Sum.map flipCylinder flipCylinder (.inr (M₁.cylinder a'))) : Fin (k + 1) → _ ⊕ _))
    (h₀ : 0 < (cobordismCylinders C κ).action (s.chord 0))
    (h₁ : (cobordismCylinders C κ).action (s.chord 1) < 0) (hA : ∀ i, s.chord i ∉ range Sum.inr)
    (hr : a.degree + a'.degree ≤ ∑ i, (e i).degree + 1) :
    s.level (Fin.last k) = 2 ∧ ((∃ r > 0, (s.target 0).IsSame (Target.scale ⟨C.acs, f⟩ r)) ∧
      (s.target 1).IsSame ⟨J₀, fun x => ‖x.2‖⁻¹⟩ ∧
        ∃ r > 0, (s.target 2).IsSame (Target.scale ⟨C.acs, f⟩ r)) ∧
      ∃ c c' : LinkChord K₀ p₀, (s.chord 0 = .inl (M₀.cylinder c) ∧
        s.chord 1 = .inl (flipCylinder (M₀.cylinder c'))) ∧
        (a.degree : ℤ) = ∑ j with s.level j.castSucc = 0, ((e j).degree : ℤ) + c.degree ∧
        (c.degree + c'.degree : ℤ) = ∑ j with s.level j.castSucc = 1, ((e j).degree : ℤ) + 1 ∧
        (a'.degree : ℤ) = c'.degree + ∑ j with s.level j.castSucc = 2, ((e j).degree : ℤ) := by
  have hS := hs.isFramedSetting.toIsSetting
  have hf := h.isFlip hs.pos
  have hb (n) := (hu n).1
  obtain ⟨c, hc⟩ := ((h.exists_cylinder_eq hs.pos _).1 h₀).2 (hA 0)
  obtain ⟨c', hc'⟩ := ((h.exists_cylinder_eq hs.pos _).2 h₁).2 (hA 1)
  have hdeg₀ (b : LinkChord K₀ p₀) :
      cylinderDegree (K₁ := K₁) (p₁ := p₁) (.inl (M₀.cylinder b)) = b.degree :=
    h.lower_product.linkDegree_cylinder b
  have hdeg₁ (b : LinkChord K₁ p₁) :
      cylinderDegree (K₀ := K₀) (p₀ := p₀) (.inr (M₁.cylinder b)) = b.degree :=
    h.upper_product.linkDegree_cylinder b
  have hdeg : cylinderDegree (K₁ := K₁) (p₁ := p₁) (.inl (flipCylinder (M₀.cylinder c'))) =
      -c'.degree := (cylinderDegree_flip (.inl (M₀.cylinder c'))).trans (congrArg _ (hdeg₀ c'))
  let σ (l : Fin 3) : Fin (Fintype.card {j // s.level j = l}) ≃o {j // s.level j = l} :=
    Fintype.orderIsoFinOfCardEq _ rfl
  -- the discs and their ends
  obtain ⟨-, hw₀⟩ := s.isEndDisc_snoc hb 0 (σ 0)
  obtain ⟨-, hw₂⟩ := s.isEndDisc_last hb (σ 2)
  have hc₂ : (Fin.cons (.inr (M₁.cylinder a)) s.chord : Fin 3 → _) (Fin.last 2) = s.chord 1 := rfl
  rw [hc₂] at hw₂
  have hlast : s.level (Fin.last k) = 2 := by
    by_contra h2
    have h3 : IsEmpty {j // s.level j = 2} := ⟨fun j => h2 (le_antisymm (Fin.le_last _)
      (j.2.symm.trans_le (s.monotone_level (Fin.le_last _))))⟩
    have := (σ 2).toEquiv.isEmpty
    have h4 := hw₂.sum_action_le hS (s.mem_target 2)
    rw [Fintype.sum_empty] at h4
    exact h4.not_gt h₁
  obtain ⟨-, hw₁, hs₁⟩ := s.isDoubleDisc hu 1 (hlast ▸ Fin.castSucc_lt_last 1) h₁ (σ 1)
  have hc₁ : (Fin.cons (.inr (M₁.cylinder a)) s.chord : Fin 3 → _) (Fin.castSucc 1) = s.chord 0 :=
    rfl
  rw [hc₁] at hw₁
  obtain ⟨E, hE₀⟩ : ∃ E : Fin (k + 1) → _ ⊕ _, Fin.snoc (fun i => .inl (M₀.cylinder (e i)))
    (Sum.map flipCylinder flipCylinder (.inr (M₁.cylinder a'))) = E := ⟨_, rfl⟩
  simp only [hE₀] at hw₀ hw₁ hw₂ hs₁
  have hE (i : Fin k) : E i.castSucc = .inl (M₀.cylinder (e i)) := by rw [← hE₀, Fin.snoc_castSucc]
  have hE' : E (Fin.last k) = Sum.map flipCylinder flipCylinder (.inr (M₁.cylinder a')) := by
    rw [← hE₀, Fin.snoc_last]
  have hletter {j : Fin (k + 1)} (hj : j ≠ Fin.last k) : ∃ b, E j = .inl (M₀.cylinder b) := by
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hj
    exact ⟨_, hE i⟩
  have hsum (l : Fin 3) : ∑ i, cylinderDegree (E (σ l i)) = ∑ j with s.level j.castSucc = l,
      ((e j).degree : ℤ) - if 2 = l then (a'.degree : ℤ) else 0 := by
    rw [sum_level (σ l) fun j => cylinderDegree (E j), Finset.sum_filter, Fin.sum_univ_castSucc,
      hlast, hE', cylinderDegree_flip, hdeg₁, Finset.sum_filter]
    simp only [hE, hdeg₀]
    split_ifs <;> ring
  have htotal : ∑ j with s.level j.castSucc = 0, ((e j).degree : ℤ) +
      ∑ j with s.level j.castSucc = 1, ((e j).degree : ℤ) +
        ∑ j with s.level j.castSucc = 2, ((e j).degree : ℤ) = ∑ j, ((e j).degree : ℤ) := by
    rw [← Finset.sum_fiberwise Finset.univ (fun j => s.level j.castSucc), Fin.sum_univ_three]
  -- the first disc
  obtain ⟨-, ⟨h2, -⟩, -⟩ | ⟨-, ⟨-, h2⟩, -⟩ | ⟨hT₀, -, h2⟩ := h.levels hs (s.mem_target 0) hw₀
    (.inl ⟨mul_pos hs.pos (M₁.chord a).length_pos, Fin.lastCases (by simpa using h₀) fun i => by
      obtain ⟨b, hb⟩ := hletter fun h => absurd ((σ 0 i).2.symm.trans
        ((congrArg s.level h).trans hlast)) (by decide)
      rw [Fin.snoc_castSucc, hb]
      exact (M₀.chord b).length_pos⟩) fun hm => hw₀.sum_action_lt hS (s.mem_target 0) hm
        (Fin.lastCases (fun h2 => hA 0 ⟨_, by simpa using h2.symm⟩) fun i => absurd i.2 (by omega))
  · exact absurd ⟨_, rfl⟩ h2
  · exact absurd (h2 (Fin.last _)) (by simpa using hA 0)
  rw [Fin.sum_univ_castSucc] at h2
  simp only [Fin.snoc_castSucc, Fin.snoc_last, ← hc, hdeg₀] at h2
  -- the disc in the middle
  obtain ⟨hT₁, -, h3⟩ | ⟨-, ⟨h3, -⟩, -⟩ | ⟨-, ⟨h3, -⟩, -⟩ := h.levels hs (s.mem_target 1) hw₁
    (.inr ⟨_, hs₁⟩) fun hm => by
      have : IsEmpty (Fin (Fintype.card {j // s.level j = 1})) := ⟨fun i => absurd i.2 (by omega)⟩
      rw [Fin.sum_univ_castSucc, Fintype.sum_empty, zero_add, Fin.snoc_last]
      exact h₁.trans h₀
  rotate_left
  · exact absurd h3 (hA 0)
  · exact absurd (h3.2 h₀) (hA 0)
  rw [Fin.sum_univ_castSucc] at h3
  simp only [Fin.snoc_castSucc, Fin.snoc_last, ← hc, hdeg₀, ← hc', hdeg, hsum] at h3
  -- the last disc, turned about
  let i₂ := (σ 2).symm ⟨Fin.last k, hlast⟩
  have hi₂ : (σ 2 i₂ : Fin (k + 1)) = Fin.last k := by simp [i₂]
  have hw₃ := hw₂.turn hS hf.map_flip hf.action_flip (s.mem_target 2) i₂
  have h4 := sum_turn cylinderDegree_flip (fun i => E (σ 2 i)) i₂ (s.chord 1)
  have hy (i) : ∃ y, (if i = i₂ then Sum.map flipCylinder flipCylinder (s.chord 1) else
      E (σ 2 i)) = .inl (M₀.cylinder y) := by
    split_ifs with hi
    · exact ⟨c', hc' ▸ hf.involutive (.inl (M₀.cylinder c'))⟩
    · exact hletter fun h => hi ((σ 2).injective (Subtype.ext (h.trans hi₂.symm)))
  choose y hy using hy
  rw [hi₂, hE', hf.involutive, funext hy] at hw₃
  simp only [hy] at h4
  rw [hi₂, hE', hf.involutive, hdeg₁, hsum, ← hc', hdeg] at h4
  obtain ⟨-, ⟨h5, -⟩, -⟩ | ⟨-, ⟨-, h5⟩, -⟩ | ⟨hT₂, -, h5⟩ := h.levels hs (s.mem_target 2) hw₃
    (.inl ⟨mul_pos hs.pos (M₁.chord a').length_pos, fun i => (M₀.chord (y i)).length_pos⟩)
      fun hm => hw₃.sum_action_lt hS (s.mem_target 2) hm fun i => Sum.inl_ne_inr
  · exact absurd ⟨_, rfl⟩ h5
  · simpa using h5 i₂
  replace h2 := (add_le_add_left (hsum 0).ge _).trans (h2.trans_eq (hdeg₁ a))
  rw [hdeg₁] at h5
  simp only [if_true] at h4
  rw [if_neg (by decide), sub_zero] at h2 h3
  zify at hr
  refine ⟨hlast, ⟨hT₀, hT₁, hT₂⟩, c, c', ⟨hc.symm, hc'.symm⟩, ?_, ?_, ?_⟩ <;> linarith

end KnotContact.Cobordism.IsGenericProduct

end
