/-
The degrees of discs of a cobordism with two positive punctures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.CobordismDegrees
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.DoubleLinkDegrees
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.DoubleSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleScaled
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Unique
import Canon.Lemmas.FurtherProofs.KnotContact.Point.Feet

/-!
# Degrees of discs of a cobordism with two positive punctures

The cylinders at the two ends of a cobordism have the degrees of their chords, with the other sign
if their ends are exchanged.  For generic data a disc that is no cylinder lies in one of the two
ends, and its top has a larger degree than its other ends together, or it lies between them, and its
top has at least their degree: if its ends are positive, or if one is negative and the boundary
changes there from the conormal to the fibre.

## Main definition

* `KnotContact.Cobordism.cylinderDegree`

## Main results

* `KnotContact.Cobordism.IsCountSetting.mem_range_inr_iff`: the levels of the ends of a disc.
* `KnotContact.Cobordism.IsGenericProduct.levels`: the three sorts of discs.
* `KnotContact.Cobordism.IsGenericProduct.eq_of_isToKnot`,
  `KnotContact.Cobordism.IsGenericProduct.eq_of_hasSides`: discs on the shortest chords.
-/

open Set

noncomputable section

namespace KnotContact.Cobordism

open Compactness

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} {f : Phase → ℝ} {κ R : ℝ} {m : ℕ} {b : Fin m → ℝ}
  {c : Chord (conormalCone K₀ ∪ fibreCone p₀) × Bool ⊕
    Chord (conormalCone K₁ ∪ fibreCone p₁) × Bool}
  {e : Fin m → Chord (conormalCone K₀ ∪ fibreCone p₀) × Bool ⊕
    Chord (conormalCone K₁ ∪ fibreCone p₁) × Bool} {w : ℂ → Phase} {T : Target}

section

variable {X Y : Type} {M₁ : CountData K₁ p₁ X} {M₀ : CountData K₀ p₀ Y}
  {τ : M₁.coordinates.FramedChord → M₀.coordinates.FramedChord}

/-- **The levels of the ends of a disc**, whatever their signs: in one of the two ends all ends of
the disc are there, and between them the top is above if it is positive, and another end if it is
negative. -/
theorem IsCountSetting.mem_range_inr_iff (hs : C.IsCountSetting M₁ M₀ τ f κ R)
    (h : C.IsGeneric M₁ M₀ τ) (hT : T ∈ cobordismTargets C f κ)
    (hw : IsEndDisc T (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ) b c e w) :
    (T.IsSame ⟨J₀, fun x => ‖x.2‖⁻¹⟩ → c ∉ range Sum.inr ∧ ∀ i, e i ∉ range Sum.inr) ∧
    (T.IsSame (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ) →
      c ∈ range Sum.inr ∧ ∀ i, e i ∈ range Sum.inr) ∧
    ((∃ r > 0, T.IsSame (Target.scale ⟨C.acs, f⟩ r)) →
      (c ∈ range Sum.inr ↔ 0 < (cobordismCylinders C κ).action c) ∧
        ∀ i, e i ∈ range Sum.inr ↔ (cobordismCylinders C κ).action (e i) < 0) := by
  have hS := hs.isFramedSetting.toIsSetting
  obtain ⟨A₀, A₁, hf⟩ := hs.exists_isTwoEnded
  have hflip := h.isFlip hs.pos
  have hmem (x : Chord (conormalCone K₀ ∪ fibreCone p₀) × Bool ⊕
      Chord (conormalCone K₁ ∪ fibreCone p₁) × Bool) :
      Sum.map flipCylinder flipCylinder x ∈ range Sum.inr ↔ x ∈ range Sum.inr := by
    cases x <;> simp [flipCylinder]
  -- the ends of positive action
  have hpos {b : Fin m → ℝ} {c} {e : Fin m → _} {w : ℂ → Phase}
      (hw : IsEndDisc T (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ) b c e w) :
      (0 < (cobordismCylinders C κ).action c →
        (T.IsSame ⟨J₀, fun x => ‖x.2‖⁻¹⟩ → c ∉ range Sum.inr) ∧
        (T.IsSame (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ) → c ∈ range Sum.inr) ∧
        ((∃ r > 0, T.IsSame (Target.scale ⟨C.acs, f⟩ r)) → c ∈ range Sum.inr)) ∧
      ∀ i, 0 < (cobordismCylinders C κ).action (e i) →
        (T.IsSame ⟨J₀, fun x => ‖x.2‖⁻¹⟩ → e i ∉ range Sum.inr) ∧
        (T.IsSame (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ) → e i ∈ range Sum.inr) ∧
        ((∃ r > 0, T.IsSame (Target.scale ⟨C.acs, f⟩ r)) → e i ∉ range Sum.inr) := by
    obtain ⟨h₀, h₁, h₂⟩ := hw.level_ends hS hs.ratio_lt hf hT
    refine ⟨fun hc => ⟨fun h => ?_, fun h => ?_, fun ⟨r, hr, h⟩ => ?_⟩, fun i hi =>
      ⟨fun h => ?_, fun h => ?_, fun ⟨r, hr, h⟩ => ?_⟩⟩
    · obtain ⟨a, rfl⟩ := (h₀ h).1 hc
      simp
    · obtain ⟨a, rfl⟩ := (h₁ h).1 hc
      simp
    · obtain ⟨a, rfl⟩ := (h₂ r hr h).1 hc
      simp
    · obtain ⟨a, ha⟩ := (h₀ h).2 i hi
      simp [ha]
    · obtain ⟨a, ha⟩ := (h₁ h).2 i hi
      simp [ha]
    · obtain ⟨a, ha⟩ := (h₂ r hr h).2 i hi
      simp [ha]
  have hturn := hw.turn hS hflip.map_flip hflip.action_flip hT
  -- the ends of negative action
  have hend (i : Fin m) (hi : (cobordismCylinders C κ).action (e i) < 0) := by
    have h1 := (hpos (hturn i)).1 (by rw [hflip.action_flip]; exact neg_pos.2 hi)
    rwa [hmem] at h1
  have htop (hc : (cobordismCylinders C κ).action c < 0) (i : Fin m) := by
    have h1 := (hpos (hturn i)).2 i (by rw [if_pos rfl, hflip.action_flip]; exact neg_pos.2 hc)
    rwa [if_pos rfl, hmem] at h1
  have hm (hc : (cobordismCylinders C κ).action c < 0) : Nonempty (Fin m) := by
    by_contra hm
    rw [not_nonempty_iff] at hm
    have h1 := hw.sum_action_le hS hT
    rw [Fintype.sum_empty] at h1
    exact h1.not_gt hc
  have hne := hS.action_ne_zero
  refine ⟨fun h => ⟨?_, fun i => ?_⟩, fun h => ⟨?_, fun i => ?_⟩, fun h => ⟨?_, fun i => ?_⟩⟩
  · obtain hc | hc := (hne c).lt_or_gt
    · exact (hm hc).elim fun i => (htop hc i).1 h
    · exact ((hpos hw).1 hc).1 h
  · obtain hc | hc := (hne (e i)).lt_or_gt
    · exact (hend i hc).1 h
    · exact ((hpos hw).2 i hc).1 h
  · obtain hc | hc := (hne c).lt_or_gt
    · exact (hm hc).elim fun i => (htop hc i).2.1 h
    · exact ((hpos hw).1 hc).2.1 h
  · obtain hc | hc := (hne (e i)).lt_or_gt
    · exact (hend i hc).2.1 h
    · exact ((hpos hw).2 i hc).2.1 h
  · obtain hc | hc := (hne c).lt_or_gt
    · exact iff_of_false ((hm hc).elim fun i => (htop hc i).2.2 h) hc.not_gt
    · exact iff_of_true (((hpos hw).1 hc).2.2 h) hc
  · obtain hc | hc := (hne (e i)).lt_or_gt
    · exact iff_of_true ((hend i hc).2.2 h) hc
    · exact iff_of_false (((hpos hw).2 i hc).2.2 h) hc.not_gt

end

variable {M₁ : CountData K₁ p₁ (LinkChord K₁ p₁)} {M₀ : CountData K₀ p₀ (LinkChord K₀ p₀)}
  {τ : M₁.coordinates.FramedChord → M₀.coordinates.FramedChord}
  {cocap₁ : LinkChord K₁ p₁ → EndOperator} {cocap₀ : LinkChord K₀ p₀ → EndOperator}

/-- The degrees of the cylinders at the two ends of a cobordism. -/
def cylinderDegree : Chord (conormalCone K₀ ∪ fibreCone p₀) × Bool ⊕
    Chord (conormalCone K₁ ∪ fibreCone p₁) × Bool → ℤ :=
  Sum.elim linkDegree linkDegree

theorem cylinderDegree_flip (x : Chord (conormalCone K₀ ∪ fibreCone p₀) × Bool ⊕
    Chord (conormalCone K₁ ∪ fibreCone p₁) × Bool) :
    cylinderDegree (Sum.map flipCylinder flipCylinder x) = -cylinderDegree x := by
  cases x <;> exact linkDegree_flip _

/-- A chord at an end of a cobordism does not end where it begins. -/
theorem fst_map_neg_one_ne (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) (κ : ℝ) (x) :
    ((cobordismCylinders C κ).map x (-1)).1 ≠ ((cobordismCylinders C κ).map x 1).1 := by
  obtain x | x := x
  · exact Compactness.fst_map_neg_one_ne x
  · exact C.map.symm.injective.ne (Compactness.fst_map_neg_one_ne x)

/-- The degrees at the punctures of a disc with two positive punctures. -/
theorem sum_elim_degree (D : (C.countProductKind M₁ M₀ τ cocap₁).Disc) :
    ∑ i, (D.1.chord i).elim (fun b => -(b.degree : ℤ)) (fun a => a.degree) =
      ((C.countProductKind M₁ M₀ τ cocap₁).top D).2.degree -
        ∑ i, (((C.countProductKind M₁ M₀ τ cocap₁).chord D i).degree : ℤ) := by
  obtain ⟨⟨k, x, u, a, d, hu⟩, n, ⟨c, e⟩, hn, hc, h1, he⟩ := D
  have hk : n + 1 = k := hn
  subst hk
  dsimp only [Fin.cast_eq_self] at h1 he
  have h2 : ∑ i, (d i).elim (fun b => -(b.degree : ℤ)) (fun a => (a.degree : ℤ)) =
      ∑ i, -((e i).degree : ℤ) + c.degree := by
    rw [Fin.sum_univ_castSucc, h1]
    simp [he]
  refine h2.trans ?_
  rw [Finset.sum_neg_distrib]
  change -∑ i, ((e i).degree : ℤ) + c.degree = c.degree - ∑ i, ((e i).degree : ℤ)
  ring

/-- All cylinders are those of letters, or these with their ends exchanged. -/
theorem IsGenericProduct.exists_cylinder_eq (h : C.IsGenericProduct M₁ M₀ τ cocap₁ cocap₀)
    (hκ : 0 < κ) (x : Chord (conormalCone K₀ ∪ fibreCone p₀) × Bool ⊕
      Chord (conormalCone K₁ ∪ fibreCone p₁) × Bool) :
    (0 < (cobordismCylinders C κ).action x →
      (x ∈ range Sum.inr → ∃ a, .inr (M₁.cylinder a) = x) ∧
        (x ∉ range Sum.inr → ∃ b, .inl (M₀.cylinder b) = x)) ∧
    ((cobordismCylinders C κ).action x < 0 →
      (x ∈ range Sum.inr → ∃ a, .inr (flipCylinder (M₁.cylinder a)) = x) ∧
        (x ∉ range Sum.inr → ∃ b, .inl (flipCylinder (M₀.cylinder b)) = x)) := by
  obtain x | x := x
  · have h1 := h.lower_product.exists_cylinder_eq x
    exact ⟨fun hx => ⟨by simp, fun _ => (h1.1 hx).imp fun b => congrArg _⟩,
      fun hx => ⟨by simp, fun _ => (h1.2 hx).imp fun b => congrArg _⟩⟩
  · have h1 := h.upper_product.exists_cylinder_eq x
    exact ⟨fun hx => ⟨fun _ => (h1.1 (pos_of_mul_pos_right hx hκ.le)).imp fun b => congrArg _,
      by simp⟩, fun hx => ⟨fun _ => (h1.2 (neg_of_mul_neg_right hx hκ.le)).imp fun b => congrArg _,
      by simp⟩⟩

/-- **The three sorts of discs of a cobordism.**  Let a disc of the setting of a cobordism have
positive ends, but perhaps for one at which the boundary changes from the conormal to the fibre, and
be no cylinder.  It lies in the lower or in the upper end, with all its ends, and its top has a
larger degree than its other ends together.  Or it lies between them, with its top above if this is
positive, and another end if it is negative, and its top has at least their degree. -/
theorem IsGenericProduct.levels (h : C.IsGenericProduct M₁ M₀ τ cocap₁ cocap₀)
    (hs : C.IsProductSetting M₁ M₀ τ cocap₁ cocap₀ f κ R) (hT : T ∈ cobordismTargets C f κ)
    (hw : IsEndDisc T (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ) b c e w)
    (hsides : 0 < (cobordismCylinders C κ).action c ∧
      (∀ i, 0 < (cobordismCylinders C κ).action (e i)) ∨
        ∃ i, HasSides (cobordismCylinders C κ) (conormalCone K₀) (fibreCone p₀) b e i w)
    (hne : m = 1 →
      ∑ i, (cobordismCylinders C κ).action (e i) < (cobordismCylinders C κ).action c) :
    (T.IsSame ⟨J₀, fun x => ‖x.2‖⁻¹⟩ ∧ (c ∉ range Sum.inr ∧ ∀ i, e i ∉ range Sum.inr) ∧
        ∑ i, cylinderDegree (e i) < cylinderDegree c) ∨
      (T.IsSame (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ) ∧
        (c ∈ range Sum.inr ∧ ∀ i, e i ∈ range Sum.inr) ∧
          ∑ i, cylinderDegree (e i) < cylinderDegree c) ∨
      (∃ r > 0, T.IsSame (Target.scale ⟨C.acs, f⟩ r)) ∧
        ((c ∈ range Sum.inr ↔ 0 < (cobordismCylinders C κ).action c) ∧
          ∀ i, e i ∈ range Sum.inr ↔ (cobordismCylinders C κ).action (e i) < 0) ∧
        ∑ i, cylinderDegree (e i) ≤ cylinderDegree c := by
  obtain ⟨h₀, h₁, h₂⟩ := hs.mem_range_inr_iff h.toIsGeneric hT hw
  rcases hT with hT | hT | ⟨r, hr, hT⟩
  · refine .inl ⟨hT, h₀ hT, ?_⟩
    have h3 := h₀ hT
    simp only [← mem_compl_iff, compl_range_inr] at h3
    obtain ⟨⟨c, rfl⟩, h4⟩ := h3
    choose e' he using h4
    obtain rfl : (fun i => .inl (e' i)) = e := funext he
    refine h.lower_product.sum_linkDegree_lt hs.isSetting_lower ⟨eqOn_refl _ _, eqOn_refl _ _⟩
      ((isEndDisc_relabel_iff (V := chordCylinders _) (j := Sum.inl)
        fun i => ⟨rfl, rfl⟩).1 (Target.IsSame.isEndDisc hT hw)) ?_ hne
    exact hsides.imp_right fun ⟨i, h⟩ => ⟨i, h.action_neg, h.action_pos, h.right, h.left⟩
  · refine .inr (.inl ⟨hT, h₁ hT, ?_⟩)
    obtain ⟨⟨c, rfl⟩, h4⟩ := h₁ hT
    choose e' he using h4
    obtain rfl : (fun i => .inr (e' i)) = e := funext he
    refine h.upper_product.sum_linkDegree_lt hs.isSetting_upper ⟨eqOn_refl _ _, eqOn_refl _ _⟩
      ((isEndDisc_upper_iff C hs.pos hs.norm_map_le_iff).1 (Target.IsSame.isEndDisc hT hw))
        (hsides.imp (And.imp (pos_of_mul_pos_right · hs.pos.le) fun h i =>
          pos_of_mul_pos_right (h i) hs.pos.le) fun ⟨i, h⟩ =>
            ⟨i, (hasSides_upper_iff C hs.pos).1 h⟩) fun hm => ?_
    refine lt_of_mul_lt_mul_left ?_ hs.pos.le
    rw [Finset.mul_sum]
    exact hne hm
  · refine .inr (.inr ⟨⟨r, hr, hT⟩, h₂ ⟨r, hr, hT⟩, ?_⟩)
    have hS := hs.isFramedSetting.toIsSetting
    have hflip := h.isFlip hs.pos
    have hT' : T ∈ cobordismTargets C f κ := .inr (.inr ⟨r, hr, hT⟩)
    have hlev {m : ℕ} {b : Fin m → ℝ} {c} {e : Fin m → _} {w : ℂ → Phase}
        (hw : IsEndDisc T (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ) b c e w) :=
      (hs.mem_range_inr_iff h.toIsGeneric hT' hw).2.2 ⟨r, hr, hT⟩
    have hcyl := h.exists_cylinder_eq hs.pos
    -- one positive end
    have h3 {m : ℕ} {b : Fin m → ℝ} {c} {e : Fin m → _} {w : ℂ → Phase}
        (hw : IsEndDisc T (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ) b c e w)
        (hc : 0 < (cobordismCylinders C κ).action c)
        (he : ∀ i, 0 < (cobordismCylinders C κ).action (e i)) :
        ∑ i, cylinderDegree (e i) ≤ cylinderDegree c := by
      obtain ⟨a, rfl⟩ := ((hcyl _).1 hc).1 ((hlev hw).1.2 hc)
      choose l hl using fun i => ((hcyl _).1 (he i)).2 (((hlev hw).2 i).not.2 (he i).not_gt)
      obtain rfl : (fun i => .inl (M₀.cylinder (l i))) = e := funext hl
      have h4 := h.sum_degree_le hs.toIsCountSetting hT' hr hT hw
      change ∑ i, (M₀.degree (l i) : ℤ) ≤ M₁.degree a
      exact_mod_cast h4
    obtain ⟨hc, he⟩ | ⟨i₀, hi₀⟩ := hsides
    · exact h3 hw hc he
    obtain hc | hc := lt_or_ge 0 ((cobordismCylinders C κ).action c)
    · obtain ⟨k, σ, hσ, hd⟩ := hi₀.exists_isDoubleDisc hS
        (fun x h0 h1 => C.fst_map_neg_one_ne κ x (h1.trans h0.symm)) hw
      obtain ⟨a, rfl⟩ := ((hcyl _).1 hc).1 ((hlev hw).1.2 hc)
      obtain ⟨a', ha'⟩ := ((hcyl _).2 hi₀.action_neg).1 (((hlev hw).2 i₀).2 hi₀.action_neg)
      have he (i : Fin k) : 0 < (cobordismCylinders C κ).action (e (σ i.castSucc)) :=
        hi₀.action_pos _ (hσ ▸ σ.injective.ne (Fin.castSucc_lt_last i).ne)
      choose l hl using fun i : Fin k =>
        ((hcyl _).1 (he i)).2 (((hlev hw).2 (σ i.castSucc)).not.2 (he i).not_gt)
      rw [← ha', ← funext hl] at hd
      obtain ⟨D, hD, hDl, -, -⟩ :=
        hs.isRealisedDouble.exists_disc_of_isSame hS hT' hr hT (a := (a, a')) hd
      have h2 := D.1.two_le_of_hasIndex h.isShort h.lower.isAdmissible.1 h.upper.isAdmissible.1
        h.lower.hasMorseLinkChords (h.isRegular_product D) (D.1.hasIndex h.isShort
          h.lower.isAdmissible.1 h.upper.isAdmissible.1 h.lower.hasMorseLinkChords
            h.upper.hasMorseLinkChords)
      have h4 : ∑ i, (((C.countProductKind M₁ M₀ τ cocap₁).chord D i).degree : ℤ) =
          ∑ i, ((l i).degree : ℤ) :=
        congrArg (fun t : Σ k, (Fin k → ℝ) × (Fin k → LinkChord K₀ p₀) =>
          ∑ i, ((t.2.2 i).degree : ℤ)) hDl
      have h5 : D.1.top.degree = a.degree := congrArg (fun a => LinkChord.degree a.1) hD
      have h6 (b : LinkChord K₀ p₀) : cylinderDegree (K₁ := K₁) (p₁ := p₁) (.inl (M₀.cylinder b)) =
          b.degree := h.lower_product.linkDegree_cylinder b
      have h7 (b : LinkChord K₁ p₁) : cylinderDegree (K₀ := K₀) (p₀ := p₀) (.inr (M₁.cylinder b)) =
          b.degree := h.upper_product.linkDegree_cylinder b
      have h8 : cylinderDegree (K₀ := K₀) (p₀ := p₀) (.inr (flipCylinder (M₁.cylinder a'))) =
          -a'.degree := (cylinderDegree_flip (.inr (M₁.cylinder a'))).trans (congrArg _ (h7 a'))
      rw [sum_elim_degree, hD, h4, h5] at h2
      rw [← Equiv.sum_comp σ, Fin.sum_univ_castSucc, hσ, ← ha', h7, h8]
      simp only [← hl, h6]
      linarith
    · have h4 := hw.turn hS hflip.map_flip hflip.action_flip hT' i₀
      have h5 := sum_turn cylinderDegree_flip e i₀ c
      have h6 := h3 h4 ?_ fun i => ?_
      · linarith
      · rw [hflip.action_flip]
        exact neg_pos.2 hi₀.action_neg
      · split_ifs with hi
        · rw [hflip.action_flip]
          exact neg_pos.2 (hc.lt_of_ne (hS.action_ne_zero c))
        · exact hi₀.action_pos i hi

/-- **A disc on a shortest chord is a cylinder**: a disc whose ends are all above, with a chord of
degree zero from the point to the knot at infinity. -/
theorem IsGenericProduct.eq_of_isToKnot (h : C.IsGenericProduct M₁ M₀ τ cocap₁ cocap₀)
    (hs : C.IsProductSetting M₁ M₀ τ cocap₁ cocap₀ f κ R) (hT : T ∈ cobordismTargets C f κ)
    {a : LinkChord K₁ p₁} (ha : a.IsToKnot) (ha₀ : a.degree = 0)
    (hw : IsEndDisc T (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ) b
      (.inr (M₁.cylinder a)) e w)
    (he : ∀ i, e i ∈ range Sum.inr ∧ 0 < (cobordismCylinders C κ).action (e i)) :
    m = 1 ∧ ∑ i, (cobordismCylinders C κ).action (e i) =
      (cobordismCylinders C κ).action (.inr (M₁.cylinder a)) := by
  have hS := hs.isFramedSetting.toIsSetting
  by_contra hcon
  obtain ⟨-, ⟨h2, -⟩, -⟩ | ⟨-, -, h2⟩ | ⟨-, ⟨-, h2⟩, -⟩ := h.levels hs hT hw
    (.inl ⟨mul_pos hs.pos (M₁.chord a).length_pos, fun i => (he i).2⟩)
      fun hm => (hw.sum_action_le hS hT).lt_of_ne fun h1 => hcon ⟨hm, h1⟩
  · exact h2 ⟨_, rfl⟩
  · have h3 : cylinderDegree (K₀ := K₀) (p₀ := p₀) (.inr (M₁.cylinder a)) = 0 :=
      (h.upper_product.linkDegree_cylinder a).trans (congrArg _ ha₀)
    refine (Finset.sum_nonneg fun i _ => ?_).not_gt (h2.trans_eq h3)
    obtain ⟨b, hb⟩ := ((h.exists_cylinder_eq hs.pos _).1 (he i).2).1 (he i).1
    rw [← hb]
    exact (Nat.cast_nonneg _).trans_eq (h.upper_product.linkDegree_cylinder b).symm
  · have : IsEmpty (Fin m) := ⟨fun i => ((h2 i).1 (he i).1).not_gt (he i).2⟩
    have h3 := h.fst_curve.2 (M₁.chord a)
    have hp := h.upper.hasMorseLinkChords.notMem
    rw [h.upper_product.chord_eq] at h3
    refine ((hs.isFramedSetting.isFramedDisc hw).fst_curve_ne isEmptyElim fun _ h4 => ?_).1 ?_
    · obtain ⟨-, s, hs, -⟩ := ha
      rw [CountData.cylinder, h.upper_product.chord_eq, h3.2, C.symm_eq_point_iff] at h4
      exact hp s (hs.trans h4)
    · rw [CountData.cylinder, h.upper_product.chord_eq, h3.1, C.symm_eq_point_iff]
      exact ha.1.1

/-- **A disc with a shortest chord at a second positive end is a cylinder**: a disc whose ends are
all above, with a second positive end at a chord of degree one from the knot to the point, and with
a negative end at infinity. -/
theorem IsGenericProduct.eq_of_hasSides (h : C.IsGenericProduct M₁ M₀ τ cocap₁ cocap₀)
    (hs : C.IsProductSetting M₁ M₀ τ cocap₁ cocap₀ f κ R) (hT : T ∈ cobordismTargets C f κ)
    {a : LinkChord K₁ p₁} (ha : a.degree = 1)
    (hw : IsEndDisc T (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ) b c e w)
    {i : Fin m} (hi : HasSides (cobordismCylinders C κ) (conormalCone K₀) (fibreCone p₀) b e i w)
    (hc : (cobordismCylinders C κ).action c < 0) (hcA : c ∈ range Sum.inr)
    (he : ∀ i, e i ∈ range Sum.inr) (hei : e i = .inr (flipCylinder (M₁.cylinder a))) :
    m = 1 ∧ ∑ i, (cobordismCylinders C κ).action (e i) = (cobordismCylinders C κ).action c := by
  have hS := hs.isFramedSetting.toIsSetting
  by_contra hcon
  obtain ⟨-, ⟨h2, -⟩, -⟩ | ⟨-, -, h2⟩ | ⟨-, ⟨h2, -⟩, -⟩ := h.levels hs hT hw (.inr ⟨i, hi⟩)
      fun hm => (hw.sum_action_le hS hT).lt_of_ne fun h1 => hcon ⟨hm, h1⟩
  · exact h2 hcA
  · obtain ⟨c, rfl⟩ := ((h.exists_cylinder_eq hs.pos _).2 hc).1 hcA
    obtain ⟨k, σ, -, hd⟩ :=
      hi.exists_isDoubleDisc hS (fun x h0 h1 => C.fst_map_neg_one_ne κ x (h1.trans h0.symm)) hw
    have hp := h.upper.hasMorseLinkChords.notMem
    have h3 : c.IsFromKnot := by
      have h3 := hd.fst_curve_top hs.isFramedSetting
      have h4 := h.fst_curve_flip (M₁.chord c)
      rw [h.upper_product.chord_eq] at h4
      rw [CountData.cylinder, flipCylinder, h.upper_product.chord_eq, Bool.not_false, h4.1, h4.2,
        ne_eq, C.symm_eq_point_iff, C.symm_eq_point_iff] at h3
      exact LinkChord.isFromKnot_of_fst_eq hp h3
    have h4 : 1 ≤ c.degree := by
      obtain ⟨s, -, -, h4⟩ := h3.exists_parameter hp
      rw [h4]
      split_ifs <;> simp
    have h5 (b : LinkChord K₁ p₁) : cylinderDegree (K₀ := K₀) (p₀ := p₀)
        (.inr (flipCylinder (M₁.cylinder b))) = -b.degree := (cylinderDegree_flip
      (.inr (M₁.cylinder b))).trans (congrArg _ (h.upper_product.linkDegree_cylinder b))
    have h6 : 0 ≤ ∑ j ∈ Finset.univ.erase i, cylinderDegree (e j) :=
      Finset.sum_nonneg fun j hj => by
        obtain ⟨b, hb⟩ := ((h.exists_cylinder_eq hs.pos _).1
          (hi.action_pos j (Finset.ne_of_mem_erase hj))).1 (he j)
        rw [← hb]
        exact (Nat.cast_nonneg _).trans_eq (h.upper_product.linkDegree_cylinder b).symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hei, h5, h5] at h2
    omega
  · exact (h2.1 hcA).not_gt hc

end KnotContact.Cobordism
