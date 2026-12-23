/-
Disjoint arcs and tripods in a Jordan domain with the same ends.
-/
import Canon.Lemmas.Jordan.CutHomeomorph

/-!
# Disjoint arcs and tripods in a Jordan domain

Finitely many disjoint crosscuts of a Jordan curve are given, and some of them carry a leg: an arc
from an inner point of the crosscut to a third point of the curve.  Two such families whose ends
are the same are carried onto each other by a homeomorphism of the plane that does not move the
points off the inside of the curve.

## Main definitions

* `Jordan.IsTripodFamily`: the families of crosscuts with legs.

## Main results

* `Jordan.exists_homeomorph_cell_of_tripods`: a homeomorphism of the curves extends to the cells.
* `Jordan.exists_homeomorph_of_tripods`: the homeomorphism of the plane.
-/

open Set Topology

namespace Jordan

variable {J J₁ J₂ L M : Set ℂ} {p q r c : ℂ}

/-- A leg that begins at an inner point of a crosscut lies in the cell on its side. -/
theorem IsCut.leg_subset_left (h : IsCut J J₁ J₂ L p q) (hM : IsArc M c r)
    (hMJ : M ⊆ inside J ∪ {r}) (hr : r ∈ J₁) (hML : L ∩ M = {c}) :
    M ⊆ inside (J₁ ∪ L) ∪ {c, r} := by
  have hrL : r ∉ L := fun hrL => hM.ne.symm (by
    have : r ∈ L ∩ M := ⟨hrL, hM.right_mem⟩
    rwa [hML] at this)
  have hsub : M \ {c, r} ⊆ inside (J₁ ∪ L) ∪ inside (J₂ ∪ L) := by
    rintro z ⟨hz, hzne⟩
    rw [mem_insert_iff, not_or] at hzne
    have hzJ : z ∈ inside J := (hMJ hz).resolve_right hzne.2
    rw [h.inside_eq] at hzJ
    rcases hzJ with hzJ | hzJ
    · exact hzJ
    · exact absurd (hML.subset ⟨hzJ.1, hz⟩) hzne.1
  rcases hM.isPreconnected_diff.subset_or_subset h.isJordanCurve_left.isOpen_inside
    h.isJordanCurve_right.isOpen_inside h.disjoint_inside hsub with h₁ | h₂
  · intro z hz
    by_cases hz' : z ∈ ({c, r} : Set ℂ)
    · exact Or.inr hz'
    · exact Or.inl (h₁ ⟨hz, hz'⟩)
  · have hr' : r ∈ cell (J₂ ∪ L) := by
      rw [h.isJordanCurve_right.cell_eq_closure]
      exact closure_mono h₂ hM.right_mem_closure_diff
    rcases hr' with hr' | hr' | hr'
    · exact absurd (h.left_subset hr)
        (disjoint_left.1 (Jordan.disjoint_inside J) (h.inside_right_subset hr'))
    · have : r ∈ ({p, q} : Set ℂ) := h.inter_eq ▸ (⟨hr, hr'⟩ : r ∈ J₁ ∩ J₂)
      rcases this with rfl | rfl
      · exact absurd h.arc.left_mem hrL
      · exact absurd h.arc.right_mem hrL
    · exact absurd hr' hrL

/-- A leg off a crosscut that begins in one of the two cells stays there. -/
theorem IsCut.leg_subset_of_mem (h : IsCut J J₁ J₂ L p q) (hM : IsArc M c r)
    (hMJ : M ⊆ inside J ∪ {r}) (hr : r ∈ J) (hML : Disjoint L M) (hc : c ∈ inside (J₁ ∪ L)) :
    M ⊆ inside (J₁ ∪ L) ∪ {r} ∧ r ∈ J₁ := by
  have hsub : M \ {c, r} ⊆ inside (J₁ ∪ L) ∪ inside (J₂ ∪ L) := by
    rintro z ⟨hz, hzne⟩
    rw [mem_insert_iff, not_or] at hzne
    have hzJ : z ∈ inside J := (hMJ hz).resolve_right hzne.2
    rw [h.inside_eq] at hzJ
    rcases hzJ with hzJ | hzJ
    · exact hzJ
    · exact absurd hz (disjoint_left.1 hML hzJ.1)
  have h₁ : M \ {c, r} ⊆ inside (J₁ ∪ L) := by
    rcases hM.isPreconnected_diff.subset_or_subset h.isJordanCurve_left.isOpen_inside
      h.isJordanCurve_right.isOpen_inside h.disjoint_inside hsub with h₁ | h₂
    · exact h₁
    · have hc' : c ∈ cell (J₂ ∪ L) := by
        rw [h.isJordanCurve_right.cell_eq_closure]
        exact closure_mono h₂ hM.left_mem_closure_diff
      exact absurd hc' (disjoint_left.1 h.disjoint_inside_cell hc)
  refine ⟨fun z hz => ?_, ?_⟩
  · by_cases hzr : z = r
    · exact Or.inr hzr
    · by_cases hzc : z = c
      · exact Or.inl (hzc ▸ hc)
      · exact Or.inl (h₁ ⟨hz, by simp [hzc, hzr]⟩)
  · have hr' : r ∈ cell (J₁ ∪ L) := by
      rw [h.isJordanCurve_left.cell_eq_closure]
      exact closure_mono h₁ hM.right_mem_closure_diff
    rcases hr' with hr' | hr' | hr'
    · exact absurd hr (disjoint_left.1 (Jordan.disjoint_inside J) (h.inside_left_subset hr'))
    · exact hr'
    · exact absurd hM.right_mem (disjoint_left.1 hML hr')

/-- An inner point of an arc goes to an inner point of another arc by a homeomorphism of the
arcs. -/
theorem IsArc.exists_map_of_mem {A B : Set ℂ} {p q p' q' x y : ℂ} (hA : IsArc A p q)
    (hB : IsArc B p' q') (hx : x ∈ A) (hxp : x ≠ p) (hxq : x ≠ q) (hy : y ∈ B) (hyp : y ≠ p')
    (hyq : y ≠ q') :
    ∃ g : ℂ → ℂ, ContinuousOn g A ∧ InjOn g A ∧ g '' A = B ∧ g p = p' ∧ g q = q' ∧ g x = y := by
  obtain ⟨A₁, A₂, hA₁, hA₂, rfl, hAi⟩ := hA.exists_split hx hxp hxq
  obtain ⟨B₁, B₂, hB₁, hB₂, rfl, hBi⟩ := hB.exists_split hy hyp hyq
  obtain ⟨g₁, hg₁, hi₁, him₁, hp₁, hx₁⟩ := hA₁.exists_map hB₁
  obtain ⟨g₂, hg₂, hi₂, him₂, hx₂, hq₂⟩ := hA₂.exists_map hB₂
  obtain ⟨k, hk, hki, hk₁, hk₂⟩ := exists_glue_of_isClosed hA₁.isClosed hA₂.isClosed hg₁ hg₂ hi₁
    hi₂ (by
      rw [hAi]
      rintro z rfl
      rw [hx₁, hx₂]) (by rw [him₁, him₂, hBi, hAi, image_singleton, hx₁])
  exact ⟨k, hk, hki, by rw [image_union, hk₁.image_eq, hk₂.image_eq, him₁, him₂],
    (hk₁ hA₁.left_mem).trans hp₁, (hk₂ hA₂.right_mem).trans hq₂, (hk₁ hA₁.right_mem).trans hx₁⟩

/-- Pairwise disjoint crosscuts `L i` of a Jordan curve, from `p i` to `q i` for `i ∈ s`, some of
which carry a leg: for `i ∈ t`, the arc `M i` from an inner point `c i` of the crosscut to the
point `r i` of the curve. -/
structure IsTripodFamily {ι : Type*} (J : Set ℂ) (s t : Finset ι) (L M : ι → Set ℂ)
    (p q r c : ι → ℂ) : Prop where
  /-- The legs belong to crosscuts of the family. -/
  subset : t ⊆ s
  /-- The crosscuts are arcs. -/
  isArc : ∀ i ∈ s, IsArc (L i) (p i) (q i)
  /-- The crosscuts run inside the curve. -/
  arc_subset : ∀ i ∈ s, L i ⊆ inside J ∪ {p i, q i}
  /-- The crosscuts begin on the curve. -/
  left_mem : ∀ i ∈ s, p i ∈ J
  /-- The crosscuts end on the curve. -/
  right_mem : ∀ i ∈ s, q i ∈ J
  /-- The legs are arcs. -/
  leg : ∀ i ∈ t, IsArc (M i) (c i) (r i)
  /-- The legs run inside the curve. -/
  leg_subset : ∀ i ∈ t, M i ⊆ inside J ∪ {r i}
  /-- The legs end on the curve. -/
  leg_mem : ∀ i ∈ t, r i ∈ J
  /-- A leg meets its crosscut at its first point only. -/
  inter : ∀ i ∈ t, L i ∩ M i = {c i}
  /-- The crosscuts are disjoint. -/
  disjoint : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (L i) (L j)
  /-- The legs do not meet the other crosscuts. -/
  disjoint_leg : ∀ i ∈ s, ∀ j ∈ t, i ≠ j → Disjoint (L i) (M j)
  /-- The legs are disjoint. -/
  disjoint_legs : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (M i) (M j)

namespace IsTripodFamily

variable {ι : Type*} {s t : Finset ι} {L M : ι → Set ℂ} {p q r c : ι → ℂ}

/-- Only the ends and the points in the family count. -/
theorem congr (h : IsTripodFamily J s t L M p q r c) {p' q' r' c' : ι → ℂ}
    (hp : ∀ i ∈ s, p' i = p i) (hq : ∀ i ∈ s, q' i = q i) (hr : ∀ i ∈ t, r' i = r i)
    (hc : ∀ i ∈ t, c' i = c i) : IsTripodFamily J s t L M p' q' r' c' where
  subset := h.subset
  isArc i hi := by rw [hp i hi, hq i hi]; exact h.isArc i hi
  arc_subset i hi := by rw [hp i hi, hq i hi]; exact h.arc_subset i hi
  left_mem i hi := by rw [hp i hi]; exact h.left_mem i hi
  right_mem i hi := by rw [hq i hi]; exact h.right_mem i hi
  leg i hi := by rw [hc i hi, hr i hi]; exact h.leg i hi
  leg_subset i hi := by rw [hr i hi]; exact h.leg_subset i hi
  leg_mem i hi := by rw [hr i hi]; exact h.leg_mem i hi
  inter i hi := by rw [hc i hi]; exact h.inter i hi
  disjoint := h.disjoint
  disjoint_leg := h.disjoint_leg
  disjoint_legs := h.disjoint_legs

/-- The leg begins inside the curve. -/
theorem mem_inside (h : IsTripodFamily J s t L M p q r c) {i : ι} (hi : i ∈ t) : c i ∈ inside J :=
  (h.leg_subset i hi (h.leg i hi).left_mem).resolve_right (h.leg i hi).ne

variable {i₀ : ι}

/-- The crosscuts and legs on the first side of a crosscut. -/
theorem side (h : IsTripodFamily J s t L M p q r c) {J₁ J₂ : Set ℂ} (hi₀ : i₀ ∈ s)
    (hcut : IsCut J J₁ J₂ (L i₀) (p i₀) (q i₀)) {i : ι} (hi : i ∈ s) (hne : i ≠ i₀)
    (hp : p i ∉ J₂) :
    L i ⊆ inside (J₁ ∪ L i₀) ∪ {p i, q i} ∧ p i ∈ J₁ ∧ q i ∈ J₁ ∧
      (i ∈ t → M i ⊆ inside (J₁ ∪ L i₀) ∪ {r i} ∧ r i ∈ J₁) := by
  have hL := (hcut.crosscut_left_or_right (h.isArc i hi) (h.arc_subset i hi) (h.left_mem i hi)
    (h.right_mem i hi) (h.disjoint i hi i₀ hi₀ hne)).resolve_right fun h' => hp h'.2.1
  refine ⟨hL.1, hL.2.1, hL.2.2, fun hit => ?_⟩
  refine hcut.leg_subset_of_mem (h.leg i hit) (h.leg_subset i hit) (h.leg_mem i hit)
    (h.disjoint_leg i₀ hi₀ i hit hne.symm) ?_
  have hci := h.mem_inside hit
  have hcL : c i ∈ L i := by
    have : c i ∈ L i ∩ M i := by rw [h.inter i hit]; rfl
    exact this.1
  refine (hL.1 hcL).resolve_right ?_
  rintro (he | he)
  · exact disjoint_left.1 (Jordan.disjoint_inside J) hci (he ▸ h.left_mem i hi)
  · exact disjoint_left.1 (Jordan.disjoint_inside J) hci (he ▸ h.right_mem i hi)

open Classical in
/-- The cell on the side of the leg: the leg is a crosscut of it. -/
theorem left (h : IsTripodFamily J s t L M p q r c) {J₁ J₂ : Set ℂ} (hi₀ : i₀ ∈ t)
    (hcut : IsCut J J₁ J₂ (L i₀) (p i₀) (q i₀)) (hr : r i₀ ∈ J₁) :
    IsTripodFamily (J₁ ∪ L i₀) (insert i₀ ((s.erase i₀).filter fun i => p i ∉ J₂))
      ((t.erase i₀).filter fun i => p i ∉ J₂) (Function.update L i₀ (M i₀)) M
      (Function.update p i₀ (c i₀)) (Function.update q i₀ (r i₀)) r c := by
  have hi₀s := h.subset hi₀
  have key : ∀ i ∈ insert i₀ ((s.erase i₀).filter fun i => p i ∉ J₂),
      i = i₀ ∨ i ≠ i₀ ∧ i ∈ s ∧ p i ∉ J₂ := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_erase] at hi
    tauto
  have keyt : ∀ i ∈ (t.erase i₀).filter fun i => p i ∉ J₂, i ≠ i₀ ∧ i ∈ t ∧ p i ∉ J₂ := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_erase] at hi
    tauto
  have hcL : c i₀ ∈ L i₀ := by
    have : c i₀ ∈ L i₀ ∩ M i₀ := by rw [h.inter i₀ hi₀]; rfl
    exact this.1
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi j hj hij => ?_,
    fun i hi j hj hij => ?_, fun i hi j hj hij => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := keyt i hi
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_erase]
    exact Or.inr ⟨⟨h₁, h.subset h₂⟩, h₃⟩
  · obtain rfl | ⟨h₁, h₂, h₃⟩ := key i hi
    · simpa using h.leg i hi₀
    · simpa [h₁] using h.isArc i h₂
  · obtain rfl | ⟨h₁, h₂, h₃⟩ := key i hi
    · simpa using hcut.leg_subset_left (h.leg i hi₀) (h.leg_subset i hi₀) hr (h.inter i hi₀)
    · simpa [h₁] using (h.side hi₀s hcut h₂ h₁ h₃).1
  · obtain rfl | ⟨h₁, h₂, h₃⟩ := key i hi
    · simpa using Or.inr hcL
    · simpa [h₁] using Or.inl (h.side hi₀s hcut h₂ h₁ h₃).2.1
  · obtain rfl | ⟨h₁, h₂, h₃⟩ := key i hi
    · simpa using Or.inl hr
    · simpa [h₁] using Or.inl (h.side hi₀s hcut h₂ h₁ h₃).2.2.1
  · exact h.leg i (keyt i hi).2.1
  · obtain ⟨h₁, h₂, h₃⟩ := keyt i hi
    exact ((h.side hi₀s hcut (h.subset h₂) h₁ h₃).2.2.2 h₂).1
  · obtain ⟨h₁, h₂, h₃⟩ := keyt i hi
    exact Or.inl ((h.side hi₀s hcut (h.subset h₂) h₁ h₃).2.2.2 h₂).2
  · obtain ⟨h₁, h₂, h₃⟩ := keyt i hi
    simpa [h₁] using h.inter i h₂
  · obtain rfl | ⟨h₁, h₂, h₃⟩ := key i hi
    · obtain rfl | ⟨h₁', h₂', h₃'⟩ := key j hj
      · exact absurd rfl hij
      · simpa [h₁'] using (h.disjoint_leg j h₂' i hi₀ h₁').symm
    · obtain rfl | ⟨h₁', h₂', h₃'⟩ := key j hj
      · simpa [h₁] using h.disjoint_leg i h₂ j hi₀ h₁
      · simpa [h₁, h₁'] using h.disjoint i h₂ j h₂' hij
  · obtain ⟨h₁', h₂', h₃'⟩ := keyt j hj
    obtain rfl | ⟨h₁, h₂, h₃⟩ := key i hi
    · simpa using h.disjoint_legs i hi₀ j h₂' hij
    · simpa [h₁] using h.disjoint_leg i h₂ j h₂' hij
  · exact h.disjoint_legs i (keyt i hi).2.1 j (keyt j hj).2.1 hij

open Classical in
/-- The cell on the other side of the leg. -/
theorem right (h : IsTripodFamily J s t L M p q r c) {J₁ J₂ : Set ℂ} (hi₀ : i₀ ∈ t)
    (hcut : IsCut J J₁ J₂ (L i₀) (p i₀) (q i₀)) :
    IsTripodFamily (J₂ ∪ L i₀) ((s.erase i₀).filter fun i => p i ∈ J₂)
      ((t.erase i₀).filter fun i => p i ∈ J₂) L M p q r c := by
  have hi₀s := h.subset hi₀
  have key : ∀ i ∈ (s.erase i₀).filter fun i => p i ∈ J₂, i ≠ i₀ ∧ i ∈ s ∧ p i ∉ J₁ := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_erase] at hi
    exact ⟨hi.1.1, hi.1.2, hcut.symm.notMem_right_of_mem_left (h.disjoint i hi.1.2 i₀ hi₀s hi.1.1)
      (h.isArc i hi.1.2).left_mem hi.2⟩
  have hss : ∀ i ∈ (t.erase i₀).filter fun i => p i ∈ J₂,
      i ∈ (s.erase i₀).filter fun i => p i ∈ J₂ := fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_erase] at hi ⊢
    exact ⟨⟨hi.1.1, h.subset hi.1.2⟩, hi.2⟩
  have ht : ∀ i ∈ (t.erase i₀).filter fun i => p i ∈ J₂, i ∈ t := fun i hi =>
    Finset.mem_of_mem_erase (Finset.mem_of_mem_filter i hi)
  have hside : ∀ i ∈ (s.erase i₀).filter fun i => p i ∈ J₂,
      L i ⊆ inside (J₂ ∪ L i₀) ∪ {p i, q i} ∧ p i ∈ J₂ ∧ q i ∈ J₂ ∧
        (i ∈ t → M i ⊆ inside (J₂ ∪ L i₀) ∪ {r i} ∧ r i ∈ J₂) := fun i hi =>
    h.side hi₀s hcut.symm (key i hi).2.1 (key i hi).1 (key i hi).2.2
  exact ⟨hss, fun i hi => h.isArc i (key i hi).2.1, fun i hi => (hside i hi).1,
    fun i hi => Or.inl (hside i hi).2.1, fun i hi => Or.inl (hside i hi).2.2.1,
    fun i hi => h.leg i (ht i hi), fun i hi => ((hside i (hss i hi)).2.2.2 (ht i hi)).1,
    fun i hi => Or.inl ((hside i (hss i hi)).2.2.2 (ht i hi)).2, fun i hi => h.inter i (ht i hi),
    fun i hi j hj => h.disjoint i (key i hi).2.1 j (key j hj).2.1,
    fun i hi j hj => h.disjoint_leg i (key i hi).2.1 j (ht j hj),
    fun i hi j hj => h.disjoint_legs i (ht i hi) j (ht j hj)⟩

end IsTripodFamily

/-- **The Schoenflies theorem with disjoint arcs and tripods.**  Let `h₀` be a homeomorphism from
the Jordan curve `J` onto the Jordan curve `J'`, and let two families of disjoint crosscuts with
legs have corresponding ends.  Then `h₀` extends to a homeomorphism between the closed Jordan
domains which carries the first family onto the second. -/
theorem exists_homeomorph_cell_of_tripods {ι : Type*} (t : Finset ι) :
    ∀ (s : Finset ι) {J J' : Set ℂ} {h₀ : ℂ → ℂ} (_ : IsJordanCurve J) (_ : IsJordanCurve J')
      (_ : ContinuousOn h₀ J) (_ : InjOn h₀ J) (_ : h₀ '' J = J') (L L' M M' : ι → Set ℂ)
      (p q r c c' : ι → ℂ) (_ : IsTripodFamily J s t L M p q r c)
      (_ : IsTripodFamily J' s t L' M' (h₀ ∘ p) (h₀ ∘ q) (h₀ ∘ r) c'),
      ∃ H : ℂ → ℂ, ContinuousOn H (cell J) ∧ InjOn H (cell J) ∧ H '' cell J = cell J' ∧
        EqOn H h₀ J ∧ (∀ i ∈ s, H '' L i = L' i) ∧ ∀ i ∈ t, H '' M i = M' i := by
  classical
  induction t using Finset.strongInduction with
  | H t ih =>
  intro s J J' h₀ hJ hJ' hc hinj himg L L' M M' p q r c c' h h'
  rcases t.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · obtain ⟨H, hHc, hHi, hHm, hHe, hHL⟩ := exists_homeomorph_cell_of_crosscuts s hJ hJ' hc hinj
      himg L L' p q h.isArc h.arc_subset h.left_mem h.right_mem h.disjoint h'.isArc h'.arc_subset
      h'.disjoint
    exact ⟨H, hHc, hHi, hHm, hHe, hHL, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  have hi₀s := h.subset hi₀
  -- cut along the crosscut `L i₀`, the leg being on the side of `J₁`
  obtain ⟨J₁, J₂, hcut, hr⟩ : ∃ J₁ J₂, IsCut J J₁ J₂ (L i₀) (p i₀) (q i₀) ∧ r i₀ ∈ J₁ := by
    obtain ⟨J₁, J₂, h₁, h₂, hun, hint⟩ :=
      hJ.exists_arcs (h.left_mem i₀ hi₀s) (h.right_mem i₀ hi₀s) (h.isArc i₀ hi₀s).ne
    have hcut : IsCut J J₁ J₂ (L i₀) (p i₀) (q i₀) :=
      ⟨hJ, h₁, h₂, hun, hint, h.isArc i₀ hi₀s, h.arc_subset i₀ hi₀s⟩
    have hr := h.leg_mem i₀ hi₀
    rw [← hun] at hr
    rcases hr with hr | hr
    · exact ⟨J₁, J₂, hcut, hr⟩
    · exact ⟨J₂, J₁, hcut.symm, hr⟩
  have hJ₁J : J₁ ⊆ J := hcut.left_subset
  have hJ₂J : J₂ ⊆ J := hcut.right_subset
  have hcut' : IsCut J' (h₀ '' J₁) (h₀ '' J₂) (L' i₀) (h₀ (p i₀)) (h₀ (q i₀)) :=
    ⟨hJ', hcut.left.image (hc.mono hJ₁J) (hinj.mono hJ₁J),
      hcut.right.image (hc.mono hJ₂J) (hinj.mono hJ₂J),
      by rw [← image_union, hcut.union_eq, himg],
      by rw [← hinj.image_inter hJ₁J hJ₂J, hcut.inter_eq, image_pair],
      h'.isArc i₀ hi₀s, h'.arc_subset i₀ hi₀s⟩
  -- a homeomorphism of the crosscuts which respects the branching point
  have hmem : ∀ {K : Set ℂ} {L M : ι → Set ℂ} {p q r c : ι → ℂ}, IsTripodFamily K s t L M p q r c →
      c i₀ ∈ L i₀ ∧ c i₀ ≠ p i₀ ∧ c i₀ ≠ q i₀ := fun {K L M p q r c} h => by
    have hci := h.mem_inside hi₀
    refine ⟨(h.inter i₀ hi₀ ▸ mem_singleton _ : c i₀ ∈ L i₀ ∩ M i₀).1, fun he => ?_, fun he => ?_⟩
    · exact disjoint_left.1 (Jordan.disjoint_inside K) hci (he ▸ h.left_mem i₀ hi₀s)
    · exact disjoint_left.1 (Jordan.disjoint_inside K) hci (he ▸ h.right_mem i₀ hi₀s)
  obtain ⟨g, hgc, hgi, hgm, hgp, hgq, hgx⟩ := (h.isArc i₀ hi₀s).exists_map_of_mem
    (h'.isArc i₀ hi₀s) (hmem h).1 (hmem h).2.1 (hmem h).2.2 (hmem h').1 (hmem h').2.1 (hmem h').2.2
  obtain ⟨k₁, hk₁c, hk₁i, hk₁m, hk₁, hk₁L⟩ := hcut.exists_glue_left hcut' (hc.mono hJ₁J)
    (hinj.mono hJ₁J) rfl rfl rfl hgc hgi hgm hgp hgq
  obtain ⟨k₂, hk₂c, hk₂i, hk₂m, hk₂, hk₂L⟩ := hcut.symm.exists_glue_left hcut'.symm
    (hc.mono hJ₂J) (hinj.mono hJ₂J) rfl rfl rfl hgc hgi hgm hgp hgq
  have hiff : ∀ i ∈ s, (h₀ ∘ p) i ∈ h₀ '' J₂ ↔ p i ∈ J₂ := fun i hi =>
    hinj.mem_image_iff hJ₂J (h.left_mem i hi)
  -- the two cells, by induction
  have hs₁ : (s.erase i₀).filter (fun i => (h₀ ∘ p) i ∉ h₀ '' J₂) =
      (s.erase i₀).filter fun i => p i ∉ J₂ :=
    Finset.filter_congr fun i hi => not_congr (hiff i (Finset.mem_of_mem_erase hi))
  have ht₁ : (t.erase i₀).filter (fun i => (h₀ ∘ p) i ∉ h₀ '' J₂) =
      (t.erase i₀).filter fun i => p i ∉ J₂ :=
    Finset.filter_congr fun i hi => not_congr (hiff i (h.subset (Finset.mem_of_mem_erase hi)))
  have hs₂ : (s.erase i₀).filter (fun i => (h₀ ∘ p) i ∈ h₀ '' J₂) =
      (s.erase i₀).filter fun i => p i ∈ J₂ :=
    Finset.filter_congr fun i hi => hiff i (Finset.mem_of_mem_erase hi)
  have ht₂ : (t.erase i₀).filter (fun i => (h₀ ∘ p) i ∈ h₀ '' J₂) =
      (t.erase i₀).filter fun i => p i ∈ J₂ :=
    Finset.filter_congr fun i hi => hiff i (h.subset (Finset.mem_of_mem_erase hi))
  have hF₁ := h'.left hi₀ hcut' (mem_image_of_mem h₀ hr)
  rw [hs₁, ht₁] at hF₁
  have hF₂ := h'.right hi₀ hcut'
  rw [hs₂, ht₂] at hF₂
  have side₁ : ∀ i ∈ (s.erase i₀).filter (fun i => p i ∉ J₂), i ≠ i₀ ∧ i ∈ s ∧
      L i ⊆ inside (J₁ ∪ L i₀) ∪ {p i, q i} ∧ p i ∈ J₁ ∧ q i ∈ J₁ ∧
        (i ∈ t → M i ⊆ inside (J₁ ∪ L i₀) ∪ {r i} ∧ r i ∈ J₁) := fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_erase] at hi
    exact ⟨hi.1.1, hi.1.2, h.side hi₀s hcut hi.1.2 hi.1.1 hi.2⟩
  have side₂ : ∀ i ∈ (s.erase i₀).filter (fun i => p i ∈ J₂), i ≠ i₀ ∧ i ∈ s ∧
      L i ⊆ inside (J₂ ∪ L i₀) ∪ {p i, q i} ∧ p i ∈ J₂ ∧ q i ∈ J₂ ∧
        (i ∈ t → M i ⊆ inside (J₂ ∪ L i₀) ∪ {r i} ∧ r i ∈ J₂) := fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_erase] at hi
    exact ⟨hi.1.1, hi.1.2, h.side hi₀s hcut.symm hi.1.2 hi.1.1
      (hcut.symm.notMem_right_of_mem_left (h.disjoint i hi.1.2 i₀ hi₀s hi.1.1)
        (h.isArc i hi.1.2).left_mem hi.2)⟩
  have hts : ∀ {P : ι → Prop} [DecidablePred P] {i : ι}, i ∈ (t.erase i₀).filter P →
      i ∈ t ∧ i ∈ (s.erase i₀).filter P := fun {P _ i} hi => by
    simp only [Finset.mem_filter, Finset.mem_erase] at hi ⊢
    exact ⟨hi.1.2, ⟨hi.1.1, h.subset hi.1.2⟩, hi.2⟩
  have hss : ∀ (P : ι → Prop) [DecidablePred P], (t.erase i₀).filter P ⊂ t := fun P _ =>
    Finset.ssubset_of_subset_of_ssubset (Finset.filter_subset _ _) (Finset.erase_ssubset hi₀)
  have hF₁' := hF₁.congr (p' := k₁ ∘ Function.update p i₀ (c i₀))
    (q' := k₁ ∘ Function.update q i₀ (r i₀)) (r' := k₁ ∘ r) (c' := c')
    (fun i hi => by
      rcases Finset.mem_insert.1 hi with rfl | hi
      · simp [hk₁L (hmem h).1, hgx]
      · simp [(side₁ i hi).1, hk₁ (side₁ i hi).2.2.2.1])
    (fun i hi => by
      rcases Finset.mem_insert.1 hi with rfl | hi
      · simp [hk₁ hr]
      · simp [(side₁ i hi).1, hk₁ (side₁ i hi).2.2.2.2.1])
    (fun i hi => hk₁ ((side₁ i (hts hi).2).2.2.2.2.2 (hts hi).1).2) fun _ _ => rfl
  have hF₂' := hF₂.congr (p' := k₂ ∘ p) (q' := k₂ ∘ q) (r' := k₂ ∘ r) (c' := c')
    (fun i hi => hk₂ (side₂ i hi).2.2.2.1) (fun i hi => hk₂ (side₂ i hi).2.2.2.2.1)
    (fun i hi => hk₂ ((side₂ i (hts hi).2).2.2.2.2.2 (hts hi).1).2) fun _ _ => rfl
  obtain ⟨H₁, hH₁c, hH₁i, hH₁m, hH₁e, hH₁L, hH₁M⟩ := ih _ (hss _) _ hcut.isJordanCurve_left
    hcut'.isJordanCurve_left hk₁c hk₁i hk₁m _ _ M M' _ _ r c c' (h.left hi₀ hcut hr) hF₁'
  obtain ⟨H₂, hH₂c, hH₂i, hH₂m, hH₂e, hH₂L, hH₂M⟩ := ih _ (hss _) _ hcut.isJordanCurve_right
    hcut'.isJordanCurve_right hk₂c hk₂i hk₂m L L' M M' p q r c c' (h.right hi₀ hcut) hF₂'
  -- glue along the crosscut
  have hL₁ : L i₀ ⊆ cell (J₁ ∪ L i₀) := fun z hz => Or.inr (Or.inr hz)
  have hL₂ : L i₀ ⊆ cell (J₂ ∪ L i₀) := fun z hz => Or.inr (Or.inr hz)
  have hH₁g : EqOn H₁ g (L i₀) := fun z hz => (hH₁e (Or.inr hz)).trans (hk₁L hz)
  have hH₂g : EqOn H₂ g (L i₀) := fun z hz => (hH₂e (Or.inr hz)).trans (hk₂L hz)
  obtain ⟨H, hHc, hHi, hE₁, hE₂⟩ := exists_glue_of_isClosed
    hcut.isJordanCurve_left.isCompact_cell.isClosed
    hcut.isJordanCurve_right.isCompact_cell.isClosed hH₁c hH₂c hH₁i hH₂i
    (by
      rw [hcut.cell_inter_cell]
      exact fun z hz => (hH₁g hz).trans (hH₂g hz).symm)
    (by
      rw [hH₁m, hH₂m, hcut'.cell_inter_cell, hcut.cell_inter_cell, hH₁g.image_eq, hgm])
  rw [hcut.cell_union] at hHc hHi
  have sub : ∀ {K A : Set ℂ} {x y : ℂ}, A ⊆ inside (K ∪ L i₀) ∪ {x, y} → x ∈ K → y ∈ K →
      A ⊆ cell (K ∪ L i₀) := fun {K A x y} hA hx hy z hz => by
    rcases hA hz with hz | rfl | rfl
    · exact Or.inl hz
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inl hy)
  refine ⟨H, hHc, hHi, ?_, ?_, ?_, ?_⟩
  · rw [← hcut.cell_union, image_union, hE₁.image_eq, hE₂.image_eq, hH₁m, hH₂m, hcut'.cell_union]
  · intro z hz
    rw [← hcut.union_eq] at hz
    rcases hz with hz | hz
    · exact (hE₁ (Or.inr (Or.inl hz))).trans ((hH₁e (Or.inl hz)).trans (hk₁ hz))
    · exact (hE₂ (Or.inr (Or.inl hz))).trans ((hH₂e (Or.inl hz)).trans (hk₂ hz))
  · intro i hi
    by_cases hii : i = i₀
    · rw [hii, (hE₁.mono hL₁).image_eq, hH₁g.image_eq, hgm]
    by_cases hpi : p i ∈ J₂
    · have hi' : i ∈ (s.erase i₀).filter fun i => p i ∈ J₂ :=
        Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hii, hi⟩, hpi⟩
      obtain ⟨-, -, h₁, h₂, h₃, -⟩ := side₂ i hi'
      rw [(hE₂.mono (sub h₁ h₂ h₃)).image_eq, hH₂L i hi']
    · have hi' : i ∈ (s.erase i₀).filter fun i => p i ∉ J₂ :=
        Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hii, hi⟩, hpi⟩
      obtain ⟨-, -, h₁, h₂, h₃, -⟩ := side₁ i hi'
      rw [(hE₁.mono (sub h₁ h₂ h₃)).image_eq]
      simpa [hii] using hH₁L i (Finset.mem_insert_of_mem hi')
  · intro i hi
    have his := h.subset hi
    by_cases hii : i = i₀
    · subst hii
      have hM := hcut.leg_subset_left (h.leg i hi) (h.leg_subset i hi) hr (h.inter i hi)
      have hM' : M i ⊆ cell (J₁ ∪ L i) := fun z hz => by
        rcases hM hz with hz | rfl | rfl
        · exact Or.inl hz
        · exact hL₁ (hmem h).1
        · exact Or.inr (Or.inl hr)
      rw [(hE₁.mono hM').image_eq]
      simpa using hH₁L i (Finset.mem_insert_self _ _)
    have sub' : ∀ {K A : Set ℂ} {x : ℂ}, A ⊆ inside (K ∪ L i₀) ∪ {x} → x ∈ K →
        A ⊆ cell (K ∪ L i₀) := fun {K A x} hA hx =>
      sub (x := x) (y := x) (by rwa [pair_eq_singleton]) hx hx
    by_cases hpi : p i ∈ J₂
    · have hi' : i ∈ (t.erase i₀).filter fun i => p i ∈ J₂ :=
        Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hii, hi⟩, hpi⟩
      obtain ⟨h₁, h₂⟩ := (side₂ i (hts hi').2).2.2.2.2.2 hi
      rw [(hE₂.mono (sub' h₁ h₂)).image_eq, hH₂M i hi']
    · have hi' : i ∈ (t.erase i₀).filter fun i => p i ∉ J₂ :=
        Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hii, hi⟩, hpi⟩
      obtain ⟨h₁, h₂⟩ := (side₁ i (hts hi').2).2.2.2.2.2 hi
      rw [(hE₁.mono (sub' h₁ h₂)).image_eq, hH₁M i hi']

/-- A homeomorphism of a closed Jordan domain which fixes the curve is continued by the identity. -/
theorem IsJordanCurve.exists_homeomorph_of_eqOn {J : Set ℂ} (hJ : IsJordanCurve J) {H : ℂ → ℂ}
    (hc : ContinuousOn H (cell J)) (hinj : InjOn H (cell J)) (himg : H '' cell J = cell J)
    (heq : EqOn H id J) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ z, z ∉ inside J → g z = z) ∧ EqOn g H (cell J) := by
  have hinter : cell J ∩ (inside J)ᶜ = J := by
    ext z
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 h2
      · exact h1
    · exact fun hz => ⟨Or.inr hz, fun hzi => inside_subset_compl hzi hz⟩
  have hunion : cell J ∪ (inside J)ᶜ = univ :=
    univ_subset_iff.1 fun z _ => (em (z ∈ inside J)).imp Or.inl id
  obtain ⟨k, hkc, hki, hk₁, hk₂⟩ := exists_glue_of_isClosed hJ.isCompact_cell.isClosed
    hJ.isOpen_inside.isClosed_compl hc (continuousOn_id (s := (inside J)ᶜ)) hinj (injOn_id _)
    (by rwa [hinter]) (by
      rw [himg, image_id, hinter]
      exact fun z hz => ⟨z, hz, heq hz⟩)
  rw [hunion] at hkc hki
  obtain ⟨g, hg⟩ := exists_homeomorph_of_bijective (continuousOn_univ.1 hkc)
    ⟨injOn_univ.1 hki, fun w => by
      by_cases hw : w ∈ cell J
      · rw [← himg] at hw
        obtain ⟨z, hz, rfl⟩ := hw
        exact ⟨z, hk₁ hz⟩
      · exact ⟨w, hk₂ fun hwi => hw (Or.inl hwi)⟩⟩
  exact ⟨g, fun z hz => (hg z).trans (hk₂ hz), fun z hz => (hg z).trans (hk₁ hz)⟩

/-- The parts of a family lie in the closed Jordan domain. -/
theorem IsTripodFamily.subset_cell {ι : Type*} {J : Set ℂ} {s t : Finset ι} {L M : ι → Set ℂ}
    {p q r c : ι → ℂ} (h : IsTripodFamily J s t L M p q r c) :
    (∀ i ∈ s, L i ⊆ cell J) ∧ ∀ i ∈ t, M i ⊆ cell J := by
  refine ⟨fun i hi z hz => ?_, fun i hi z hz => ?_⟩
  · rcases h.arc_subset i hi hz with hz | rfl | rfl
    · exact Or.inl hz
    · exact Or.inr (h.left_mem i hi)
    · exact Or.inr (h.right_mem i hi)
  · rcases h.leg_subset i hi hz with hz | rfl
    · exact Or.inl hz
    · exact Or.inr (h.leg_mem i hi)

/-- Two families of disjoint arcs and tripods with the same ends on a Jordan curve are carried onto
each other by a homeomorphism of the plane that does not move the points off the inside of the
curve. -/
theorem exists_homeomorph_of_tripods {ι : Type*} {J : Set ℂ} (hJ : IsJordanCurve J)
    {s t : Finset ι} {L L' M M' : ι → Set ℂ} {p q r c c' : ι → ℂ}
    (h : IsTripodFamily J s t L M p q r c) (h' : IsTripodFamily J s t L' M' p q r c') :
    ∃ g : ℂ ≃ₜ ℂ, (∀ z, z ∉ inside J → g z = z) ∧ (∀ i ∈ s, g '' L i = L' i) ∧
      ∀ i ∈ t, g '' M i = M' i := by
  obtain ⟨H, hHc, hHi, hHm, hHe, hHL, hHM⟩ := exists_homeomorph_cell_of_tripods t s hJ hJ
    continuousOn_id (injOn_id J) (image_id J) L L' M M' p q r c c' h h'
  obtain ⟨g, hg, hgH⟩ := hJ.exists_homeomorph_of_eqOn hHc hHi hHm hHe
  exact ⟨g, hg, fun i hi => (hgH.mono (h.subset_cell.1 i hi)).image_eq.trans (hHL i hi),
    fun i hi => (hgH.mono (h.subset_cell.2 i hi)).image_eq.trans (hHM i hi)⟩

end Jordan
