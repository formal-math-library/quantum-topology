/-
Jordan curves as sets, and the theta-curve theorem.
-/
import Canon.Lemmas.Jordan.CurveTheorem
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The theta-curve theorem

A set `J` is a *Jordan curve* (`Jordan.IsJordanCurve J`) if it is the range of a continuous
injective map from the circle.  The union of two arcs with the same end points and no other
common point is a Jordan curve.

Let `J` be a Jordan curve in the plane, the union of two arcs `J₁`, `J₂` from `p` to `q`, and let
`L` be a *crosscut*: an arc from `p` to `q` lying in the inside of `J` except for its end points.
Then `J₁ ∪ L` and `J₂ ∪ L` are Jordan curves, their insides are disjoint, and the inside of `J`
is the union of the two insides and of `L` without its end points
(`Jordan.inside_eq_union_of_crosscut`).
-/

open Set Metric ContinuousLog

namespace Jordan

section Defs

variable {X : Type*} [TopologicalSpace X]

/-- A *Jordan curve*: the range of a continuous injective map from the circle. -/
def IsJordanCurve (J : Set X) : Prop :=
  ∃ γ : Circle → X, Continuous γ ∧ Function.Injective γ ∧ range γ = J

/-- Two arcs with the same end points and no other common point form a Jordan curve. -/
theorem IsArc.isJordanCurve_union [T2Space X] {A₁ A₂ : Set X} {p q : X} (h₁ : IsArc A₁ p q)
    (h₂ : IsArc A₂ q p) (hint : A₁ ∩ A₂ = {p, q}) : IsJordanCurve (A₁ ∪ A₂) := by
  classical
  obtain ⟨α₁, hα₁, hinj₁, rfl, rfl, hq₁⟩ := h₁
  obtain ⟨α₂, hα₂, hinj₂, rfl, hq₂, hp₂⟩ := h₂
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the parametrisation on `[0, 2]`
  set g : ℝ → X := fun t => if t ≤ 1 then α₁ t else α₂ (t - 1) with hg
  have hg1 : ∀ t, t ≤ 1 → g t = α₁ t := fun t ht => by simp [hg, ht]
  have hg2 : ∀ t, 1 ≤ t → g t = α₂ (t - 1) := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · simp [hg, hq₁, ← hq₂]
    · simp [hg, not_le.2 ht]
  have hmaps : MapsTo (fun t : ℝ => t - 1) (Icc 1 2) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hgc : ContinuousOn g (Icc 0 (0 + 2)) := by
    have hcover : Icc (0 : ℝ) (0 + 2) = Icc 0 1 ∪ Icc 1 2 := by
      rw [zero_add, Icc_union_Icc_eq_Icc zero_le_one one_le_two]
    rw [hcover]
    refine ContinuousOn.union_of_isClosed (hα₁.congr fun t ht => hg1 t ht.2) ?_ isClosed_Icc
      isClosed_Icc
    exact (hα₂.comp (by fun_prop) hmaps).congr fun t ht => hg2 t ht.1
  have hg02 : g 0 = g (0 + 2) := by
    rw [hg1 0 zero_le_one, zero_add, hg2 2 one_le_two]
    norm_num [hp₂]
  have hginj : InjOn g (Ico 0 (0 + 2)) := by
    have key : ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 1 < t → t < 2 → g s ≠ g t := by
      intro s t hs0 hs1 ht1 ht2 hst
      rw [hg1 s hs1, hg2 t ht1.le] at hst
      have hs : s ∈ Icc (0 : ℝ) 1 := ⟨hs0, hs1⟩
      have ht : t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hmem : α₁ s ∈ α₁ '' Icc 0 1 ∩ α₂ '' Icc 0 1 :=
        ⟨mem_image_of_mem _ hs, hst ▸ mem_image_of_mem _ ht⟩
      rw [hint] at hmem
      rcases hmem with h | h
      · -- `α₂ (t - 1) = α₁ 0 = α₂ 1`
        have : t - 1 = 1 := hinj₂ ht h11 (by rw [← hst, h, hp₂])
        linarith
      · have : t - 1 = 0 := hinj₂ ht h01 (by rw [← hst, h, hq₂])
        linarith
    intro s hs t ht hst
    rw [zero_add] at hs ht
    rcases le_or_gt s 1 with hs1 | hs1 <;> rcases le_or_gt t 1 with ht1 | ht1
    · rw [hg1 s hs1, hg1 t ht1] at hst
      exact hinj₁ ⟨hs.1, hs1⟩ ⟨ht.1, ht1⟩ hst
    · exact absurd hst (key s t hs.1 hs1 ht1 ht.2)
    · exact absurd hst.symm (key t s ht.1 ht1 hs1 hs.2)
    · rw [hg2 s hs1.le, hg2 t ht1.le] at hst
      have := hinj₂ ⟨by linarith, by linarith [hs.2]⟩ ⟨by linarith, by linarith [ht.2]⟩ hst
      linarith
  have : Fact ((0 : ℝ) < 2) := ⟨two_pos⟩
  set f : AddCircle (2 : ℝ) → X := AddCircle.liftIco 2 0 g with hf
  have hfc : Continuous f := AddCircle.liftIco_continuous hg02 hgc
  have hfcoe : ∀ t ∈ Ico (0 : ℝ) (0 + 2), f (t : AddCircle (2 : ℝ)) = g t := fun t ht =>
    AddCircle.liftIco_coe_apply ht
  have hsurj : ∀ x : AddCircle (2 : ℝ), ∃ t ∈ Ico (0 : ℝ) (0 + 2), (t : AddCircle (2 : ℝ)) = x := by
    intro x
    have := AddCircle.coe_image_Ico_eq (2 : ℝ) 0 ▸ mem_univ x
    exact this
  have hfinj : Function.Injective f := by
    intro x y hxy
    obtain ⟨s, hs, rfl⟩ := hsurj x
    obtain ⟨t, ht, rfl⟩ := hsurj y
    rw [hfcoe s hs, hfcoe t ht] at hxy
    rw [hginj hs ht hxy]
  have hfrange : range f = α₁ '' Icc 0 1 ∪ α₂ '' Icc 0 1 := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨t, ht, rfl⟩ := hsurj x
      rw [hfcoe t ht]
      rw [zero_add] at ht
      rcases le_or_gt t 1 with ht1 | ht1
      · exact Or.inl ⟨t, ⟨ht.1, ht1⟩, (hg1 t ht1).symm⟩
      · exact Or.inr ⟨t - 1, ⟨by linarith, by linarith [ht.2]⟩, (hg2 t ht1.le).symm⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · refine ⟨(t : AddCircle (2 : ℝ)), ?_⟩
        rw [hfcoe t ⟨ht.1, by linarith [ht.2]⟩, hg1 t ht.2]
      · rcases ht.2.eq_or_lt with rfl | ht1
        · refine ⟨((0 : ℝ) : AddCircle (2 : ℝ)), ?_⟩
          rw [hfcoe 0 ⟨le_rfl, by norm_num⟩, hg1 0 zero_le_one, hp₂]
        · refine ⟨((t + 1 : ℝ) : AddCircle (2 : ℝ)), ?_⟩
          rw [hfcoe (t + 1) ⟨by linarith [ht.1], by linarith⟩, hg2 (t + 1) (by linarith [ht.1])]
          simp
  refine ⟨f ∘ (AddCircle.homeomorphCircle (two_ne_zero (α := ℝ))).symm,
    hfc.comp (Homeomorph.continuous _), hfinj.comp (Homeomorph.injective _), ?_⟩
  rw [range_comp, (Homeomorph.surjective _).range_eq, image_univ, hfrange]

/-- An arc has a point other than its end points. -/
theorem IsArc.exists_mem_ne {A : Set X} {p q : X} (h : IsArc A p q) :
    ∃ x ∈ A, x ≠ p ∧ x ≠ q := by
  obtain ⟨γ, -, hinj, rfl, rfl, rfl⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨γ (1 / 2), mem_image_of_mem γ hh, fun h => ?_, fun h => ?_⟩
  · have := hinj hh h0 h
    norm_num at this
  · have := hinj hh h1 h
    norm_num at this

end Defs

section Plane

variable {J : Set ℂ}

theorem IsJordanCurve.isCompact (hJ : IsJordanCurve J) : IsCompact J := by
  obtain ⟨γ, hγ, -, rfl⟩ := hJ
  exact isCompact_range hγ

theorem IsJordanCurve.isConnected_inside (hJ : IsJordanCurve J) : IsConnected (inside J) := by
  obtain ⟨γ, hγ, hinj, rfl⟩ := hJ
  exact isConnected_inside_range hγ hinj

theorem IsJordanCurve.isConnected_outside (hJ : IsJordanCurve J) : IsConnected (outside J) :=
  ⟨outside_nonempty hJ.isCompact, isPreconnected_outside hJ.isCompact⟩

theorem IsJordanCurve.frontier_inside (hJ : IsJordanCurve J) : frontier (inside J) = J := by
  obtain ⟨γ, hγ, hinj, rfl⟩ := hJ
  exact frontier_inside_range hγ hinj

theorem IsJordanCurve.frontier_outside (hJ : IsJordanCurve J) : frontier (outside J) = J := by
  obtain ⟨γ, hγ, hinj, rfl⟩ := hJ
  exact frontier_outside_range hγ hinj

theorem IsJordanCurve.isOpen_inside (hJ : IsJordanCurve J) : IsOpen (inside J) :=
  Jordan.isOpen_inside hJ.isCompact.isClosed

theorem IsJordanCurve.isOpen_outside (hJ : IsJordanCurve J) : IsOpen (outside J) :=
  Jordan.isOpen_outside hJ.isCompact.isClosed

/-- The closure of the inside of a Jordan curve is the inside together with the curve. -/
theorem IsJordanCurve.closure_inside (hJ : IsJordanCurve J) :
    closure (inside J) = inside J ∪ J := by
  rw [closure_eq_interior_union_frontier, hJ.isOpen_inside.interior_eq, hJ.frontier_inside]

/-- The closure of the outside of a Jordan curve is the outside together with the curve. -/
theorem IsJordanCurve.closure_outside (hJ : IsJordanCurve J) :
    closure (outside J) = outside J ∪ J := by
  rw [closure_eq_interior_union_frontier, hJ.isOpen_outside.interior_eq, hJ.frontier_outside]

/-- The two arcs of a Jordan curve between two of its points. -/
theorem IsJordanCurve.exists_arcs (hJ : IsJordanCurve J) {p q : ℂ} (hp : p ∈ J) (hq : q ∈ J)
    (hpq : p ≠ q) :
    ∃ J₁ J₂ : Set ℂ, IsArc J₁ p q ∧ IsArc J₂ p q ∧ J₁ ∪ J₂ = J ∧ J₁ ∩ J₂ = {p, q} := by
  obtain ⟨γ, hγ, hinj, rfl⟩ := hJ
  obtain ⟨x, rfl⟩ := hp
  obtain ⟨y, rfl⟩ := hq
  have hxy : x ≠ y := fun h => hpq (congrArg γ h)
  obtain ⟨A₁, A₂, h₁, h₂, hun, hint⟩ := exists_isArc_union_eq_range hγ hinj hxy
  exact ⟨A₁, A₂, h₁, h₂.symm, hun, hint⟩

/-- A connected set disjoint from the compact set `K` that meets the outside of `K` lies in the
outside of `K`. -/
theorem subset_outside_of_isPreconnected {K S : Set ℂ} (hS : IsPreconnected S)
    (hSK : Disjoint S K) {a : ℂ} (haS : a ∈ S) (ha : a ∈ outside K) : S ⊆ outside K :=
  (hS.subset_connectedComponentIn haS fun _ hx hxK => hSK.le_bot ⟨hx, hxK⟩).trans
    (connectedComponentIn_subset_outside ha)

/-- A connected set disjoint from the closed set `K` that meets the inside of `K` lies in the
inside of `K`. -/
theorem subset_inside_of_isPreconnected {K S : Set ℂ} (hS : IsPreconnected S)
    (hSK : Disjoint S K) {a : ℂ} (haS : a ∈ S) (ha : a ∈ inside K) : S ⊆ inside K :=
  (hS.subset_connectedComponentIn haS fun _ hx hxK => hSK.le_bot ⟨hx, hxK⟩).trans
    (connectedComponentIn_subset_inside ha)

/-- **The theta-curve theorem.** Let `J = J₁ ∪ J₂` be a Jordan curve, the union of two arcs from
`p` to `q`, and let `L` be an arc from `p` to `q` lying inside `J` except for its end points.
Then `J₁ ∪ L` and `J₂ ∪ L` are Jordan curves with disjoint insides, and the inside of `J` is the
union of these two insides and of `L` without its end points. -/
theorem inside_eq_union_of_crosscut {J₁ J₂ L : Set ℂ} {p q : ℂ} (hJ : IsJordanCurve J)
    (h₁ : IsArc J₁ p q) (h₂ : IsArc J₂ p q) (hun : J₁ ∪ J₂ = J) (hint : J₁ ∩ J₂ = {p, q})
    (hL : IsArc L p q) (hLU : L ⊆ inside J ∪ {p, q}) :
    IsJordanCurve (J₁ ∪ L) ∧ IsJordanCurve (J₂ ∪ L) ∧
      Disjoint (inside (J₁ ∪ L)) (inside (J₂ ∪ L)) ∧
      inside J = inside (J₁ ∪ L) ∪ inside (J₂ ∪ L) ∪ (L \ {p, q}) := by
  have hpJ : p ∈ J := hun ▸ Or.inl h₁.left_mem
  have hqJ : q ∈ J := hun ▸ Or.inl h₁.right_mem
  -- the crosscut meets the curve only in its end points
  have hLJ : ∀ z ∈ L, z ∈ J → z ∈ ({p, q} : Set ℂ) := by
    intro z hzL hzJ
    rcases hLU hzL with h | h
    · exact absurd hzJ h.1
    · exact h
  have hL₁ : J₁ ∩ L = {p, q} := by
    refine Subset.antisymm (fun z hz => hLJ z hz.2 (hun ▸ Or.inl hz.1)) ?_
    rintro z (rfl | rfl)
    · exact ⟨h₁.left_mem, hL.left_mem⟩
    · exact ⟨h₁.right_mem, hL.right_mem⟩
  have hL₂ : J₂ ∩ L = {p, q} := by
    refine Subset.antisymm (fun z hz => hLJ z hz.2 (hun ▸ Or.inr hz.1)) ?_
    rintro z (rfl | rfl)
    · exact ⟨h₂.left_mem, hL.left_mem⟩
    · exact ⟨h₂.right_mem, hL.right_mem⟩
  have hJC₁ : IsJordanCurve (J₁ ∪ L) := h₁.isJordanCurve_union hL.symm hL₁
  have hJC₂ : IsJordanCurve (J₂ ∪ L) := h₂.isJordanCurve_union hL.symm hL₂
  -- a far away point
  obtain ⟨R, hR⟩ := (hJ.isCompact.union hL.isCompact).isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨a, haR⟩ := nonempty_compl_closedBall (0 : ℂ) R
  have haK : ∀ K : Set ℂ, K ⊆ J ∪ L → a ∈ outside K := fun K hK =>
    compl_closedBall_subset_outside (hK.trans hR) haR
  have haJ : a ∈ outside J := haK J subset_union_left
  -- the inside of `A ∪ L` lies inside `J` and misses the other arc `B`
  have key : ∀ A B : Set ℂ, IsArc A p q → A ∪ B = J → A ∩ B = {p, q} →
      inside (A ∪ L) ⊆ inside J ∧ Disjoint (inside (A ∪ L)) B := by
    intro A B hA hAB hABint
    have hWconn : IsPreconnected (outside J ∪ (B \ {p, q})) := by
      refine hJ.isConnected_outside.isPreconnected.subset_closure subset_union_left ?_
      rw [hJ.closure_outside]
      exact union_subset_union_right _ (sdiff_subset.trans (hAB ▸ subset_union_right))
    have hWdisj : Disjoint (outside J ∪ (B \ {p, q})) (A ∪ L) := by
      rw [disjoint_left]
      rintro z (hz | hz) (hzA | hzL)
      · exact hz.1 (hAB ▸ Or.inl hzA)
      · rcases hLU hzL with h | h
        · exact (disjoint_inside_outside J).le_bot ⟨h, hz⟩
        · rcases h with rfl | rfl
          · exact hz.1 hpJ
          · exact hz.1 hqJ
      · exact hz.2 (hABint ▸ ⟨hzA, hz.1⟩)
      · exact hz.2 (hLJ z hzL (hAB ▸ Or.inr hz.1))
    have hW : outside J ∪ (B \ {p, q}) ⊆ outside (A ∪ L) :=
      subset_outside_of_isPreconnected hWconn hWdisj (Or.inl haJ)
        (haK _ (union_subset_union_left L (hAB ▸ subset_union_left)))
    have hnotpq : ∀ z ∈ inside (A ∪ L), z ∉ ({p, q} : Set ℂ) := by
      rintro z hz (rfl | rfl)
      · exact hz.1 (Or.inl hA.left_mem)
      · exact hz.1 (Or.inl hA.right_mem)
    have hB : Disjoint (inside (A ∪ L)) B := by
      rw [disjoint_left]
      intro z hz hzB
      exact (disjoint_inside_outside _).le_bot ⟨hz, hW (Or.inr ⟨hzB, hnotpq z hz⟩)⟩
    refine ⟨fun z hz => ?_, hB⟩
    have hzJ : z ∉ J := by
      intro hzJ
      rw [← hAB] at hzJ
      rcases hzJ with h | h
      · exact hz.1 (Or.inl h)
      · exact hB.le_bot ⟨hz, h⟩
    rcases mem_inside_or_mem_outside hzJ with h | h
    · exact h
    · exact absurd (hW (Or.inl h)) fun h' => (disjoint_inside_outside _).le_bot ⟨hz, h'⟩
  obtain ⟨hV₁J, hV₁J₂⟩ := key J₁ J₂ h₁ hun hint
  obtain ⟨hV₂J, hV₂J₁⟩ := key J₂ J₁ h₂ (by rw [union_comm]; exact hun)
    (by rw [inter_comm]; exact hint)
  have hV₁L : Disjoint (inside (J₁ ∪ L)) (J₂ ∪ L) :=
    disjoint_union_right.2 ⟨hV₁J₂, disjoint_left.2 fun z hz hzL => hz.1 (Or.inr hzL)⟩
  have hV₂L : Disjoint (inside (J₂ ∪ L)) (J₁ ∪ L) :=
    disjoint_union_right.2 ⟨hV₂J₁, disjoint_left.2 fun z hz hzL => hz.1 (Or.inr hzL)⟩
  -- the two insides are disjoint
  have hdisj : Disjoint (inside (J₁ ∪ L)) (inside (J₂ ∪ L)) := by
    rw [disjoint_left]
    intro z hz₁ hz₂
    have h12 : inside (J₁ ∪ L) ⊆ inside (J₂ ∪ L) :=
      subset_inside_of_isPreconnected hJC₁.isConnected_inside.isPreconnected hV₁L hz₁ hz₂
    have h21 : inside (J₂ ∪ L) ⊆ inside (J₁ ∪ L) :=
      subset_inside_of_isPreconnected hJC₂.isConnected_inside.isPreconnected hV₂L hz₂ hz₁
    have hfr : J₁ ∪ L = J₂ ∪ L := by
      rw [← hJC₁.frontier_inside, ← hJC₂.frontier_inside, Subset.antisymm h12 h21]
    obtain ⟨x, hx, hxp, hxq⟩ := h₁.exists_mem_ne
    have hx' : x ∈ J₂ ∪ L := hfr ▸ Or.inl hx
    have hxpq : x ∈ ({p, q} : Set ℂ) := by
      rcases hx' with h | h
      · exact hint ▸ ⟨hx, h⟩
      · exact hL₁ ▸ ⟨hx, h⟩
    rcases hxpq with rfl | rfl
    · exact hxp rfl
    · exact hxq rfl
  refine ⟨hJC₁, hJC₂, hdisj, Subset.antisymm ?_ ?_⟩
  · intro z hz
    by_cases hzL : z ∈ L
    · right
      refine ⟨hzL, ?_⟩
      rintro (rfl | rfl)
      · exact hz.1 hpJ
      · exact hz.1 hqJ
    · left
      by_contra hcon
      rw [mem_union, not_or] at hcon
      have hz₁' : z ∉ J₁ ∪ L := fun h => h.elim (fun h => hz.1 (hun ▸ Or.inl h)) hzL
      have hz₂' : z ∉ J₂ ∪ L := fun h => h.elim (fun h => hz.1 (hun ▸ Or.inr h)) hzL
      have hz₁ : z ∈ outside (J₁ ∪ L) := (mem_inside_or_mem_outside hz₁').resolve_left hcon.1
      have hz₂ : z ∈ outside (J₂ ∪ L) := (mem_inside_or_mem_outside hz₂').resolve_left hcon.2
      have ha₁ : a ∈ outside (J₁ ∪ L) := haK _ (union_subset_union_left L (hun ▸ subset_union_left))
      have ha₂ : a ∈ outside (J₂ ∪ L) :=
        haK _ (union_subset_union_left L (hun ▸ subset_union_right))
      have hc₁ : z ∈ connectedComponentIn (J₁ ∪ L)ᶜ a := by
        rw [← outside_eq_connectedComponentIn hJC₁.isCompact ha₁]; exact hz₁
      have hc₂ : z ∈ connectedComponentIn (J₂ ∪ L)ᶜ a := by
        rw [← outside_eq_connectedComponentIn hJC₂.isCompact ha₂]; exact hz₂
      have hinterL : (J₁ ∪ L) ∩ (J₂ ∪ L) = L := by
        refine Subset.antisymm ?_ fun x hx => ⟨Or.inr hx, Or.inr hx⟩
        rintro x ⟨h | h, h' | h'⟩
        · have : x ∈ ({p, q} : Set ℂ) := hint ▸ ⟨h, h'⟩
          rcases this with rfl | rfl
          · exact hL.left_mem
          · exact hL.right_mem
        · exact h'
        · exact h
        · exact h
      have hinterconn : IsPreconnected ((J₁ ∪ L) ∩ (J₂ ∪ L)) := by
        rw [hinterL]; exact hL.isPreconnected
      have hJan := mem_connectedComponentIn_union hJC₁.isCompact hJC₂.isCompact
        hinterconn hc₁ hc₂
      have hmono : connectedComponentIn ((J₁ ∪ L) ∪ (J₂ ∪ L))ᶜ a ⊆ connectedComponentIn Jᶜ a := by
        refine connectedComponentIn_mono a (compl_subset_compl.2 ?_)
        rw [← hun]
        exact union_subset (subset_union_left.trans subset_union_left)
          (subset_union_left.trans subset_union_right)
      exact (disjoint_inside_outside J).le_bot
        ⟨hz, connectedComponentIn_subset_outside haJ (hmono hJan)⟩
  · rintro z ((h | h) | h)
    · exact hV₁J h
    · exact hV₂J h
    · rcases hLU h.1 with h' | h'
      · exact h'
      · exact absurd h' h.2

end Plane

end Jordan
