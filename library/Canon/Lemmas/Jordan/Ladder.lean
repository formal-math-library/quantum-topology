/-
The Schoenflies theorem for a Jordan domain with finitely many disjoint crosscuts.
-/
import Canon.Lemmas.MarkedSurface.CrosscutSchoenflies

/-!
# The Schoenflies theorem with finitely many disjoint crosscuts

A crosscut of a Jordan curve `J` is an arc between two points of `J` that otherwise runs in the
inside of `J`.  Finitely many pairwise disjoint crosscuts divide the closed Jordan domain of `J`
into closed Jordan domains, and the Schoenflies theorem extends a homeomorphism of the boundary
curves to the domains so that each crosscut of the first goes onto the corresponding crosscut of
the second.  No hypothesis on the order of the end points is needed: the induction cuts along one
crosscut, and the others fall on corresponding sides because their end points do.

## Main results

* `Jordan.exists_homeomorph_cell_of_crosscuts`: the boundary map is prescribed on the whole
  curve, and the corresponding crosscuts join corresponding points.
* `Jordan.exists_homeomorph_cell_extending_crosscuts`: the map is prescribed on the crosscuts
  too.
* `Jordan.exists_homeomorph_cell_of_crosscuts_of_arc`: the curve is the union of two arcs `P`
  and `Q`, every crosscut joins a point of `P` to a point of `Q`, and the boundary map is
  prescribed on `P` alone; the extension maps `Q` onto the second arc of the other curve.  In
  particular the end points of the crosscuts follow each other on `Q` as they do on `P`.
-/

open Set Topology

namespace Jordan

section Arc

variable {X : Type*} [TopologicalSpace X]

omit [TopologicalSpace X] in
/-- The image of the open unit interval under a parametrisation of an arc is the arc without
its end points. -/
theorem image_Icc_diff_pair {γ : ℝ → X} (hinj : InjOn γ (Icc 0 1)) :
    γ '' Icc 0 1 \ {γ 0, γ 1} = γ '' Ioo 0 1 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  ext x
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hne⟩
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h => hne (Or.inl (by rw [← h])),
      lt_of_le_of_ne ht.2 fun h => hne (Or.inr (by rw [h]; rfl))⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨t, Ioo_subset_Icc_self ht, rfl⟩, ?_⟩
    rintro (h | h)
    · exact ht.1.ne' (hinj (Ioo_subset_Icc_self ht) h0 h)
    · exact ht.2.ne (hinj (Ioo_subset_Icc_self ht) h1 h)

/-- An arc without its end points is connected. -/
theorem IsArc.isPreconnected_diff {A : Set X} {p q : X} (h : IsArc A p q) :
    IsPreconnected (A \ {p, q}) := by
  obtain ⟨γ, hγ, hinj, rfl, rfl, rfl⟩ := h
  rw [image_Icc_diff_pair hinj]
  exact isPreconnected_Ioo.image γ (hγ.mono Ioo_subset_Icc_self)

/-- The first end point of an arc is a limit of points of the arc other than its end points. -/
theorem IsArc.left_mem_closure_diff {A : Set X} {p q : X} (h : IsArc A p q) :
    p ∈ closure (A \ {p, q}) := by
  obtain ⟨γ, hγ, hinj, rfl, rfl, rfl⟩ := h
  rw [image_Icc_diff_pair hinj]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  refine ((hγ 0 h0).mono Ioo_subset_Icc_self).mem_closure_image ?_
  rw [closure_Ioo zero_ne_one]
  exact h0

/-- The second end point of an arc is a limit of points of the arc other than its end
points. -/
theorem IsArc.right_mem_closure_diff {A : Set X} {p q : X} (h : IsArc A p q) :
    q ∈ closure (A \ {p, q}) := by
  have := h.symm.left_mem_closure_diff
  rwa [pair_comm] at this

/-- An arc is cut at an inner point into two arcs that meet in this point only. -/
theorem IsArc.exists_split {A : Set X} {p q x : X} (h : IsArc A p q) (hx : x ∈ A) (hxp : x ≠ p)
    (hxq : x ≠ q) :
    ∃ A₁ A₂ : Set X, IsArc A₁ p x ∧ IsArc A₂ x q ∧ A₁ ∪ A₂ = A ∧ A₁ ∩ A₂ = {x} := by
  obtain ⟨γ, hγ, hinj, rfl, rfl, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := hx
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h => hxp (by rw [← h])
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h => hxq (by rw [h])
  have hs₁ : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl ht.2
  have hs₂ : Icc t 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ht.1 le_rfl
  refine ⟨γ '' Icc 0 t, γ '' Icc t 1, IsArc.of_Icc ht0 (hγ.mono hs₁) (hinj.mono hs₁),
    IsArc.of_Icc ht1 (hγ.mono hs₂) (hinj.mono hs₂), ?_, ?_⟩
  · rw [← image_union, Icc_union_Icc_eq_Icc ht.1 ht.2]
  · rw [← hinj.image_inter hs₁ hs₂, Icc_inter_Icc_eq_singleton ht.1 ht.2, image_singleton]

end Arc

/-- Two maps on closed sets that agree on the common part, each continuous and injective on its
set, and whose images meet only in the image of the common part, glue to a map that is
continuous and injective on the union. -/
theorem exists_glue_of_isClosed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A₁ A₂ : Set X} {f₁ f₂ : X → Y} (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂)
    (hf₁ : ContinuousOn f₁ A₁) (hf₂ : ContinuousOn f₂ A₂) (hi₁ : InjOn f₁ A₁) (hi₂ : InjOn f₂ A₂)
    (heq : EqOn f₁ f₂ (A₁ ∩ A₂)) (hsep : f₁ '' A₁ ∩ f₂ '' A₂ ⊆ f₁ '' (A₁ ∩ A₂)) :
    ∃ k : X → Y, ContinuousOn k (A₁ ∪ A₂) ∧ InjOn k (A₁ ∪ A₂) ∧ EqOn k f₁ A₁ ∧ EqOn k f₂ A₂ := by
  classical
  have hE₂ : EqOn (fun z => if z ∈ A₂ then f₂ z else f₁ z) f₂ A₂ := fun z hz => if_pos hz
  have hE₁ : EqOn (fun z => if z ∈ A₂ then f₂ z else f₁ z) f₁ A₁ := by
    intro z hz
    by_cases hz₂ : z ∈ A₂
    · simp only [if_pos hz₂]
      exact (heq ⟨hz, hz₂⟩).symm
    · simp only [if_neg hz₂]
  have hcross : ∀ x ∈ A₁, ∀ y ∈ A₂, f₁ x = f₂ y → x = y := by
    intro x hx y hy hxy
    obtain ⟨z, hz, hzx⟩ := hsep ⟨mem_image_of_mem f₁ hx, hxy ▸ mem_image_of_mem f₂ hy⟩
    have hxz : x = z := hi₁ hx hz.1 hzx.symm
    subst hxz
    exact hi₂ hz.2 hy ((heq hz).symm.trans hxy)
  refine ⟨_, (hf₁.congr hE₁).union_of_isClosed (hf₂.congr hE₂) hA₁ hA₂, ?_, hE₁, hE₂⟩
  rintro x (hx | hx) y (hy | hy) hxy
  · rw [hE₁ hx, hE₁ hy] at hxy
    exact hi₁ hx hy hxy
  · rw [hE₁ hx, hE₂ hy] at hxy
    exact hcross x hx y hy hxy
  · rw [hE₂ hx, hE₁ hy] at hxy
    exact (hcross y hy x hx hxy.symm).symm
  · rw [hE₂ hx, hE₂ hy] at hxy
    exact hi₂ hx hy hxy

section Cut

variable {J J₁ J₂ L : Set ℂ} {p q : ℂ}

/-- A crosscut that does not meet a given crosscut and whose inner points lie in the first of
the two cells is a crosscut of that cell, with its end points on the first arc. -/
theorem IsCut.crosscut_left_of_subset (h : IsCut J J₁ J₂ L p q) {A : Set ℂ} {x y : ℂ}
    (hA : IsArc A x y) (hx : x ∈ J) (hy : y ∈ J) (hAL : Disjoint A L)
    (hsub : A \ {x, y} ⊆ inside (J₁ ∪ L)) :
    A ⊆ inside (J₁ ∪ L) ∪ {x, y} ∧ x ∈ J₁ ∧ y ∈ J₁ := by
  have hmem : ∀ z ∈ A, z ∈ J → z ∈ closure (A \ {x, y}) → z ∈ J₁ := by
    intro z hzA hzJ hz
    have hz' : z ∈ cell (J₁ ∪ L) := by
      rw [h.isJordanCurve_left.cell_eq_closure]
      exact closure_mono hsub hz
    rcases hz' with hz' | hz' | hz'
    · exact absurd hzJ (disjoint_left.1 (Jordan.disjoint_inside J) (h.inside_left_subset hz'))
    · exact hz'
    · exact absurd hz' (disjoint_left.1 hAL hzA)
  refine ⟨fun z hz => ?_, hmem x hA.left_mem hx hA.left_mem_closure_diff,
    hmem y hA.right_mem hy hA.right_mem_closure_diff⟩
  by_cases hz' : z ∈ ({x, y} : Set ℂ)
  · exact Or.inr hz'
  · exact Or.inl (hsub ⟨hz, hz'⟩)

/-- A crosscut that does not meet a given crosscut is a crosscut of one of the two cells, with
its end points on the corresponding arc of the curve. -/
theorem IsCut.crosscut_left_or_right (h : IsCut J J₁ J₂ L p q) {A : Set ℂ} {x y : ℂ}
    (hA : IsArc A x y) (hAJ : A ⊆ inside J ∪ {x, y}) (hx : x ∈ J) (hy : y ∈ J)
    (hAL : Disjoint A L) :
    (A ⊆ inside (J₁ ∪ L) ∪ {x, y} ∧ x ∈ J₁ ∧ y ∈ J₁) ∨
      (A ⊆ inside (J₂ ∪ L) ∪ {x, y} ∧ x ∈ J₂ ∧ y ∈ J₂) := by
  have hsub : A \ {x, y} ⊆ inside (J₁ ∪ L) ∪ inside (J₂ ∪ L) := by
    rintro z ⟨hz, hzne⟩
    have hzJ : z ∈ inside J := (hAJ hz).resolve_right hzne
    rw [h.inside_eq] at hzJ
    rcases hzJ with hzJ | hzJ
    · exact hzJ
    · exact absurd hzJ.1 (disjoint_left.1 hAL hz)
  rcases hA.isPreconnected_diff.subset_or_subset h.isJordanCurve_left.isOpen_inside
    h.isJordanCurve_right.isOpen_inside h.disjoint_inside hsub with h₁ | h₂
  · exact Or.inl (h.crosscut_left_of_subset hA hx hy hAL h₁)
  · exact Or.inr (h.symm.crosscut_left_of_subset hA hx hy hAL h₂)

/-- A point of a crosscut that does not meet a given crosscut lies on at most one of the two
arcs of the curve. -/
theorem IsCut.notMem_right_of_mem_left (h : IsCut J J₁ J₂ L p q) {A : Set ℂ} {x : ℂ}
    (hAL : Disjoint A L) (hxA : x ∈ A) (hx : x ∈ J₁) : x ∉ J₂ := by
  intro hx₂
  have hx' : x ∈ ({p, q} : Set ℂ) := h.inter_eq ▸ (⟨hx, hx₂⟩ : x ∈ J₁ ∩ J₂)
  rcases hx' with rfl | rfl
  · exact disjoint_left.1 hAL hxA h.arc.left_mem
  · exact disjoint_left.1 hAL hxA h.arc.right_mem

/-- The boundary map of the first cell of a crosscut: a map of the first arc of the curve and a
map of the crosscut that agree at the two ends glue to a map of their union. -/
theorem IsCut.exists_glue_left {J' J₁' J₂' L' : Set ℂ} {p' q' : ℂ}
    (h : IsCut J J₁ J₂ L p q) (h' : IsCut J' J₁' J₂' L' p' q') {h₀ g : ℂ → ℂ}
    (hc : ContinuousOn h₀ J₁) (hinj : InjOn h₀ J₁) (h₁ : h₀ '' J₁ = J₁') (hp : h₀ p = p')
    (hq : h₀ q = q') (hg : ContinuousOn g L) (hginj : InjOn g L) (hgimg : g '' L = L')
    (hgp : g p = p') (hgq : g q = q') :
    ∃ k : ℂ → ℂ, ContinuousOn k (J₁ ∪ L) ∧ InjOn k (J₁ ∪ L) ∧ k '' (J₁ ∪ L) = J₁' ∪ L' ∧
      EqOn k h₀ J₁ ∧ EqOn k g L := by
  have heq : EqOn h₀ g (J₁ ∩ L) := by
    intro z hz
    rw [h.left_inter_arc] at hz
    rcases hz with rfl | rfl
    · rw [hp, hgp]
    · rw [hq, hgq]
  have hsep : h₀ '' J₁ ∩ g '' L ⊆ h₀ '' (J₁ ∩ L) := by
    rw [h₁, hgimg, h'.left_inter_arc, h.left_inter_arc, image_pair, hp, hq]
  obtain ⟨k, hkc, hkinj, hk₁, hkL⟩ := exists_glue_of_isClosed h.left.isClosed h.arc.isClosed hc hg
    hinj hginj heq hsep
  exact ⟨k, hkc, hkinj, by rw [image_union, hk₁.image_eq, hkL.image_eq, h₁, hgimg], hk₁, hkL⟩

end Cut

/-- **The Schoenflies theorem with finitely many disjoint crosscuts.**  Let `h₀` be a
homeomorphism from the Jordan curve `J` onto the Jordan curve `J'`.  Let `L i`, for `i` in a
finite set, be pairwise disjoint crosscuts of `J`, from `p i` to `q i`, and `L' i` pairwise
disjoint crosscuts of `J'`, from `h₀ (p i)` to `h₀ (q i)`, and `g i` a homeomorphism from `L i`
onto `L' i` that agrees with `h₀` at the ends.  Then `h₀` and the `g i` extend to a homeomorphism
between the closed Jordan domains. -/
theorem exists_homeomorph_cell_extending_crosscuts {ι : Type*} (s : Finset ι) {J J' : Set ℂ}
    {h₀ : ℂ → ℂ} (hJ : IsJordanCurve J) (hJ' : IsJordanCurve J') (hc : ContinuousOn h₀ J)
    (hinj : InjOn h₀ J) (himg : h₀ '' J = J') (L L' : ι → Set ℂ) (p q : ι → ℂ)
    (hL : ∀ i ∈ s, IsArc (L i) (p i) (q i)) (hLJ : ∀ i ∈ s, L i ⊆ inside J ∪ {p i, q i})
    (hp : ∀ i ∈ s, p i ∈ J) (hq : ∀ i ∈ s, q i ∈ J)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (L i) (L j))
    (hL' : ∀ i ∈ s, IsArc (L' i) (h₀ (p i)) (h₀ (q i)))
    (hLJ' : ∀ i ∈ s, L' i ⊆ inside J' ∪ {h₀ (p i), h₀ (q i)})
    (hdisj' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (L' i) (L' j)) (g : ι → ℂ → ℂ)
    (hg : ∀ i ∈ s, ContinuousOn (g i) (L i) ∧ InjOn (g i) (L i) ∧ g i '' L i = L' i ∧
      g i (p i) = h₀ (p i) ∧ g i (q i) = h₀ (q i)) :
    ∃ H : ℂ → ℂ, ContinuousOn H (cell J) ∧ InjOn H (cell J) ∧ H '' cell J = cell J' ∧
      EqOn H h₀ J ∧ ∀ i ∈ s, EqOn H (g i) (L i) := by
  classical
  induction s using Finset.strongInduction generalizing J J' h₀ with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · obtain ⟨H, hHc, hHinj, hHimg, hHeq⟩ := exists_homeomorph_cell hJ hJ' hc hinj himg
    exact ⟨H, hHc, hHinj, hHimg, hHeq, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  -- cut along the crosscut `L i₀`
  obtain ⟨J₁, J₂, h₁, h₂, hun, hint⟩ :=
    hJ.exists_arcs (hp i₀ hi₀) (hq i₀ hi₀) (hL i₀ hi₀).ne
  have hcut : IsCut J J₁ J₂ (L i₀) (p i₀) (q i₀) :=
    ⟨hJ, h₁, h₂, hun, hint, hL i₀ hi₀, hLJ i₀ hi₀⟩
  have hJ₁J : J₁ ⊆ J := hcut.left_subset
  have hJ₂J : J₂ ⊆ J := hcut.right_subset
  have hcut' : IsCut J' (h₀ '' J₁) (h₀ '' J₂) (L' i₀) (h₀ (p i₀)) (h₀ (q i₀)) :=
    ⟨hJ', h₁.image (hc.mono hJ₁J) (hinj.mono hJ₁J), h₂.image (hc.mono hJ₂J) (hinj.mono hJ₂J),
      by rw [← image_union, hun, himg],
      by rw [← hinj.image_inter hJ₁J hJ₂J, hint, image_pair],
      hL' i₀ hi₀, hLJ' i₀ hi₀⟩
  obtain ⟨hgc, hginj, hgimg, hgp, hgq⟩ := hg i₀ hi₀
  -- the boundary maps of the two cells
  obtain ⟨k₁, hk₁c, hk₁inj, hk₁img, hk₁, hk₁L⟩ := hcut.exists_glue_left hcut' (hc.mono hJ₁J)
    (hinj.mono hJ₁J) rfl rfl rfl hgc hginj hgimg hgp hgq
  obtain ⟨k₂, hk₂c, hk₂inj, hk₂img, hk₂, hk₂L⟩ := hcut.symm.exists_glue_left hcut'.symm
    (hc.mono hJ₂J) (hinj.mono hJ₂J) rfl rfl rfl hgc hginj hgimg hgp hgq
  -- every other crosscut lies in one of the two cells, on the same side for both curves
  have hother : ∀ j ∈ s.erase i₀, j ∈ s ∧ Disjoint (L j) (L i₀) ∧ Disjoint (L' j) (L' i₀) :=
    fun j hj => ⟨Finset.mem_of_mem_erase hj,
      hdisj j (Finset.mem_of_mem_erase hj) i₀ hi₀ (Finset.ne_of_mem_erase hj),
      hdisj' j (Finset.mem_of_mem_erase hj) i₀ hi₀ (Finset.ne_of_mem_erase hj)⟩
  have hside₁ : ∀ j ∈ s.erase i₀, p j ∈ J₁ →
      (L j ⊆ inside (J₁ ∪ L i₀) ∪ {p j, q j} ∧ q j ∈ J₁) ∧
        L' j ⊆ inside (h₀ '' J₁ ∪ L' i₀) ∪ {h₀ (p j), h₀ (q j)} := by
    intro j hj hpj
    obtain ⟨hjs, hd, hd'⟩ := hother j hj
    have hnot : p j ∉ J₂ := hcut.notMem_right_of_mem_left hd (hL j hjs).left_mem hpj
    refine ⟨?_, ?_⟩
    · rcases hcut.crosscut_left_or_right (hL j hjs) (hLJ j hjs) (hp j hjs) (hq j hjs) hd with
        h | h
      · exact ⟨h.1, h.2.2⟩
      · exact absurd h.2.1 hnot
    · rcases hcut'.crosscut_left_or_right (hL' j hjs) (hLJ' j hjs)
        (himg ▸ mem_image_of_mem h₀ (hp j hjs)) (himg ▸ mem_image_of_mem h₀ (hq j hjs)) hd' with
        h | h
      · exact h.1
      · obtain ⟨z, hz, hzp⟩ := h.2.1
        exact absurd (hinj (hJ₂J hz) (hp j hjs) hzp ▸ hz) hnot
  have hside₂ : ∀ j ∈ s.erase i₀, p j ∉ J₁ →
      (L j ⊆ inside (J₂ ∪ L i₀) ∪ {p j, q j} ∧ p j ∈ J₂ ∧ q j ∈ J₂) ∧
        L' j ⊆ inside (h₀ '' J₂ ∪ L' i₀) ∪ {h₀ (p j), h₀ (q j)} := by
    intro j hj hpj
    obtain ⟨hjs, hd, hd'⟩ := hother j hj
    refine ⟨?_, ?_⟩
    · rcases hcut.crosscut_left_or_right (hL j hjs) (hLJ j hjs) (hp j hjs) (hq j hjs) hd with
        h | h
      · exact absurd h.2.1 hpj
      · exact h
    · rcases hcut'.crosscut_left_or_right (hL' j hjs) (hLJ' j hjs)
        (himg ▸ mem_image_of_mem h₀ (hp j hjs)) (himg ▸ mem_image_of_mem h₀ (hq j hjs)) hd' with
        h | h
      · obtain ⟨z, hz, hzp⟩ := h.2.1
        exact absurd (hinj (hJ₁J hz) (hp j hjs) hzp ▸ hz) hpj
      · exact h.1
  -- the two cells, by induction
  have hss₁ : (s.erase i₀).filter (fun j => p j ∈ J₁) ⊂ s :=
    Finset.ssubset_of_subset_of_ssubset (Finset.filter_subset _ _) (Finset.erase_ssubset hi₀)
  have hss₂ : (s.erase i₀).filter (fun j => p j ∉ J₁) ⊂ s :=
    Finset.ssubset_of_subset_of_ssubset (Finset.filter_subset _ _) (Finset.erase_ssubset hi₀)
  obtain ⟨H₁, hH₁c, hH₁inj, hH₁img, hH₁eq, hH₁L⟩ := ih _ hss₁
    hcut.isJordanCurve_left hcut'.isJordanCurve_left hk₁c hk₁inj hk₁img
    (fun j hj => hL j (hother j (Finset.mem_of_mem_filter j hj)).1)
    (fun j hj => (hside₁ j (Finset.mem_of_mem_filter j hj) (Finset.mem_filter.1 hj).2).1.1)
    (fun j hj => Or.inl (Finset.mem_filter.1 hj).2)
    (fun j hj => Or.inl (hside₁ j (Finset.mem_of_mem_filter j hj) (Finset.mem_filter.1 hj).2).1.2)
    (fun i hi j hj hij => hdisj i (hother i (Finset.mem_of_mem_filter i hi)).1 j
      (hother j (Finset.mem_of_mem_filter j hj)).1 hij)
    (fun j hj => by
      have h := hside₁ j (Finset.mem_of_mem_filter j hj) (Finset.mem_filter.1 hj).2
      rw [hk₁ (Finset.mem_filter.1 hj).2, hk₁ h.1.2]
      exact hL' j (hother j (Finset.mem_of_mem_filter j hj)).1)
    (fun j hj => by
      have h := hside₁ j (Finset.mem_of_mem_filter j hj) (Finset.mem_filter.1 hj).2
      rw [hk₁ (Finset.mem_filter.1 hj).2, hk₁ h.1.2]
      exact h.2)
    (fun i hi j hj hij => hdisj' i (hother i (Finset.mem_of_mem_filter i hi)).1 j
      (hother j (Finset.mem_of_mem_filter j hj)).1 hij)
    (fun j hj => by
      have h := hside₁ j (Finset.mem_of_mem_filter j hj) (Finset.mem_filter.1 hj).2
      rw [hk₁ (Finset.mem_filter.1 hj).2, hk₁ h.1.2]
      exact hg j (hother j (Finset.mem_of_mem_filter j hj)).1)
  obtain ⟨H₂, hH₂c, hH₂inj, hH₂img, hH₂eq, hH₂L⟩ := ih _ hss₂
    hcut.isJordanCurve_right hcut'.isJordanCurve_right hk₂c hk₂inj hk₂img
    (fun j hj => hL j (hother j (Finset.mem_of_mem_filter j hj)).1)
    (fun j hj => (hside₂ j (Finset.mem_of_mem_filter j hj) (Finset.mem_filter.1 hj).2).1.1)
    (fun j hj =>
      Or.inl (hside₂ j (Finset.mem_of_mem_filter j hj) (Finset.mem_filter.1 hj).2).1.2.1)
    (fun j hj =>
      Or.inl (hside₂ j (Finset.mem_of_mem_filter j hj) (Finset.mem_filter.1 hj).2).1.2.2)
    (fun i hi j hj hij => hdisj i (hother i (Finset.mem_of_mem_filter i hi)).1 j
      (hother j (Finset.mem_of_mem_filter j hj)).1 hij)
    (fun j hj => by
      have h := hside₂ j (Finset.mem_of_mem_filter j hj) (Finset.mem_filter.1 hj).2
      rw [hk₂ h.1.2.1, hk₂ h.1.2.2]
      exact hL' j (hother j (Finset.mem_of_mem_filter j hj)).1)
    (fun j hj => by
      have h := hside₂ j (Finset.mem_of_mem_filter j hj) (Finset.mem_filter.1 hj).2
      rw [hk₂ h.1.2.1, hk₂ h.1.2.2]
      exact h.2)
    (fun i hi j hj hij => hdisj' i (hother i (Finset.mem_of_mem_filter i hi)).1 j
      (hother j (Finset.mem_of_mem_filter j hj)).1 hij)
    (fun j hj => by
      have h := hside₂ j (Finset.mem_of_mem_filter j hj) (Finset.mem_filter.1 hj).2
      rw [hk₂ h.1.2.1, hk₂ h.1.2.2]
      exact hg j (hother j (Finset.mem_of_mem_filter j hj)).1)
  -- glue along the crosscut
  have hL₁ : L i₀ ⊆ cell (J₁ ∪ L i₀) := fun z hz => Or.inr (Or.inr hz)
  have hL₂ : L i₀ ⊆ cell (J₂ ∪ L i₀) := fun z hz => Or.inr (Or.inr hz)
  have hH₁g : EqOn H₁ (g i₀) (L i₀) := fun z hz => (hH₁eq (Or.inr hz)).trans (hk₁L hz)
  have hH₂g : EqOn H₂ (g i₀) (L i₀) := fun z hz => (hH₂eq (Or.inr hz)).trans (hk₂L hz)
  obtain ⟨H, hHc, hHinj, hE₁, hE₂⟩ := exists_glue_of_isClosed
    hcut.isJordanCurve_left.isCompact_cell.isClosed
    hcut.isJordanCurve_right.isCompact_cell.isClosed hH₁c hH₂c hH₁inj hH₂inj
    (by
      rw [hcut.cell_inter_cell]
      exact fun z hz => (hH₁g hz).trans (hH₂g hz).symm)
    (by
      rw [hH₁img, hH₂img, hcut'.cell_inter_cell, hcut.cell_inter_cell, hH₁g.image_eq, hgimg])
  rw [hcut.cell_union] at hHc hHinj
  refine ⟨H, hHc, hHinj, ?_, ?_, ?_⟩
  · rw [← hcut.cell_union, image_union, hE₁.image_eq, hE₂.image_eq, hH₁img, hH₂img,
      hcut'.cell_union]
  · intro z hz
    rw [← hun] at hz
    rcases hz with hz | hz
    · exact (hE₁ (Or.inr (Or.inl hz))).trans ((hH₁eq (Or.inl hz)).trans (hk₁ hz))
    · exact (hE₂ (Or.inr (Or.inl hz))).trans ((hH₂eq (Or.inl hz)).trans (hk₂ hz))
  · intro i hi
    by_cases hii : i = i₀
    · rw [hii]
      exact fun z hz => (hE₁ (hL₁ hz)).trans (hH₁g hz)
    · have hie : i ∈ s.erase i₀ := Finset.mem_erase.2 ⟨hii, hi⟩
      by_cases hpi : p i ∈ J₁
      · have h := hside₁ i hie hpi
        have hsub : L i ⊆ cell (J₁ ∪ L i₀) := by
          intro z hz
          rcases h.1.1 hz with hz | hz | hz
          · exact Or.inl hz
          · exact Or.inr (Or.inl (hz ▸ hpi))
          · exact Or.inr (Or.inl (mem_singleton_iff.1 hz ▸ h.1.2))
        exact (hE₁.mono hsub).trans (hH₁L i (Finset.mem_filter.2 ⟨hie, hpi⟩))
      · have h := hside₂ i hie hpi
        have hsub : L i ⊆ cell (J₂ ∪ L i₀) := by
          intro z hz
          rcases h.1.1 hz with hz | hz | hz
          · exact Or.inl hz
          · exact Or.inr (Or.inl (hz ▸ h.1.2.1))
          · exact Or.inr (Or.inl (mem_singleton_iff.1 hz ▸ h.1.2.2))
        exact (hE₂.mono hsub).trans (hH₂L i (Finset.mem_filter.2 ⟨hie, hpi⟩))

/-- **The Schoenflies theorem with finitely many disjoint crosscuts**, the crosscuts mapped onto
their partners. -/
theorem exists_homeomorph_cell_of_crosscuts {ι : Type*} (s : Finset ι) {J J' : Set ℂ}
    {h₀ : ℂ → ℂ} (hJ : IsJordanCurve J) (hJ' : IsJordanCurve J') (hc : ContinuousOn h₀ J)
    (hinj : InjOn h₀ J) (himg : h₀ '' J = J') (L L' : ι → Set ℂ) (p q : ι → ℂ)
    (hL : ∀ i ∈ s, IsArc (L i) (p i) (q i)) (hLJ : ∀ i ∈ s, L i ⊆ inside J ∪ {p i, q i})
    (hp : ∀ i ∈ s, p i ∈ J) (hq : ∀ i ∈ s, q i ∈ J)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (L i) (L j))
    (hL' : ∀ i ∈ s, IsArc (L' i) (h₀ (p i)) (h₀ (q i)))
    (hLJ' : ∀ i ∈ s, L' i ⊆ inside J' ∪ {h₀ (p i), h₀ (q i)})
    (hdisj' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (L' i) (L' j)) :
    ∃ H : ℂ → ℂ, ContinuousOn H (cell J) ∧ InjOn H (cell J) ∧ H '' cell J = cell J' ∧
      EqOn H h₀ J ∧ ∀ i ∈ s, H '' L i = L' i := by
  classical
  choose g hg using fun i (hi : i ∈ s) => (hL i hi).exists_map (hL' i hi)
  obtain ⟨H, hHc, hHinj, hHimg, hHeq, hHL⟩ :=
    exists_homeomorph_cell_extending_crosscuts s hJ hJ' hc hinj himg L L' p q hL hLJ hp hq hdisj
      hL' hLJ' hdisj' (fun i => if hi : i ∈ s then g i hi else id)
      fun i hi => by simpa [dif_pos hi] using hg i hi
  refine ⟨H, hHc, hHinj, hHimg, hHeq, fun i hi => ?_⟩
  rw [(hHL i hi).image_eq, dif_pos hi, (hg i hi).2.2.1]

section Split

variable {J K P Q Pa Pb Qa Qb L : Set ℂ} {a b x y : ℂ}

/-- Let the Jordan curve `P ∪ Q` be the union of two arcs from `a` to `b`, let `x` cut `P` into
`Pa` and `Pb`, and let `y` cut `Q` into `Qa` and `Qb`.  A crosscut from `x` to `y` cuts the curve
into the arcs `Pa ∪ Qa` and `Pb ∪ Qb`. -/
theorem isCut_of_split (hJ : IsJordanCurve (P ∪ Q)) (hPQ : P ∩ Q = {a, b}) (hPa : IsArc Pa a x)
    (hPb : IsArc Pb x b) (hPu : Pa ∪ Pb = P) (hPi : Pa ∩ Pb = {x}) (hQa : IsArc Qa a y)
    (hQb : IsArc Qb y b) (hQu : Qa ∪ Qb = Q) (hQi : Qa ∩ Qb = {y}) (hL : IsArc L x y)
    (hLJ : L ⊆ inside (P ∪ Q) ∪ {x, y}) :
    IsCut (P ∪ Q) (Pa ∪ Qa) (Pb ∪ Qb) L x y ∧ Pa ∩ Qa = {a} ∧ Pb ∩ Qb = {b} := by
  have haPa := hPa.left_mem
  have hbPb := hPb.right_mem
  have haQa := hQa.left_mem
  have hbQb := hQb.right_mem
  have hxa := hPa.ne
  have hxb := hPb.ne
  have hya := hQa.ne
  have hyb := hQb.ne
  have h₁ := Set.ext_iff.1 hPQ
  have h₂ := Set.ext_iff.1 hPu
  have h₃ := Set.ext_iff.1 hPi
  have h₄ := Set.ext_iff.1 hQu
  have h₅ := Set.ext_iff.1 hQi
  simp only [mem_inter_iff, mem_union, mem_insert_iff, mem_singleton_iff] at h₁ h₂ h₃ h₄ h₅
  have hPQa : Pa ∩ Qa = {a} := by
    ext z
    simp only [mem_inter_iff, mem_singleton_iff]
    grind
  have hPQb : Pb ∩ Qb = {b} := by
    ext z
    simp only [mem_inter_iff, mem_singleton_iff]
    grind
  refine ⟨⟨hJ, hPa.symm.union hQa hPQa, hPb.union hQb.symm hPQb, ?_, ?_, hL, hLJ⟩, hPQa, hPQb⟩
  · ext z
    simp only [mem_union]
    grind
  · ext z
    simp only [mem_inter_iff, mem_union, mem_insert_iff, mem_singleton_iff]
    grind

/-- One side of a crosscut from `x` to `y` whose first arc consists of an arc `Pa` from `a` to
`x` and an arc `Qa` from `a` to `y`: the arc `Pa` followed by the crosscut is an arc from `a` to
`y`, which forms with `Qa` the boundary of the first cell. -/
theorem IsCut.isArc_union_arc (h : IsCut J (Pa ∪ Qa) K L x y) (hPa : IsArc Pa a x)
    (hQa : IsArc Qa a y) (hPQa : Pa ∩ Qa = {a}) :
    IsArc (Pa ∪ L) a y ∧ Pa ∩ L = {x} ∧ (Pa ∪ L) ∩ Qa = {a, y} := by
  have haPa := hPa.left_mem
  have hxPa := hPa.right_mem
  have haQa := hQa.left_mem
  have hyQa := hQa.right_mem
  have hxL := h.arc.left_mem
  have hyL := h.arc.right_mem
  have hax := hPa.ne
  have hay := hQa.ne
  have h₁ := Set.ext_iff.1 h.left_inter_arc
  have h₂ := Set.ext_iff.1 hPQa
  simp only [mem_inter_iff, mem_union, mem_insert_iff, mem_singleton_iff] at h₁ h₂
  have hPL : Pa ∩ L = {x} := by
    ext z
    simp only [mem_inter_iff, mem_singleton_iff]
    grind
  refine ⟨hPa.union h.arc hPL, hPL, ?_⟩
  ext z
  simp only [mem_inter_iff, mem_union, mem_insert_iff, mem_singleton_iff]
  grind

end Split

/-- **The Schoenflies theorem with finitely many disjoint crosscuts between two arcs.**  Let the
Jordan curve `P ∪ Q` be the union of two arcs from `a` to `b`, and likewise `P' ∪ Q'` with `a'`
and `b'`.  Let `h₀` be a homeomorphism from `P` onto `P'` with `h₀ a = a'` and `h₀ b = b'`.
Let `L i`, for `i` in a finite set, be pairwise disjoint crosscuts of `P ∪ Q`, from an inner
point `x i` of `P` to an inner point `y i` of `Q`, and `L' i` pairwise disjoint crosscuts of
`P' ∪ Q'`, from `h₀ (x i)` to an inner point `y' i` of `Q'`.  Then `h₀` extends to a
homeomorphism between the closed Jordan domains that maps `Q` onto `Q'` and each `L i` onto
`L' i`. -/
theorem exists_homeomorph_cell_of_crosscuts_of_arc {ι : Type*} (s : Finset ι) {P Q P' Q' : Set ℂ}
    {a b a' b' : ℂ} {h₀ : ℂ → ℂ} (hP : IsArc P a b) (hQ : IsArc Q a b) (hPQ : P ∩ Q = {a, b})
    (hP' : IsArc P' a' b') (hQ' : IsArc Q' a' b') (hPQ' : P' ∩ Q' = {a', b'})
    (hc : ContinuousOn h₀ P) (hinj : InjOn h₀ P) (himg : h₀ '' P = P') (ha : h₀ a = a')
    (hb : h₀ b = b') (L L' : ι → Set ℂ) (x y y' : ι → ℂ)
    (hL : ∀ i ∈ s, IsArc (L i) (x i) (y i)) (hLJ : ∀ i ∈ s, L i ⊆ inside (P ∪ Q) ∪ {x i, y i})
    (hx : ∀ i ∈ s, x i ∈ P \ {a, b}) (hy : ∀ i ∈ s, y i ∈ Q \ {a, b})
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (L i) (L j))
    (hL' : ∀ i ∈ s, IsArc (L' i) (h₀ (x i)) (y' i))
    (hLJ' : ∀ i ∈ s, L' i ⊆ inside (P' ∪ Q') ∪ {h₀ (x i), y' i})
    (hy' : ∀ i ∈ s, y' i ∈ Q' \ {a', b'})
    (hdisj' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (L' i) (L' j)) :
    ∃ H : ℂ → ℂ, ContinuousOn H (cell (P ∪ Q)) ∧ InjOn H (cell (P ∪ Q)) ∧
      H '' cell (P ∪ Q) = cell (P' ∪ Q') ∧ EqOn H h₀ P ∧ H '' Q = Q' ∧
      ∀ i ∈ s, H '' L i = L' i := by
  classical
  induction s using Finset.strongInduction generalizing P Q P' Q' a b a' b' h₀ with
  | H s ih =>
  have hJ : IsJordanCurve (P ∪ Q) := hP.isJordanCurve_union hQ.symm hPQ
  have hJ' : IsJordanCurve (P' ∪ Q') := hP'.isJordanCurve_union hQ'.symm hPQ'
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · -- no crosscut: extend `h₀` over `Q` and apply the Schoenflies theorem
    obtain ⟨φ, hφ, hφinj, hφimg, hφa, hφb⟩ := hQ.exists_map hQ'
    obtain ⟨k, hkc, hkinj, hkP, hkQ⟩ := exists_glue_of_isClosed hP.isClosed hQ.isClosed hc hφ
      hinj hφinj
      (by
        rw [hPQ]
        rintro z (rfl | rfl)
        · rw [ha, hφa]
        · rw [hb, hφb])
      (by rw [himg, hφimg, hPQ', hPQ, image_pair, ha, hb])
    obtain ⟨H, hHc, hHinj, hHimg, hHeq⟩ := exists_homeomorph_cell hJ hJ' hkc hkinj
      (by rw [image_union, hkP.image_eq, hkQ.image_eq, himg, hφimg])
    refine ⟨H, hHc, hHinj, hHimg, fun z hz => (hHeq (Or.inl hz)).trans (hkP hz), ?_,
      fun i hi => absurd hi (Finset.notMem_empty i)⟩
    rw [(hHeq.mono subset_union_right).image_eq, hkQ.image_eq, hφimg]
  subst ha hb himg
  -- cut both curves along the crosscuts of `i₀`
  have hxP := hx i₀ hi₀
  have hyQ := hy i₀ hi₀
  have hyQ' := hy' i₀ hi₀
  obtain ⟨Pa, Pb, hPa, hPb, hPu, hPi⟩ :=
    hP.exists_split hxP.1 (fun h => hxP.2 (Or.inl h)) fun h => hxP.2 (Or.inr h)
  obtain ⟨Qa, Qb, hQa, hQb, hQu, hQi⟩ :=
    hQ.exists_split hyQ.1 (fun h => hyQ.2 (Or.inl h)) fun h => hyQ.2 (Or.inr h)
  obtain ⟨Qa', Qb', hQa', hQb', hQu', hQi'⟩ :=
    hQ'.exists_split hyQ'.1 (fun h => hyQ'.2 (Or.inl h)) fun h => hyQ'.2 (Or.inr h)
  have hPaP : Pa ⊆ P := hPu ▸ subset_union_left
  have hPbP : Pb ⊆ P := hPu ▸ subset_union_right
  have hQaQ : Qa ⊆ Q := hQu ▸ subset_union_left
  have hQbQ : Qb ⊆ Q := hQu ▸ subset_union_right
  obtain ⟨hcut, hPQa, hPQb⟩ :=
    isCut_of_split hJ hPQ hPa hPb hPu hPi hQa hQb hQu hQi (hL i₀ hi₀) (hLJ i₀ hi₀)
  obtain ⟨hcut', hPQa', hPQb'⟩ := isCut_of_split hJ' hPQ'
    (hPa.image (hc.mono hPaP) (hinj.mono hPaP)) (hPb.image (hc.mono hPbP) (hinj.mono hPbP))
    (by rw [← image_union, hPu]) (by rw [← hinj.image_inter hPaP hPbP, hPi, image_singleton])
    hQa' hQb' hQu' hQi' (hL' i₀ hi₀) (hLJ' i₀ hi₀)
  obtain ⟨g, hg, hginj, hgimg, hgx, hgy⟩ := (hL i₀ hi₀).exists_map (hL' i₀ hi₀)
  have hxQ : ∀ j ∈ s, x j ∉ Q := fun j hj h =>
    (hx j hj).2 (hPQ ▸ (⟨(hx j hj).1, h⟩ : x j ∈ P ∩ Q))
  have hyP : ∀ j ∈ s, y j ∉ P := fun j hj h =>
    (hy j hj).2 (hPQ ▸ (⟨h, (hy j hj).1⟩ : y j ∈ P ∩ Q))
  have hyP' : ∀ j ∈ s, y' j ∉ h₀ '' P := fun j hj h =>
    (hy' j hj).2 (hPQ' ▸ (⟨h, (hy' j hj).1⟩ : y' j ∈ h₀ '' P ∩ Q'))
  -- one of the two cells: its boundary is the union of the arc `A ∪ L i₀`, on which the map is
  -- prescribed, and the arc `B`
  have side : ∀ {c : ℂ} {A B K B' K' : Set ℂ}, IsCut (P ∪ Q) (A ∪ B) K (L i₀) (x i₀) (y i₀) →
      IsCut (h₀ '' P ∪ Q') (h₀ '' A ∪ B') K' (L' i₀) (h₀ (x i₀)) (y' i₀) →
      IsArc A c (x i₀) → IsArc B c (y i₀) → A ∩ B = {c} → A ⊆ P → B ⊆ Q →
      IsArc B' (h₀ c) (y' i₀) → h₀ '' A ∩ B' = {h₀ c} →
      ∃ H : ℂ → ℂ, ContinuousOn H (cell (A ∪ B ∪ L i₀)) ∧ InjOn H (cell (A ∪ B ∪ L i₀)) ∧
        H '' cell (A ∪ B ∪ L i₀) = cell (h₀ '' A ∪ B' ∪ L' i₀) ∧ EqOn H h₀ A ∧
        EqOn H g (L i₀) ∧ H '' B = B' ∧
        ∀ j ∈ s.erase i₀, x j ∈ A → L j ⊆ cell (A ∪ B ∪ L i₀) ∧ H '' L j = L' j := by
    intro c A B K B' K' hcutA hcutA' hA hB hAB hAP hBQ hB' hAB'
    obtain ⟨hAL, hAL₀, hALB⟩ := hcutA.isArc_union_arc hA hB hAB
    obtain ⟨hAL', hAL₀', hALB'⟩ :=
      hcutA'.isArc_union_arc (hA.image (hc.mono hAP) (hinj.mono hAP)) hB' hAB'
    obtain ⟨k, hkc, hkinj, hkA, hkL⟩ := exists_glue_of_isClosed hA.isClosed
      (hL i₀ hi₀).isClosed (hc.mono hAP) hg (hinj.mono hAP) hginj
      (by
        rw [hAL₀]
        rintro z rfl
        exact hgx.symm)
      (by rw [hgimg, hAL₀', hAL₀, image_singleton])
    have hkimg : k '' (A ∪ L i₀) = h₀ '' A ∪ L' i₀ := by
      rw [image_union, hkA.image_eq, hkL.image_eq, hgimg]
    have key : ∀ j ∈ s, j ≠ i₀ → x j ∈ A →
        (L j ⊆ inside (A ∪ B ∪ L i₀) ∪ {x j, y j} ∧ y j ∈ B ∧ y j ≠ y i₀) ∧
          L' j ⊆ inside (h₀ '' A ∪ B' ∪ L' i₀) ∪ {h₀ (x j), y' j} ∧ y' j ∈ B' ∧
            y' j ≠ y' i₀ := by
      intro j hj hne hxj
      have hd := hdisj j hj i₀ hi₀ hne
      have hd' := hdisj' j hj i₀ hi₀ hne
      refine ⟨?_, ?_⟩
      · rcases hcutA.crosscut_left_or_right (hL j hj) (hLJ j hj) (Or.inl (hx j hj).1)
          (Or.inr (hy j hj).1) hd with h | h
        · exact ⟨h.1, h.2.2.resolve_left fun h' => hyP j hj (hAP h'), fun h' =>
            disjoint_left.1 hd (hL j hj).right_mem (h' ▸ (hL i₀ hi₀).right_mem)⟩
        · exact absurd h.2.1
            (hcutA.notMem_right_of_mem_left hd (hL j hj).left_mem (Or.inl hxj))
      · rcases hcutA'.crosscut_left_or_right (hL' j hj) (hLJ' j hj)
          (Or.inl (mem_image_of_mem h₀ (hx j hj).1)) (Or.inr (hy' j hj).1) hd' with h | h
        · exact ⟨h.1, h.2.2.resolve_left fun h' => hyP' j hj (image_mono hAP h'), fun h' =>
            disjoint_left.1 hd' (hL' j hj).right_mem (h' ▸ (hL' i₀ hi₀).right_mem)⟩
        · exact absurd h.2.1 (hcutA'.notMem_right_of_mem_left hd' (hL' j hj).left_mem
            (Or.inl (mem_image_of_mem h₀ hxj)))
    have hss : (s.erase i₀).filter (fun j => x j ∈ A) ⊂ s :=
      Finset.ssubset_of_subset_of_ssubset (Finset.filter_subset _ _) (Finset.erase_ssubset hi₀)
    have hmem : ∀ j ∈ (s.erase i₀).filter (fun j => x j ∈ A), j ∈ s ∧ j ≠ i₀ ∧ x j ∈ A :=
      fun j hj => ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_filter j hj),
        Finset.ne_of_mem_erase (Finset.mem_of_mem_filter j hj), (Finset.mem_filter.1 hj).2⟩
    obtain ⟨H, hHc, hHinj, hHimg, hHeq, hHB, hHL⟩ := ih _ hss hAL hB hALB hAL' hB' hALB' hkc
      hkinj hkimg (hkA hA.left_mem) ((hkL (hL i₀ hi₀).right_mem).trans hgy)
      (fun j hj => hL j (hmem j hj).1)
      (fun j hj => by
        obtain ⟨hjs, hne, hxj⟩ := hmem j hj
        rw [union_right_comm A (L i₀) B]
        exact (key j hjs hne hxj).1.1)
      (fun j hj => by
        obtain ⟨hjs, hne, hxj⟩ := hmem j hj
        refine ⟨Or.inl hxj, ?_⟩
        rintro (h | h)
        · exact hxQ j hjs (h ▸ hBQ hB.left_mem)
        · exact hxQ j hjs (h ▸ hBQ hB.right_mem))
      (fun j hj => by
        obtain ⟨hjs, hne, hxj⟩ := hmem j hj
        refine ⟨(key j hjs hne hxj).1.2.1, ?_⟩
        rintro (h | h)
        · exact hyP j hjs (h ▸ hAP hA.left_mem)
        · exact (key j hjs hne hxj).1.2.2 h)
      (fun i hi j hj hij => hdisj i (hmem i hi).1 j (hmem j hj).1 hij)
      (fun j hj => by
        obtain ⟨hjs, hne, hxj⟩ := hmem j hj
        rw [hkA hxj]
        exact hL' j hjs)
      (fun j hj => by
        obtain ⟨hjs, hne, hxj⟩ := hmem j hj
        rw [hkA hxj, union_right_comm (h₀ '' A) (L' i₀) B']
        exact (key j hjs hne hxj).2.1)
      (fun j hj => by
        obtain ⟨hjs, hne, hxj⟩ := hmem j hj
        refine ⟨(key j hjs hne hxj).2.2.1, ?_⟩
        rintro (h | h)
        · exact hyP' j hjs (h ▸ image_mono hAP (mem_image_of_mem h₀ hA.left_mem))
        · exact (key j hjs hne hxj).2.2.2 h)
      (fun i hi j hj hij => hdisj' i (hmem i hi).1 j (hmem j hj).1 hij)
    rw [union_right_comm A (L i₀) B] at hHc hHinj hHimg
    rw [union_right_comm (h₀ '' A) (L' i₀) B'] at hHimg
    refine ⟨H, hHc, hHinj, hHimg, fun z hz => (hHeq (Or.inl hz)).trans (hkA hz),
      fun z hz => (hHeq (Or.inr hz)).trans (hkL hz), hHB, fun j hj hxj => ?_⟩
    have hjs := Finset.mem_of_mem_erase hj
    refine ⟨fun z hz => ?_, hHL j (Finset.mem_filter.2 ⟨hj, hxj⟩)⟩
    have hk := (key j hjs (Finset.ne_of_mem_erase hj) hxj).1
    rcases hk.1 hz with hz | hz | hz
    · exact Or.inl hz
    · exact Or.inr (Or.inl (Or.inl (hz ▸ hxj)))
    · exact Or.inr (Or.inl (Or.inr (mem_singleton_iff.1 hz ▸ hk.2.1)))
  obtain ⟨Ha, hHac, hHainj, hHaimg, hHaP, hHag, hHaQ, hHaL⟩ :=
    side hcut hcut' hPa hQa hPQa hPaP hQaQ hQa' hPQa'
  obtain ⟨Hb, hHbc, hHbinj, hHbimg, hHbP, hHbg, hHbQ, hHbL⟩ :=
    side hcut.symm hcut'.symm hPb.symm hQb.symm hPQb hPbP hQbQ hQb'.symm hPQb'
  -- glue along the crosscut
  obtain ⟨H, hHc, hHinj, hE₁, hE₂⟩ := exists_glue_of_isClosed
    hcut.isJordanCurve_left.isCompact_cell.isClosed
    hcut.isJordanCurve_right.isCompact_cell.isClosed hHac hHbc hHainj hHbinj
    (by
      rw [hcut.cell_inter_cell]
      exact fun z hz => (hHag hz).trans (hHbg hz).symm)
    (by
      rw [hHaimg, hHbimg, hcut'.cell_inter_cell, hcut.cell_inter_cell, hHag.image_eq, hgimg])
  rw [hcut.cell_union] at hHc hHinj
  have hLa : L i₀ ⊆ cell (Pa ∪ Qa ∪ L i₀) := fun z hz => Or.inr (Or.inr hz)
  have hPac : Pa ⊆ cell (Pa ∪ Qa ∪ L i₀) := fun z hz => Or.inr (Or.inl (Or.inl hz))
  have hQac : Qa ⊆ cell (Pa ∪ Qa ∪ L i₀) := fun z hz => Or.inr (Or.inl (Or.inr hz))
  have hPbc : Pb ⊆ cell (Pb ∪ Qb ∪ L i₀) := fun z hz => Or.inr (Or.inl (Or.inl hz))
  have hQbc : Qb ⊆ cell (Pb ∪ Qb ∪ L i₀) := fun z hz => Or.inr (Or.inl (Or.inr hz))
  refine ⟨H, hHc, hHinj, ?_, ?_, ?_, ?_⟩
  · rw [← hcut.cell_union, image_union, hE₁.image_eq, hE₂.image_eq, hHaimg, hHbimg,
      hcut'.cell_union]
  · intro z hz
    rw [← hPu] at hz
    rcases hz with hz | hz
    · exact (hE₁ (hPac hz)).trans (hHaP hz)
    · exact (hE₂ (hPbc hz)).trans (hHbP hz)
  · rw [← hQu, image_union, (hE₁.mono hQac).image_eq, (hE₂.mono hQbc).image_eq, hHaQ, hHbQ,
      hQu']
  · intro i hi
    by_cases hii : i = i₀
    · rw [hii, (hE₁.mono hLa).image_eq, hHag.image_eq, hgimg]
    · have hie : i ∈ s.erase i₀ := Finset.mem_erase.2 ⟨hii, hi⟩
      by_cases hxi : x i ∈ Pa
      · obtain ⟨hsub, himg⟩ := hHaL i hie hxi
        rw [(hE₁.mono hsub).image_eq, himg]
      · have hxi' : x i ∈ Pb := by
          have := (hx i hi).1
          rw [← hPu] at this
          exact this.resolve_left hxi
        obtain ⟨hsub, himg⟩ := hHbL i hie hxi'
        rw [(hE₂.mono hsub).image_eq, himg]

end Jordan
