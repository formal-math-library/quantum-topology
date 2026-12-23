/-
Codes of bordered diagrams seen on a model of their surface.
-/
import Canon.BorderedFloer.BorderedDiagram

/-!
# Bordered codes on a model surface

A homeomorphism of a space with the surface of a bordered diagram pulls the circles back to
circles of the whole space.  These have the same code, and they are a nice diagram if the old ones
are.

## Main results

* `FloerTheory.BorderedUniqueness.isBorderedCodeAt_pullback`: the code on the model.
* `FloerTheory.BorderedUniqueness.isNiceBorderedDiagram_pullback`: niceness on the model.
-/

open Set Topology HeegaardFloer BorderedFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {S : Set M} (Φ : X ≃ₜ S)
  {g m : ℕ} {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M}
  {a' : Fin g → Circle → X} {b' : Fin (g + 1) → Circle → X} {l' : Fin 2 → Circle → X}

/-- A chart of the surface read on the model. -/
def pullbackChart (c : OpenPartialHomeomorph S ℂ) : OpenPartialHomeomorph (univ : Set X) ℂ :=
  ((Homeomorph.Set.univ X).trans Φ).transOpenPartialHomeomorph c

/-- The inverse of the chart read on the model. -/
theorem coe_pullbackChart_symm (c : OpenPartialHomeomorph S ℂ) (z : ℂ) :
    ((pullbackChart Φ c).symm z : X) = Φ.symm (c.symm z) :=
  rfl

/-- Its target is the same. -/
theorem pullbackChart_target (c : OpenPartialHomeomorph S ℂ) :
    (pullbackChart Φ c).target = c.target := by
  simp [pullbackChart]

/-- Its corners are the preimages of the corners. -/
theorem mem_cornerSet_pullbackChart (c : OpenPartialHomeomorph S ℂ) (j : ZMod 4) (x : X) :
    x ∈ cornerSet (pullbackChart Φ c) j ↔ (Φ x : M) ∈ cornerSet c j := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, by simp [coe_pullbackChart_symm]⟩
  · rintro ⟨z, hz, he⟩
    refine ⟨z, hz, ?_⟩
    show Φ.symm (c.symm z) = x
    rw [show c.symm z = Φ x from Subtype.coe_injective he, Φ.symm_apply_apply]

/-- The regions on the model are the preimages of the regions. -/
theorem mem_region_pullback (T : Set M) {x y : X} :
    y ∈ region univ {u : X | (Φ u : M) ∈ T} x ↔ (Φ y : M) ∈ region S T (Φ x : M) := by
  set j : X → M := fun u => (Φ u : M)
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.comp Φ.isEmbedding
  have hmem : ∀ u, j u ∈ S \ T ↔ u ∈ (univ : Set X) \ j ⁻¹' T := fun u =>
    ⟨fun h => ⟨mem_univ u, h.2⟩, fun h => ⟨(Φ u).2, h.2⟩⟩
  show y ∈ connectedComponentIn (univ \ j ⁻¹' T) x ↔ j y ∈ connectedComponentIn (S \ T) (j x)
  by_cases hx : x ∈ (univ : Set X) \ j ⁻¹' T
  swap
  · rw [connectedComponentIn_eq_empty hx,
      connectedComponentIn_eq_empty (mt (hmem x).1 hx)]
    simp
  have himage : j '' (j ⁻¹' connectedComponentIn (S \ T) (j x)) =
      connectedComponentIn (S \ T) (j x) :=
    image_preimage_eq_of_subset fun v hv =>
      ⟨Φ.symm ⟨v, (connectedComponentIn_subset _ _ hv).1⟩, by simp [j]⟩
  constructor
  · intro hy
    refine ((hj.continuous.continuousOn.image_connectedComponentIn_subset hx).trans
      (connectedComponentIn_mono (j x) ?_)) (mem_image_of_mem j hy)
    rintro _ ⟨u, hu, rfl⟩
    exact (hmem u).2 hu
  · intro hy
    refine IsPreconnected.subset_connectedComponentIn
      (s := j ⁻¹' connectedComponentIn (S \ T) (j x)) ?_
      (mem_connectedComponentIn ((hmem x).2 hx))
      (fun u hu => (hmem u).1 (connectedComponentIn_subset _ _ hu)) hy
    rw [← hj.isInducing.isPreconnected_image, himage]
    exact isPreconnected_connectedComponentIn

variable (ha : ∀ i x, x ∈ range (a' i) ↔ (Φ x : M) ∈ range (a i))
  (hb : ∀ j x, x ∈ range (b' j) ↔ (Φ x : M) ∈ range (b j))
  (hl : ∀ s u, (Φ (l' s u) : M) = l s u)

include ha hl in
/-- The α-curves on the model. -/
theorem lowerSet_pullback :
    (⋃ i, range (a' i)) ∪ ⋃ s, range (l' s) =
      {x | (Φ x : M) ∈ (⋃ i, range (a i)) ∪ ⋃ s, range (l s)} := by
  ext x
  simp only [mem_union, mem_iUnion, ha, mem_ofPred_eq]
  refine or_congr Iff.rfl (exists_congr fun s => ⟨?_, ?_⟩)
  · rintro ⟨u, rfl⟩
    exact ⟨u, (hl s u).symm⟩
  · rintro ⟨u, hu⟩
    exact ⟨u, Φ.injective (Subtype.coe_injective ((hl s u).trans hu))⟩

include hb in
/-- The β-circles on the model. -/
theorem upperSet_pullback :
    (⋃ j, range (b' j)) = {x | (Φ x : M) ∈ ⋃ j, range (b j)} := by
  ext x
  simp only [mem_iUnion, hb, mem_ofPred_eq]

include ha hb hl in
/-- **The code on the model.** -/
theorem isBorderedCodeAt_pullback
    (hS : (⋃ i, range (a i)) ∪ (⋃ s, range (l s)) ∪ (⋃ j, range (b j)) ⊆ S)
    {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
    {pt : Fin m → M} {c : Fin m → OpenPartialHomeomorph S ℂ} {w : M}
    (h : IsBorderedCodeAt S a b l p₀ edge low up P pt c w) :
    ∃ (pt' : Fin m → X) (w' : X), (∀ p, (Φ (pt' p) : M) = pt p) ∧ (Φ w' : M) = w ∧
      IsBorderedCodeAt univ a' b' l' p₀ edge low up P pt'
        (fun p => pullbackChart Φ (c p)) w' := by
  obtain ⟨⟨hinj, h0, h0B, hiff⟩, hlu, hc, ⟨ε, hε, hll⟩, hcoh, hedge, hw, hP⟩ := h
  set j : X → M := fun u => (Φ u : M)
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.comp Φ.isEmbedding
  have hptS : ∀ p, pt p ∈ S := fun p => (hc p).2.1 ▸ ((c p).symm 0).2
  have hwS : w ∈ S := by
    obtain ⟨v, hv⟩ : (cornerSet (c p₀) 0).Nonempty :=
      Nonempty.image _ ⟨((1 / 4 : ℝ) : ℂ) * (1 + Complex.I), by
        simp [HeegaardFloer.sector, Complex.norm_eq_sqrt_sq_add_sq]
        rw [Real.sqrt_lt' one_pos]
        norm_num⟩
    by_contra hwS
    have hwT : w ∉ S \ ((⋃ i, range (a i)) ∪ (⋃ s, range (l s)) ∪ ⋃ j, range (b j)) :=
      fun h => hwS h.1
    have := hw hv
    rw [HeegaardFloer.region, connectedComponentIn_eq_empty hwT] at this
    exact this
  have hA := lowerSet_pullback Φ ha hl
  have hB := upperSet_pullback Φ hb
  have hAB : ((⋃ i, range (a' i)) ∪ ⋃ s, range (l' s)) ∪ (⋃ j, range (b' j)) =
      {x | j x ∈ (⋃ i, range (a i)) ∪ (⋃ s, range (l s)) ∪ ⋃ j, range (b j)} := by
    rw [hA, hB]; rfl
  have hl' : ∀ s u x, j x = l s u → x = l' s u := fun s u x hx =>
    hj.injective (hx.trans (hl s u).symm)
  have hlr : ∀ s x, x ∈ range (l' s) ↔ j x ∈ range (l s) := fun s x =>
    ⟨fun ⟨u, hu⟩ => hu ▸ ⟨u, (hl s u).symm⟩, fun ⟨u, hu⟩ => ⟨u, (hl' s u x hu.symm).symm⟩⟩
  have hpre : ∀ v : S, (Φ (Φ.symm v) : M) = v := fun v => by simp
  have hpt : ∀ p, j (Φ.symm ⟨pt p, hptS p⟩) = pt p := fun p => hpre _
  have hw' : j (Φ.symm ⟨w, hwS⟩) = w := hpre _
  classical
  refine ⟨fun p => Φ.symm ⟨pt p, hptS p⟩, Φ.symm ⟨w, hwS⟩, hpt, hw', ?_⟩
  dsimp only [IsBorderedCodeAt]
  rw [hAB, hA, hB]
  refine ⟨⟨fun p q e => hinj (congrArg Subtype.val (Φ.symm.injective e)), ?_, ?_, fun y => ?_⟩,
    fun p hp => ?_, fun p => ?_, ⟨ε, hε, fun t ht => ?_⟩, fun p q => ?_, fun d => ?_, ?_,
    fun d => ?_⟩
  · exact hl' 0 1 _ ((hpt p₀).trans h0)
  · show j (Φ.symm ⟨pt p₀, hptS p₀⟩) ∉ ⋃ j, range (b j)
    rw [hpt]
    exact h0B
  · have hy := hiff (j y)
    constructor
    · rintro ⟨p, rfl⟩
      rcases (hiff _).1 ⟨p, (hpt p).symm⟩ with e | e
      · exact .inl (hl' 0 1 _ e)
      · exact .inr e
    · rintro (e | e)
      · obtain ⟨p, hp⟩ := hy.2 (.inl (by rw [e]; exact hl 0 1))
        exact ⟨p, hj.injective ((hpt p).trans hp)⟩
      · obtain ⟨p, hp⟩ := hy.2 (.inr e)
        exact ⟨p, hj.injective ((hpt p).trans hp)⟩
  · obtain ⟨⟨u, hu⟩, v, hv⟩ := hlu p hp
    constructor
    · rcases hlp : low p with i | s <;> rw [hlp] at hu
      · exact (ha i _).2 ⟨u, hu.trans (hpt p).symm⟩
      · exact (hlr s _).2 ⟨u, hu.trans (hpt p).symm⟩
    · exact (hb _ _).2 ⟨v, hv.trans (hpt p).symm⟩
  · obtain ⟨ht, h0', hz⟩ := hc p
    refine ⟨(pullbackChart_target Φ _).trans ht, ?_, fun z hzb => ?_⟩
    · refine hj.injective ?_
      rw [hpt, coe_pullbackChart_symm, ← h0']
      exact hpre _
    · obtain ⟨h1, h2, h3, h4⟩ := hz z hzb
      rw [coe_pullbackChart_symm]
      split_ifs at h1 h2 ⊢ with hpp <;>
        simp only [hlr, mem_ofPred_eq, j, hpre] <;>
        exact ⟨h1, h2, h3, h4⟩
  · obtain ⟨⟨r, hr, hr'⟩, r', hrr, hr''⟩ := hll t ht
    exact ⟨⟨r, hr, (hl' _ _ _ ((hpre _).trans hr'.symm)).symm⟩,
      r', hrr, (hl' _ _ _ ((hpre _).trans hr''.symm)).symm⟩
  · obtain ⟨k, hk, hkS, hkc⟩ := hcoh p q
    have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Metric.ball (0 : ℂ) 1,
        j (if h : k t z ∈ S then Φ.symm ⟨k t z, h⟩ else Φ.symm ⟨w, hwS⟩) = k t z := by
      intro t ht z hz
      rw [dif_pos ((hkS t ht).2 hz)]
      exact hpre _
    refine ⟨fun t z => if h : k t z ∈ S then Φ.symm ⟨k t z, h⟩ else Φ.symm ⟨w, hwS⟩,
      hj.isInducing.continuousOn_iff.2 (hk.congr fun v hv => key v.1 hv.1 v.2 hv.2),
      fun t ht => ⟨fun z hz z' hz' e => (hkS t ht).1 hz hz' ?_, fun z _ => mem_univ _⟩,
      fun z hz => ⟨hj.injective ?_, hj.injective ?_⟩⟩
    · rw [← key t ht z hz, ← key t ht z' hz']
      exact congrArg j e
    · rw [key 0 (left_mem_Icc.2 zero_le_one) z hz, (hkc z hz).1, coe_pullbackChart_symm]
      exact (hpre _).symm
    · rw [key 1 (right_mem_Icc.2 zero_le_one) z hz, (hkc z hz).2, coe_pullbackChart_symm]
      exact (hpre _).symm
  · obtain ⟨h1, h2, k, hk, hk0, hk1, hint, ⟨ε₀, hε₀, hs⟩, ⟨ε₁, hε₁, he⟩, hcor⟩ := hedge d
    have hkS : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, k t s ∈ S := by
      intro t ht s hs'
      rcases hs'.1.eq_or_lt with rfl | hs0
      · rcases ht.1.eq_or_lt with rfl | ht0
        · exact hk0 ▸ hptS _
        rcases ht.2.eq_or_lt with rfl | ht1
        · exact hk1 ▸ hptS _
        exact hS (hint t ⟨ht0, ht1⟩).1
      · exact ((hcor s ⟨hs0, hs'.2⟩).2.2 t ht).1
    set k' : ℝ → ℝ → X := fun t s =>
      if h : k t s ∈ S then Φ.symm ⟨k t s, h⟩ else Φ.symm ⟨w, hwS⟩
    have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, j (k' t s) = k t s := by
      intro t ht s hs'
      simp only [k']
      rw [dif_pos (hkS t ht s hs')]
      exact hpre _
    have h00 := left_mem_Icc.2 (zero_le_one (α := ℝ))
    have h11 := right_mem_Icc.2 (zero_le_one (α := ℝ))
    refine ⟨h1, h2, k', hj.isInducing.continuousOn_iff.2
      (hk.congr fun v hv => key v.1 hv.1 v.2 hv.2),
      hj.injective ((key 0 h00 0 h00).trans (hk0.trans (hpt _).symm)),
      hj.injective ((key 1 h11 0 h00).trans (hk1.trans (hpt _).symm)),
      fun t ht => ?_, ⟨min ε₀ 1, lt_min hε₀ one_pos, fun t ht => ?_⟩,
      ⟨min ε₁ 1, lt_min hε₁ one_pos, fun t ht => ?_⟩, fun s hs' => ?_⟩
    · have e := key t (Ioo_subset_Icc_self ht) 0 h00
      refine ⟨?_, ?_⟩
      · rw [mem_ofPred_eq, e]
        exact (hint t ht).1
      · rintro ⟨p, hp⟩
        exact (hint t ht).2 ⟨p, by rw [← e, ← hp, hpt]⟩
    · obtain ⟨r, hr, hr'⟩ := hs t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
      refine ⟨r, hr, hj.injective ?_⟩
      rw [key t ⟨ht.1.le, (ht.2.trans_le (min_le_right _ _)).le⟩ 0 h00, hr', coe_pullbackChart_symm]
      exact (hpre _).symm
    · obtain ⟨r, hr, hr'⟩ := he t ⟨by linarith [ht.1, min_le_left ε₁ 1], ht.2⟩
      refine ⟨r, hr, hj.injective ?_⟩
      rw [key t ⟨by linarith [ht.1, min_le_right ε₁ 1], ht.2.le⟩ 0 h00, hr', coe_pullbackChart_symm]
      exact (hpre _).symm
    · obtain ⟨g0, g1, g2⟩ := hcor s hs'
      have hsI := Ioc_subset_Icc_self hs'
      refine ⟨?_, ?_, fun t ht => ⟨mem_univ _, ?_⟩⟩
      · rw [mem_cornerSet_pullbackChart]
        show j (k' 0 s) ∈ _
        rw [key 0 h00 s hsI]
        exact g0
      · rw [mem_cornerSet_pullbackChart]
        show j (k' 1 s) ∈ _
        rw [key 1 h11 s hsI]
        exact g1
      · rw [mem_ofPred_eq, key t ht s hsI]
        exact (g2 t ht).2
  · intro v hv
    rw [mem_cornerSet_pullbackChart] at hv
    rw [mem_region_pullback, hpre]
    exact hw hv
  · rw [hP d]
    constructor
    · intro hd v hv
      rw [mem_cornerSet_pullbackChart] at hv
      rw [mem_region_pullback, hpre]
      exact hd hv
    · rintro hd _ ⟨z, hz, rfl⟩
      have := hd ((mem_cornerSet_pullbackChart Φ (c d.1) d.2 (Φ.symm ((c d.1).symm z))).2
        ⟨z, hz, (hpre _).symm⟩)
      rw [mem_region_pullback, hpre, hpre] at this
      exact this

include ha hb hl in
/-- **A nice diagram on the model.** -/
theorem isNiceBorderedDiagram_pullback
    (hS : (⋃ i, range (a i)) ∪ (⋃ s, range (l s)) ∪ (⋃ j, range (b j)) ⊆ S)
    (h : IsNiceBorderedDiagram S a b l) : IsNiceBorderedDiagram univ a' b' l' := by
  obtain ⟨m, p₀, edge, low, up, P, pt, c, w, hcode, hdisc, hsmall⟩ := h
  obtain ⟨pt', w', -, hw', hcode'⟩ := isBorderedCodeAt_pullback Φ ha hb hl hS hcode
  refine ⟨m, p₀, edge, low, up, P, pt', _, w', hcode', fun y hy hyw => ?_, hsmall⟩
  have hreg : region univ (((⋃ i, range (a' i)) ∪ ⋃ s, range (l' s)) ∪ ⋃ j, range (b' j)) y =
      {x | (Φ x : M) ∈ region S
        ((⋃ i, range (a i)) ∪ (⋃ s, range (l s)) ∪ ⋃ j, range (b j)) (Φ y : M)} := by
    ext x
    rw [lowerSet_pullback Φ ha hl, upperSet_pullback Φ hb]
    exact mem_region_pullback Φ ((⋃ i, range (a i)) ∪ (⋃ s, range (l s)) ∪ ⋃ j, range (b j))
  rw [lowerSet_pullback Φ ha hl, upperSet_pullback Φ hb] at hy
  rw [hreg, mem_ofPred_eq, hw'] at hyw
  obtain ⟨⟨e⟩, d, hd⟩ := hdisc (Φ y : M) ⟨(Φ y).2, hy.2⟩ hyw
  refine ⟨⟨(Homeomorph.setCongr hreg).trans (Homeomorph.trans ?_ e)⟩, d, fun x hx => ?_⟩
  · exact
      { toFun := fun v => ⟨(Φ v.1 : M), v.2⟩
        invFun := fun v => ⟨Φ.symm ⟨v.1, (connectedComponentIn_subset _ _ v.2).1⟩, by
          rw [mem_ofPred_eq, Φ.apply_symm_apply]
          exact v.2⟩
        left_inv := fun v => Subtype.ext (Φ.symm_apply_apply _)
        right_inv := fun v => Subtype.ext (by simp)
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
  · rw [hreg]
    exact hd ((mem_cornerSet_pullbackChart Φ _ _ x).1 hx)

end FloerTheory.BorderedUniqueness
