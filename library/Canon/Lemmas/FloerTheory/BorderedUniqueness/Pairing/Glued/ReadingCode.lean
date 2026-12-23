/-
The cell code of a reading on the darts of two curve families.
-/
import Canon.Lemmas.FloerAnalysis.LSP.NiceCode

/-!
# Readings as cell codes

An identification of the ends of a code with the darts of a pair of curve families keeps the
quarter turns, so at each crossing it is the frame or the frame turned by a half turn.  The
turned frames show that the code is read off the pair as a cell code.

## Main results

* `FloerAnalysis.CodeCells.IsReading.isCellCode`: the code is a cell code of the pair.
* `FloerAnalysis.CodeCells.IsReading.hasBigonSquareFaces`: its faces are small for a nice pair.
* `FloerAnalysis.CodeCells.IsReading.isAdmissibleCode`: it is admissible with the diagram.
-/

noncomputable section

open Set Metric Filter Topology HeegaardFloer HeegaardFloer.CurveFamily

namespace FloerAnalysis.CodeCells

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {P : Cells.CurvePair S g}

omit [RiemannSurface S] in
/-- The opposite of a positive chart is positive. -/
theorem isPositive_neg {χ : OpenPartialHomeomorph S ℂ} (h : Cells.IsPositive χ) :
    Cells.IsPositive (χ.transHomeomorph (Homeomorph.neg ℂ)) := fun q hq => by
  obtain ⟨L, hL, hpos⟩ := h q hq
  refine ⟨-L, hL.neg, ?_⟩
  simpa [Cells.area] using hpos

namespace IsReading

variable {m : ℕ} {w : S} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {B : Finset (Fin m × ZMod 4)} {σ : Fin m × ZMod 4 ≃ P.Dart}
  (h : IsReading P w edge circ B σ)
include h

/-- The ends at a crossing are those at the first one, turned. -/
theorem apply_eq (p : Fin m) (j : ZMod 4) : σ (p, j) = ((σ (p, 0)).1, (σ (p, 0)).2 + j) := by
  have h1 := h.rot p 0
  have h2 := h.rot p 1
  have h3 := h.rot p 2
  rw [zero_add] at h1
  rw [h1, show (1 : ZMod 4) + 1 = 2 from rfl, add_assoc, show (1 : ZMod 4) + 1 = 2 from rfl] at h2
  rw [h2, show (2 : ZMod 4) + 1 = 3 from rfl, add_assoc, show (2 : ZMod 4) + 1 = 3 from rfl] at h3
  rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl
  exacts [by rw [add_zero], h1, h2, h3]

/-- The next corner of a face goes to the next dart. -/
theorem apply_faceNext (d : Fin m × ZMod 4) : σ (faceNext edge d) = P.dartMap.next (σ d) := by
  show σ ((edge d).1, (edge d).2 - 1) = _
  rw [P.dartMap_next, ← h.flip, ← Prod.mk.eta (p := edge d), h.apply_eq, h.apply_eq _ (edge d).2]
  exact congrArg (Prod.mk _) (add_sub_assoc _ _ _).symm

/-- The first end at a crossing leaves along the first or the opposite half axis of the frame. -/
theorem apply_zero_cases (p : Fin m) : (σ (p, 0)).2 = 0 ∨ (σ (p, 0)).2 = 2 := by
  have := h.family (p, 0)
  revert this
  show Cells.endFamily (σ (p, 0)).2 = false → _
  generalize (σ (p, 0)).2 = t
  revert t
  decide

/-- Faces away from the basepoint of a nice pair are bigons and squares. -/
theorem hasBigonSquareFaces [CompactSpace S] (hn : P.IsNice {w}) : HasBigonSquareFaces edge B :=
  fun d hd => card_faceOf_eq hn σ h.apply_faceNext fun hm => hd ((h.base d).2 hm)

/-- **A reading is a cell code.** -/
theorem isCellCode [CompactSpace S] [PreconnectedSpace S] (hw : w ∈ P.off) :
    IsCellCode (univ : Set S) (Function.uncurry (P.curve false))
      (Function.uncurry (P.curve true)) w edge circ B := by
  classical
  have ht := h.apply_zero_cases
  let x : Fin m → P.Crossing := fun p => (σ (p, 0)).1
  have hfst : ∀ d, (σ d).1 = x d.1 := fun d => by rw [← Prod.mk.eta (p := d), h.apply_eq]
  have hxinj : Function.Injective x := fun p q e => by
    have : σ (p, (σ (q, 0)).2 - (σ (p, 0)).2) = σ (q, 0) := by
      rw [h.apply_eq, add_sub_cancel]
      exact Prod.ext e rfl
    exact congrArg Prod.fst (σ.injective this)
  have hxsurj : ∀ y, ∃ p, x p = y := fun y =>
    ⟨(σ.symm (y, 0)).1, by rw [← hfst (σ.symm (y, 0)), σ.apply_symm_apply]⟩
  let χ : Fin m → OpenPartialHomeomorph S ℂ := fun p =>
    if (σ (p, 0)).2 = 0 then (P.frame (x p)).chart
    else (P.frame (x p)).chart.transHomeomorph (Homeomorph.neg ℂ)
  set c := fun p => CornerChart.onUniv (χ p) with hcdef
  have hsymm : ∀ d z, ((c d.1).symm (z * Complex.I ^ d.2.val) : S) =
      (P.frame (σ d).1).chart.symm (z * Complex.I ^ (σ d).2.val) := fun d z => by
    obtain ⟨p, j⟩ := d
    rw [hcdef, CornerChart.onUniv_symm_apply, h.apply_eq p j]
    simp only [χ]
    rcases ht p with e | e <;> rw [e]
    · rw [if_pos rfl, zero_add]
    · rw [if_neg (by decide)]
      show (P.frame (x p)).chart.symm (-(z * Complex.I ^ j.val)) = _
      congr 1
      have key : ∀ j : ZMod 4, (j.val + 2) % 4 = (2 + j).val := by decide
      rw [← key, ← Complex.I_pow_eq_pow_mod, pow_add, Complex.I_sq]
      ring
  have htarget : ∀ p, (χ p).target = ball 0 1 := fun p => by
    simp only [χ]
    split_ifs
    · exact (P.frame (x p)).target_eq
    · ext z
      simp [(P.frame (x p)).target_eq, OpenPartialHomeomorph.transHomeomorph]
  have hpos : ∀ p, Cells.IsPositive (χ p) := fun p => by
    simp only [χ]
    split_ifs
    exacts [(P.frame (x p)).isPositive, isPositive_neg (P.frame (x p)).isPositive]
  have hc : ∀ p, Manifold3.IsCrossingChart univ (P.union false) (P.union true) (x p : S) (c p) := by
    intro p
    obtain ⟨-, h0, hax⟩ := P.isCrossingChart_frame (x p)
    have hz : ∀ z, ((c p).symm z : S) = (P.frame (x p)).chart.symm z ∨
        ((c p).symm z : S) = (P.frame (x p)).chart.symm (-z) := fun z => by
      rw [hcdef, CornerChart.onUniv_symm_apply]
      simp only [χ]
      split_ifs
      exacts [Or.inl rfl, Or.inr rfl]
    refine ⟨by rw [hcdef]; simp [CornerChart.onUniv, htarget p], ?_, fun z hzb => ?_⟩
    · rcases hz 0 with e | e <;> rw [e]
      exacts [h0, by rw [neg_zero]; exact h0]
    · rcases hz z with e | e <;> rw [e]
      exacts [hax z hzb, by
        simpa [CornerChart.onUniv_symm_apply] using hax (-z) (by simpa using hzb)]
  have hcorner : ∀ d, cornerSet (c d.1) d.2 = P.quarter (σ d) := fun d => by
    have key : ∀ (j : ZMod 4) (z : ℂ), z * (-Complex.I) ^ j.val * Complex.I ^ j.val = z :=
      fun j z => by rw [mul_assoc, ← mul_pow, neg_mul, Complex.I_mul_I, neg_neg, one_pow, mul_one]
    have key' : ∀ (j : ZMod 4) (z : ℂ), z * Complex.I ^ j.val * (-Complex.I) ^ j.val = z :=
      fun j z => by rw [mul_assoc, ← mul_pow, mul_neg, Complex.I_mul_I, neg_neg, one_pow, mul_one]
    rw [cornerSet, Cells.CurvePair.quarter]
    ext y
    constructor <;> rintro ⟨z, ⟨hz1, hz⟩, rfl⟩
    · refine ⟨z * (-Complex.I) ^ d.2.val * Complex.I ^ (σ d).2.val,
        ⟨by simpa [norm_mul] using hz1, by rwa [key']⟩, ?_⟩
      rw [← hsymm, key]
    · refine ⟨z * (-Complex.I) ^ (σ d).2.val * Complex.I ^ d.2.val,
        ⟨by simpa [norm_mul] using hz1, by rwa [key']⟩, ?_⟩
      show ((c d.1).symm _ : S) = _
      rw [hsymm, key]
  have hsub : ∀ d y, cornerSet (c d.1) d.2 ⊆ P.regionOf y ↔
      P.cornerRegion (σ d) = P.regionOf y := fun d y => by
    rw [hcorner]
    refine ⟨fun h => P.cornerPoint_mem_regionOf_iff.1 (h (P.cornerPoint_mem_quarter _)),
      fun h => h ▸ P.quarter_subset_cornerRegion _⟩
  have hmarked : ∀ d, d ∈ B ↔ P.cornerRegion (σ d) = P.regionOf w := fun d => by
    rw [h.base, Cells.CurvePair.IsMarked, disjoint_singleton_right, not_not]
    exact ⟨fun e => connectedComponentIn_eq e, fun e => e ▸ mem_connectedComponentIn hw⟩
  have hwoff : w ∈ (univ : Set S) \ (P.union false ∪ P.union true) := by
    obtain ⟨h1, h2⟩ := Bool.forall_bool.1 (P.mem_off_iff.1 hw)
    exact ⟨mem_univ _, fun h => h.elim h1 h2⟩
  have hfr : ∀ d, ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, ∃ r ∈ Ioo (0 : ℝ) 1,
      P.edgePath (σ d) t = ((c d.1).symm (r * Complex.I ^ d.2.val) : S) := fun d => by
    have hR := (P.frame (σ d).1).radius_pos
    have hl := (P.len_spec (σ d)).1
    refine ⟨(P.frame (σ d).1).radius / P.len (σ d), div_pos hR hl, fun t ht => ?_⟩
    have h1 : P.len (σ d) * t < (P.frame (σ d).1).radius := by
      have := ht.2
      rw [lt_div_iff₀ hl] at this
      linarith
    refine ⟨_, ⟨div_pos (mul_pos hl ht.1) hR, (div_lt_one hR).2 h1⟩, ?_⟩
    rw [hsymm]
    exact (P.edgePath_frameAxis (σ d) ht.1.le h1).trans rfl
  refine ⟨fun p => (x p : S), c, ⟨Subtype.val_injective.comp hxinj, fun y => ?_⟩, fun p => ?_, ?_,
    ?_, fun d => ?_, ⟨?_, fun d => ?_⟩, fun d hd => ?_, fun y hy hwy => ?_⟩
  · simp only [range_uncurry_curve]
    refine ⟨fun ⟨p, hp⟩ => hp ▸ (x p).2, fun hy => ?_⟩
    obtain ⟨p, hp⟩ := hxsurj ⟨y, hy⟩
    exact ⟨p, congrArg Subtype.val hp⟩
  · have hon : ∀ j, ∃ u, P.curve (CodeDarts.endColour (p, j))
        (circ (p, CodeDarts.endColour (p, j))) u = (x p : S) := fun j => by
      refine ⟨Circle.exp (P.angleOf (σ (p, j))), ?_⟩
      have := P.path_angleOf (σ (p, j))
      rw [h.family, h.curve, hfst] at this
      exact this
    obtain ⟨u, hu⟩ := hon 0
    obtain ⟨v, hv⟩ := hon 1
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  · intro p
    simp only [range_uncurry_curve]
    exact hc p
  · exact LSP.areCoherentlyOriented_of_isPositive hpos htarget
  · obtain ⟨k, hcont, hbot, hside⟩ := P.exists_edgeStrip (σ d)
    refine ⟨?_, fun he => ?_, k, hcont, ?_, ?_, fun t ht => ⟨?_, ?_⟩, ?_, ?_, fun s hs => ?_⟩
    · apply σ.injective
      rw [h.flip, h.flip, P.flipDart_flipDart]
    · exact P.dartMap.flip_ne (σ d) ((h.flip d).symm.trans (congrArg σ he))
    · rw [hbot 0 ⟨le_rfl, zero_le_one⟩, P.edgePath_zero, hfst]
    · rw [hbot 1 ⟨zero_le_one, le_rfl⟩, P.edgePath_one, ← h.flip, hfst]
    · simp only [range_uncurry_curve, hbot t (Ioo_subset_Icc_self ht)]
      have := P.edgePath_mem_union (σ d) t
      cases hf : P.family (σ d) <;> rw [hf] at this
      exacts [Or.inl this, Or.inr this]
    · rintro ⟨p, hp⟩
      rw [hbot t (Ioo_subset_Icc_self ht)] at hp
      refine P.edgePath_not_mem_crossings (σ d) ht ?_
      rw [← show (x p : S) = P.edgePath (σ d) t from hp]
      exact (x p).2
    · obtain ⟨ε, hε, hε'⟩ := hfr d
      refine ⟨min ε 1, lt_min hε one_pos, fun t ht => ?_⟩
      rw [hbot t ⟨ht.1.le, ht.2.le.trans (min_le_right _ _)⟩]
      exact hε' t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    · obtain ⟨ε, hε, hε'⟩ := hfr (edge d)
      refine ⟨min ε 1, lt_min hε one_pos, fun t ht => ?_⟩
      obtain ⟨r, hr, he⟩ := hε' (1 - t)
        ⟨by linarith [ht.2], by linarith [ht.1, min_le_left ε 1]⟩
      refine ⟨r, hr, ?_⟩
      rw [hbot t ⟨by linarith [ht.1, min_le_right ε 1], ht.2.le⟩, ← he, h.flip,
        P.edgePath_flipDart, sub_sub_cancel]
    · obtain ⟨h0, h1, hoff⟩ := hside s hs
      refine ⟨(hcorner d).symm ▸ h0, ?_, fun t ht => ⟨mem_univ _, ?_⟩⟩
      · rw [hcorner, h.apply_faceNext]
        exact h1
      · simp only [range_uncurry_curve]
        obtain ⟨h2, h3⟩ := Bool.forall_bool.1 (P.mem_off_iff.1 (hoff t ht))
        exact fun e => e.elim h2 h3
  · simp only [range_uncurry_curve]
    exact hwoff
  · simp only [range_uncurry_curve, region_eq_regionOf]
    rw [hsub]
    exact hmarked d
  · simp only [range_uncurry_curve, region_eq_regionOf]
    refine ⟨P.cornerPoint (σ d), (hsub d _).2 rfl, ?_⟩
    rw [range_uncurry_curve, range_uncurry_curve, region_eq_regionOf]
    exact h.isDisc _ fun e => hd ((h.base d).2 e)
  · simp only [range_uncurry_curve, region_eq_regionOf] at hy hwy ⊢
    have hyoff : y ∈ P.off := by
      rw [P.mem_off_iff, Bool.forall_bool]
      exact ⟨fun e => hy.2 (Or.inl e), fun e => hy.2 (Or.inr e)⟩
    obtain ⟨e, he⟩ := h.exists_corner y hyoff hwy
    exact ⟨σ.symm e, (hsub _ _).2 (by rw [σ.apply_symm_apply]; exact he)⟩

/-- The code read off an admissible diagram is admissible. -/
theorem isAdmissibleCode [CompactSpace S] (hw : w ∈ P.off) (hn : P.IsNice {w})
    (hadm : Manifold3.IsAdmissibleDiagram univ (P.curve false) (P.curve true) {w}) :
    IsAdmissibleCode edge B := by
  classical
  intro φ hφ hpos
  obtain ⟨hface, hzero, hsum⟩ := hφ
  set ψ : P.Dart → ℤ := fun e => φ (σ.symm e)
  have hψface : P.dartMap.IsFaceConstant ψ := fun e => by
    show φ (σ.symm (P.dartMap.next e)) = φ (σ.symm e)
    rw [← hface (σ.symm e)]
    congr 1
    rw [σ.symm_apply_eq, h.apply_faceNext, σ.apply_symm_apply]
  have hψzero : ∀ e, P.IsMarked {w} e → ψ e = 0 := fun e he =>
    hzero _ ((h.base _).2 (by rwa [σ.apply_symm_apply]))
  set f : S → ℤ := fun q =>
    if hex : ∃ e, P.cornerRegion e = P.regionOf q then ψ hex.choose else 0
  have hf : ∀ e q, P.cornerRegion e = P.regionOf q → f q = ψ e := fun e q he => by
    have hex : ∃ e, P.cornerRegion e = P.regionOf q := ⟨e, he⟩
    simp only [f, dif_pos hex]
    exact eq_of_cornerRegion_eq hn hψface hψzero (hex.choose_spec.trans he.symm)
  have hfval : ∀ d, φ d = f (P.cornerPoint (σ d)) := fun d => by
    rw [hf (σ d) _ rfl]
    show φ d = φ _
    rw [σ.symm_apply_apply]
  have hcs : Manifold3.circleSet (P.curve false) = P.union false ∧
      Manifold3.circleSet (P.curve true) = P.union true := ⟨rfl, rfl⟩
  have hreg : ∀ y, connectedComponentIn (univ \ (P.union false ∪ P.union true)) y = P.regionOf y :=
    region_eq_regionOf
  have hperiodic : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet (P.curve false))
      (Manifold3.circleSet (P.curve true)) {w} f := by
    rw [hcs.1, hcs.2]
    refine ⟨fun x hx y hy => ?_, fun y hy => ?_, fun p hp cp hcp q hq => ?_⟩
    · rw [hreg] at hy
      have heq : P.regionOf y = P.regionOf x := (connectedComponentIn_eq hy).symm
      simp only [f, heq]
    · rw [mem_singleton_iff.1 hy]
      by_cases hex : ∃ e, P.cornerRegion e = P.regionOf w
      · simp only [f, dif_pos hex]
        refine hψzero _ ?_
        rw [Cells.CurvePair.IsMarked, hex.choose_spec, disjoint_singleton_right, not_not]
        exact mem_connectedComponentIn hw
      · simp only [f, dif_neg hex]
    · obtain ⟨pc, rfl⟩ : ∃ pc : P.Crossing, (pc : S) = p := ⟨⟨p, hp⟩, rfl⟩
      obtain ⟨r, ε₁, ε₂, hr, -, h₁, h₂, hs, -⟩ := exists_hasSigns (p := pc) hcp
      obtain ⟨p', hp'⟩ : ∃ p, (σ (p, 0)).1 = pc := ⟨(σ.symm (pc, 0)).1, by
        rw [show (σ ((σ.symm (pc, 0)).1, 0)).1 = (σ (σ.symm (pc, 0))).1 by
          rw [← Prod.mk.eta (p := σ.symm (pc, 0)), h.apply_eq _ (σ.symm (pc, 0)).2],
          σ.apply_symm_apply]⟩
      have hval : ∀ j, f (q j) =
          φ (p', CornerChart.quarterFlip ε₁ ε₂ j - (σ (p', 0)).2) := fun j => by
        rw [hfval]
        set e : P.Dart := (pc, CornerChart.quarterFlip ε₁ ε₂ j)
        have he : σ (p', CornerChart.quarterFlip ε₁ ε₂ j - (σ (p', 0)).2) = e := by
          rw [h.apply_eq, add_sub_cancel, hp']
        rw [he, hf e _ rfl, hf e]
        have h' := (cornerSet_subset_iff hcp hr h₁ h₂ hs j (P.cornerPoint e)).2 rfl (hq j)
        rw [region_eq_regionOf] at h'
        exact (connectedComponentIn_eq h')
      have hp0 := hsum p'
      simp only [hval, Finset.notMem_empty, if_false, sub_self] at hp0 ⊢
      rw [Manifold3.sum_neg_one_pow_mul_quarter]
      rcases h.apply_zero_cases p' with e | e <;> rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
        norm_num [e, CornerChart.quarterFlip] <;>
        (try simp only [show (4 : ZMod 4) = 0 from rfl, show (5 : ZMod 4) = 1 from rfl,
          neg_zero, show (-1 : ZMod 4) = 3 from rfl, show (-2 : ZMod 4) = 2 from rfl,
          show (-3 : ZMod 4) = 1 from rfl]) <;>
        linarith
  intro d
  rw [hfval]
  refine hadm f hperiodic (fun y hy => ?_) _ ?_
  · by_cases hex : ∃ e, P.cornerRegion e = P.regionOf y
    · simp only [f, dif_pos hex]
      exact hpos _
    · simp only [f, dif_neg hex, le_refl]
  · obtain ⟨h1, h2⟩ := Bool.forall_bool.1 (P.mem_off_iff.1 (P.cornerPoint_mem_off (σ d)))
    exact ⟨mem_univ _, fun h => h.elim h1 h2⟩

end IsReading

end FloerAnalysis.CodeCells

end
