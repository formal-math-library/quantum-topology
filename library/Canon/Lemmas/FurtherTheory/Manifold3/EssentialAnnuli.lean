/-
Every essential annulus can be moved into the characteristic submanifold.
-/
import Canon.Lemmas.FurtherTheory.Manifold3.ProductRegions
import Canon.Lemmas.Manifold3.GlueCollar
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.SkeinStructure.Guts.IntervalBlocks

/-!
# Essential annuli and the characteristic submanifold

An essential annulus has a product neighbourhood with its sides in the subsurface.  A part of this
neighbourhood is an interval bundle whose frontier is made of two parallel copies of the annulus,
so it can be moved into the characteristic submanifold, and the annulus with it.

## Main results

* `FurtherTheory.exists_isFibredSubmanifold_of_isEssentialAnnulus`.
* `FurtherTheory.isIsotopicInto_of_isEssentialAnnulus`.
-/

open Set Topology TopManifold Manifold3 SkeinStructure.Guts
open scoped unitInterval

namespace FurtherTheory

variable {X : Type} [TopologicalSpace X] {P C A : Set X}

/-- The homeomorphism of the line that moves `0` to `1` and keeps `2` and `-2`. -/
noncomputable def shiftLine : ℝ ≃ₜ ℝ where
  toFun r := 1 + min (r / 2) (3 * r / 2)
  invFun s := max (2 * (s - 1)) (2 * (s - 1) / 3)
  left_inv r := by
    dsimp only
    rcases le_total 0 r with h | h
    · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      ring
  right_inv s := by
    dsimp only
    rcases le_total 1 s with h | h
    · rw [max_eq_left (by linarith), min_eq_left (by linarith)]
      ring
    · rw [max_eq_right (by linarith), min_eq_right (by linarith)]
      ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem shiftLine_zero : shiftLine 0 = 1 := by simp [shiftLine]

theorem shiftLine_mem_iff (r : ℝ) : r ∈ Icc (-2 : ℝ) 2 ↔ shiftLine r ∈ Icc (-2 : ℝ) 2 := by
  show _ ↔ 1 + min (r / 2) (3 * r / 2) ∈ Icc (-2 : ℝ) 2
  rcases le_total 0 r with h | h
  · rw [min_eq_left (by linarith)]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · rw [min_eq_right (by linarith)]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem shiftLine_eq_self {r : ℝ} (hr : r = 2 ∨ r = -2) : shiftLine r = r := by
  rcases hr with rfl | rfl <;> norm_num [shiftLine]

/-- A product neighbourhood of an essential annulus with its sides in the inside of `P`. -/
theorem exists_neighbourhood_of_isEssentialAnnulus (hA : IsEssentialAnnulus P A) :
    ∃ d : (Circle × unitInterval) × ℝ → X, IsOpenEmbedding d ∧ range (fun p => d (p, 0)) = A ∧
      (∀ p r, p.2 = 0 ∨ p.2 = 1 → d (p, r) ∈ P \ closure (boundary 3 X \ P)) ∧
      IsPi1Injective A ∧
      ¬ ∃ g : (Circle × unitInterval) × unitInterval → X, IsEmbedding g ∧
        (∀ p, g (p, 0) = d (p, 0)) ∧ (∀ p s, (p.2 = 0 ∨ p.2 = 1) → g (p, s) ∈ P) ∧
        ∀ p, g (p, 1) ∈ P := by
  obtain ⟨c, hc, hr, hends, hinj, hpar⟩ := hA
  let E : Set (Circle × unitInterval) := {p | p.2 = 0 ∨ p.2 = 1}
  have hE : IsCompact E := ((isClosed_eq continuous_snd continuous_const).union
    (isClosed_eq continuous_snd continuous_const)).isCompact
  have hb : ∀ p ∈ E, ∀ r, c (p, r) ∈ boundary 3 X := fun p hp r => by
    have h := mem_boundary_prod_iff (k := 2) (m := 1) (y := p) (x := r)
      (exists_halfSpaceChart_prod' (k := 1) (m := 1) (exists_chart_circle p.1)
        (exists_halfSpaceChart_unitInterval p.2)) ⟨((Homeomorph.funUnique (Fin 1) ℝ).symm.trans
          (PiLp.homeomorph 2 _).symm).toOpenPartialHomeomorph, trivial⟩
    rw [mem_boundary_iff_of_isOpenEmbedding hc, h, boundary_circle_prod_unitInterval]
    exact hp
  obtain ⟨u, v, -, hv, hEu, hv0, huv⟩ := generalized_tube_lemma hE
    (isCompact_singleton (x := (0 : ℝ)))
    ((isClosed_closure (s := boundary 3 X \ P)).isOpen_compl.preimage hc.continuous) (by
      rintro ⟨⟨z, t⟩, r⟩ ⟨hp, hr⟩
      obtain rfl : r = 0 := hr
      obtain rfl | rfl : t = 0 ∨ t = 1 := hp
      exacts [(hends z).1.2, (hends z).2.2])
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
  let ρ : ℝ → ℝ := fun r => ε * (Homeomorph.unitBall r : ℝ)
  have hρ : IsOpenEmbedding ρ := (Homeomorph.mulLeft₀ ε hε.ne').isOpenEmbedding.comp
    (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding)
  have hρ0 : ρ 0 = 0 := by simp [ρ]
  have hρv : ∀ r, ρ r ∈ v := fun r => hεv (by
    have h := (Homeomorph.unitBall r).2
    rw [mem_ball_zero_iff] at h ⊢
    rw [norm_mul, Real.norm_of_nonneg hε.le]
    nlinarith)
  refine ⟨fun q => c (q.1, ρ q.2), hc.comp (IsOpenEmbedding.id.prodMap hρ), ?_, fun p r hp => ?_,
    hinj, ?_⟩
  · simpa only [hρ0] using hr
  · have h : c (p, ρ r) ∉ closure (boundary 3 X \ P) := huv ⟨hEu hp, hρv r⟩
    exact ⟨not_not.1 fun hP => h (subset_closure ⟨hb p hp _, hP⟩), h⟩
  · simpa only [hρ0] using hpar

/-- A product neighbourhood with its sides in `P` meets the boundary in these sides only. -/
theorem mem_boundary_iff_of_neighbourhood {d : (Circle × unitInterval) × ℝ → X}
    (hd : IsOpenEmbedding d) (p : Circle × unitInterval) (r : ℝ) :
    d (p, r) ∈ boundary 3 X ↔ p.2 = 0 ∨ p.2 = 1 := by
  have h := mem_boundary_prod_iff (k := 2) (m := 1) (y := p) (x := r)
    (exists_halfSpaceChart_prod' (k := 1) (m := 1) (exists_chart_circle p.1)
      (exists_halfSpaceChart_unitInterval p.2)) ⟨((Homeomorph.funUnique (Fin 1) ℝ).symm.trans
        (PiLp.homeomorph 2 _).symm).toOpenPartialHomeomorph, trivial⟩
  rw [mem_boundary_iff_of_isOpenEmbedding hd, h, boundary_circle_prod_unitInterval]
  rfl

/-- The parallel copies of an essential annulus are essential. -/
theorem isEssentialAnnulus_copy [T2Space X] (hP : P ⊆ boundary 3 X)
    {d : (Circle × unitInterval) × ℝ → X} (hd : IsOpenEmbedding d)
    (hside : ∀ p r, p.2 = 0 ∨ p.2 = 1 → d (p, r) ∈ P \ closure (boundary 3 X \ P))
    (hinj : IsPi1Injective (range fun p => d (p, 0)))
    (hpar : ¬ ∃ g : (Circle × unitInterval) × unitInterval → X, IsEmbedding g ∧
      (∀ p, g (p, 0) = d (p, 0)) ∧ (∀ p s, (p.2 = 0 ∨ p.2 = 1) → g (p, s) ∈ P) ∧
      ∀ p, g (p, 1) ∈ P) :
    IsEssentialAnnulus P (range fun p => d (p, 1)) := by
  let κ : (Circle × unitInterval) × ↥(Icc (-2 : ℝ) 2) → X := fun q => d (q.1, q.2)
  have hκ : IsClosedEmbedding κ := Continuous.isClosedEmbedding (hd.continuous.comp (by fun_prop))
    fun q q' h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hd.injective h)
      exact Prod.ext h1 (Subtype.ext h2)
  let V : Set ((Circle × unitInterval) × ↥(Icc (-2 : ℝ) 2)) := {q | (q.2 : ℝ) ∈ Ioo (-2 : ℝ) 2}
  have hV : IsOpen (κ '' V) := by
    have e : κ '' V = d '' (univ ×ˢ Ioo (-2 : ℝ) 2) := by
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨(q.1, q.2), ⟨trivial, hq⟩, rfl⟩
      · rintro ⟨q, ⟨-, hq⟩, rfl⟩
        exact ⟨(q.1, ⟨q.2, hq.1.le, hq.2.le⟩), hq, rfl⟩
    exact e ▸ hd.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  let Θ := (Homeomorph.refl (Circle × unitInterval)).prodCongr (shiftLine.subtype shiftLine_mem_iff)
  obtain ⟨T, hT, hTo⟩ := GluePieces.exists_homeomorph_extend_fixing hκ hV Θ fun q hq => by
    refine Prod.ext rfl (Subtype.ext (shiftLine_eq_self ?_))
    have h1 := q.2.2.1
    have h2 := q.2.2.2
    by_contra! h
    exact hq ⟨lt_of_le_of_ne h1 (Ne.symm h.2), lt_of_le_of_ne h2 h.1⟩
  have hmem : ∀ p r, d (p, r) ∈ P ↔ p.2 = 0 ∨ p.2 = 1 := fun p r =>
    ⟨fun h => (mem_boundary_iff_of_neighbourhood hd p r).1 (hP h), fun h => (hside p r h).1⟩
  have hTP : ∀ x, T x ∈ P ↔ x ∈ P := fun x => by
    by_cases hx : x ∈ range κ
    · obtain ⟨q, rfl⟩ := hx
      rw [hT]
      exact (hmem _ _).trans (hmem _ _).symm
    · rw [hTo x hx]
  have hT1 : ∀ p, T (d (p, 0)) = d (p, 1) := fun p => by
    have h := hT (p, ⟨0, by norm_num⟩)
    exact h.trans (congrArg (fun r => d (p, r)) shiftLine_zero)
  refine ⟨fun q => d (q.1, q.2 + 1), hd.comp (IsOpenEmbedding.id.prodMap
    (Homeomorph.addRight (1 : ℝ)).isOpenEmbedding), by simp, fun z => ?_, ?_, ?_⟩
  · exact ⟨hside _ _ (Or.inl rfl), hside _ _ (Or.inr rfl)⟩
  · have e : range (fun p => d (p, 1)) = T '' range fun p => d (p, 0) := by
      rw [← range_comp]
      exact congrArg range (funext fun p => (hT1 p).symm)
    exact e ▸ hinj.image T
  · rintro ⟨g, hg, h0, hs, h1⟩
    refine hpar ⟨T.symm ∘ g, T.symm.isEmbedding.comp hg, fun p => ?_, fun p s hp => ?_, fun p => ?_⟩
    · rw [Function.comp_apply, h0, Homeomorph.symm_apply_eq, hT1]
      exact congrArg (fun r => d (p, r)) (zero_add 1)
    · rw [← hTP, Function.comp_apply, T.apply_symm_apply]
      exact hs p s hp
    · rw [← hTP, Function.comp_apply, T.apply_symm_apply]
      exact h1 p

/-- **A product neighbourhood of an essential annulus is fibred**: it is an interval bundle, and two
parallel copies of the annulus are its frontier. -/
theorem exists_isFibredSubmanifold_of_isEssentialAnnulus [T2Space X] (hP : P ⊆ boundary 3 X)
    (hA : IsEssentialAnnulus P A) : ∃ W, A ⊆ W ∧ IsFibredSubmanifold P W := by
  classical
  obtain ⟨d, hd, rfl, hside, hinj, hpar⟩ := exists_neighbourhood_of_isEssentialAnnulus hA
  have hmem : ∀ p r, d (p, r) ∈ P ↔ p.2 = 0 ∨ p.2 = 1 := fun p r =>
    ⟨fun h => (mem_boundary_iff_of_neighbourhood hd p r).1 (hP h), fun h => (hside p r h).1⟩
  let W : Set X := d '' (univ ×ˢ Icc (-1 : ℝ) 1)
  have hWc : IsCompact W := (isCompact_univ.prod isCompact_Icc).image hd.continuous
  have hmemW : ∀ p r, d (p, r) ∈ W ↔ r ∈ Icc (-1 : ℝ) 1 := fun p r =>
    (hd.injective.mem_set_image).trans (by simp)
  have hint : d '' (univ ×ˢ Ioo (-1 : ℝ) 1) ⊆ interior W :=
    interior_maximal (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self))
      (hd.isOpenMap _ (isOpen_univ.prod isOpen_Ioo))
  have hpre : IsPreconnected W := (isPreconnected_univ.prod isPreconnected_Icc).image _
    hd.continuous.continuousOn
  have hflip := isEssentialAnnulus_copy hP (d := fun q => d (q.1, -q.2))
    (hd.comp (IsOpenEmbedding.id.prodMap (Homeomorph.neg ℝ).isOpenEmbedding))
    (fun p r h => hside p _ h) (by simpa using hinj) (by simpa using hpar)
  refine ⟨W, ?_, hWc.isClosed, ?_, fun x hx => Or.inl ?_,
    {range fun p => d (p, 1), range fun p => d (p, -1)}, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact (hmemW p 0).2 (by norm_num)
  · refine Subset.antisymm (closure_minimal interior_subset hWc.isClosed) ?_
    calc W = d '' closure (univ ×ˢ Ioo (-1 : ℝ) 1) := by
          rw [closure_prod_eq, closure_univ, closure_Ioo (by norm_num)]
      _ ⊆ closure (d '' (univ ×ˢ Ioo (-1 : ℝ) 1)) :=
        image_closure_subset_closure_image hd.continuous
      _ ⊆ closure (interior W) := closure_mono hint
  · rw [Subset.antisymm (connectedComponentIn_subset _ _)
      (hpre.subset_connectedComponentIn hx subset_rfl)]
    let φ : (Circle × ↥(Icc (-1 : ℝ) 1)) × unitInterval → X := fun q => d ((q.1.1, q.2), q.1.2)
    have hφ : range φ = W := by
      ext x
      constructor
      · rintro ⟨q, rfl⟩
        exact (hmemW _ _).2 q.1.2.2
      · rintro ⟨q, ⟨-, hq⟩, rfl⟩
        exact ⟨((q.1.1, ⟨q.2, hq⟩), q.1.2), rfl⟩
    have hφi : Function.Injective φ := fun q q' h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hd.injective h)
      obtain ⟨h3, h4⟩ := Prod.mk.inj h1
      exact Prod.ext (Prod.ext h3 (Subtype.ext h2)) h4
    refine hφ ▸ isIntervalBundlePiece_range φ (hd.continuous.comp (by fun_prop))
      (fun k u v h => (Prod.mk.inj (hφi h)).2) (fun k u => hmem _ _) fun k l s t h => Or.inl ?_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hφi h)
    exact ⟨rfl, fun _ => rfl⟩
  · intro B hB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl
    exacts [isEssentialAnnulus_copy hP hd hside hinj hpar, hflip]
  · have hdis : Disjoint (range fun p => d (p, 1)) (range fun p => d (p, -1)) := by
      refine disjoint_left.2 ?_
      rintro _ ⟨p, rfl⟩ ⟨q, h⟩
      have := (Prod.mk.inj (hd.injective h)).2
      norm_num at this
    simp only [Finset.coe_insert, Finset.coe_singleton]
    exact (pairwiseDisjoint_singleton _ _).insert fun B hB _ => by
      obtain rfl : B = _ := hB
      exact hdis
  · simp only [Finset.set_biUnion_insert, Finset.set_biUnion_singleton]
    refine Subset.antisymm (fun x hx => ?_) (union_subset ?_ ?_)
    · obtain ⟨⟨p, r⟩, ⟨-, hr⟩, rfl⟩ := hWc.isClosed.frontier_subset hx
      by_contra h
      refine hx.2 (hint ⟨(p, r), ⟨trivial, lt_of_le_of_ne hr.1 fun e => h (Or.inr ⟨p, ?_⟩),
        lt_of_le_of_ne hr.2 fun e => h (Or.inl ⟨p, ?_⟩)⟩, rfl⟩)
      · exact congrArg (fun r => d (p, r)) e
      · exact congrArg (fun r => d (p, r)) e.symm
    all_goals
      rintro _ ⟨p, rfl⟩
      refine ⟨subset_closure ((hmemW _ _).2 (by norm_num)), fun h => ?_⟩
      have h' := preimage_interior_subset_interior_preimage (f := fun r => d (p, r))
        (hd.continuous.comp (by fun_prop)) h
      rw [show (fun r => d (p, r)) ⁻¹' W = Icc (-1 : ℝ) 1 from ext (hmemW p), interior_Icc] at h'
      norm_num at h'

/-- **Every essential annulus can be moved into the characteristic submanifold.** -/
theorem isIsotopicInto_of_isEssentialAnnulus (hC : IsCharacteristicSubmanifold P C)
    (hA : IsEssentialAnnulus P A) : IsIsotopicInto P A C := by
  have := hC.1.1.t2Space
  obtain ⟨W, hAW, hW⟩ := exists_isFibredSubmanifold_of_isEssentialAnnulus hC.1.2.2.2.2.2.1 hA
  obtain ⟨f, h1, h2, h3, h4⟩ := hC.2.2.2 W hW
  exact ⟨f, h1, h2, h3, (image_mono hAW).trans h4⟩

end FurtherTheory
