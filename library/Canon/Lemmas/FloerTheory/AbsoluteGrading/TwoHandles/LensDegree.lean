/-
The drop in degree across one lens.
-/
import Canon.Lemmas.FloerAnalysis.BP.PairCharts
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisationOne
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.HAT.RelativeGrading
import Canon.Lemmas.FloerAnalysis.HS.LensClasses

/-!
# The drop across a lens

In a diagram in which a lower circle meets only the upper circle of the same number, a generator
with a point at the first corner of a lens is one degree above the generator with that point moved
to the second corner, whatever the other pairs of circles look like and in every genus.

## Main results

* `FloerTheory.AbsoluteGrading.hasDegreeDifference_of_lens`: the drop.
-/

open Set Filter Function Manifold3 HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.AbsoluteGrading

/-- **The drop across a lens** is one. -/
theorem hasDegreeDifference_of_lens {D : PointedDiagram}
    (hne : ∀ i j, i ≠ j → Disjoint (range (D.lower i)) (range (D.upper j))) {i : Fin D.d}
    {R : Set D.Surface} {top bot : D.Surface} (hR : HS.IsLens D i R top bot)
    (hw : ∀ m, D.w m ∉ R) {x y : D.Generator} {P : Fin D.d → D.Surface}
    (hP : ∀ k, P k ∈ range (D.lower k)) (hPi : P i = top)
    (hx : x.1 = SymmetricProductSpace.mk P)
    (hy : y.1 = SymmetricProductSpace.mk (update P i bot)) :
    D.HasDegreeDifference x y 1 := by
  classical
  have ht : top ∈ range (D.lower i) ∩ range (D.upper i) := by
    rw [hR.inter_eq]; exact mem_insert _ _
  have hb : bot ∈ range (D.lower i) ∩ range (D.upper i) := by
    rw [hR.inter_eq]; exact mem_insert_of_mem _ rfl
  set Q := update P i bot
  have hQ : ∀ k, Q k ∈ range (D.lower k) := fun k => by
    by_cases h : k = i
    · subst h; simpa [Q] using hb.1
    · simpa [Q, h] using hP k
  have hidx : ∀ {p k l}, p ∈ range (D.lower k) → p ∈ range (D.lower l) → k = l :=
    fun {p k l} hk hl => by
      by_contra h
      exact disjoint_left.1 (D.lower_disjoint h) hk hl
  have hcount : ∀ (T : Fin D.d → D.Surface), (∀ k, T k ∈ range (D.lower k)) →
      ∀ {k p}, p ∈ range (D.lower k) →
        ((SymmetricProductSpace.points (SymmetricProductSpace.mk T)).count p : ℤ) =
          if T k = p then 1 else 0 := fun T hT k p hp => by
    rw [DomainBoundary.count_points_mk]
    have e : (Finset.univ.filter fun l => T l = p) =
        if T k = p then {k} else (∅ : Finset (Fin D.d)) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h
      · rw [Finset.mem_singleton]
        exact ⟨fun e => hidx (e ▸ hT l) hp, fun e => e ▸ h⟩
      · simp only [Finset.notMem_empty, iff_false]
        exact fun e => h (hidx (e ▸ hT l) hp ▸ e)
    rw [e]
    split_ifs <;> simp
  -- the crossings
  have hcross : ∀ {p}, IsCrossing (range ∘ D.lower) (range ∘ D.upper) p →
      p = top ∨ p = bot ∨ ∃ j, j ≠ i ∧ p ∈ range (D.lower j) ∩ range (D.upper j) := fun {p} hp => by
    obtain ⟨h1, h2⟩ := (BP.isCrossing_iff D).1 hp
    obtain ⟨j, hj⟩ := mem_iUnion.1 h1
    obtain ⟨l, hl⟩ := mem_iUnion.1 h2
    obtain rfl : j = l := by
      by_contra h
      exact disjoint_left.1 (hne j l h) hj hl
    by_cases h : j = i
    · subst h
      have : p ∈ range (D.lower j) ∩ range (D.upper j) := ⟨hj, hl⟩
      rw [hR.inter_eq] at this
      exact this.imp_right Or.inl
    · exact Or.inr (Or.inr ⟨j, h, hj, hl⟩)
  set f : D.Surface → ℤ := fun p => if p ∈ R then 1 else 0 with hf
  have hfc : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
      ∀ q ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p, f q = f p :=
    fun p hp q hq => by simp only [hf, HS.mem_region_iff_of_mem_component hR.mem_regions hp hq]
  have hchart : ∀ {p}, IsCrossing (range ∘ D.lower) (range ∘ D.upper) p →
      ∃ Ψ : OpenPartialHomeomorph D.Surface ℂ, IsStraightening 1 p Ψ ∧
        (∀ z ∈ Ψ.source, (z ∈ circleSet D.lower ↔ (Ψ z).im = 0) ∧
          (z ∈ circleSet D.upper ↔ (Ψ z).re = 0)) ∧
        ∀ k, f (quadrantPoint (CornerChart.onUniv Ψ) k) =
          (if p = top ∧ k = 0 then 1 else 0) + if p = bot ∧ k = 3 then 1 else 0 := fun {p} hp => by
    rcases hcross hp with rfl | rfl | ⟨j, hj, hpj⟩
    · obtain ⟨Ψ, hΨ, hax, hk⟩ := hR.isCornerQuarter_top
      exact ⟨Ψ, hΨ, hax, fun k => by simp [hf, hk, hR.ne]⟩
    · obtain ⟨Ψ, hΨ, hax, hk⟩ := hR.isCornerQuarter_bot
      exact ⟨Ψ, hΨ, hax, fun k => by simp [hf, hk, hR.ne.symm]⟩
    · obtain ⟨Ψ, hΨ, -, hax⟩ :=
        BP.exists_straightening_chart D ((BP.isCrossing_iff D).1 hp) univ_mem
      refine ⟨Ψ, hΨ, hax, fun k => ?_⟩
      have h1 : p ≠ top := fun e => hj (hidx hpj.1 (e ▸ ht.1))
      have h2 : p ≠ bot := fun e => hj (hidx hpj.1 (e ▸ hb.1))
      simp [hf, h1, h2, hR.quadrantPoint_notMem hj.symm hne hpj
        (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax) k]
  have hK : DomainBoundary.HasCorners (circleSet D.lower) (circleSet D.upper) f x.1 y.1 := by
    intro p hp
    have hp' := (BP.isCrossing_iff D).2 hp
    obtain ⟨Ψ, hΨ, hax, hv⟩ := hchart hp'
    refine ⟨Ψ, hΨ, hax, ?_⟩
    rw [hx, hy, CornerChart.alternatingSum, hv, hv, hv, hv]
    rcases hcross hp' with rfl | rfl | ⟨j, hj, hpj⟩
    · rw [hcount P hP ht.1, hcount Q hQ ht.1]
      simp [Q, hPi, hR.ne, hR.ne.symm]
      decide
    · rw [hcount P hP hb.1, hcount Q hQ hb.1]
      simp [Q, hPi, hR.ne, hR.ne.symm]
      decide
    · rw [hcount P hP hpj.1, hcount Q hQ hpj.1]
      have h1 : p ≠ top := fun e => hj (hidx hpj.1 (e ▸ ht.1))
      have h2 : p ≠ bot := fun e => hj (hidx hpj.1 (e ▸ hb.1))
      simp [Q, hj, h1, h2]
  obtain ⟨φ, c, hφ⟩ : ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1) (c : ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ fun p => f p + c := by
    rcases Nat.lt_or_ge D.d 2 with h | h
    · exact PointedDiagram.exists_isDomain_add_of_hasCorners
        (by have := D.d_pos; omega) x.2 y.2 hfc hK
    · obtain ⟨φ, hφ⟩ := PointedDiagram.exists_isDomain_of_hasCorners h x y hfc hK
      exact ⟨φ, 0, by simpa using hφ⟩
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses φ
  refine ⟨φ, μ, fun _ => c, hμ, fun m => (hφ _ (D.w_notMem m) c).2 (by simp [hf, hw m]), ?_⟩
  -- the measures
  have hpm : ∀ {p}, IsCrossing (range ∘ D.lower) (range ∘ D.upper) p →
      pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) f p =
        (if p = top then 1 / 4 else 0) + if p = bot then 1 / 4 else 0 := fun {p} hp => by
    obtain ⟨Ψ, hΨ, hax, hv⟩ := hchart hp
    rw [BP.pointMeasureAt_eq_of_chart hfc
      (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax)]
    simp only [hv]
    by_cases h1 : p = top <;> by_cases h2 : p = bot <;>
      simp [h1, h2, hR.ne, hR.ne.symm, Finset.sum_ite_eq', apply_ite (Int.cast (R := ℚ))]
  have hmean : ∀ (T : Fin D.d → D.Surface), (∀ k, T k ∈ range (D.lower k)) →
      (T i = top ∨ T i = bot) →
      (∀ k, IsCrossing (range ∘ D.lower) (range ∘ D.upper) (T k)) →
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) f (SymmetricProductSpace.mk T) = 1 / 4 := by
    intro T hT hTi hTc
    rw [pointMeasure, SymmetricProductSpace.points_mk, ← Fin.univ_val_map, Multiset.map_map]
    show ∑ k, pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) f (T k) = _
    rw [Finset.sum_eq_single i (fun k _ hk => ?_) fun h => absurd (Finset.mem_univ i) h,
      hpm (hTc i)]
    · rcases hTi with e | e <;> simp [e, hR.ne, hR.ne.symm]
    · have h1 : T k ≠ top := fun e => hk (hidx (hT k) (e ▸ ht.1))
      have h2 : T k ≠ bot := fun e => hk (hidx (hT k) (e ▸ hb.1))
      simp [hpm (hTc k), h1, h2]
  have hmem : ∀ {z : D.Generator} {T : Fin D.d → D.Surface},
      z.1 = SymmetricProductSpace.mk T → ∀ k,
        IsCrossing (range ∘ D.lower) (range ∘ D.upper) (T k) := fun {z T} hz k =>
    D.isCrossing_of_mem_points z (by
      rw [hz, SymmetricProductSpace.points_mk, ← Fin.univ_val_map]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ k))
  have hmx := hmean P hP (Or.inl hPi) (hmem hx)
  have hmy := hmean Q hQ (Or.inr (by simp [Q])) (hmem hy)
  have hfin : {p | IsCrossing (range ∘ D.lower) (range ∘ D.upper) p}.Finite :=
    (finite_curves_inter D.isCurveFamily_lower D.isCurveFamily_upper D.crosses).subset
      fun p hp => (BP.isCrossing_iff D).1 hp
  have htc : IsCrossing (range ∘ D.lower) (range ∘ D.upper) top :=
    (BP.isCrossing_iff D).2 ⟨mem_iUnion.2 ⟨i, ht.1⟩, mem_iUnion.2 ⟨i, ht.2⟩⟩
  have hbc : IsCrossing (range ∘ D.lower) (range ∘ D.upper) bot :=
    (BP.isCrossing_iff D).2 ⟨mem_iUnion.2 ⟨i, hb.1⟩, mem_iUnion.2 ⟨i, hb.2⟩⟩
  have heul : eulerMeasure (range ∘ D.lower) (range ∘ D.upper) f = 1 / 2 := by
    rw [HS.eulerMeasure_eq_sub_sum (R := fun _ : Unit => R) (fun _ => hR.mem_regions)
      (fun _ _ _ => rfl) (v := fun _ => 1) (fun _ q hq => by simp [hf, hq])
      (fun q _ hq => ⟨(), by by_contra h; simp [hf, h] at hq⟩)
      (X := hfin.toFinset) fun p => hfin.mem_toFinset]
    rw [← Finset.sum_subset (s₁ := ({top, bot} : Finset D.Surface))
      (fun p hp => hfin.mem_toFinset.2 (by
        rcases Finset.mem_insert.1 hp with rfl | hp
        exacts [htc, Finset.mem_singleton.1 hp ▸ hbc]))
      (fun p hp hp' => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp'
        simp [hpm (hfin.mem_toFinset.1 hp), hp'.1, hp'.2]),
      Finset.sum_pair hR.ne, hpm htc, hpm hbc]
    simp [hR.euler, hR.ne, hR.ne.symm]
    norm_num
  have hreg : ∀ S' ∈ regions (range ∘ D.lower) (range ∘ D.upper), ∀ s ∈ S',
      f s = regionValue f S' := by
    rintro _ ⟨q, hq, rfl⟩ s hs
    have hne' : (connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) q).Nonempty :=
      ⟨s, hs⟩
    rw [regionValue, dif_pos hne', hfc q hq s hs, hfc q hq _ hne'.some_mem]
  have e := D.maslovIndex_eq_measures x y hμ hφ
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  rw [FloerAnalysis.eulerMeasure_add_const D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      D.contMDiff_lower D.contMDiff_upper hreg,
    pointMeasure_add_const f c fun p => D.isCrossing_of_mem_points x,
    pointMeasure_add_const f c fun p => D.isCrossing_of_mem_points y, hx, hy, heul, hmx, hmy,
    D.isOfType.eulerCharacteristic_eq_of_punctured] at e
  have hd : (D.d : ℚ) + 1 = D.genus + D.k := by exact_mod_cast D.d_add_one
  push_cast at e
  have key : ((1 : ℤ) : ℚ) = ((maslovDifference μ fun _ : Fin D.k => c : ℤ) : ℚ) := by
    simp only [maslovDifference, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    linear_combination -e - 2 * (c : ℚ) * hd
  exact_mod_cast key

end FloerTheory.AbsoluteGrading
