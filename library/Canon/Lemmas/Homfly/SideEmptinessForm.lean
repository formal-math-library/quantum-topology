/-
A linear form on the skein over two separated regions that tells whether one of them is empty.
-/
import Canon.Lemmas.Homfly.EmptinessForm
import Canon.Lemmas.Homfly.SkeinPush
import Canon.Lemmas.Skein.SqrtSign

/-!
# The emptiness form of one side

When the thickened surface lies in two disjoint open sets, every chart lies in one of them, so at
`x = v = 1` and `z = 0` each relation of the skein keeps the emptiness of a link on either side.

## Main results

* `Homfly.exists_sideEmptinessForm`: the linear form of one side.
-/

noncomputable section

namespace Homfly

open Set Real AxisStrands

variable {R : Type*} [CommRing R] {F : Set ℂ}

open Classical in
/-- At `x = v = 1` and `z = 0`, when the thickened surface lies in the disjoint open sets `U`
and `V`, a linear form is `1` on the links without points in `V` and `0` on all others. -/
theorem exists_sideEmptinessForm {U V : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (hV : IsOpen V) (hUV : Disjoint U V) (hF : thickening F ⊆ U ∪ V) :
    ∃ φ : ClosedSkein F (1 : Rˣ) 1 0 →ₗ[R] R, ∀ L : ClosedLink F,
      φ (ClosedSkein.mk 1 1 0 L) = if L.1.points ∩ Prod.fst ⁻¹' V = ∅ then 1 else 0 := by
  let e : Quot (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅)) → R :=
    Quot.lift (fun L => if L.1.points ∩ Prod.fst ⁻¹' V = ∅ then (1 : R) else 0) (by
      rintro L L' ⟨m, n, a, af, c, cf, -, hc, hadm, h0, h1⟩
      suffices h : L.1.points ∩ Prod.fst ⁻¹' V = ∅ ↔ L'.1.points ∩ Prod.fst ⁻¹' V = ∅ by
        simp only [h]
      obtain rfl : m = 0 :=
        IsEmbeddingFamily.arcs_eq_zero (hadm 0 ⟨le_rfl, zero_le_one⟩)
      have key : ∀ u : ℝ, u ∈ Icc (0 : ℝ) 1 →
          ((FramedCurves.points ⟨0, n, fun i => (a u i, af u i), fun j => (c u j, cf u j)⟩ ∩
            Prod.fst ⁻¹' V = ∅) ↔ ∀ j t, c 0 j t ∈ U) := by
        intro u hu
        have hside : ∀ j t, c u j t ∈ U ↔ c 0 j t ∈ U := fun j t => by
          have hsub : (fun s => c s j t) '' Icc (0 : ℝ) 1 ⊆ U ∪ V := by
            rintro _ ⟨s, hs, rfl⟩
            exact hF ((hadm s hs).2.2.2.2.2.2.1 j t)
          have hpre : IsPreconnected ((fun s => c s j t) '' Icc (0 : ℝ) 1) :=
            isPreconnected_Icc.image _
              (((hc j).1.continuous.comp (by fun_prop : Continuous fun s : ℝ => (s, t))).continuousOn)
          rcases hpre.subset_or_subset hU hV hUV hsub with h | h
          · exact iff_of_true (h ⟨u, hu, rfl⟩) (h ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
          · exact iff_of_false (hUV.notMem_of_mem_right (h ⟨u, hu, rfl⟩))
              (hUV.notMem_of_mem_right (h ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩))
        refine ⟨fun h j t => ?_, fun h => ?_⟩
        · rcases hF ((hadm u hu).2.2.2.2.2.2.1 j t) with h' | h'
          · exact (hside j t).1 h'
          · exact absurd h (Set.Nonempty.ne_empty ⟨_, Or.inr (mem_iUnion.2
              ⟨j, t, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩), h'⟩)
        · refine eq_empty_of_forall_notMem fun q hq => ?_
          rcases hq.1 with hq' | hq' <;> simp only [mem_iUnion] at hq' <;>
            obtain ⟨j, t, -, a, e, b, -, -, rfl⟩ := hq'
          · exact j.elim0
          · exact hUV.notMem_of_mem_left ((hside j t).2 (h j t)) hq.2
      rw [← h0, ← h1, key 0 ⟨le_rfl, zero_le_one⟩, key 1 ⟨zero_le_one, le_rfl⟩])
  have hle : Submodule.span R (skeinRelators (thickening F) (IsSurfaceTangle F ∅ ∅) (1 : Rˣ) 1 0 ∪
      circleRelators F (1 : Rˣ) 0) ≤ LinearMap.ker (Finsupp.linearCombination R e) := by
    -- two links that agree outside a chart and are not empty in it have the same empty sides
    have same : ∀ {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {T T' : ClosedLink F},
        IsChartIn (thickening F) φ → AgreeOff φ T.1 T'.1 →
        (T.1.points ∩ Prod.fst ⁻¹' (φ '' Skein.standardBall)).Nonempty →
        (T'.1.points ∩ Prod.fst ⁻¹' (φ '' Skein.standardBall)).Nonempty →
        e (Quot.mk _ T) = e (Quot.mk _ T') := by
      intro φ T T' hφ ha hT hT'
      suffices h : T.1.points ∩ Prod.fst ⁻¹' V = ∅ ↔ T'.1.points ∩ Prod.fst ⁻¹' V = ∅ by
        simp only [e, h]
      have hpre : IsPreconnected (φ '' Skein.standardBall) :=
        Skein.convex_standardBall.isPreconnected.image _ hφ.1.1.continuous.continuousOn
      rcases hpre.subset_or_subset hU hV hUV (hφ.2.trans hF) with h | h
      · have hd : ∀ W : FramedCurves, W.points ∩ Prod.fst ⁻¹' V =
            (W.points \ Prod.fst ⁻¹' (φ '' Skein.standardBall)) ∩ Prod.fst ⁻¹' V := fun W => by
          ext q
          exact ⟨fun hq => ⟨⟨hq.1, fun hb => hUV.notMem_of_mem_left (h hb) hq.2⟩, hq.2⟩,
            fun hq => ⟨hq.1.1, hq.2⟩⟩
        rw [hd, hd, ha]
      · exact iff_of_false (hT.mono (t := T.1.points ∩ Prod.fst ⁻¹' V) fun q hq => ⟨hq.1, h hq.2⟩).ne_empty
          (hT'.mono (t := T'.1.points ∩ Prod.fst ⁻¹' V) fun q hq => ⟨hq.1, h hq.2⟩).ne_empty
    have shown : ∀ {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {P : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}
        {T : ClosedLink F}, ShowsPicture φ P T.1 → ∀ q ∈ P, q.1 ∈ Skein.standardBall →
        (T.1.points ∩ Prod.fst ⁻¹' (φ '' Skein.standardBall)).Nonempty := by
      intro φ P T h q hq hb
      exact h.symm ▸ ⟨_, q, ⟨hq, hb⟩, rfl⟩
    refine Submodule.span_le.2 ?_
    rintro w ((⟨φ, Tp, Tm, Tz, hφ, hp, hm, hz, hpm, -, rfl⟩ | ⟨φ, T, T', hφ, h, h', ha, rfl⟩) |
      ⟨φ, T, T', -, -, -, -, rfl⟩)
    · have hov : Knot.overArc 3 ∈ Skein.standardBall := fun k => by
        fin_cases k <;> simp [Knot.overArc, Skein.hill_of_one_le]
      have hun : Knot.mirrorMap (Knot.overArc 3) ∈ Skein.standardBall := fun k => by
        fin_cases k <;> simp [Knot.overArc, Knot.mirrorMap_apply, Skein.hill_of_one_le]
      have he := same hφ hpm
        (shown hp _ (Or.inl ⟨3, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩) hov)
        (shown hm _ (Or.inl ⟨3, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩) hun)
      simp [he]
    · have hl : (!₂[0, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ Skein.standardBall := fun k => by
        fin_cases k <;> simp
      have he := same hφ ha
        (shown h _ ⟨0, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩ hl)
        (shown h' _ ⟨0, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩ hl)
      simp [he]
    · simp
  exact ⟨Submodule.liftQ _ _ hle, fun L => (Submodule.liftQ_apply _ _ _).trans (by simp [e])⟩

end Homfly

end
