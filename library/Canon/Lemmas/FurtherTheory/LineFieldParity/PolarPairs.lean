/-
Continuous families of pairs in polar coordinates.
-/
import Canon.Lemmas.FurtherTheory.LineFieldParity.PairFamily
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Families of pairs over an annulus

Let the pairs of a family be given over an annulus, in polar coordinates.  A continuous point of
the pairs over the coordinates comes back to itself after one turn everywhere or nowhere, and it
does so exactly when the pairs have a continuous point over the outer circle.

## Main results

* `LineFieldParity.IsPointOf.eqOn_turn`: the dichotomy.
* `LineFieldParity.IsPointOf.exists_circle_iff`: points over the outer circle.
-/

open Set Topology

namespace LineFieldParity

variable {Y E : Type*} [TopologicalSpace Y] [TopologicalSpace E] [T2Space E] {Q : Y × ℝ → Sym2 E}
  {φ : ℝ × ℝ → Y} {δ R ε : ℝ} {α : ℝ × ℝ × ℝ → E}

omit [TopologicalSpace Y] [T2Space E] in
/-- One turn later a continuous point of the pairs is again one. -/
theorem IsPointOf.turn (hper : ∀ ρ t, φ (ρ, t + 1) = φ (ρ, t))
    (hα : IsPointOf (fun p : ℝ × ℝ × ℝ => Q (φ (p.1, p.2.1), p.2.2))
      (Icc δ R ×ˢ univ ×ˢ Ioc 0 ε) α) :
    IsPointOf (fun p : ℝ × ℝ × ℝ => Q (φ (p.1, p.2.1), p.2.2)) (Icc δ R ×ˢ univ ×ˢ Ioc 0 ε)
      fun p => α (p.1, p.2.1 + 1, p.2.2) := by
  have hm : MapsTo (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1 + 1, p.2.2)) (Icc δ R ×ˢ univ ×ˢ Ioc 0 ε)
      (Icc δ R ×ˢ univ ×ˢ Ioc 0 ε) := fun p hp => ⟨hp.1, trivial, hp.2.2⟩
  exact ⟨hα.1.comp (by fun_prop) hm, fun p hp => by simpa [hper] using hα.2 _ (hm hp)⟩

omit [TopologicalSpace Y] in
/-- A continuous point of the pairs that comes back to itself after one turn once does so
everywhere. -/
theorem IsPointOf.eqOn_turn (hper : ∀ ρ t, φ (ρ, t + 1) = φ (ρ, t))
    (hQ : IsPairFamilyOn (fun p : ℝ × ℝ × ℝ => Q (φ (p.1, p.2.1), p.2.2))
      (Icc δ R ×ˢ univ ×ˢ Ioc 0 ε))
    (hα : IsPointOf (fun p : ℝ × ℝ × ℝ => Q (φ (p.1, p.2.1), p.2.2))
      (Icc δ R ×ˢ univ ×ˢ Ioc 0 ε) α) {p : ℝ × ℝ × ℝ} (hp : p ∈ Icc δ R ×ˢ univ ×ˢ Ioc 0 ε)
    (h : α (p.1, p.2.1 + 1, p.2.2) = α p) :
    EqOn (fun p => α (p.1, p.2.1 + 1, p.2.2)) α (Icc δ R ×ˢ univ ×ˢ Ioc 0 ε) :=
  hQ.eqOn ((convex_Icc δ R).prod (convex_univ.prod (convex_Ioc 0 ε))).isPreconnected
    (hα.turn hper) hα hp h

/-- The pairs have a continuous point over the outer circle exactly when a continuous point over
the polar coordinates comes back to itself after one turn. -/
theorem IsPointOf.exists_circle_iff [T2Space Y] (hφ : Continuous fun t => φ (R, t))
    (hper : ∀ ρ t, φ (ρ, t + 1) = φ (ρ, t))
    (hinj : ∀ t t', φ (R, t) = φ (R, t') → ∃ n : ℤ, t' = t + n) (hδR : δ ≤ R)
    (hQ : IsPairFamilyOn (fun p : ℝ × ℝ × ℝ => Q (φ (p.1, p.2.1), p.2.2))
      (Icc δ R ×ˢ univ ×ˢ Ioc 0 ε))
    (hα : IsPointOf (fun p : ℝ × ℝ × ℝ => Q (φ (p.1, p.2.1), p.2.2))
      (Icc δ R ×ˢ univ ×ˢ Ioc 0 ε) α) {p : ℝ × ℝ × ℝ} (hp : p ∈ Icc δ R ×ˢ univ ×ˢ Ioc 0 ε) :
    (∃ ε' > (0 : ℝ), ∃ a, IsPointOf Q (range (fun t => φ (R, t)) ×ˢ Ioc 0 ε') a) ↔
      α (p.1, p.2.1 + 1, p.2.2) = α p := by
  have hε : 0 < ε := hp.2.2.1.trans_le hp.2.2.2
  constructor
  · rintro ⟨ε', hε', a, ha⟩
    have hsub : Icc R R ×ˢ (univ : Set ℝ) ×ˢ Ioc 0 (min ε ε') ⊆ Icc δ R ×ˢ univ ×ˢ Ioc 0 ε :=
      prod_mono (Icc_subset_Icc_left hδR)
        (prod_mono_right (Ioc_subset_Ioc_right (min_le_left _ _)))
    have hm : MapsTo (fun p : ℝ × ℝ × ℝ => (φ (p.1, p.2.1), p.2.2))
        (Icc R R ×ˢ (univ : Set ℝ) ×ˢ Ioc 0 (min ε ε'))
        (range (fun t => φ (R, t)) ×ˢ Ioc 0 ε') := by
      rintro ⟨ρ, t, s⟩ ⟨hρ, -, hs⟩
      obtain rfl : ρ = R := by simpa using hρ
      exact ⟨mem_range_self t, hs.1, hs.2.trans (min_le_right _ _)⟩
    have hb : IsPointOf (fun p : ℝ × ℝ × ℝ => Q (φ (p.1, p.2.1), p.2.2))
        (Icc R R ×ˢ (univ : Set ℝ) ×ˢ Ioc 0 (min ε ε')) fun p => a (φ (p.1, p.2.1), p.2.2) := by
      refine ⟨ha.1.comp ?_ hm, fun p hp => ha.2 _ (hm hp)⟩
      refine ContinuousOn.prodMk ((hφ.comp (continuous_fst.comp continuous_snd)).continuousOn.congr
        ?_) (by fun_prop)
      rintro ⟨ρ, t, s⟩ ⟨hρ, -⟩
      obtain rfl : ρ = R := by simpa using hρ
      rfl
    have hq : (R, (0 : ℝ), min ε ε') ∈ Icc R R ×ˢ (univ : Set ℝ) ×ˢ Ioc 0 (min ε ε') :=
      ⟨by simp, trivial, lt_min hε hε', le_rfl⟩
    have hq' : (R, (0 : ℝ) + 1, min ε ε') ∈ Icc R R ×ˢ (univ : Set ℝ) ×ˢ Ioc 0 (min ε ε') :=
      ⟨by simp, trivial, lt_min hε hε', le_rfl⟩
    have hpre : IsPreconnected (Icc R R ×ˢ (univ : Set ℝ) ×ˢ Ioc 0 (min ε ε')) :=
      ((convex_Icc R R).prod (convex_univ.prod (convex_Ioc 0 (min ε ε')))).isPreconnected
    have key : α (R, (0 : ℝ) + 1, min ε ε') = α (R, (0 : ℝ), min ε ε') := by
      by_cases h : α (R, (0 : ℝ), min ε ε') = a (φ (R, 0), min ε ε')
      · have e := (hQ.mono hsub).eqOn hpre (hα.mono hsub) hb hq h
        rw [e hq', e hq]
        simp only [hper]
      · have h' : α (R, (0 : ℝ) + 1, min ε ε') ≠ a (φ (R, 0 + 1), min ε ε') := fun h' =>
          h ((hQ.mono hsub).eqOn hpre (hα.mono hsub) hb hq' h' hq)
        rw [hper] at h'
        have h1 := hα.2 _ (hsub hq')
        simp only [hper] at h1
        exact eq_of_ne_of_ne h1 (hα.2 _ (hsub hq)) (hb.2 _ hq) h' h
    exact hα.eqOn_turn hper hQ (hsub hq) key hp
  · intro h
    have hper' : ∀ s ∈ Ioc 0 ε, Function.Periodic (fun t => α (R, t, s)) 1 := fun s hs t =>
      hα.eqOn_turn hper hQ hp h (x := (R, t, s)) ⟨⟨hδR, le_rfl⟩, trivial, hs⟩
    classical
    choose! T hT using fun (y : Y) (hy : y ∈ range fun t => φ (R, t)) => hy
    have hTα : ∀ t, ∀ s ∈ Ioc 0 ε, α (R, T (φ (R, t)), s) = α (R, t, s) := fun t s hs => by
      obtain ⟨n, hn⟩ := hinj t (T (φ (R, t))) (hT _ ⟨t, rfl⟩).symm
      rw [hn]
      simpa using (hper' s hs).int_mul n t
    refine ⟨ε, hε, fun z => α (R, T z.1, z.2), ?_, ?_⟩
    · let q : Icc (0 : ℝ) 1 → range fun t => φ (R, t) := fun t => ⟨φ (R, t), t, rfl⟩
      have hqc : Continuous q := (hφ.comp continuous_subtype_val).subtype_mk _
      have hqs : Function.Surjective q := by
        rintro ⟨_, t, rfl⟩
        refine ⟨⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, Subtype.ext ?_⟩
        have hp1 : Function.Periodic (fun t => φ (R, t)) 1 := fun t => hper R t
        have h1 := hp1.sub_int_mul_eq ⌊t⌋ (x := t)
        rwa [mul_one, Int.self_sub_floor] at h1
      have hprop : IsProperMap (Prod.map q (id : Ioc (0 : ℝ) ε → Ioc (0 : ℝ) ε)) :=
        hqc.isProperMap.prodMap isProperMap_id
      have hquot := hprop.isClosedMap.isQuotientMap hprop.continuous
        (hqs.prodMap Function.surjective_id)
      have hc : Continuous fun z : (range fun t => φ (R, t)) × Ioc (0 : ℝ) ε =>
          α (R, T z.1, z.2) := by
        refine hquot.continuous_iff.2 ((hα.1.comp_continuous (f := fun z : Icc (0 : ℝ) 1 ×
          Ioc (0 : ℝ) ε => (R, (z.1 : ℝ), (z.2 : ℝ))) (by fun_prop)
          fun z => ⟨⟨hδR, le_rfl⟩, trivial, z.2.2⟩).congr fun z => ?_)
        exact (hTα z.1 z.2 z.2.2).symm
      rw [continuousOn_iff_continuous_domRestrict]
      exact hc.comp (f := fun z : ↥((range fun t => φ (R, t)) ×ˢ Ioc 0 ε) =>
        ((⟨z.1.1, z.2.1⟩ : range fun t => φ (R, t)), (⟨z.1.2, z.2.2⟩ : Ioc (0 : ℝ) ε)))
        (by fun_prop)
    · rintro ⟨_, s⟩ ⟨⟨t, rfl⟩, hs⟩
      have := hα.2 (R, t, s) ⟨⟨hδR, le_rfl⟩, trivial, hs⟩
      simpa [hTα t s hs] using this

end LineFieldParity
