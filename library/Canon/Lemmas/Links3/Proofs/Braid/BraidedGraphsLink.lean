/-
The links of families of polar graphs are links of closed braids.
-/
import Canon.Bridge.Proofs.Knot.Link
import Canon.Lemmas.Analysis.SignedZeroCount
import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Graphs
import Canon.Published3.Braid.ClosedBraidLink
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Links of polar graphs as closed braids

`Canon.BraidedGraphs.link` is the link of a family of periodic distances from the vertical axis and
heights, one component for each.  Such a family is a pure closed braid, and its link is the official
link `Published3.ClosedBraid.link` of this closed braid.

## Main definitions and results

* `Published3.Links.BraidedGraphs.closedBraid`: the closed braid of a family.
* `Published3.Links.BraidedGraphs.ofPeriodOne_link_eq`: the links are equal, after the change from
  period one to period `2π`.
* `Published3.Links.BraidedGraphs.exists_closedBraid_eq_iff`: the closed braids that arise are the
  pure ones in general position with respect to the distance from the axis.
-/

noncomputable section

open Real Set
open scoped Manifold ContDiff

namespace Published3.Links.BraidedGraphs

variable {m : ℕ}

/-- The closed braid of a family of polar graphs: the distance `r` from the axis and the height `z`
of a strand become the point `-log r + z i` of the plane. -/
def closedBraid (G : Canon.BraidedGraphs m) : ClosedBraid m where
  perm := 1
  strand k s := ⟨-log (G.radius k ((2 * π)⁻¹ * s)), G.height k ((2 * π)⁻¹ * s)⟩
  contDiff_strand k := by
    have h : ContDiff ℝ ∞ fun s : ℝ => (2 * π)⁻¹ * s := contDiff_const.mul contDiff_id
    exact Complex.equivRealProdCLM.symm.contDiff.comp
      (((ContDiff.log ((G.contDiff_radius k).comp h) fun s => (G.radius_pos k _).ne').neg).prodMk
        ((G.contDiff_height k).comp h))
  injective_strand s k l h := by
    have h1 := Real.log_injOn_pos (G.radius_pos k _) (G.radius_pos l _)
      (neg_injective (congrArg Complex.re h))
    have h2 : G.height k ((2 * π)⁻¹ * s) = G.height l ((2 * π)⁻¹ * s) := congrArg Complex.im h
    exact (G.link.eq_imp k l _ _ (show G.spaceCurve k _ = G.spaceCurve l _ by
      rw [Canon.BraidedGraphs.spaceCurve, h1, h2]; rfl)).1
  strand_add_two_pi k s := by
    rw [mul_add, inv_mul_cancel₀ (by positivity), G.periodic_radius k, G.periodic_height k]
    rfl

/-- The distance from the axis and the height of the points of the closed braid. -/
theorem page_closedBraid (G : Canon.BraidedGraphs m) (k : Fin m) (s : ℝ) :
    (closedBraid G).page k s = (G.radius k ((2 * π)⁻¹ * s), G.height k ((2 * π)⁻¹ * s)) := by
  simp [ClosedBraid.page, closedBraid, exp_log (G.radius_pos k _)]

/-- The identity has as many cycles as there are points. -/
theorem numCycles_one : Braid.ClosedBraid.numCycles (1 : Equiv.Perm (Fin m)) = m := by
  simp [Braid.ClosedBraid.numCycles, Braid.ClosedBraid.cycleMins]

/-- The cycles of the identity are numbered as the points. -/
theorem cycleMin_one (c : Fin (Braid.ClosedBraid.numCycles (1 : Equiv.Perm (Fin m)))) :
    Braid.ClosedBraid.cycleMin 1 c = finCongr numCycles_one c := by
  have h := Finset.orderEmbOfFin_unique (s := Braid.ClosedBraid.cycleMins (1 : Equiv.Perm (Fin m)))
    rfl (f := finCongr numCycles_one) (fun x => by simp [Braid.ClosedBraid.cycleMins])
    (Fin.cast_strictMono numCycles_one)
  exact (congrFun h c).symm

/-- The strands of a family of polar graphs are the closed curves of its closed braid. -/
theorem curve_closedBraid (G : Canon.BraidedGraphs m) (k : Fin m) (t : ℝ) :
    (closedBraid G).curve k t = G.spaceCurve k ((2 * π)⁻¹ * t) := by
  have hp : Function.minimalPeriod (closedBraid G).perm k = 1 := Function.minimalPeriod_id
  rw [ClosedBraid.curve, hp, Nat.cast_one, one_mul, page_closedBraid]
  ext i
  fin_cases i <;> 
    simp [-mul_inv_rev, Braid.ClosedBraid.cyl, Canon.BraidedGraphs.spaceCurve, Canon.polarPoint]

/-- **The link of a family of polar graphs is the link of its closed braid.** -/
theorem ofPeriodOne_link_eq (G : Canon.BraidedGraphs m) :
    Knot.Link.ofPeriodOne G.link (finCongr numCycles_one) = (closedBraid G).link :=
  Knot.Link.ext fun c t => (curve_closedBraid G _ t).symm.trans
    (congrArg (fun k => (closedBraid G).curve k t) (cycleMin_one c).symm)

/-! ### Which closed braids arise -/

/-- Two points of the closed braid with one real part have one distance from the axis. -/
theorem radius_eq_of_re_eq {G : Canon.BraidedGraphs m} {i j : Fin m} {s : ℝ}
    (h : ((closedBraid G).strand i s).re = ((closedBraid G).strand j s).re) :
    G.radius i ((2 * π)⁻¹ * s) = G.radius j ((2 * π)⁻¹ * s) :=
  Real.log_injOn_pos (G.radius_pos i _) (G.radius_pos j _) (neg_injective h)

/-- The derivative of the real part of a point of the closed braid. -/
theorem deriv_re_strand (G : Canon.BraidedGraphs m) (i : Fin m) (s : ℝ) :
    deriv (fun t => ((closedBraid G).strand i t).re) s =
      -((2 * π)⁻¹ * deriv (G.radius i) ((2 * π)⁻¹ * s) / G.radius i ((2 * π)⁻¹ * s)) := by
  have h := ((((G.contDiff_radius i).differentiable (by simp) ((2 * π)⁻¹ * s)).hasDerivAt.comp s
    ((hasDerivAt_id s).const_mul (2 * π)⁻¹)).log (G.radius_pos i _).ne').neg
  refine h.deriv.trans ?_
  simp [mul_comm]

/-- At every time at which two of the graphs meet they are the graphs of one crossing. -/
theorem exists_crossing (G : Canon.BraidedGraphs m) {i j : Fin m} {t : ℝ} (hij : i ≠ j)
    (h : G.radius i t = G.radius j t) :
    ∃ g ∈ G.crossings, g.time = Int.fract t ∧ s(g.upper, g.lower) = s(i, j) := by
  have e : ∀ k, G.radius k (Int.fract t) = G.radius k t := fun k => by
    rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg, G.radius_add_int]
  obtain ⟨g, hg, ht, hor⟩ := G.complete _ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ i j hij
    (by rw [e, e, h])
  exact ⟨g, hg, ht, Sym2.eq_iff.2 hor⟩

/-- The speeds are periodic with every whole number of turns. -/
theorem deriv_radius_fract (G : Canon.BraidedGraphs m) (i : Fin m) (t : ℝ) :
    deriv (G.radius i) (Int.fract t) = deriv (G.radius i) t := by
  rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg, ← deriv_comp_add_const]
  exact congrFun (congrArg deriv (funext fun u => G.radius_add_int i u _)) t

/-- A closed braid is given by its permutation and its points. -/
theorem closedBraid_ext {B B' : ClosedBraid m} (hp : B.perm = B'.perm)
    (hs : ∀ k s, B.strand k s = B'.strand k s) : B = B' := by
  obtain ⟨ρ, f, _, _, _⟩ := B
  obtain ⟨ρ', f', _, _, _⟩ := B'
  obtain rfl : ρ = ρ' := hp
  obtain rfl : f = f' := funext₂ hs
  rfl

/-- **The closed braids of polar graphs** are the pure closed braids whose points pass each other,
in their distances from the axis, transversally and one pair at a time. -/
theorem exists_closedBraid_eq_iff (B : ClosedBraid m) :
    (∃ G, closedBraid G = B) ↔ B.perm = 1 ∧
      (∀ s i j, i ≠ j → (B.strand i s).re = (B.strand j s).re →
        deriv (fun t => (B.strand i t).re) s ≠ deriv (fun t => (B.strand j t).re) s) ∧
      ∀ s i j k l, i ≠ j → k ≠ l → (B.strand i s).re = (B.strand j s).re →
        (B.strand k s).re = (B.strand l s).re → s(i, j) = s(k, l) := by
  constructor
  · rintro ⟨G, rfl⟩
    refine ⟨rfl, fun s i j hij h h' => ?_, fun s i j k l hij hkl h h' => ?_⟩
    · have hr := radius_eq_of_re_eq h
      obtain ⟨g, hg, ht, e⟩ := exists_crossing G hij hr
      rw [deriv_re_strand, deriv_re_strand, hr, neg_inj,
        div_left_inj' (G.radius_pos j _).ne', mul_right_inj' (by positivity),
        ← deriv_radius_fract G i, ← deriv_radius_fract G j, ← ht] at h'
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 e
      · exact G.transverse g hg h'
      · exact G.transverse g hg h'.symm
    · obtain ⟨g, hg, ht, e⟩ := exists_crossing G hij (radius_eq_of_re_eq h)
      obtain ⟨g', hg', ht', e'⟩ := exists_crossing G hkl (radius_eq_of_re_eq h')
      rw [← e, ← e', G.crossing_ext hg hg' (ht.trans ht'.symm)]
  · rintro ⟨hp, hd, hu⟩
    have hc : ContDiff ℝ ∞ fun t : ℝ => 2 * π * t := contDiff_const.mul contDiff_id
    have hre : ∀ k, ContDiff ℝ ∞ fun s => (B.strand k s).re := fun k =>
      Complex.reCLM.contDiff.comp (B.contDiff_strand k)
    have hper : ∀ k t, B.strand k (2 * π * (t + 1)) = B.strand k (2 * π * t) := fun k t => by
      rw [mul_add, mul_one, B.strand_add_two_pi, hp]; rfl
    -- the times at which two points have the same distance from the axis
    let T : Set ℝ := {t ∈ Ico (0 : ℝ) 1 | ∃ i j, i ≠ j ∧
      (B.strand i (2 * π * t)).re = (B.strand j (2 * π * t)).re}
    have hT : T.Finite := by
      have h : ∀ i j : Fin m, i ≠ j → {t ∈ Icc (0 : ℝ) 1 |
          (B.strand i (2 * π * t)).re - (B.strand j (2 * π * t)).re = 0}.Finite := fun i j hij => by
        refine SignedZeroCount.finite_zeros
          ((((hre i).comp hc).sub ((hre j).comp hc)).continuous.continuousOn) fun t _ h0 => ?_
        have hi := ((hre i).differentiable (by simp) (2 * π * t)).hasDerivAt.comp t
          ((hasDerivAt_id t).const_mul (2 * π))
        have hj := ((hre j).differentiable (by simp) (2 * π * t)).hasDerivAt.comp t
          ((hasDerivAt_id t).const_mul (2 * π))
        refine fun h => hd _ i j hij (sub_eq_zero.1 h0) ?_
        have h := (hi.sub hj).deriv.symm.trans h
        rw [mul_one, ← sub_mul] at h
        exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right (by positivity))
      refine (Set.finite_iUnion fun p : {p : Fin m × Fin m // p.1 ≠ p.2} =>
        h p.1.1 p.1.2 p.2).subset ?_
      rintro t ⟨ht, i, j, hij, e⟩
      exact Set.mem_iUnion.2 ⟨⟨(i, j), hij⟩, Ico_subset_Icc_self ht, sub_eq_zero.2 e⟩
    have hg : ∀ t : T, ∃ g : Canon.GraphCrossing m, g.time = t ∧ g.upper ≠ g.lower ∧
        (B.strand g.upper (2 * π * t)).re = (B.strand g.lower (2 * π * t)).re ∧
        (B.strand g.lower (2 * π * t)).im < (B.strand g.upper (2 * π * t)).im := by
      rintro ⟨t, ht, i, j, hij, e⟩
      rcases lt_trichotomy (B.strand i (2 * π * t)).im (B.strand j (2 * π * t)).im with h | h | h
      · exact ⟨⟨t, j, i⟩, rfl, hij.symm, e.symm, h⟩
      · exact absurd (B.injective_strand _ (Complex.ext e h)) hij
      · exact ⟨⟨t, i, j⟩, rfl, hij, e, h⟩
    choose g htime hne hmeet hlt using hg
    have := hT.fintype
    have hmem : ∀ {x}, x ∈ ((Finset.univ : Finset T).sort (· ≤ ·)).map g ↔ ∃ t, g t = x := by
      simp
    have hder : ∀ k t, HasDerivAt (fun t => exp (-(B.strand k (2 * π * t)).re))
        (exp (-(B.strand k (2 * π * t)).re) *
          -(deriv (fun s => (B.strand k s).re) (2 * π * t) * (2 * π))) t := fun k t => by
      simpa using ((((hre k).differentiable (by simp) (2 * π * t)).hasDerivAt.comp t
        ((hasDerivAt_id t).const_mul (2 * π))).neg).exp
    refine ⟨{
      radius := fun k t => exp (-(B.strand k (2 * π * t)).re)
      height := fun k t => (B.strand k (2 * π * t)).im
      crossings := ((Finset.univ : Finset T).sort (· ≤ ·)).map g
      contDiff_radius := fun k => contDiff_exp.comp ((hre k).comp hc).neg
      contDiff_height := fun k => Complex.imCLM.contDiff.comp ((B.contDiff_strand k).comp hc)
      periodic_radius := fun k t => by simp only [hper]
      periodic_height := fun k t => by simp only [hper]
      radius_pos := fun k t => exp_pos _
      time_mem := fun x hx => by
        obtain ⟨t, rfl⟩ := hmem.1 hx
        exact htime t ▸ t.2.1
      sorted := List.pairwise_map.2 ((Finset.sortedLT_sort _).pairwise.imp fun h => by
        rw [htime, htime]
        exact h)
      upper_ne_lower := fun x hx => by
        obtain ⟨t, rfl⟩ := hmem.1 hx
        exact hne t
      meet := fun x hx => by
        obtain ⟨t, rfl⟩ := hmem.1 hx
        rw [htime, hmeet]
      height_lt := fun x hx => by
        obtain ⟨t, rfl⟩ := hmem.1 hx
        exact htime t ▸ hlt t
      transverse := fun x hx => by
        obtain ⟨t, rfl⟩ := hmem.1 hx
        rw [htime, (hder _ _).deriv, (hder _ _).deriv, hmeet, Ne, mul_right_inj' (exp_pos _).ne',
          neg_inj, mul_left_inj' (by positivity)]
        exact hd _ _ _ (hne t) (hmeet t)
      complete := fun t ht i j hij h => by
        have e := neg_injective (exp_injective h)
        refine ⟨g ⟨t, ht, i, j, hij, e⟩, hmem.2 ⟨_, rfl⟩, htime _, ?_⟩
        exact Sym2.eq_iff.1 (hu (2 * π * t) _ _ i j (hne _) hij (hmeet _) e) }, ?_⟩
    exact closedBraid_ext hp.symm fun k s =>
      Complex.ext (by simp [-mul_inv_rev, closedBraid]) (by simp [-mul_inv_rev, closedBraid])

end Published3.Links.BraidedGraphs
