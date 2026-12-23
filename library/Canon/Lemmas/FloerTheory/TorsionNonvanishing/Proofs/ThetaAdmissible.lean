/-
The triple of taking one index out of a winding is admissible.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.Admissibility
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.DualMap
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.ThetaCycle
import Canon.Lemmas.FloerAnalysis.CLS.DegreeRelation
import Canon.Lemmas.FloerAnalysis.CLS.Periodic
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.HS.TriangleJumps
import Canon.Lemmas.FloerAnalysis.ISO.BandPeriodicClasses
import Canon.Lemmas.FloerAnalysis.SURG.EndClassFamilies
import Canon.Lemmas.FloerAnalysis.SURG.TriangleExtension

/-!
# Admissibility of the triple

The map to the circle of the index turns once along the dual circle and on no other circle of the
triple, so a multi-periodic domain does not jump across the dual circle.  Taking away a periodic
domain of the two windings in the thin bands leaves one of the winding of `A`, which at the tips
agrees with the given one.  So if there are no negative coefficients it vanishes, and what is left
is a periodic domain of the admissible pair of the two windings.

## Main results

* `FloerTheory.TorsionNonvanishing.WindFrame.windBand_ne_tipPoint`: tips are off the bands.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift.exists_jump`: one jump along each circle.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift.exists_periodic_add`: the sum.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift.isAdmissible_at`: admissibility, also at
  other points off the bands.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift.isAdmissible`: admissibility.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FloerTheory.TorsionNonvanishing.WindFrame

open FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBandFamily wave)

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {d k : ℕ} (F : WindFrame X d k)

/-- **The tips of a wound index are off all bands of the winding.** -/
theorem windBand_ne_tipPoint {A : Finset (Fin k)} {n l : ℤ} {i : Fin k} (hi : i ∈ A)
    (hl : |l| ≤ |n|) (q : Fin d) {p : ℝ × ℝ} (hp : |p.2| < 1) :
    F.windBand A n q p ≠ F.tipPoint n l i := by
  intro he
  obtain ⟨ht, htl⟩ := turns_riseHeight hl
  set t := riseHeight n l
  have ht1 : |t| < 1 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain rfl := F.eq_idx_of_windBand_eq_dual (q := (F.tip i, t)) hp ht1 he
  rw [F.windBand_of_mem n hi, comp_apply] at he
  have hpre : F.twist n i (F.dual i (F.tip i - turnShift n t, t)) = F.dual i (F.tip i, t) := by
    rw [F.twist_dual n i (q := (F.tip i - turnShift n t, t)) ht1]
    simp
  obtain ⟨-, m, hm⟩ := F.band_dual i (F.idx i) p (F.tip i - turnShift n t, t) hp ht1
    (F.twist_injective n i (he.trans hpre.symm))
  have hg := F.tip_gap i (l + m)
  simp only [turnShift, htl] at hm
  rw [show F.tip i - ((l + m : ℤ) : ℝ) * (2 * π) = F.tip i - 2 * π * l - m * (2 * π) by
    push_cast; ring] at hg
  exact hg.not_gt hm

variable {F}

namespace IsThetaShift

variable [RiemannSurface X] {A : Finset (Fin k)} {j : Fin k} {n : ℤ} {h : Fin d → ℝ → ℝ} {η ψ : ℝ}
  (hs : F.IsThetaShift A j n h η ψ) {hd : 0 < d} {hA : IsPreconnected (circleSet (F.family A n h))ᶜ}
  {hA' : IsPreconnected (circleSet (F.family (A.erase j) n (F.shiftHeights j h η ψ)))ᶜ}

/-- **A multi-periodic domain jumps by one number along each circle and not across the dual
circle.** -/
theorem exists_jump {φ : X → ℤ} (hφ : (hs.triple hd hA hA').IsMultiPeriodicDomain φ) :
    ∃ N : Fin d → ℤ, N (F.idx j) = 0 ∧ ∀ l θ,
      F.family (A.erase j) n (F.shiftHeights j h η ψ) l (Circle.exp θ) ∉
        circleSet F.lower ∪ circleSet (F.family A n h) →
      HasJump φ (F.family (A.erase j) n (F.shiftHeights j h η ψ) l) θ (N l) := by
  classical
  set T := hs.triple hd hA hA'
  have : Nonempty X := ⟨F.z⟩
  have := F.isOfType.compactSpace
  have hcl : ∀ i, IsClosed (⋃ m ∈ {m | m ≠ i}, ⋃ c, range (T.curve m c)) := fun i =>
    (Set.toFinite _).isClosed_biUnion fun m _ => isClosed_familySet T.isCurveFamily_curve m
  have hfin : ∀ i, ((⋃ c, range (T.curve i c)) ∩
      ⋃ m ∈ {m | m ≠ i}, ⋃ c, range (T.curve m c)).Finite := fun i => by
    rw [inter_iUnion₂]
    exact (Set.toFinite _).biUnion fun m hm => T.finite_inter (Ne.symm hm)
  choose N hN using fun i (l : Fin d) => FloerAnalysis.Surgery.exists_hasJump_of_isSplit
    (T.isCurveFamily_curve i) (hcl i) (hfin i) (hφ.isSplit i) l
  obtain ⟨u, hfl, hfam⟩ := F.exists_dualMap j
  choose Hb hHb using fun l => exists_isCircleLift u ((hs.small.isCurveFamily A).continuous l)
  choose Hc hHc using fun l =>
    exists_isCircleLift u ((hs.small_shift.isCurveFamily (A.erase j)).continuous l)
  refine ⟨N 2, ?_, fun l θ hθ => hN 2 l θ fun hm => hθ ?_⟩
  rotate_left
  · refine (iUnion₂_subset fun m hm' => ?_ :
      (⋃ m ∈ {m : Fin 3 | m ≠ 2}, ⋃ c, range (T.curve m c)) ⊆
        circleSet F.lower ∪ circleSet (F.family A n h)) hm
    fin_cases m
    exacts [subset_union_left, subset_union_right, absurd rfl hm']
  set δ : Fin d → ℤ := Pi.single (F.idx j) 1 with hδ
  have key := sum_jump_mul_degree_eq_zero (c := T.curve) T.isCurveFamily_curve
    (fun i m hne l l' => (T.finite_inter hne).subset (inter_subset_inter
      (subset_iUnion (fun c => range (T.curve i c)) l)
      (subset_iUnion (fun c => range (T.curve m c)) l')))
    (f := φ) (fun p hp => by
      refine eventually_eq_of_continuousOn
        ((isClosed_familySet T.isCurveFamily_curve 0).union (hcl 0)).isOpen_compl
        (hφ.isSplit 0).continuousOn fun hm => hp ?_
      rcases hm with hm | hm
      · exact mem_iUnion.2 ⟨0, hm⟩
      · obtain ⟨m, -, hm⟩ := mem_iUnion₂.1 hm
        exact mem_iUnion.2 ⟨m, hm⟩)
    (A := N) hN u (H := ![fun _ => 0, Hb, Hc]) (fun i l => by
      fin_cases i
      exacts [isCircleLift_zero (hfl l), hHb l, hHc l])
    (n := ![0, 0, δ]) (fun i l θ => by
      fin_cases i
      · show (0 : ℝ) = 0 + ((0 : ℤ) : ℝ) * (2 * π)
        rw [Int.cast_zero, zero_mul, add_zero]
      · show Hb l (θ + 2 * π) = Hb l θ + ((0 : ℤ) : ℝ) * (2 * π)
        rw [hfam A n h (fun l => (hs.small.contDiff l).continuous) hs.small.periodic l _ (hHb l) θ,
          if_neg fun e => e.2 hs.mem]
      · show Hc l (θ + 2 * π) = Hc l θ + ((δ l : ℤ) : ℝ) * (2 * π)
        refine (hfam _ n _ (fun l => (hs.small_shift.contDiff l).continuous)
          hs.small_shift.periodic l _ (hHc l) θ).trans ?_
        by_cases hl : (show Fin d from l) = F.idx j
        · subst hl
          simp [hδ]
        · have h0 : δ l = 0 := Pi.single_eq_of_ne (M := fun _ : Fin d => ℤ) hl 1
          rw [if_neg fun e => hl e.1, h0])
  rw [Fin.sum_univ_three] at key
  replace key : (∑ l : Fin d, N 0 l * 0) + (∑ l : Fin d, N 1 l * 0) +
      ∑ l : Fin d, N 2 l * δ l = 0 := key
  simp only [mul_zero, Finset.sum_const_zero, zero_add] at key
  rwa [Finset.sum_eq_single (F.idx j)
    (fun l _ hl => by rw [hδ, Pi.single_eq_of_ne hl, mul_zero])
    (fun e => absurd (Finset.mem_univ _) e), hδ, Pi.single_eq_same, mul_one] at key

/-- The circles of the triple. -/
theorem iUnion_curve : (⋃ i, ⋃ m, range ((hs.triple hd hA hA').curve i m)) =
    circleSet F.lower ∪ circleSet (F.family A n h) ∪
      circleSet (F.family (A.erase j) n (F.shiftHeights j h η ψ)) := by
  set T := hs.triple hd hA hA'
  refine Subset.antisymm (iUnion_subset fun i => ?_) (union_subset (union_subset
    (subset_iUnion (fun i => ⋃ m, range (T.curve i m)) 0)
    (subset_iUnion (fun i => ⋃ m, range (T.curve i m)) 1))
    (subset_iUnion (fun i => ⋃ m, range (T.curve i m)) 2))
  fin_cases i
  exacts [subset_union_left.trans subset_union_left,
    subset_union_right.trans subset_union_left, subset_union_right]

/-- **A multi-periodic domain is a sum** of a periodic domain of the two windings, which vanishes
off the bands, and one of the lower circles and the first winding. -/
theorem exists_periodic_add (hη : 0 < η) (hb : ∀ q s, |h q s| + 2 * |η| ≤ 1) {φ : X → ℤ}
    (hφ : (hs.triple hd hA hA').IsMultiPeriodicDomain φ) :
    ∃ f g : X → ℤ, IsPeriodicDomain univ (circleSet (F.family A n h))
        (circleSet (F.family (A.erase j) n (F.shiftHeights j h η ψ))) {F.z} f ∧
      ContinuousOn f (circleSet (F.family A n h) ∪
        circleSet (F.family (A.erase j) n (F.shiftHeights j h η ψ)))ᶜ ∧
      IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.family A n h)) {F.z} g ∧
      ∀ p ∉ ⋃ i, ⋃ c, range ((hs.triple hd hA hA').curve i c), φ p = f p + g p ∧
        ((∀ q (x : ℝ × ℝ), |x.2| < 1 → F.windBand A n q x ≠ p) → f p = 0) := by
  classical
  set T := hs.triple hd hA hA'
  have : Nonempty X := ⟨F.z⟩
  have := F.isOfType.compactSpace
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  set h' := F.shiftHeights j h η ψ
  set a := circleSet F.lower
  set b := circleSet (F.family A n h)
  set c := circleSet (F.family (A.erase j) n h')
  set C := a ∪ b ∪ c with hC
  have hcurves : (⋃ i, ⋃ m, range (T.curve i m)) = C := hs.iUnion_curve
  have ha : IsClosed a := isClosed_familySet T.isCurveFamily_curve 0
  have hbc : IsClosed b := isClosed_familySet T.isCurveFamily_curve 1
  have hcc : IsClosed c := isClosed_familySet T.isCurveFamily_curve 2
  have hCc : IsClosed C := (ha.union hbc).union hcc
  obtain ⟨N, hNj, hN⟩ := hs.exists_jump hφ
  -- a periodic domain of the two windings with the same jumps across the second
  have hη2 : (0 : ℝ) < 2 * |η| := mul_pos two_pos (abs_pos.2 hs.ne_zero)
  have hlt : ∀ q (p : ℝ × ℝ), |p.2| < 1 → |h q p.1 + 2 * |η| * p.2| < 1 := fun q p hp => by
    have := abs_add_le (h q p.1) (2 * |η| * p.2)
    rw [abs_mul, abs_of_pos hη2] at this
    nlinarith [hb q p.1]
  set G : {q // q ≠ F.idx j} → ℝ × ℝ → X :=
    fun i p => F.windBand A n i.1 (p.1, h i.1 p.1 + 2 * |η| * p.2) with hG'
  have hG : IsBandFamily (∅ : Set X) G :=
    ⟨fun i => isBand_shear (F.isBand_windBand A n i.1) (hs.small.contDiff _)
        (hs.small.periodic _) hη2 (hb i.1),
      fun i i' p q hp hq e =>
        Subtype.ext (F.windBand_disjoint A n (hlt i.1 p hp) (hlt i'.1 q hq) e),
      fun _ _ _ => notMem_empty _⟩
  set w : ℝ × ℝ := (1 / 2 * Real.cos ψ, -(1 / 2 * Real.sin ψ)) with hw0
  have hsmall : |w.1| + |w.2| < 1 := by
    have h1 := Real.sin_sq_add_cos_sq ψ
    simp only [hw0, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith [sq_abs (Real.cos ψ), sq_abs (Real.sin ψ), abs_nonneg (Real.cos ψ),
      abs_nonneg (Real.sin ψ), sq_nonneg (|Real.cos ψ| - |Real.sin ψ|)]
  have hsmall₀ : |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < 1 := by simp
  have hwave : ∀ s, 2 * |η| * wave w s = η * Real.sin (s - ψ) := fun s => by
    simp only [wave, hw0, Real.sin_sub, abs_of_pos hη]
    ring
  obtain ⟨cl, f, hf, -, hout, -, hjump⟩ := hG.exists_periodicClass_of_bands
    (v := 0) (v' := w) hsmall₀ hsmall (hs.small.isCurveFamily A)
    (hs.small_shift.isCurveFamily (A.erase j)) hs.crosses (e := Subtype.val) Subtype.val_injective
    (fun i => funext fun z => by
      obtain ⟨s, rfl⟩ := Circle.exp_surjective z
      rw [hG.bandCurve_exp hsmall₀, F.family_exp A n (hs.small.periodic _)]
      simp [G, wave])
    (fun i => funext fun z => by
      obtain ⟨s, rfl⟩ := Circle.exp_surjective z
      rw [hG.bandCurve_exp hsmall, hs.erase_exp i.2]
      simp [G, hwave])
    (fun l hl i p hp => by
      obtain rfl : l = F.idx j := not_not.1 fun h => hl ⟨⟨l, h⟩, rfl⟩
      rintro (⟨z, hz⟩ | ⟨z, hz⟩)
      · obtain ⟨s, rfl⟩ := Circle.exp_surjective z
        rw [F.family_exp A n (hs.small.periodic _)] at hz
        exact i.2 (F.windBand_disjoint A n (hs.small.abs_lt _ s) (hlt i.1 p hp) hz).symm
      · obtain ⟨s, rfl⟩ := Circle.exp_surjective z
        rw [hs.erase_idx_exp] at hz
        exact i.2 (F.eq_idx_of_windBand_eq_dual (q := (s, -3 / 4)) (hlt i.1 p hp) (by norm_num)
          hz.symm))
    hs.thetaPoint_mem.1 hs.thetaPoint_mem.2 (-N) (fun l hl => by
      obtain rfl : l = F.idx j := not_not.1 fun h => hl ⟨⟨l, h⟩, rfl⟩
      simp [hNj])
  have hF₁ : ∀ l, IsClosed ((range ∘ F.family A n h) l) :=
    (hs.small.isCurveFamily A).isClosed_range
  have hF₂ : ∀ l, IsClosed ((range ∘ F.family (A.erase j) n h') l) :=
    (hs.small_shift.isCurveFamily (A.erase j)).isClosed_range
  -- off the bands it vanishes
  have hf0 : ∀ p, p ∉ C → (∀ q (x : ℝ × ℝ), |x.2| < 1 → F.windBand A n q x ≠ p) → f p = 0 :=
    fun p hp hband => hout p (fun hm => hm.elim (fun hm => hp (Or.inl (Or.inr hm)))
      fun hm => hp (Or.inr hm)) fun i q hq => hband i.1 _ (hlt i.1 q hq)
  have hzC : F.z ∉ C := fun hm => hm.elim (fun hm => hm.elim F.z_notMem_lower
    (F.z_notMem_family hs.small.abs_lt)) (F.z_notMem_family hs.small_shift.abs_lt)
  have hfz : f F.z = 0 := hf0 F.z hzC fun q x hx => F.windBand_ne_z A n q hx
  have hφz : φ F.z = 0 := (hφ 0).2.1 _ ⟨⟨0, Nat.one_pos⟩, rfl⟩
  -- taking it away leaves a domain without jumps across the second winding
  have hφc : ContinuousOn φ Cᶜ := (hφ.isSplit 0).continuousOn.mono fun x hx hm => hx (by
    rw [← hcurves]
    rcases hm with hm | hm
    · exact mem_iUnion.2 ⟨0, hm⟩
    · obtain ⟨m, -, hm⟩ := mem_iUnion₂.1 hm
      exact mem_iUnion.2 ⟨m, hm⟩)
  have hfc : ContinuousOn f (b ∪ c)ᶜ := continuousOn_of_forall_connectedComponentIn
    (hbc.union hcc).isOpen_compl fun x hx y hy =>
      hf.eq_of_mem_connectedComponentIn hF₁ hF₂ hx hy
  set g₀ : X → ℤ := φ - f
  have hg₀ : ContinuousOn g₀ Cᶜ :=
    hφc.sub (hfc.mono fun x hx hm => hx (hm.elim (fun h => Or.inl (Or.inr h)) Or.inr))
  have hloc : ∀ u ∈ (a ∪ b)ᶜ, u ∈ closure Cᶜ ∧ ∃ l, ∀ᶠ y in 𝓝 u, y ∈ Cᶜ → g₀ y = l := by
    intro u hu
    by_cases huc : u ∈ c
    · obtain ⟨l, v, rfl⟩ := mem_iUnion.1 huc
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective v
      refine HS.exists_eventually_eq_of_hasJump_zero hCc
        (fun x hx y hy => eq_of_continuousOn_of_isPreconnected hg₀
          isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) hy
          (mem_connectedComponentIn hx))
        (hs.small_shift.isCurveFamily (A.erase j)) (ha.union hbc) subset_union_right
        (fun x hx => hx.elim Or.inr Or.inl) hu ?_
      have hjf := hjump l θ fun m hm => hu (Or.inr (mem_iUnion.2 ⟨m, hm⟩))
      simpa using (hN l θ hu).sub hjf
    · have huC : u ∈ Cᶜ := fun hm => hm.elim hu huc
      exact ⟨subset_closure huC, g₀ u, (eventually_eq_of_continuousOn hCc.isOpen_compl hg₀
        huC).mono fun _ hy _ => hy⟩
  choose! hcl l hl using hloc
  have hlim : ∀ u ∈ (a ∪ b)ᶜ, Tendsto g₀ (𝓝[Cᶜ] u) (𝓝 (l u)) := fun u hu =>
    tendsto_const_nhds.congr' ((eventually_nhdsWithin_iff.2 (hl u hu)).mono fun _ h => h.symm)
  set g := extendFrom Cᶜ g₀
  have hgc : ContinuousOn g (a ∪ b)ᶜ := continuousOn_extendFrom hcl fun u hu => ⟨_, hlim u hu⟩
  have hgC : ∀ x, x ∉ C → g x = φ x - f x := fun x hx =>
    extendFrom_eq (subset_closure hx) (hg₀ x hx)
  -- a periodic domain of the winding
  have hg : IsSplit a b g := by
    intro p
    by_cases hpa : p ∈ a
    swap
    · exact ⟨aᶜ, ha.isOpen_compl, hpa, 0, g, continuousOn_const,
        hgc.mono fun x hx hm => hm.elim hx.1 hx.2, fun x _ => (zero_add _).symm⟩
    by_cases hpb : p ∈ b
    swap
    · exact ⟨bᶜ, hbc.isOpen_compl, hpb, g, 0, hgc.mono fun x hx hm => hm.elim hx.2 hx.1,
        continuousOn_const, fun x _ => (add_zero _).symm⟩
    have hpc : p ∉ c := fun hm => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 hpb
      obtain ⟨l', hl'⟩ := mem_iUnion.1 hm
      exact hs.notMem_lower_of_mem hl hl' hpa
    have hsp : IsSplit (X := X) a (⋃ m ∈ {m : Fin 3 | m ≠ 0}, ⋃ i, range (T.curve m i)) φ :=
      hφ.isSplit 0
    obtain ⟨U, hU, hpU, u, v, hu, hv, huv⟩ := hsp p
    have hoth : (⋃ m ∈ {m : Fin 3 | m ≠ 0}, ⋃ i, range (T.curve m i)) ⊆ b ∪ c :=
      iUnion₂_subset fun m hm => by
        fin_cases m
        exacts [absurd rfl hm, subset_union_left, subset_union_right]
    refine ⟨U \ c, hU.sdiff hcc, ⟨hpU, hpc⟩, u, v - f, hu.mono fun x hx => ⟨hx.1.1, hx.2⟩,
      (hv.mono fun x hx => ⟨hx.1.1, fun hm => (hoth hm).elim hx.2 hx.1.2⟩).sub
        (hfc.mono fun x hx hm => hm.elim hx.2 hx.1.2), fun x hx => ?_⟩
    rw [hgC x fun hm => hm.elim hx.2 hx.1.2, Pi.sub_apply, huv x ⟨hx.1.1, fun hm =>
      hm.elim (fun h => hx.2 (Or.inl h)) fun h =>
        (hoth h).elim (fun h => hx.2 (Or.inr h)) hx.1.2⟩]
    ring
  have hper : IsPeriodicDomain univ a b {F.z} g := isPeriodicDomain_of_isSplit hg fun y hy => by
    rw [mem_singleton_iff.1 hy, hgC F.z hzC, hfz, hφz, sub_zero]
  exact ⟨f, g, hf.isPeriodicDomain hF₁ hF₂ fun p hp => by rw [mem_singleton_iff.1 hp, hfz], hfc,
    hper, fun p hp => ⟨by rw [hgC p (hcurves ▸ hp)]; ring, hf0 p (hcurves ▸ hp)⟩⟩

/-- A nowhere negative multi-periodic domain vanishes, also when it is normalised at a point off the
bands where the periodic domains of the winding have small multiples of their exponents. -/
theorem eq_zero_of_nonneg (hη : 0 < η) (hw : F.IsWinding n h)
    (hw' : F.IsWinding n (F.shiftHeights j h η ψ)) (hb : ∀ q s, |h q s| + 2 * |η| ≤ 1) {φ : X → ℤ}
    {v : X} (hvb : ∀ q (p : ℝ × ℝ), |p.2| < 1 → F.windBand A n q p ≠ v) {u : Fin k → ℤ}
    (hu : ∀ g : X → ℤ, IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.family A n h)) {F.z}
      g → g v = ∑ b ∈ A, F.exponent g b * u b) (hun : ∑ b ∈ A, |u b| < |n|)
    (hvC : v ∉ ⋃ i, ⋃ c, range ((hs.triple hd hA hA').curve i c))
    (hφ : ∀ i, IsPeriodicDomain univ (⋃ c, range ((hs.triple hd hA hA').curve i c))
      (⋃ l ∈ {l | l ≠ i}, ⋃ c, range ((hs.triple hd hA hA').curve l c)) {v} φ)
    (hpos : ∀ p ∉ ⋃ i, ⋃ c, range ((hs.triple hd hA hA').curve i c), 0 ≤ φ p) :
    ∀ p ∉ ⋃ i, ⋃ c, range ((hs.triple hd hA hA').curve i c), φ p = 0 := by
  have hn : n ≠ 0 := abs_pos.1 ((Finset.sum_nonneg fun _ _ => abs_nonneg _).trans_lt hun)
  have hv : φ v = 0 := (hφ 0).2.1 v rfl
  obtain ⟨f, g, hf, hfc, hg, hadd⟩ := hs.exists_periodic_add hη hb (φ := fun p => φ p + -φ F.z)
    fun i => ((hφ i).mono (empty_subset _)).add (isPeriodicDomain_const _) (by
      rintro _ ⟨m, rfl⟩
      exact add_neg_cancel _)
  -- the tips of the last levels see the domain of the winding
  have hlast : ∀ i ∈ A, ∀ l : ℤ, |l| = |n| → 0 ≤ φ F.z - l * F.exponent g i := fun i hi l hl => by
    have h₁ := hw.tipPoint_notMem A i l hl.le (Or.inl hi)
    have h₂ := hw'.tipPoint_notMem (A.erase j) i l hl.le
      (Or.inr fun e => hn (abs_eq_zero.1 (hl.symm.trans (by rw [e, abs_zero]))))
    have hmem : F.tipPoint n l i ∉ ⋃ i, ⋃ c, range ((hs.triple hd hA hA').curve i c) := by
      rw [hs.iUnion_curve]
      exact fun hm => hm.elim h₁ fun hm => h₂ (Or.inr hm)
    obtain ⟨h₃, h₄⟩ := hadd _ hmem
    rw [h₄ fun q x hx => F.windBand_ne_tipPoint hi hl.le q hx, hw.apply_tipPoint hg hi hl.le] at h₃
    linarith [hpos _ hmem]
  -- so there are no exponents
  have hzu : φ F.z = -∑ b ∈ A, F.exponent g b * u b := by
    obtain ⟨h₁, h₂⟩ := hadd v hvC
    rw [h₂ hvb, hv, hu g hg] at h₁
    linarith
  have he : ∀ i ∈ A, F.exponent g i = 0 := eq_zero_of_abs_mul_le hun fun i hi => by
    rw [← hzu, ← abs_mul, abs_le']
    have h₁ := hlast i hi n rfl
    have h₂ := hlast i hi (-n) (abs_neg n)
    constructor <;> linarith
  have hz : φ F.z = 0 := by
    rw [hzu, Finset.sum_eq_zero fun b hb => by rw [he b hb, zero_mul], neg_zero]
  have hφf : ∀ p ∉ ⋃ i, ⋃ c, range ((hs.triple hd hA hA').curve i c), φ p = f p := fun p hp => by
    obtain ⟨P, u, v, -, -, hspan, -⟩ := hw.exists_periodicBasis A
    have h₀ : g p = 0 := by
      rw [hspan g hg p fun hm => hp (hs.iUnion_curve ▸ Or.inl hm), Finset.sum_eq_zero fun i hi => by
        rw [he i hi, zero_mul]]
    linarith [(hadd p hp).1]
  -- what is left is a periodic domain of the pair
  have hfnn : ∀ p ∈ univ \ (circleSet (F.family A n h) ∪
      circleSet (F.family (A.erase j) n (F.shiftHeights j h η ψ))), 0 ≤ f p := fun p hp => by
    obtain ⟨y, hy, hyC⟩ := mem_closure_iff_nhds.1 ((hs.triple hd hA hA').dense_compl_curves p) _
      (eventually_eq_of_continuousOn
        ((isClosed_familySet (hs.triple hd hA hA').isCurveFamily_curve 1).union
          (isClosed_familySet (hs.triple hd hA hA').isCurveFamily_curve 2)).isOpen_compl hfc hp.2)
    rw [← show f y = f p from hy, ← hφf y hyC]
    exact hpos y hyC
  have hzero := hs.isAdmissible_pair hη hd hA hA' f
    ⟨hf.1, fun p hp => hf.2.1 p (by obtain ⟨m, rfl⟩ := hp; rfl), hf.2.2⟩ hfnn
  intro p hp
  rw [hφf p hp]
  exact hzero p ⟨mem_univ _, fun hm => hp (hs.iUnion_curve ▸
    hm.elim (fun h => Or.inl (Or.inr h)) Or.inr)⟩

/-- **The triple is admissible**, also with its basepoint at a point off the bands where the
periodic domains of the winding have small multiples of their exponents. -/
theorem isAdmissible_at (hη : 0 < η) (hw : F.IsWinding n h)
    (hw' : F.IsWinding n (F.shiftHeights j h η ψ)) (hb : ∀ q s, |h q s| + 2 * |η| ≤ 1) {v : X}
    (hvb : ∀ q (p : ℝ × ℝ), |p.2| < 1 → F.windBand A n q p ≠ v) {u : Fin k → ℤ}
    (hu : ∀ g : X → ℤ, IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.family A n h)) {F.z}
      g → g v = ∑ b ∈ A, F.exponent g b * u b) (hun : ∑ b ∈ A, |u b| < |n|)
    (hvC : v ∉ ⋃ i, ⋃ c, range ((hs.triple hd hA hA').curve i c)) {φ : X → ℤ}
    (hφ : ∀ i, IsPeriodicDomain univ (⋃ c, range ((hs.triple hd hA hA').curve i c))
      (⋃ l ∈ {l | l ≠ i}, ⋃ c, range ((hs.triple hd hA hA').curve l c)) {v} φ)
    (hne : ∃ p ∉ ⋃ i, ⋃ c, range ((hs.triple hd hA hA').curve i c), φ p ≠ 0) :
    (∃ p ∉ ⋃ i, ⋃ c, range ((hs.triple hd hA hA').curve i c), 0 < φ p) ∧
      ∃ p ∉ ⋃ i, ⋃ c, range ((hs.triple hd hA hA').curve i c), φ p < 0 := by
  obtain ⟨p, hp, hne⟩ := hne
  constructor
  · by_contra! hall
    exact hne (neg_eq_zero.1 (hs.eq_zero_of_nonneg hη hw hw' hb hvb hu hun hvC (fun i => (hφ i).neg)
      (fun q hq => neg_nonneg.2 (hall q hq)) p hp))
  · by_contra! hall
    exact hne (hs.eq_zero_of_nonneg hη hw hw' hb hvb hu hun hvC hφ hall p hp)

/-- **The triple is admissible.** -/
theorem isAdmissible (hη : 0 < η) (hw : F.IsWinding n h)
    (hw' : F.IsWinding n (F.shiftHeights j h η ψ)) (hn : n ≠ 0)
    (hb : ∀ q s, |h q s| + 2 * |η| ≤ 1) : (hs.triple hd hA hA').IsAdmissible := fun φ hφ hne =>
  hs.isAdmissible_at hη hw hw' hb (fun q _ hp => F.windBand_ne_z A n q hp) (u := 0)
    (fun g hg => by simp [hg.2.1 F.z (mem_singleton _)]) (by simpa using hn) (fun hm => by
      rw [hs.iUnion_curve] at hm
      exact hm.elim (fun hm => hm.elim F.z_notMem_lower (F.z_notMem_family hs.small.abs_lt))
        (F.z_notMem_family hs.small_shift.abs_lt))
    (fun i => (hφ i).mono (singleton_subset_iff.2 ⟨⟨0, Nat.one_pos⟩, rfl⟩)) hne

end IsThetaShift

end FloerTheory.TorsionNonvanishing.WindFrame

end
