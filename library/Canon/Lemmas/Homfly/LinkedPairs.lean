/-
The Gauss linking integrals of the circles of a framed tangle without arcs under isotopy.
-/
import Canon.Homfly.BallSkein
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.TangleSkeleton.Reparam
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Linked pairs of circles

A framed tangle in a ball without marked points has a linked pair when two of its circles have
nonzero Gauss linking integral. This depends only on the framed points and does not change under
isotopy, so it tells isotopy classes apart.

## Main results

* `Homfly.hasLinkedPair_iff_of_isotopic`: isotopic tangles both have a linked pair or neither.
-/

noncomputable section

namespace Homfly

open Set Metric Function
open scoped ContDiff

/-- The closed curve `i` of `L`, rescaled to the period `2π`. -/
def loop (L : FramedCurves) (i : Fin L.2.1) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (L.2.2.2 i).1 (s / (2 * Real.pi))

/-- Two circles of `L` have nonzero Gauss linking integral. -/
def HasLinkedPair (L : FramedCurves) : Prop :=
  ∃ i j, i ≠ j ∧ Knot.linkingIntegral (loop L i) (loop L j) ≠ 0

variable {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {L L' : FramedCurves}

/-- A tangle without marked points consists of immersed disjoint circles. -/
theorem circles_of_isBallTangle (h : IsBallTangle c r ∅ ∅ ν L) :
    IsEmpty (Fin L.1) ∧ (∀ i, ContDiff ℝ ∞ (loop L i)) ∧
      (∀ i, Periodic (loop L i) (2 * Real.pi)) ∧ (∀ i s, deriv (loop L i) s ≠ 0) ∧
      ∀ i j s t, loop L i s = loop L j t → i = j ∧ Circle.exp s = Circle.exp t := by
  obtain ⟨T, rfl, -⟩ := h
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have hsd : ∀ (i : Fin T.circles) s, HasDerivAt (loop (FramedCurves.ofBallTangle T) i)
      ((2 * Real.pi)⁻¹ • deriv (T.circle i) (s / (2 * Real.pi))) s := fun i s =>
    (((T.circle_contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt).scomp s
      (by simpa [div_eq_mul_inv] using (hasDerivAt_id s).div_const (2 * Real.pi))
  refine ⟨⟨fun i => ?_⟩, fun i => (T.circle_contDiff i).comp (contDiff_id.div_const _),
    fun i s => ?_, fun i s => ?_, fun i j s t h => ?_⟩
  · exact (T.range_arc_zero.subset (mem_range_self (f := fun k => T.arc k 0) i)).elim
  · show T.circle i ((s + 2 * Real.pi) / (2 * Real.pi)) = T.circle i (s / (2 * Real.pi))
    rw [add_div, div_self hπ]
    exact T.circle_periodic i _
  · rw [(hsd i s).deriv]
    exact smul_ne_zero (inv_ne_zero hπ) (T.circle_deriv_ne_zero i _)
  · change T.circle i (s / (2 * Real.pi)) = T.circle j (t / (2 * Real.pi)) at h
    have e : ∀ k u, T.circle k (Int.fract u) = T.circle k u := fun k u => by
      rw [Int.fract]
      simpa using (T.circle_periodic k).sub_int_mul_eq (x := u) ⌊u⌋
    obtain ⟨hij, hst⟩ := T.circle_injective i j _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ _
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ((e i _).trans (h.trans (e j _).symm))
    obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 hst
    refine ⟨hij, Circle.exp_eq_exp.2 ⟨m, ?_⟩⟩
    field_simp at hm
    linarith

/-- A point of a circle of `L` is a point of a circle of `L'` with the same unit tangent. -/
theorem exists_unitTangent_eq (hL' : IsBallTangle c r ∅ ∅ ν L') (h : L.points = L'.points)
    (hL : IsBallTangle c r ∅ ∅ ν L) (i : Fin L.2.1) (s : ℝ) :
    ∃ j t, Tangle.unitTangent (loop L i) s = Tangle.unitTangent (loop L' j) t := by
  have hπ : 0 < (2 * Real.pi)⁻¹ := by positivity
  have hd : ∀ {K : FramedCurves}, IsBallTangle c r ∅ ∅ ν K → ∀ k u,
      deriv (loop K k) u = (2 * Real.pi)⁻¹ • deriv (K.2.2.2 k).1 (u / (2 * Real.pi)) := by
    rintro K ⟨T, rfl, -⟩ k u
    exact ((((T.circle_contDiff k).differentiable (by simp)).differentiableAt.hasDerivAt).scomp u
      (by simpa [div_eq_mul_inv] using (hasDerivAt_id u).div_const (2 * Real.pi))).deriv
  have hmem : ((L.2.2.2 i).1 (s / (2 * Real.pi)),
      (1 : ℝ) • deriv (L.2.2.2 i).1 (s / (2 * Real.pi)),
      (1 : ℝ) • (L.2.2.2 i).2 (s / (2 * Real.pi)) +
        (0 : ℝ) • deriv (L.2.2.2 i).1 (s / (2 * Real.pi))) ∈ L'.points :=
    h ▸ Or.inr (mem_iUnion.2 ⟨i, _, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩)
  rcases hmem with hmem | hmem
  · exact ((circles_of_isBallTangle hL').1.false (mem_iUnion.1 hmem).choose).elim
  · obtain ⟨j, t, -, a, e, b, ha, -, hq⟩ := mem_iUnion.1 hmem
    refine ⟨j, t * (2 * Real.pi), ?_⟩
    have ht : t * (2 * Real.pi) / (2 * Real.pi) = t := by
      rw [mul_div_assoc, div_self (by positivity), mul_one]
    have h1 := congrArg Prod.fst hq
    have h2 := congrArg (fun q => q.2.1) hq
    simp only [one_smul] at h2
    refine Prod.ext (by simpa [Tangle.unitTangent, loop, ht] using h1) ?_
    show ‖_‖⁻¹ • _ = ‖_‖⁻¹ • _
    rw [hd hL, hd hL', ht, h2]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hπ]
    simp only [smul_smul]
    congr 1
    field_simp

/-- Each circle of `L` lies on one circle of `L'`. -/
theorem exists_range_subset (hL : IsBallTangle c r ∅ ∅ ν L) (hL' : IsBallTangle c r ∅ ∅ ν L')
    (h : L.points = L'.points) (i : Fin L.2.1) : ∃ j, ∀ s, loop L i s ∈ range (loop L' j) := by
  obtain ⟨-, hc, -, -, -⟩ := circles_of_isBallTangle hL
  obtain ⟨-, hc', hp', -, hi'⟩ := circles_of_isBallTangle hL'
  obtain ⟨j, t, ht⟩ := exists_unitTangent_eq hL' h hL i 0
  refine ⟨j, fun s => ?_⟩
  have hcl : ∀ k, IsClosed (range (loop L' k)) := fun k =>
    ((hp' k).compact_of_continuous (by positivity) (hc' k).continuous).isClosed
  have hcompl : (loop L i ⁻¹' range (loop L' j))ᶜ =
      ⋃ k ∈ {k : Fin L'.2.1 | k ≠ j}, loop L i ⁻¹' range (loop L' k) := by
    ext u
    simp only [mem_compl_iff, mem_preimage, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · intro hu
      obtain ⟨k, w, hw⟩ := exists_unitTangent_eq hL' h hL i u
      exact ⟨k, fun e => hu ⟨w, e ▸ (congrArg Prod.fst hw).symm⟩, w, (congrArg Prod.fst hw).symm⟩
    · rintro ⟨k, hk, w, hw⟩ ⟨w', hw'⟩
      exact hk (hi' k j w w' (hw.trans hw'.symm)).1
  have hclopen : IsClopen (loop L i ⁻¹' range (loop L' j)) := by
    refine ⟨(hcl j).preimage (hc i).continuous, isClosed_compl_iff.1 ?_⟩
    rw [hcompl]
    exact (Set.toFinite _).isClosed_biUnion fun k _ => (hcl k).preimage (hc i).continuous
  rcases isClopen_iff.1 hclopen with he | he
  · exact absurd (show (0 : ℝ) ∈ loop L i ⁻¹' range (loop L' j) from
      ⟨t, (congrArg Prod.fst ht).symm⟩) (by simp [he])
  · exact he.symm.subset (mem_univ s)

/-- A closed curve of period `2π` as a map of the circle. -/
theorem periodic_arg {C : ℝ → EuclideanSpace ℝ (Fin 3)} (hp : Periodic C (2 * Real.pi)) (s : ℝ) :
    C (Complex.arg (Circle.exp s : ℂ)) = C s := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp s))
  rw [hm]
  exact hp.int_mul m s

/-- A linked pair is a property of the framed points. -/
theorem HasLinkedPair.of_points_eq (hL : IsBallTangle c r ∅ ∅ ν L)
    (hL' : IsBallTangle c r ∅ ∅ ν L') (h : L.points = L'.points) (hl : HasLinkedPair L) :
    HasLinkedPair L' := by
  obtain ⟨-, hc, hp, hd, hi⟩ := circles_of_isBallTangle hL
  obtain ⟨-, hc', hp', hd', hi'⟩ := circles_of_isBallTangle hL'
  choose σ hσ using exists_range_subset hL hL' h
  choose τ hτ using exists_range_subset hL' hL h.symm
  have hl' : ∀ i, τ (σ i) = i := fun i => by
    obtain ⟨w, hw⟩ := hσ i 0
    obtain ⟨w', hw'⟩ := hτ (σ i) w
    exact (hi _ _ w' 0 (hw'.trans hw)).1
  have key : ∀ i, ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
      (∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) ∧
      ∀ t, loop L i t = loop L' (σ i) (θ t) := by
    intro i
    have eC := periodic_arg (hp i)
    have eD := periodic_arg (hp' (σ i))
    obtain ⟨θ, h1, h2, h3⟩ := CurveReparam.exists_reparam
      (C := fun z => loop L i (Complex.arg (z : ℂ)))
      (D := fun z => loop L' (σ i) (Complex.arg (z : ℂ)))
      (by simpa only [eC] using hc i) (by simpa only [eD] using hc' (σ i))
      (by simpa only [eD] using hd' (σ i))
      (fun z w e => by simpa only [Circle.exp_arg] using (hi _ _ _ _ e).2)
      (fun z w e => by simpa only [Circle.exp_arg] using (hi' _ _ _ _ e).2)
      (fun t => by
        obtain ⟨j, u, hu⟩ := exists_unitTangent_eq hL' h hL i t
        obtain ⟨w, hw⟩ := hσ i t
        have hj : j = σ i :=
          (hi' _ _ _ _ ((congrArg Prod.fst hu).symm.trans hw.symm)).1
        subst hj
        exact ⟨u, by simpa only [eC, eD] using hu⟩)
    exact ⟨θ, h1, h2, fun t => by simpa only [eC, eD] using h3 t⟩
  choose θ hθ hθp hθe using key
  obtain ⟨i, j, hij, hne⟩ := hl
  have hσij : σ i ≠ σ j := fun e => hij (by rw [← hl' i, ← hl' j, e])
  refine ⟨σ i, σ j, hσij, fun h0 => hne ?_⟩
  rw [funext (hθe i), funext (hθe j)]
  refine Eq.trans ?_ h0
  exact Knot.linkingIntegral_comp_comp ((hc' _).of_le (by norm_cast)) ((hc' _).of_le (by norm_cast))
    (hp' _) (hp' _) (fun s t e => hσij (hi' _ _ s t e).1) ((hθ i).of_le (by norm_cast))
    ((hθ j).of_le (by norm_cast)) (hθp i) (hθp j)

/-- Isotopic tangles without marked points both have a linked pair or neither has one. -/
theorem hasLinkedPair_iff_of_isotopic {T T' : {L // IsBallTangle c r ∅ ∅ ν L}}
    (h : FramedCurves.Isotopic _ T T') : HasLinkedPair T.1 ↔ HasLinkedPair T'.1 := by
  obtain ⟨m, n, a, af, d, df, -, hd, hadm, h0, h1⟩ := h
  have s0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have s1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  let fam : ℝ → FramedCurves := fun u =>
    ⟨m, n, fun i => (a u i, af u i), fun j => (d u j, df u j)⟩
  have hu : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have he : HasLinkedPair (fam 0) ↔ HasLinkedPair (fam 1) := by
    refine exists_congr fun i => exists_congr fun j => and_congr_right fun hij => ?_
    have hsm : ∀ k, ContDiff ℝ 2 fun p : ℝ × ℝ =>
        loop (fam (Real.smoothTransition p.1)) k p.2 := fun k =>
      ((hd k).1.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
        (contDiff_snd.div_const _))).of_le (by norm_cast)
    have hadm' : ∀ u, IsBallTangle c r ∅ ∅ ν (fam (Real.smoothTransition u)) := fun u =>
      hadm _ (hu u)
    have hper : ∀ (k : Fin n) (u : ℝ), Periodic (loop (fam (Real.smoothTransition u)) k) (2 * Real.pi) :=
      fun k u => (circles_of_isBallTangle (hadm' u)).2.2.1 k
    have hne : ∀ u s t, loop (fam (Real.smoothTransition u)) i s ≠
        loop (fam (Real.smoothTransition u)) j t := fun u s t e =>
      hij ((circles_of_isBallTangle (hadm' u)).2.2.2.2 i j s t e).1
    have := Knot.linkingIntegral_eq_of_contDiff_family
      (g₁ := fun u => loop (fam (Real.smoothTransition u)) i)
      (g₂ := fun u => loop (fam (Real.smoothTransition u)) j)
      (hsm i) (hsm j) (hper i) (hper j) hne 0 1
    rw [Real.smoothTransition.zero, Real.smoothTransition.one] at this
    exact iff_of_eq (congrArg (· ≠ 0) this)
  exact ⟨fun hl => (he.1 (hl.of_points_eq T.2 (hadm 0 s0) h0.symm)).of_points_eq (hadm 1 s1) T'.2 h1,
    fun hl => (he.2 (hl.of_points_eq T'.2 (hadm 1 s1) h1.symm)).of_points_eq (hadm 0 s0) T.2 h0⟩

end Homfly
