/-
The heights of the ends of bad arcs.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.BadArcs.Vanishing
import Canon.Lemmas.FurtherTheorems.SLnQuantumTrace.CornerEnds
import Canon.Lemmas.FurtherTheorems.SLnQuantumTrace.EndExchange

/-!
# The heights of the ends of bad arcs

## Main statements

* `FurtherTheorems.SLnQuantumTrace.exists_isotopic_archPath`: corner arcs over the standard curve.
* `FurtherTheorems.SLnQuantumTrace.badArcIdeal_le`: the bad arcs with one order of the heights generate
  the ideal of all bad arcs.
-/

open scoped Manifold ContDiff Topology
open Set Surface Skein Skein.RiseArcs

noncomputable section

namespace FurtherTheorems.SLnQuantumTrace

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {ψ : EuclideanHalfSpace 2 → S}
  {n : ℕ} {R : Type*} [CommRing R] {v : Rˣ}

/-- The standard curve is transverse to the boundary. -/
theorem isTransverseEnd_archPath (hψ : IsOrientedCorner o ψ) (b b' : Bool) :
    IsTransverseEnd (archPath ψ b) (endTime b') := by
  cases b
  · obtain ⟨U, hU, φ, hφ, hbd, d, hd, hder⟩ := hψ.isTransverseEnd_arch (!b')
    have e : endParam (!b') = 1 - endTime b' := by cases b' <;> simp [endParam, endTime]
    rw [e] at hU hder
    refine ⟨U, hU, φ, hφ, hbd, -d, neg_ne_zero.2 hd, ?_⟩
    have h := hder.comp (h := fun t : ℝ => 1 - t) (endTime b') (s := Icc (0 : ℝ) 1)
      ((hasDerivWithinAt_id _ _).const_sub 1) fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rwa [mul_neg_one] at h
  · exact endParam_eq_endTime b' ▸ hψ.isTransverseEnd_arch b'

/-- **The upward arcs over the standard curve** are corner arcs. -/
theorem isCornerArc_riseWeb (hψ : IsOrientedCorner o ψ) (b : Bool) {η : Fin 1 → ℝ → ℝ}
    {above : Fin 1 → Fin 1 → Prop}
    (hs : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => archPath ψ b) η above) (i j : Fin n) :
    IsCornerArc o i j (riseWeb (isArcs_archPath hψ b) hs (endStates b i j)) := by
  have h := archPath_endTime ψ b
  refine ⟨ψ, hψ, image_carrier_riseWeb hψ b hs _, ?_⟩
  rw [sep_cornerCurve.1, sep_cornerCurve.2, image_singleton, image_singleton]
  cases b
  · exact .inr (isSimpleArc_riseWeb (isArcs_archPath hψ false) hs (endStates false i j) h.1 h.2)
  · exact .inl (isSimpleArc_riseWeb (isArcs_archPath hψ true) hs (endStates true i j) h.2 h.1)

/-- The standard curve in the half-plane around the puncture, shrunk to a half-disc. -/
theorem exists_shrink_archPath (hψ : IsOrientedCorner o ψ) (b : Bool) :
    ∃ β : ℝ → puncturedHalfPlane, ContinuousOn β (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ψ (SLnInjective.shrink (β t)) = archPath ψ b t) ∧
      (β (endTime !b)).1.1 1 < 0 ∧ 0 < (β (endTime b)).1.1 1 := by
  have hex : ∀ t ∈ Icc (0 : ℝ) 1, ∃ z,
      SLnInjective.shrink z = arch (fun t => 2 * t - 1) (bif b then t else 1 - t) := fun t ht => by
    have ht' : (bif b then t else 1 - t) ∈ Icc (0 : ℝ) 1 := by
      cases b
      exacts [⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩, ht]
    generalize (bif b then t else 1 - t) = u at ht'
    have h0 : 0 ≤ u * (1 - u) := mul_nonneg ht'.1 (by linarith [ht'.2])
    have e0 : (arch (fun t => 2 * t - 1) u).1 0 = u * (1 - u) := by
      rw [arch_val_zero, max_eq_left h0]
    have e1 : (arch (fun t => 2 * t - 1) u).1 1 = 2 * u - 1 := arch_val_one _ _
    refine SLnInjective.exists_shrink_eq (fun h => ?_) ?_
    · rw [h] at e0 e1
      change (0 : ℝ) = _ at e0 e1
      nlinarith
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
        sq_abs, e0, e1, Real.sqrt_lt' (by norm_num)]
      nlinarith [ht'.1, ht'.2]
  have : Nonempty puncturedHalfPlane := ⟨(hex 0 (by simp)).choose⟩
  choose! β hβ using hex
  have hsign : ∀ e : Bool, ∃ r : ℝ, 0 < r ∧
      2 * (bif b then endTime e else 1 - endTime e) - 1 = r * (β (endTime e)).1.1 1 := fun e => by
    obtain ⟨r, hr, h⟩ := SLnInjective.exists_shrink_apply (β (endTime e))
    exact ⟨r, hr, by rw [← h 1, hβ _ (RiseArcs.endTime_mem e)]; exact (arch_val_one _ _).symm⟩
  refine ⟨β, (SLnInjective.isOpenEmbedding_comp_shrink hψ).isInducing.continuousOn_iff.2
    (((isArcs_archPath hψ b).contMDiffOn 0).continuousOn.congr fun t ht => congrArg ψ (hβ t ht)),
    fun t ht => congrArg ψ (hβ t ht), ?_, ?_⟩
  · obtain ⟨r, hr, h⟩ := hsign (!b)
    refine neg_of_mul_neg_right (h.symm.trans_lt ?_) hr.le
    cases b <;> norm_num [endTime]
  · obtain ⟨r, hr, h⟩ := hsign b
    refine (mul_pos_iff_of_pos_left hr).1 (lt_of_lt_of_eq ?_ h)
    cases b <;> norm_num [endTime]

/-- **A corner arc is an upward arc over the standard curve.** -/
theorem exists_isotopic_archPath {i j : Fin n} {W : FramedWeb (𝓡∂ 2) S n}
    (h : IsCornerArc o i j W) :
    ∃ (ψ : EuclideanHalfSpace 2 → S) (hψ : IsOrientedCorner o ψ) (b : Bool) (η : ℝ → ℝ)
      (hs : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => archPath ψ b) (fun _ => η) fun _ _ => False),
      W.Isotopic (riseWeb (isArcs_archPath hψ b) hs (endStates b i j)) := by
  obtain ⟨ψ, hψ, hcar, hW⟩ := h
  have hst : endStates true i j = fun _ b => bif b then j else i := by
    funext _ b
    cases b <;> rfl
  have hst' : endStates false i j = fun _ b => bif b then i else j := by
    funext _ b
    cases b <;> rfl
  rcases hW with hW | hW
  · obtain ⟨β, hβ, hβψ, h0, h1⟩ := exists_shrink_archPath hψ true
    obtain ⟨ε, -, hs, hi⟩ := SLnInjective.exists_isotopic_riseWeb hψ hcar (.inr rfl)
      (by rwa [neg_neg]) (isArcs_archPath hψ true) hβ hβψ (by simpa [endTime] using h0)
      (by simpa [endTime] using h1)
    exact ⟨ψ, hψ, true, _, hs, hst ▸ hi⟩
  · obtain ⟨β, hβ, hβψ, h0, h1⟩ := exists_shrink_archPath hψ false
    obtain ⟨ε, -, hs, hi⟩ := SLnInjective.exists_isotopic_riseWeb hψ hcar (.inl rfl)
      hW (isArcs_archPath hψ false) hβ hβψ (by simpa [endTime] using h1)
      (by simpa [endTime] using h0)
    exact ⟨ψ, hψ, false, _, hs, hst' ▸ hi⟩

/-- The end points of an arc with different states. -/
theorem eq_of_mem_states {c : ℝ → S} (hc : IsArcs (𝓡∂ 2) fun _ : Fin 1 => c) {η : ℝ → ℝ} {b : Bool}
    (hs : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => c) (fun _ => η) fun _ _ => False) {i j i' j' : Fin n}
    (hij : i < j) (h : i' < j') {p q : S × ℝ} (hp : p ∈ (riseWeb hc hs (endStates b i j)).states i')
    (hq : q ∈ (riseWeb hc hs (endStates b i j)).states j') :
    p = (c (endTime !b), η (endTime !b)) ∧ q = (c (endTime b), η (endTime b)) := by
  obtain ⟨-, ⟨k, x⟩, rfl, rfl⟩ := hp
  obtain ⟨-, ⟨l, y⟩, rfl, rfl⟩ := hq
  simp only [endStates] at h
  split_ifs at h with h1 h2 h2
  · exact absurd h (lt_irrefl _)
  · exact absurd h hij.not_gt
  · subst h2
    obtain rfl : x = !y := by cases x <;> cases y <;> simp_all
    exact ⟨rfl, rfl⟩
  · exact absurd h (lt_irrefl _)

variable {F E : Type*} {lam : IdealTriangulation S F E}

/-- **Either end of a bad arc may be the higher one.**  An ideal contains all bad arcs if it
contains those whose ends, when they lie on one boundary edge, have heights in a fixed order. -/
theorem badArcIdeal_le (hlam : lam.IsSmooth (𝓡∂ 2) o) {r : ℝ → ℝ → Prop}
    (hr : r = (· < ·) ∨ r = (· > ·)) {I : TwoSidedIdeal (StatedSLnSkein n o R v)}
    (hI : ∀ W : FramedWeb (𝓡∂ 2) S n, IsBadArc o W → (∀ i j, i < j → ∀ p ∈ W.states i,
      ∀ q ∈ W.states j, connectedComponentIn ((𝓡∂ 2).boundary S) p.1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) q.1 → r p.2 q.2) → StatedSLnSkein.mk o R v W ∈ I) :
    badArcIdeal n o R v ≤ I := by
  have := lam.t2Space
  refine TwoSidedIdeal.span_le.2 ?_
  rintro _ ⟨W, ⟨i, j, hij, h⟩, rfl⟩
  obtain ⟨ψ, hψ, b, η, hs, hi⟩ := exists_isotopic_archPath h
  have hc := isArcs_archPath hψ b
  set w : Bool → Set S := fun e =>
    connectedComponentIn ((𝓡∂ 2).boundary S) (archPath ψ b (endTime e))
  have key : ∀ {η : ℝ → ℝ}
      (hs : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => archPath ψ b) (fun _ => η) fun _ _ => False)
      {i j : Fin n}, i < j → (w (!b) = w b → r (η (endTime !b)) (η (endTime b))) →
      StatedSLnSkein.mk o R v (riseWeb hc hs (endStates b i j)) ∈ I := fun hs i j hij h => by
    refine hI _ ⟨i, j, hij, isCornerArc_riseWeb hψ b hs i j⟩ fun i' j' h' p hp q hq e => ?_
    obtain ⟨rfl, rfl⟩ := eq_of_mem_states hc hs hij h' hp hq
    exact h e
  rw [StatedSLnSkein.mk_eq_of_isotopic hi]
  by_cases hw : w (!b) = w b
  · obtain ⟨e1, e0⟩ := archPath_endTime ψ b
    obtain ⟨χ, hχ, h0, h1⟩ := exists_isOrientedHalfDisc hlam hψ (by rw [← e0, ← e1]; exact hw)
    obtain ⟨η', hη', hne, hr'⟩ : ∃ η' : ℝ → ℝ, ContDiff ℝ ∞ η' ∧ η' 0 ≠ η' 1 ∧
        r (η' (endTime !b)) (η' (endTime b)) := by
      rcases hr with rfl | rfl
      · refine ⟨fun t => (bif b then 1 else -1) * t, by fun_prop, ?_, ?_⟩ <;>
          cases b <;> norm_num [endTime]
      · refine ⟨fun t => (bif b then -1 else 1) * t, by fun_prop, ?_, ?_⟩ <;>
          cases b <;> norm_num [endTime]
    have hs' := SLnInjective.isSeparated_single (c := archPath ψ b) hη'.contDiffOn fun _ => hne
    have hle : Submodule.span R {z | ∃ i j : Fin n, i < j ∧
        StatedSLnSkein.mk o R v (riseWeb hc hs' (endStates b i j)) = z} ≤
          (TwoSidedIdeal.asIdeal I).restrictScalars R := Submodule.span_le.2 <| by
      rintro _ ⟨i, j, hij, rfl⟩
      exact TwoSidedIdeal.mem_asIdeal.2 (key hs' hij fun _ => hr')
    refine TwoSidedIdeal.mem_asIdeal.1 (hle ?_)
    rw [← span_riseWeb_eq hχ hc (e1.trans h0) (e0.trans h1) (isTransverseEnd_archPath hψ b) hw hs]
    exact Submodule.subset_span ⟨i, j, hij, rfl⟩
  · exact key hs hij fun e => absurd e hw

end FurtherTheorems.SLnQuantumTrace
