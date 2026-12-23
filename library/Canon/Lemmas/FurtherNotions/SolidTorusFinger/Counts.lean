/-
The counts of the torus with a finger for every structure.
-/
import Canon.Lemmas.BorderedFloer.DiagonalTorus.AllStructures
import Canon.Lemmas.FloerTheory.BorderedExamples.TypeDCoefficient
import Canon.Lemmas.FloerTheory.BorderedNice.Index
import Canon.Lemmas.FloerTheory.BorderedNice.RigidDomain
import Canon.Lemmas.FurtherNotions.SolidTorusFinger.Cells

/-!
# The counts of the torus with a finger

For every path of structures split near the puncture each of the three cells carries exactly one
curve.  The only other sequence of single chords with a curve is the long chord below the horizontal
circle, whose disc is the union of the two triangles.

## Main results

* `BorderedFloer.FingerTorus.curveCount_cell`: the cells count once.
* `BorderedFloer.FingerTorus.eq_of_curveCount_ne_zero`: the counts that are not zero.
-/

noncomputable section

open Set Metric HeegaardFloer HeegaardFloer.AngleTorus
open FloerTheory.BorderedNice FloerTheory.BorderedPairing
open scoped Manifold Topology

namespace BorderedFloer.FingerTorus

/-- The cells have holomorphic parametrisations. -/
theorem isDiscParam_cell (k : Fin 3) : (cell k).IsDiscParam (cell k).param :=
  ⟨(cell k).continuousOn, (cell k).injOn.bijOn_image,
    ((cell k).injOn.mono ball_subset_closedBall).bijOn_image,
    DiagonalCells.mdifferentiableOn_proj (exists_face k).choose_spec.2.2.1⟩

/-- The values of a rigid domain. -/
theorem exists_domain_of_mem_rigidDomains {c d : Fin 3} {ρs : List (Finset (Fin 4 × Fin 4))}
    {n : fingerTorus.Surface → ℤ}
    (hn : n ∈ rigidDomains fingerTorus (generator c) (generator d) ρs) :
    ∃ v : Fin 3 → ℤ, n = domain v ∧ (∀ k, 0 ≤ v k) ∧
      (∀ e, jump v e = (if e = c then 1 else 0) - if e = d then 1 else 0) ∧
      ∀ j : Fin 5, (sector j).elim 0 v = sectorProfile ρs j := by
  obtain ⟨h0, hpos, hs, -⟩ := hn
  obtain ⟨v, rfl⟩ := exists_eq_domain hpos.eq_on_regions hpos.baseRay h0
  refine ⟨v, rfl, fun k => ?_, hasCornerJumps_domain.1 hpos.corners,
    fun j => (domain_apply (sectorPoint_mem j)).symm.trans (hs j)⟩
  obtain ⟨z, hz⟩ := piece_nonempty (some k)
  have h : proj z ∈ proj '' piece (some k) := ⟨z, hz, rfl⟩
  exact (hpos.nonneg (proj z) (compl_curves.ge (mem_iUnion.2 ⟨_, h⟩))).trans_eq (domain_apply h)

/-- The values of a domain in order. -/
theorem eq_of_values {v w : Fin 3 → ℤ} (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) :
    v = w :=
  funext (Fin.forall_fin_succ.2 ⟨h0, Fin.forall_fin_two.2 ⟨h1, h2⟩⟩)

/-- The corners of the cells. -/
theorem jump_single : ∀ k e : Fin 3, jump (Pi.single k 1) e =
    (if e = bottom k then 1 else 0) - if e = top k then 1 else 0 := by
  decide

/-- The cells are the rigid domains with their ends and chords. -/
theorem rigidDomains_cell (k : Fin 3) :
    rigidDomains fingerTorus (generator (bottom k)) (generator (top k))
      ((chords k).map fun p => {p}) = {domain (Pi.single k 1)} := by
  have hs : ∀ (k : Fin 3) (j : Fin 5), (sector j).elim 0 (Pi.single k 1 : Fin 3 → ℤ) =
      sectorProfile ((chords k).map fun p => {p}) j := by decide
  refine eq_singleton_iff_unique_mem.2 ⟨⟨fun a ha => domain_eq_zero ha, ⟨domain_eq_on_regions,
    fun a ha => (cell k).nonneg ha, (cell k).baseRay, hasCornerJumps_domain.2 (jump_single k)⟩,
    fun j => (domain_apply (sectorPoint_mem j)).trans (hs k j), (cell k).index_eq⟩, fun n hn => ?_⟩
  obtain ⟨v, rfl, -, hj, hv⟩ := exists_domain_of_mem_rigidDomains hn
  have h0 : v 0 = (Pi.single k 1 : Fin 3 → ℤ) 0 := (hv 1).trans (hs k 1).symm
  have h2 : v 2 + v 0 = (Pi.single k 1 : Fin 3 → ℤ) 2 + (Pi.single k 1 : Fin 3 → ℤ) 0 :=
    (hj 0).trans (jump_single k 0).symm
  exact congrArg domain (eq_of_values h0 ((hv 2).trans (hs k 2).symm)
    (add_right_cancel (h2.trans (congrArg _ h0.symm))))

variable {J : fingerTorus.StructureFamily} {V : Set fingerTorus.Surface}
  (hV : V ∈ 𝓝 fingerTorus.puncture)
  (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) fingerTorus.Surface) ∈ fingerTorus.structuresSplitOver V)
include hV hJ

/-- **The cells count once.** -/
theorem curveCount_cell (k : Fin 3) :
    fingerTorus.curveCount J (generator (bottom k)) (generator (top k))
      ((chords k).map fun p => {p}) = 1 := by
  rw [curveCount_eq_ncard hV hJ fun n hn => ?_, rigidDomains_cell, ncard_singleton, Nat.cast_one]
  obtain rfl := (rigidDomains_cell k).subset hn
  exact FurtherProofs.BorderedCells.exists_moduliSpace_eq_singleton_of_isDiscParam
    (isDiscParam_cell k) (by simp [cell]) hn.2.1 hJ

/-- **The counts that are not zero.**  Those of the cells, and possibly one for the chord that
covers both triangles. -/
theorem eq_of_curveCount_ne_zero {c d : Fin 3} {l : List (Fin 4 × Fin 4)}
    (hne : fingerTorus.curveCount J (generator c) (generator d) (l.map fun p => {p}) ≠ 0) :
    (∃ k, c = bottom k ∧ d = top k ∧ l = chords k) ∨
      c = 0 ∧ d = 2 ∧ l = [(0, 2)] := by
  have hlt := FloerTheory.BorderedExamples.fst_lt_snd_of_isChordChain
    (FloerTheory.BorderedExamples.chain_and_endsOccupied ⟨V, hV, hJ⟩ hne).1
  obtain ⟨X, _, _, Pm, Pp, E, u, w, n, hc, hn, hi⟩ :=
    Boundedness.exists_curve_of_curveCount_ne_zero hne
  have hr := indicator_mem_rigidDomains hc hn hV hJ hi
  obtain ⟨v, hv, h0, hj, hs⟩ := exists_domain_of_mem_rigidDomains hr
  have hi' := hr.2.2.2
  rw [hv] at hi'
  obtain ⟨B, hB, hBn⟩ := hn.2
  have hn' : fingerTorus.IsDomain u (domain v) := ⟨domain_eq_on_regions, B, hB, fun a ha => by
    rw [← hv, indicator_of_mem (mem_compl fun h => ha (Or.inl h))]
    exact hBn a ha⟩
  have hlen := (embeddedIndex_eq hc hn' hV hJ).symm.trans hi'
  rw [measures_domain.1, mul_div_cancel₀ _ two_ne_zero, List.length_map] at hlen
  set r := Strips.ramification fingerTorus Pm Pp w {a | a.re ∈ Ioo (0 : ℝ) 1}
  have hlen' : v 2 + r + l.length = 1 := by exact_mod_cast hlen
  have h2 := h0 2
  have hk : ∀ k, v = Pi.single k 1 → c = bottom k ∧ d = top k := by
    rintro k rfl
    revert hj
    have : ∀ k c d : Fin 3, (∀ e, jump (Pi.single k 1) e =
      (if e = c then 1 else 0) - if e = d then 1 else 0) → c = bottom k ∧ d = top k := by decide
    exact this k c d
  match l with
  | [] =>
    rcases (by simp only [List.length_nil] at hlen'; omega : v 2 = 0 ∨ v 2 = 1) with h | h
    · obtain rfl := eq_of_values (w := 0) (hs 1) (hs 2) h
      have h' := (embeddedIndex_domain 0 c d []).symm.trans hi'
      rw [show twiceIotaSequence ([] : List (Finset (Fin 4 × Fin 4))) = 0 from rfl] at h'
      fin_cases c <;> fin_cases d <;> simp at h'
    · obtain ⟨h, h'⟩ := hk 2 (eq_of_values (hs 1) (hs 2) h)
      exact Or.inl ⟨2, h, h', rfl⟩
  | [p] =>
    have hp : ∀ p : Fin 4 × Fin 4, p.1 < p.2 → (0 : ℤ) = sectorProfile [{p}] 3 →
      p = (0, 1) ∨ p = (1, 2) ∨ p = (0, 2) := by decide
    have h : v 2 = 0 := by simp only [List.length_singleton] at hlen'; omega
    rcases hp p (hlt p (by simp)) (hs 3) with rfl | rfl | rfl
    · obtain ⟨h, h'⟩ := hk 0 (eq_of_values (hs 1) (hs 2) h)
      exact Or.inl ⟨0, h, h', rfl⟩
    · obtain ⟨h, h'⟩ := hk 1 (eq_of_values (hs 1) (hs 2) h)
      exact Or.inl ⟨1, h, h', rfl⟩
    · obtain rfl := eq_of_values (w := ![1, 1, 0]) (hs 1) (hs 2) h
      have : ∀ c d : Fin 3, (∀ e, jump ![1, 1, 0] e =
        (if e = c then 1 else 0) - if e = d then 1 else 0) → c = 0 ∧ d = 2 := by decide
      exact Or.inr ⟨(this c d hj).1, (this c d hj).2, rfl⟩
  | _ :: _ :: _ =>
    simp only [List.length_cons] at hlen'
    omega

end BorderedFloer.FingerTorus
