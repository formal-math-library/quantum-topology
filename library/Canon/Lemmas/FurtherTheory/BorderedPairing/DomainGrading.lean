/-
The grading of the domains of a bordered diagram, and the index of the curves.
-/
import Canon.Lemmas.BorderedFloer.CountModule.CurveClasses
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.EndSum
import Canon.Lemmas.FurtherTheory.BorderedPairing.GradingGroup

/-!
# The grading of domains

A domain from `x` to `y` has a grading in the large grading group: minus its Euler measure and its
multiplicities at `x` and `y`, and its boundary at the puncture.  If the chords of a sequence add up
to this boundary, the grading of the domain is the product of those of the sets of chords, up to the
embedded index and the number of sets.  So the gradings multiply when two curves follow one another.

## Main definitions

* `BorderedFloer.domainGrading`: the grading of a domain.

## Main results

* `BorderedFloer.domainGrading_eq`: the index from the gradings.
* `BorderedFloer.domainGrading_mul_reversed`: the same for single chords, reversed.
* `BorderedFloer.domainGrading_of_mem_curves`: the grading of the domain of a curve.
* `BorderedFloer.domainGrading_add`: the grading of a two-story building.
-/

open scoped Manifold Topology
open Set HeegaardFloer

noncomputable section

namespace BorderedFloer

open AnalyticBorderedDiagram LargeGrading

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {x y w : H.Generator}
  {n n' : H.Surface → ℤ} {ρs σs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

variable (x y n) in
/-- The grading of the domain `n` from `x` to `y`. -/
def domainGrading : LargeGrading (4 * k) :=
  ⟨-H.eulerMeasure n - (∑ᶠ a ∈ x.1, FloerAnalysis.pointMeasureAt (fun _ : Fin 1 => H.alphaSet)
      (fun _ : Fin 1 => H.betaSet) n a) -
    ∑ᶠ a ∈ y.1, FloerAnalysis.pointMeasureAt (fun _ : Fin 1 => H.alphaSet)
      (fun _ : Fin 1 => H.betaSet) n a, fun j => n (H.sectorPoint j)⟩

/-- **The index from the gradings.**  If the chords go up and add up to the boundary of the domain
at the puncture, the gradings of the domain and of the chords differ by the index, less the number
of sets of chords, in the Maslov component. -/
theorem domainGrading_eq (hup : ∀ ρ ∈ ρs, ∀ c ∈ ρ, c.1 < c.2)
    (hn : ∀ j, n (H.sectorPoint j) = (ρs.map ofChords).prod.interval j) :
    domainGrading x y n =
      ⟨ρs.length - H.embeddedIndex x y n ρs, 0⟩ * (ρs.map ofChords).prod := by
  refine LargeGrading.ext ?_ (funext fun j => by simp [domainGrading, hn])
  rw [maslov_mul, linking_zero_left, prod_ofChords hup, domainGrading, embeddedIndex]
  ring

/-- The chords of a sequence cancel with the reversed chords in reverse order, up to one for each
chord in the Maslov component. -/
theorem prod_mul_prod_reversed {m : ℕ} {cs : List (Fin m × Fin m)} (hup : ∀ c ∈ cs, c.1 < c.2) :
    (cs.map fun c => ofChords {c}).prod *
        (cs.reverse.map fun c => (⟨-1 / 2, -chordInterval c⟩ : LargeGrading m)).prod =
      ⟨-cs.length, 0⟩ := by
  induction cs with
  | nil => exact LargeGrading.ext (by simp) (by simp)
  | cons c l ih =>
    have hc := hup c List.mem_cons_self
    have h0 : linking (chordInterval c) (-chordInterval c) = 0 := by
      have h := linking_ofChords (ρ := {c}) (σ := {c}) (by simpa using hc) (by simpa using hc)
      have hneg := linking_add_right (chordInterval c) (chordInterval c) (-chordInterval c)
      simp only [ofChords, Finset.sum_singleton, twiceLink] at h
      rw [add_neg_cancel, linking_zero_right, h] at hneg
      have : twiceMultiplicity c c.2 - twiceMultiplicity c c.1 = 0 := by
        simp [twiceMultiplicity]
      rw [this] at hneg
      simpa using hneg.symm
    have hι : (ofChords {c}).maslov = -1 / 2 := by
      simp [ofChords, twiceIota, twiceMultiplicity]
    rw [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.prod_append,
      mul_assoc, ← mul_assoc (l.map _).prod, ih fun d hd => hup d (List.mem_cons_of_mem _ hd)]
    refine LargeGrading.ext ?_ ?_
    · have hi : (ofChords {c}).interval = chordInterval c := by simp [ofChords]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, maslov_mul,
        interval_mul, linking_zero_left, zero_add, hi, h0, hι, List.length_cons]
      push_cast
      ring
    · simp [ofChords]

/-- **The index from the reversed chords.**  For a sequence of single chords that add up to the
boundary of the domain, the product of the grading of the domain with those of the reversed chords
is minus the index. -/
theorem domainGrading_mul_reversed {cs : List (Fin (4 * k) × Fin (4 * k))}
    (hup : ∀ c ∈ cs, c.1 < c.2)
    (hn : ∀ j, n (H.sectorPoint j) = (cs.map fun c => ofChords {c}).prod.interval j) :
    domainGrading x y n *
        (cs.reverse.map fun c => (⟨-1 / 2, -chordInterval c⟩ : LargeGrading (4 * k))).prod =
      ⟨-H.embeddedIndex x y n (cs.map fun c => {c}), 0⟩ := by
  have hmap : (cs.map fun c => ({c} : Finset _)).map ofChords = cs.map fun c => ofChords {c} :=
    List.map_map ..
  have hup' : ∀ ρ ∈ cs.map fun c => ({c} : Finset _), ∀ c ∈ ρ, c.1 < c.2 := by
    rintro ρ hρ c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hρ
    exact Finset.mem_singleton.1 hc ▸ hup d hd
  rw [domainGrading_eq hup' fun j => by rw [hn, hmap], hmap, mul_assoc, prod_mul_prod_reversed hup]
  exact LargeGrading.ext (by simp; ring) (by simp)

/-- The boundary of the domain of a curve at the puncture is the sum of its chords. -/
theorem sectorPoint_of_mem_curves {J : H.StructureFamily} {V : Set H.Surface}
    (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {C : Set (H.Surface × ℂ)} (hC : C ∈ H.curves J x y n ρs) :
    (∀ ρ ∈ ρs, ∀ c ∈ ρ, c.1 < c.2) ∧
      ∀ j, n (H.sectorPoint j) = (ρs.map ofChords).prod.interval j := by
  obtain ⟨X, _, _, Pm, Pp, E, u, v, hc, hn, -⟩ := hC
  have hup : ∀ ρ ∈ ρs, ∀ c ∈ ρ, c.1 < c.2 := by
    intro ρ hρ c hcρ
    obtain ⟨t, lab, -, hlab, hlab'⟩ := hc.chords
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hρ
    obtain ⟨q, -, hq⟩ := hlab.surjOn (show ((⟨i, hi⟩ : Fin ρs.length), c) ∈ _ from hcρ)
    simpa [hq] using (hlab' q).2.1
  refine ⟨hup, fun j => ?_⟩
  rw [Strips.Adjunction.domain_sectorPoint (Strips.isSimpleCurve_of_isCurve hc) hV
    (fun s hs a ha z => (hJ.2 s hs).2 a ha z) hn, prod_ofChords hup]
  simp only
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_apply]
  rfl

/-- The grading of the domain of a curve. -/
theorem domainGrading_of_mem_curves {J : H.StructureFamily} {V : Set H.Surface}
    (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {C : Set (H.Surface × ℂ)} (hC : C ∈ H.curves J x y n ρs) :
    domainGrading x y n =
      ⟨ρs.length - H.embeddedIndex x y n ρs, 0⟩ * (ρs.map ofChords).prod :=
  let h := sectorPoint_of_mem_curves hV hJ hC
  domainGrading_eq h.1 h.2

/-- **The gradings of two stories.**  If a curve from `x` to `w` is followed by one from `w` to `y`,
the grading of the sum of their domains is the product of the two gradings. -/
theorem domainGrading_add {J : H.StructureFamily} {V : Set H.Surface}
    (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {C C' : Set (H.Surface × ℂ)} (hC : C ∈ H.curves J x w n ρs) (hC' : C' ∈ H.curves J w y n' σs) :
    domainGrading x y (n + n') = domainGrading x w n * domainGrading w y n' := by
  have h := sectorPoint_of_mem_curves hV hJ hC
  have h' := sectorPoint_of_mem_curves hV hJ hC'
  rw [domainGrading_eq (ρs := ρs ++ σs) (by grind) fun j => by
      simp [h.2, h'.2], domainGrading_eq h.1 h.2, domainGrading_eq h'.1 h'.2,
    embeddedIndex_add hV hJ hC hC']
  refine LargeGrading.ext ?_ ?_
  · simp [linking_add_right]
    ring
  · simp

end BorderedFloer
