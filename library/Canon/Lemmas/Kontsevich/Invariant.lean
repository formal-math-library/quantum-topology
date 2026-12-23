import Canon.Kontsevich.Invariant
import Canon.Lemmas.Jacobi.CodeDiagram.Isolated
import Canon.Lemmas.Jacobi.CodeDiagram.Crossed
import Canon.Lemmas.Jacobi.CodeDiagram.Mixed
import Canon.Lemmas.Kontsevich.FramedReduced
import Canon.Lemmas.Kontsevich.Link.Final
import Canon.Lemmas.Knot.MorsePosition

/-!
# The Kontsevich invariant of a link: existence, uniqueness and invariance

The class modulo the framing independence relation of a rational series of chord diagrams depends
only on the image of the series among unframed chord diagrams
(`Kontsevich.invariant.IsClassOf.eq_of_toReduced_eq`): the four-term relations hold among Jacobi
diagrams, a chord diagram with an isolated chord is, modulo the four-term relations, a diagram in
which the two feet of a chord are neighbours, and the relations among chord diagrams have rational
coefficients. The final framed Kontsevich integrals of the Morse links of an isotopy class, with
all framings, have the same image among unframed chord diagrams, the final Kontsevich integral,
and they are rational. Hence the Kontsevich invariant of every link is the class of each of them
(`Kontsevich.isClassOf_invariant`), and it is an invariant of links
(`Kontsevich.invariant_eq_of_isotopic`).
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open ChordDiagram Jacobi

variable {n : ℕ}

namespace invariant

/-- The classes of the diagrams in which an edge joins two univalent vertices that are neighbours
on a circle lie in the framing independence relation: they span it. -/
theorem of_mem_framingIndependence (D : ListedDiagram (Fin n)) (x : Fin n) (p q : D.L)
    (l : List D.L) (hl : (D.legs x).IsRotated (p :: q :: l))
    (hpq : D.graph.pair (Sum.inr p) = Sum.inr q) :
    SupportSpace.of ℚ _ D ∈ framingIndependence n :=
  Submodule.subset_span ⟨D, ⟨x, p, q, l, hl, hpq⟩, rfl⟩

/-- The diagram of a Gauss code in which the word of a circle begins with the same letter twice
has an isolated chord. -/
theorem hasIsolatedChord_ofCode {w : Fin n → List ℕ} (hw : IsCode w) {c : Fin n} {a : ℕ}
    {v : List ℕ} (hc : w c = a :: a :: v) : HasIsolatedChord (ListedDiagram.ofCode w hw) :=
  let ⟨p, q, l, hl, hpq⟩ := ListedDiagram.exists_isRotated_pair_ofCode hw hc
  ⟨c, p, q, l, hl, hpq⟩

/-- The class, among Jacobi diagrams, of a chord diagram with an isolated chord lies in the
framing independence relation: modulo the four-term relations the chord diagram is one in which
the two feet of a chord are neighbours. -/
theorem chordClass_mem_framingIndependence {D : OnCircles n} (hD : D.HasIsolatedChord) :
    SupportSpace.chordClass ℚ D ∈ framingIndependence n :=
  SupportSpace.chordClass_mem_of_hasIsolatedChord of_mem_framingIndependence hD

/-- A linear functional that vanishes on the classes of the diagrams in which an edge joins two
univalent vertices that are neighbours on a circle vanishes on the framing independence
relation. -/
theorem apply_eq_zero_of_mem {φ : (SupportSpace ℚ fun _ : Fin n => true) →ₗ[ℚ] ℚ}
    (hφ : ∀ (D : ListedDiagram (Fin n)) (x : Fin n) (p q : D.L) (l : List D.L),
      (D.legs x).IsRotated (p :: q :: l) → D.graph.pair (Sum.inr p) = Sum.inr q →
        φ (SupportSpace.of ℚ _ D) = 0)
    {a : SupportSpace ℚ fun _ : Fin n => true} (ha : a ∈ framingIndependence n) : φ a = 0 := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨D, ⟨x, p, q, l, hl, hpq⟩, rfl⟩ := ha
    exact hφ D x p q l hl hpq
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, ha, smul_zero]

/-- The functional that counts the diagrams without trivalent vertices all of whose chords join
two different circles vanishes on the framing independence relation. -/
theorem mixedIndicator_eq_zero_of_mem {a : SupportSpace ℚ fun _ : Fin n => true}
    (ha : a ∈ framingIndependence n) : SupportSpace.mixedIndicator ℚ _ a = 0 :=
  apply_eq_zero_of_mem
    (fun D _ _ _ _ hl hpq => SupportSpace.mixedIndicator_of_eq_zero ℚ _ D hl hpq) ha

/-- The class of the chord diagram with two crossing chords on one circle does not lie in the
framing independence relation: the Alexander–Conway weight system vanishes on the relation and
is one on this diagram. -/
theorem chordClass_crossed_not_mem :
    SupportSpace.chordClass ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide) : OnCircles 1)
      ∉ framingIndependence 1 := by
  obtain ⟨φ, hφ, h1⟩ := SupportSpace.exists_functional_crossed
  intro h
  rw [apply_eq_zero_of_mem hφ h] at h1
  exact zero_ne_one h1

/-- Two combinations of chord diagrams with rational coefficients that agree among unframed
chord diagrams over the complex numbers give the same class of Jacobi diagrams modulo the framing
independence relation. -/
theorem mkQ_sum_chordClass_eq {c c' : OnCircles n →₀ ℚ}
    (h : (c.sum fun D q => algebraMap ℚ ℂ q • ReducedSpace.of ℂ D)
      = c'.sum fun D q => algebraMap ℚ ℂ q • ReducedSpace.of ℂ D) :
    (framingIndependence n).mkQ (c.sum fun D q => q • SupportSpace.chordClass ℚ D)
      = (framingIndependence n).mkQ (c'.sum fun D q => q • SupportSpace.chordClass ℚ D) := by
  rw [← sub_eq_zero, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (SupportSpace.sum_chordClass_sub_mem of_mem_framingIndependence h)

/-- The class of a rational series of chord diagrams depends only on the image of the series among
unframed chord diagrams. -/
theorem IsClassOf.eq_of_toReduced_eq {y y' : Space.Completed ℂ n} {x x' : Completed n}
    (hx : IsClassOf y x) (hx' : IsClassOf y' x')
    (h : Space.Completed.toReduced ℂ n y = Space.Completed.toReduced ℂ n y') : x = x' := by
  apply Subtype.ext
  funext d
  obtain ⟨c, -, hc, hxd⟩ := hx d
  obtain ⟨c', -, hc', hxd'⟩ := hx' d
  rw [hxd, hxd']
  apply mkQ_sum_chordClass_eq
  have hd : Space.toReduced ℂ n (y d) = Space.toReduced ℂ n (y' d) := by
    rw [← Space.Completed.toReduced_apply, ← Space.Completed.toReduced_apply, h]
  rw [hc, hc', map_finsuppSum, map_finsuppSum] at hd
  simpa only [map_smul, Space.toReduced_of] using hd

/-- The terms of the class of a series of chord diagrams are read off the terms of the series
among unframed chord diagrams: if the term of degree `d` is there a combination of chord diagrams
with rational coefficients, the term of degree `d` of the class is the class of the same
combination of Jacobi diagrams. -/
theorem IsClassOf.apply_eq {y : Space.Completed ℂ n} {x : Completed n} (hx : IsClassOf y x)
    {d : ℕ} (c : OnCircles n →₀ ℚ)
    (hd : Space.toReduced ℂ n (y d) = c.sum fun D q => algebraMap ℚ ℂ q • ReducedSpace.of ℂ D) :
    (x : ℕ → _) d
      = (framingIndependence n).mkQ (c.sum fun D q => q • SupportSpace.chordClass ℚ D) := by
  obtain ⟨c', -, hc', hxd⟩ := hx d
  rw [hxd]
  apply mkQ_sum_chordClass_eq
  rw [← hd, hc', map_finsuppSum]
  simp only [map_smul, Space.toReduced_of]

/-- A series of chord diagrams has at most one class. -/
theorem IsClassOf.unique {y : Space.Completed ℂ n} {x x' : Completed n}
    (hx : IsClassOf y x) (hx' : IsClassOf y x') : x = x' :=
  hx.eq_of_toReduced_eq hx' rfl

end invariant

open invariant

/-- For every link there is a series that is the class of the final framed Kontsevich integral of
every Morse link isotopic to it, with every framing. -/
theorem exists_forall_isClassOf
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ x : invariant.Completed n,
      ∀ (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (w : Fin n → ℤ), L.IsotopicB L' → L'.IsMorse →
          invariant.IsClassOf (finalFramedIntegral L' w) x := by
  obtain ⟨L₀, h₀, hM₀⟩ := Knot.Link.exists_isotopic_isMorse L
  obtain ⟨x, hx⟩ := exists_isClassOf (isRational_finalFramedIntegral_of_isMorse L₀ hM₀ 0)
  refine ⟨x, fun L' w h' hM' => ?_⟩
  obtain ⟨x', hx'⟩ := exists_isClassOf (isRational_finalFramedIntegral_of_isMorse L' hM' w)
  have e : x' = x := hx'.eq_of_toReduced_eq hx (by
    rw [toReduced_finalFramedIntegral_of_isMorse L' hM' w,
      toReduced_finalFramedIntegral_of_isMorse L₀ hM₀ 0,
      ← LinkInvariance.finalIntegral_eq_of_isotopic h', LinkInvariance.finalIntegral_eq_of_isotopic h₀])
  exact e ▸ hx'

/-- **The Kontsevich invariant is the class of the framed invariant.** For every Morse link `L'`
isotopic to `L` and every framing `w`, the Kontsevich invariant of `L` is the class modulo the
framing independence relation of the final framed Kontsevich integral of `L'` with the framing
`w`. -/
theorem isClassOf_invariant
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') (hL' : L'.IsMorse) (w : Fin n → ℤ) :
    invariant.IsClassOf (finalFramedIntegral L' w) (invariant L) := by
  obtain ⟨x, hx⟩ := exists_forall_isClassOf L
  have h0 : invariant.IsClassOf (finalFramedIntegral (invariant.morsePosition L).1 0)
      (invariant L) := (invariant.classOf _ _).2
  have e : invariant L = x :=
    h0.unique (hx _ 0 (invariant.morsePosition L).2.1 (invariant.morsePosition L).2.2)
  exact e ▸ hx L' w h hL'

/-- The Kontsevich invariant of a link is the only series that is the class of the final framed
Kontsevich integral of a Morse link isotopic to it, with any one framing. -/
theorem invariant_eq_of_isClassOf
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') (hL' : L'.IsMorse) (w : Fin n → ℤ) {x : invariant.Completed n}
    (hx : invariant.IsClassOf (finalFramedIntegral L' w) x) : invariant L = x :=
  (isClassOf_invariant h hL' w).unique hx

/-- The Kontsevich invariant takes the same value on isotopic links. -/
theorem invariant_eq_of_isotopic
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') : invariant L = invariant L' := by
  obtain ⟨L₀, h₀, hM₀⟩ := Knot.Link.exists_isotopic_isMorse L'
  exact invariant_eq_of_isClassOf (h.trans h₀) hM₀ 0 (isClassOf_invariant h₀ hM₀ 0)

/-- The Kontsevich invariant and the final Kontsevich integral: in every degree, some rational
combination of chord diagrams gives the term of the final Kontsevich integral of the link, among
unframed chord diagrams with complex coefficients, and the term of the Kontsevich invariant, among
Jacobi diagrams modulo the framing independence relation. -/
theorem exists_finalIntegral_eq_and_invariant_eq
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (d : ℕ) :
    ∃ c : OnCircles n →₀ ℚ, (∀ D ∈ c.support, D.order = d) ∧
      (finalIntegral L d : ReducedSpace ℂ n)
        = (c.sum fun D q => algebraMap ℚ ℂ q • ReducedSpace.of ℂ D) ∧
      (invariant L : ℕ → _) d = (invariant.framingIndependence n).mkQ
        (c.sum fun D q => q • SupportSpace.chordClass ℚ D) := by
  obtain ⟨L₀, h₀, hM₀⟩ := Knot.Link.exists_isotopic_isMorse L
  obtain ⟨c, hc, hy, hx⟩ := isClassOf_invariant h₀ hM₀ 0 d
  refine ⟨c, hc, ?_, hx⟩
  rw [LinkInvariance.finalIntegral_eq_of_isotopic h₀, ← toReduced_finalFramedIntegral_of_isMorse L₀ hM₀ 0,
    Space.Completed.toReduced_apply, hy, map_finsuppSum]
  simp only [map_smul, Space.toReduced_of]

end Kontsevich

end
