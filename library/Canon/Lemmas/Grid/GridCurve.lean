/-
Curves in grid position for a planar grid diagram: they are embedded, unique up to isotopy, and
exist for every diagram.
-/
import Canon.Grid.Link
import Canon.Lemmas.Grid.NearGrid
import Canon.Lemmas.Knot.Sphere

/-!
# Curves in grid position

Consequences of `Grid.Diagram.IsGridCurve`, in two parts.

* Corners, injectivity and uniqueness.  A curve in grid position passes through the centres of
  the decorated squares, at height zero if it is continuous; so a continuous curve in grid
  position is near grid position in the sense of `Grid.Diagram.IsNearGridCurve`.  Hence
  continuous periodic curves in grid position, one on each of several components, are injective
  modulo the period and pairwise disjoint, and two links in grid position through the same
  columns are isotopic, both being isotopic to the standard link.
* Existence.  The standard curves of `Canon.Lemmas.Grid.StandardCurve`, one through each
  component, form a link in grid position; hence every grid diagram presents a link of the
  3-sphere, unique up to isotopy.

## Main results

* `Grid.Diagram.IsGridCurve.apply_even`, `Grid.Diagram.IsGridCurve.apply_odd`,
  `Grid.Diagram.IsGridCurve.apply_two_even`, `Grid.Diagram.IsGridCurve.apply_two_odd`: the
  corners of a curve in grid position.
* `Grid.Diagram.IsGridCurve.isNearGridCurve`: a continuous curve in grid position is near grid
  position.
* `Grid.Diagram.injective_of_isGridCurve`: curves in grid position are embedded and disjoint.
* `Grid.Diagram.isotopic_of_isGridCurve`: two links in grid position for the same grid diagram,
  through the same columns, are isotopic.
* `Grid.Diagram.isGridCurve_gridCurve`, `Grid.Diagram.isGridCurve_gridLink`: the standard link is
  in grid position.
* `Grid.Diagram.exists_presentsAt`, `Grid.Diagram.exists_link_presents`: every grid diagram
  presents a link.
* `Grid.Diagram.PresentsAt.isotopic`: two links with the same grid presentation, their components
  running through the same marked columns, are isotopic.
-/

open scoped Manifold ContDiff

namespace Grid

namespace Diagram

/-! ### Corners, injectivity and uniqueness -/

section Corners

variable {n l : ℕ} {G : Diagram n} {i : Fin n} {c : ℝ → EuclideanSpace ℝ (Fin 3)}

namespace IsGridCurve

/-- At the even multiples of the length of a part, a curve in grid position is above or below the
centre of a square decorated with an `X`. -/
theorem apply_even (h : G.IsGridCurve i c) (q : ℤ) :
    c (2 * q * (Real.pi / Function.minimalPeriod G.next i)) 0 =
        ((G.next ^ q) i : ℕ) + 1 / 2 ∧
      c (2 * q * (Real.pi / Function.minimalPeriod G.next i)) 1 =
        (G.X ((G.next ^ q) i) : ℕ) + 1 / 2 := by
  have he := partLength_pos G i
  set e := Real.pi / (Function.minimalPeriod G.next i : ℝ) with hedef
  refine ⟨(h q).1 _ ⟨le_rfl, by nlinarith⟩, ?_⟩
  have h3 := (h (q - 1)).2.2.1 (2 * q * e) ⟨by push_cast; nlinarith, by push_cast; nlinarith⟩
  rw [h3, X_zpow]

/-- At the odd multiples of the length of a part, a curve in grid position is above or below the
centre of a square decorated with an `O`. -/
theorem apply_odd (h : G.IsGridCurve i c) (q : ℤ) :
    c ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i)) 0 =
        ((G.next ^ q) i : ℕ) + 1 / 2 ∧
      c ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i)) 1 =
        (G.O ((G.next ^ q) i) : ℕ) + 1 / 2 := by
  have he := partLength_pos G i
  set e := Real.pi / (Function.minimalPeriod G.next i : ℝ) with hedef
  exact ⟨(h q).1 _ ⟨by nlinarith, le_rfl⟩, (h q).2.2.1 _ ⟨le_rfl, by nlinarith⟩⟩

/-- The height of a continuous curve in grid position vanishes at the even multiples of the length
of a part: the curve passes through the centre of a square decorated with an `X`. -/
theorem apply_two_even (h : G.IsGridCurve i c) (hc : Continuous c) (q : ℤ) :
    c (2 * q * (Real.pi / Function.minimalPeriod G.next i)) 2 = 0 := by
  have he := partLength_pos G i
  set e := Real.pi / (Function.minimalPeriod G.next i : ℝ) with hedef
  have hz : Continuous fun t => c t 2 := continuous_coord hc 2
  apply le_antisymm
  · have h1 := nonpos_of_neg_on_Ioo hz (a := (2 * ((q - 1 : ℤ) : ℝ) + 1) * e)
      (b := (2 * ((q - 1 : ℤ) : ℝ) + 2) * e) (by nlinarith)
      (fun t ht => ((h (q - 1)).2.2.2 t ht).2)
    exact h1 _ ⟨by push_cast; nlinarith, by push_cast; nlinarith⟩
  · have h1 := nonneg_of_pos_on_Ioo hz (a := 2 * q * e) (b := (2 * q + 1) * e) (by nlinarith)
      (fun t ht => ((h q).2.1 t ht).2)
    exact h1 _ ⟨le_rfl, by nlinarith⟩

/-- The height of a continuous curve in grid position vanishes at the odd multiples of the length
of a part: the curve passes through the centre of a square decorated with an `O`. -/
theorem apply_two_odd (h : G.IsGridCurve i c) (hc : Continuous c) (q : ℤ) :
    c ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i)) 2 = 0 := by
  have he := partLength_pos G i
  set e := Real.pi / (Function.minimalPeriod G.next i : ℝ) with hedef
  have hz : Continuous fun t => c t 2 := continuous_coord hc 2
  apply le_antisymm
  · have h1 := nonpos_of_neg_on_Ioo hz (a := (2 * q + 1) * e) (b := (2 * q + 2) * e)
      (by nlinarith) (fun t ht => ((h q).2.2.2 t ht).2)
    exact h1 _ ⟨le_rfl, by nlinarith⟩
  · have h1 := nonneg_of_pos_on_Ioo hz (a := 2 * q * e) (b := (2 * q + 1) * e) (by nlinarith)
      (fun t ht => ((h q).2.1 t ht).2)
    exact h1 _ ⟨by nlinarith, le_rfl⟩

/-- **A continuous curve in grid position is near grid position**, in the sense of
`Grid.Diagram.IsNearGridCurve`: it passes through the centres of the decorated squares, and it
lies on the vertical and horizontal lines near which a curve near grid position has to stay. -/
theorem isNearGridCurve (h : G.IsGridCurve i c) (hc : Continuous c) : G.IsNearGridCurve i c := by
  intro q
  refine ⟨⟨(h.apply_even q).1, (h.apply_even q).2, h.apply_two_even hc q⟩,
    ⟨(h.apply_odd q).1, (h.apply_odd q).2, h.apply_two_odd hc q⟩, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨h1, h2⟩ := (h q).2.1 s hs
    refine ⟨?_, h1, h2⟩
    rw [(h q).1 s ⟨hs.1.le, hs.2.le⟩, sub_self, abs_zero]
    norm_num
  · obtain ⟨h1, h2⟩ := (h q).2.2.2 s hs
    refine ⟨?_, h1, h2⟩
    rw [(h q).2.2.1 s ⟨hs.1.le, hs.2.le⟩, sub_self, abs_zero]
    norm_num

end IsGridCurve

variable {start : Fin l → Fin n} {γ : Fin l → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- **Curves in grid position are embedded.**  Continuous `2π`-periodic curves in grid position
for a grid diagram, through columns on different components, take the same value at two parameters
only if these lie on the same curve and differ by a multiple of `2π`. -/
theorem injective_of_isGridCurve (hstart : Function.Injective (G.comp ∘ start))
    (h : ∀ k, G.IsGridCurve (start k) (γ k)) (hc : ∀ k, Continuous (γ k))
    (hper : ∀ k, Function.Periodic (γ k) (2 * Real.pi)) {k k' : Fin l} {s s' : ℝ}
    (hss : γ k s = γ k' s') : k = k' ∧ ∃ j : ℤ, s - s' = j * (2 * Real.pi) :=
  injective_of_isNearGridCurve hstart (fun k => (h k).isNearGridCurve (hc k)) hc hper hss

/-- **The link in grid position is unique up to isotopy.**  Two links in grid position for the
same grid diagram, with their components through the same columns on different components of the
diagram, are isotopic: both are isotopic to the standard link of the diagram, by segments of
links near grid position. -/
theorem isotopic_of_isGridCurve
    {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l}
    (hstart : Function.Injective (G.comp ∘ start)) (h : ∀ k, G.IsGridCurve (start k) (L k))
    (h' : ∀ k, G.IsGridCurve (start k) (L' k)) : L.IsotopicB L' :=
  (isotopic_gridLink_of_isNearGridCurve hstart fun k =>
    (h k).isNearGridCurve (L.contDiff k).continuous).trans
    (isotopic_gridLink_of_isNearGridCurve hstart fun k =>
      (h' k).isNearGridCurve (L'.contDiff k).continuous).symm

end Corners

/-! ### Existence, and the links presented by a grid diagram -/

section Existence

variable {n l : ℕ}

/-- The standard curve through the component of a column is in grid position. -/
theorem isGridCurve_gridCurve (G : Diagram n) (i : Fin n) : G.IsGridCurve i (G.gridCurve i) :=
  fun q => ⟨fun _ hs => gridCurve_apply_zero G i q hs,
    fun _ hs => ⟨gridCurve_deriv_one_pos G i q hs, gridCurve_apply_two_pos G i q hs⟩,
    fun _ hs => gridCurve_apply_one G i q hs,
    fun _ hs => ⟨gridCurve_deriv_zero_pos G i q hs, gridCurve_apply_two_neg G i q hs⟩⟩

/-- The components of the standard link are in grid position. -/
theorem isGridCurve_gridLink (G : Diagram n) (start : Fin l → Fin n)
    (hstart : Function.Injective (G.comp ∘ start)) (k : Fin l) :
    G.IsGridCurve (start k) (G.gridLink start hstart k) :=
  isGridCurve_gridCurve G (start k)

/-- A link of `ℝ³` in grid position for `G`, seen in the 3-sphere, has the grid presentation
`G`. -/
theorem presentsAt_toSphere {G : Diagram n} {start : Fin l → Fin n}
    (hstart : Function.Bijective (G.comp ∘ start))
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l}
    (h : ∀ k, G.IsGridCurve (start k) (L k)) : G.PresentsAt start L.toSphere :=
  ⟨L, ⟨hstart, h⟩, Knot.Link.IsotopicB.refl _⟩

/-- **Every planar grid diagram presents a link**, for every choice of one column on each of
its components. -/
theorem exists_presentsAt (G : Diagram n) {start : Fin l → Fin n}
    (hstart : Function.Bijective (G.comp ∘ start)) :
    ∃ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l,
      G.PresentsAt start K :=
  ⟨_, presentsAt_toSphere hstart (isGridCurve_gridLink G start hstart.1)⟩

/-- A link has a grid presentation if and only if it has one for some choice of the columns
through which its components run. -/
theorem presents_iff_exists_presentsAt {G : Diagram n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} :
    G.Presents K ↔ ∃ start : Fin l → Fin n, G.PresentsAt start K :=
  Iff.rfl

/-- A grid presentation with marked columns is a grid presentation. -/
theorem PresentsAt.presents {G : Diagram n} {start : Fin l → Fin n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.PresentsAt start K) : G.Presents K :=
  presents_iff_exists_presentsAt.2 ⟨start, h⟩

/-- **Every planar grid diagram presents a link**, with as many components as the diagram. -/
theorem exists_link_presents (G : Diagram n) :
    ∃ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Fintype.card G.Component), G.Presents K := by
  obtain ⟨start, hstart⟩ := G.exists_start
  obtain ⟨K, hK⟩ := G.exists_presentsAt hstart
  exact ⟨K, hK.presents⟩

/-- **The link presented by a grid diagram is unique up to isotopy**: two links with the same
grid presentation, their components running through the same columns, are isotopic. -/
theorem PresentsAt.isotopic {G : Diagram n} {start : Fin l → Fin n}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.PresentsAt start K) (h' : G.PresentsAt start K') : K.IsotopicB K' := by
  obtain ⟨L, ⟨hstart, hL⟩, hLK⟩ := h
  obtain ⟨L', ⟨-, hL'⟩, hLK'⟩ := h'
  exact hLK.symm.trans ((isotopic_of_isGridCurve hstart.1 hL hL').toSphere.trans hLK')

/-- A link isotopic to a link with a grid presentation has the same grid presentation, its
components running through the same columns. -/
theorem PresentsAt.of_isotopic {G : Diagram n} {start : Fin l → Fin n}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.PresentsAt start K) (hK : K.IsotopicB K') : G.PresentsAt start K' := by
  obtain ⟨L, hL, hLK⟩ := h
  exact ⟨L, hL, hLK.trans hK⟩

/-- A link isotopic to a link with a grid presentation has the same grid presentation. -/
theorem Presents.of_isotopic {G : Diagram n}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.Presents K) (hK : K.IsotopicB K') : G.Presents K' := by
  obtain ⟨start, h⟩ := presents_iff_exists_presentsAt.1 h
  exact (h.of_isotopic hK).presents

/-- The marked columns of a grid presentation lie on different components of the diagram, one on
each. -/
theorem PresentsAt.bijective {G : Diagram n} {start : Fin l → Fin n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.PresentsAt start K) : Function.Bijective (G.comp ∘ start) := by
  obtain ⟨L, ⟨hstart, -⟩, -⟩ := h
  exact hstart

/-- A link with a grid presentation has as many components as the diagram. -/
theorem Presents.card_eq {G : Diagram n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.Presents K) : Fintype.card G.Component = l := by
  obtain ⟨start, h⟩ := presents_iff_exists_presentsAt.1 h
  rw [← Fintype.card_of_bijective h.bijective, Fintype.card_fin]

/-- A link with a grid presentation is isotopic to the standard link of the diagram through the
marked columns. -/
theorem PresentsAt.isotopic_gridLink {G : Diagram n} {start : Fin l → Fin n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.PresentsAt start K) : (G.gridLink start h.bijective.1).toSphere.IsotopicB K := by
  obtain ⟨L, ⟨hstart, hL⟩, hLK⟩ := h
  exact (isotopic_of_isGridCurve hstart.1 (isGridCurve_gridLink G start hstart.1)
    hL).toSphere.trans hLK

/-- A grid diagram presents exactly the links isotopic to its standard link through the marked
columns. -/
theorem presentsAt_iff_isotopic_gridLink {G : Diagram n} {start : Fin l → Fin n}
    (hstart : Function.Bijective (G.comp ∘ start))
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} :
    G.PresentsAt start K ↔ (G.gridLink start hstart.1).toSphere.IsotopicB K :=
  ⟨fun h => h.isotopic_gridLink, fun h =>
    (presentsAt_toSphere hstart (isGridCurve_gridLink G start hstart.1)).of_isotopic h⟩

/-- Two links presented by the same grid diagram, the marked columns of the two presentations
lying on the same components, are isotopic: only the component of a marked column matters. -/
theorem PresentsAt.isotopic_of_comp_eq {G : Diagram n} {start start' : Fin l → Fin n}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.PresentsAt start K) (h' : G.PresentsAt start' K')
    (hc : ∀ k, G.comp (start k) = G.comp (start' k)) : K.IsotopicB K' :=
  h.isotopic_gridLink.symm.trans
    ((isotopic_gridLink_of_comp_eq G h.bijective.1 h'.bijective.1 hc).toSphere.trans
      h'.isotopic_gridLink)

/-- Renumbering the components of a link with a grid presentation renumbers the marked
columns. -/
theorem PresentsAt.reindex {G : Diagram n} {start : Fin l → Fin n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.PresentsAt start K) (σ : Equiv.Perm (Fin l)) :
    G.PresentsAt (start ∘ σ) (K.reindex σ) := by
  obtain ⟨L, ⟨hstart, hL⟩, hLK⟩ := h
  exact ⟨L.reindex σ, ⟨hstart.comp σ.bijective, fun k => hL (σ k)⟩, hLK.reindex σ⟩

/-- **The oriented link presented by a grid diagram is unique**: two links with a grid
presentation given by the same diagram are equivalent as oriented links, that is, isotopic after
a renumbering of the components. -/
theorem Presents.equivalent {G : Diagram n}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.Presents K) (h' : G.Presents K') : K.Equivalent K' := by
  obtain ⟨start, h⟩ := presents_iff_exists_presentsAt.1 h
  obtain ⟨start', h'⟩ := presents_iff_exists_presentsAt.1 h'
  refine ⟨(Equiv.ofBijective _ h'.bijective).trans (Equiv.ofBijective _ h.bijective).symm,
    (h.reindex _).isotopic_of_comp_eq h' fun k => ?_⟩
  exact (Equiv.ofBijective _ h.bijective).apply_symm_apply _

/-- A link equivalent, as an oriented link, to a link with a grid presentation has the same grid
presentation. -/
theorem Presents.of_equivalent {G : Diagram n}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.Presents K) (hK : K.Equivalent K') : G.Presents K' := by
  obtain ⟨start, h⟩ := presents_iff_exists_presentsAt.1 h
  obtain ⟨σ, hσ⟩ := hK
  exact ((h.reindex σ).of_isotopic hσ).presents

/-- **The knot presented by a grid diagram is unique up to isotopy.** -/
theorem Presents.isotopic {G : Diagram n}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : G.Presents K) (h' : G.Presents K') : K.IsotopicB K' := by
  obtain ⟨σ, hσ⟩ := h.equivalent h'
  rwa [Subsingleton.elim σ 1, Knot.Link.reindex_one] at hσ

end Existence

end Diagram

end Grid
