/-
Colourings and functions on the plane.
-/
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.DiscMarks
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.RowColours

/-!
# Colourings and functions on the plane

The colourings of a list of slices are the functions on the plane that are locally constant on the
regions of its drawing and along its strings.

## Main definitions

* `FurtherNotions.PlanarIsotopy.IsPlaneColouring`: such a function with given values at the vertices and
  far up.

## Main results

* `FurtherNotions.PlanarIsotopy.IsPlaneColouring.exists_colouring`: the colouring of the list of slices.
* `FurtherNotions.PlanarIsotopy.exists_isPlaneColouring`: the function of a colouring.
-/

open Set Filter Topology ShadedPlanar

noncomputable section

namespace FurtherNotions.PlanarIsotopy

/-! ### Colourings from functions on the plane

Let a function on the plane be locally constant on the regions of a drawing and along its strings.
Its values on the gaps and strands of the rows colour the list of slices of the drawing. -/

section Strata

variable {ι : Type} {K : Type*} {X : ι → Colour} {v : ι → ℂ} {w : List (Slice ι)} {S : Set ℂ}
  {I : Set ι} {d e : ι → ℕ → K} {c : ℕ → Prop → K} {h : ℂ → K}

/-- The function `h` is locally constant on the complement of `S` and on `S`, away from the vertices
of the discs in `I`. It has the value `d i m` at the interval `m` and the value `e i m` at the
marked point `m` of the disc `i`. Far up it has the value `c t False` on the gap and the value
`c t True` on the strand with `t` strands on the left. -/
structure IsPlaneColouring (X : ι → Colour) (v : ι → ℂ) (I : Set ι) (S : Set ℂ) (d e : ι → ℕ → K)
    (c : ℕ → Prop → K) (h : ℂ → K) : Prop where
  eventually_eq : ∀ q, (∀ i ∈ I, v i ≠ q) → ∀ᶠ q' in 𝓝 q, (q' ∈ S ↔ q ∈ S) → h q' = h q
  below : ∀ i ∈ I, ∀ᶠ u : ℝ in 𝓝[>] 0, h (v i - u * Complex.I) = d i 0
  gap : ∀ i ∈ I, ∀ m < 2 * (X i).2, ∀ᶠ u : ℝ in 𝓝[>] 0,
    h (v i + u * gapDir (2 * (X i).2) m) = d i m
  mark : ∀ i ∈ I, ∀ m < 2 * (X i).2, ∀ᶠ u : ℝ in 𝓝[>] 0,
    h (v i + u * markDir (2 * (X i).2) m) = e i m
  top : ∀ᶠ y in atTop, ∀ a : ℝ, h ⟨a, y⟩ = c (leftCount S ⟨a, y⟩) ((⟨a, y⟩ : ℂ) ∈ S)

/-- The legs of an event downwards. -/
theorem IsEvent.hasLegs_below {g : Slice ι} {q : ℂ} (hq : IsEvent X v S g q) :
    ∃ x, HasLegs S q (𝓝[<] q.im) g.inp x := by
  obtain ⟨hqS, -, hq⟩ := hq
  cases g with
  | min p => exact ⟨fun _ _ => 0, IsMinAt.hasLegs_below hqS hq _⟩
  | max p => exact IsMaxAt.hasLegs_below hqS hq
  | disc p i => exact ⟨fun _ _ => 0, hq.2.hasLegs_below _⟩

/-- The legs of an event upwards. -/
theorem IsEvent.hasLegs_above {g : Slice ι} {q : ℂ} (hq : IsEvent X v S g q) :
    ∃ x, HasLegs S q (𝓝[>] q.im) (g.out X) x := by
  obtain ⟨hqS, -, hq⟩ := hq
  cases g with
  | min p => exact IsMinAt.hasLegs_above hqS hq
  | max p => exact ⟨fun _ _ => 0, IsMaxAt.hasLegs_above hqS hq _⟩
  | disc p i => exact ⟨_, hq.2.hasLegs_above⟩

namespace HasEvents

variable {z : ℕ → ℂ} (hz : HasEvents X v w S z)
include hz

/-- Different events have different heights. -/
theorem eq_of_im_eq {i j : ℕ} (hi : i < w.length) (hj : j < w.length) (hij : (z i).im = (z j).im) :
    i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (hz.im_lt i j h hj).ne
  · exact h
  · exact absurd hij (hz.im_lt j i h hi).ne'

/-- The vertices are events. -/
theorem exists_vertex {i : ι} (hi : i ∈ discs w) : ∃ k, ∃ hk : k < w.length, v i = z k ∧
    ∃ p, w[k] = Slice.disc p i := by
  obtain ⟨g, hg, hgi⟩ := List.mem_filterMap.1 hi
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
  have h1 := hz.event k hk
  refine ⟨k, hk, ?_⟩
  generalize w[k] = g at *
  cases g with
  | min p => exact absurd hgi (by simp [Slice.name?])
  | max p => exact absurd hgi (by simp [Slice.name?])
  | disc p j =>
    obtain rfl : j = i := by simpa [Slice.name?] using hgi
    exact ⟨h1.2.2.1, p, rfl⟩

/-- The other points at the height of an event are regular. -/
theorem regular_row {k : ℕ} (hk : k < w.length) :
    ∀ a ∈ row S (z k).im, a ≠ (z k).re → IsRegularAt S ⟨a, (z k).im⟩ := by
  intro a ha hak
  refine hz.regular _ ha fun j hj h1 => hak ?_
  have h2 : j = k := hz.eq_of_im_eq hj hk (congrArg Complex.im h1).symm
  rw [← h2, ← h1]

end HasEvents

/-- For every height `y` the function `C y` gives the values of `h` on the gaps and points of the
row at this height, followed by the colours `b`. -/
structure IsRowColours (S : Set ℂ) (h : ℂ → K) (b : ℕ → Prop → K) (C : ℝ → ℕ → Prop → K) :
    Prop where
  eq : ∀ y a : ℝ, C y (leftCount S ⟨a, y⟩) ((⟨a, y⟩ : ℂ) ∈ S) = h ⟨a, y⟩
  strand : ∀ y j, C y ((row S y).ncard + j) True = b j True
  gap : ∀ y j, C y ((row S y).ncard + j + 1) False = b (j + 1) False

/-- The function `c₀` gives the values of `h` at the row of the point `q`, when `q` counts `m`
times, followed by the colours `b`. -/
structure IsSide (S : Set ℂ) (h : ℂ → K) (b : ℕ → Prop → K) (q : ℂ) (m : ℕ) (c₀ : ℕ → Prop → K) :
    Prop where
  left : ∀ a < q.re, c₀ (leftCount S ⟨a, q.im⟩) ((⟨a, q.im⟩ : ℂ) ∈ S) = h ⟨a, q.im⟩
  right : ∀ a, q.re < a → ∀ t, t + 1 = leftCount S ⟨a, q.im⟩ + m →
    c₀ t ((⟨a, q.im⟩ : ℂ) ∈ S) = h ⟨a, q.im⟩
  strand : ∀ t j, t + 1 = (row S q.im).ncard + m + j → c₀ t True = b j True
  gap : ∀ t j, t = (row S q.im).ncard + m + j → c₀ t False = b (j + 1) False

variable {b : ℕ → Prop → K} {C : ℝ → ℕ → Prop → K} {l : Filter ℝ} {q : ℂ} {r y₀ a : ℝ} {m m' t : ℕ}
  {c₀ c₁ : ℕ → Prop → K} {x : ℕ → ℝ → ℝ}

/-- The colours of rows near a point of the plane which is not an event. -/
theorem IsRowColours.eventually_eq (hC : IsRowColours S h b C) (hS : IsClosed S) (hl : l ≤ 𝓝 y₀)
    (hh : ∀ᶠ q in 𝓝 (⟨a, y₀⟩ : ℂ), (q ∈ S ↔ a ∈ row S y₀) → h q = h ⟨a, y₀⟩)
    (hreg : a ∈ row S y₀ → IsRegularAt S ⟨a, y₀⟩)
    (ht : ∀ᶠ p in 𝓝 a ×ˢ l, ((⟨p.1, p.2⟩ : ℂ) ∈ S ↔ a ∈ row S y₀) → leftCount S ⟨p.1, p.2⟩ = t) :
    ∀ᶠ y in l, C y t (a ∈ row S y₀) = h ⟨a, y₀⟩ := by
  obtain ⟨u, hu, hu'⟩ : ∃ u : ℝ → ℝ, Tendsto u l (𝓝 a) ∧
      ∀ᶠ y in l, (⟨u y, y⟩ : ℂ) ∈ S ↔ a ∈ row S y₀ := by
    by_cases ha : a ∈ row S y₀
    · obtain ⟨x, hx⟩ := (hreg ha).hasLegs ha
      have hx' := hx.mono hl
      have ht : Tendsto (fun y => (x 0 y, y)) l (𝓝 a ×ˢ l) :=
        (hx'.tendsto 0 one_pos).prodMk tendsto_id
      refine ⟨x 0, hx'.tendsto 0 one_pos, ?_⟩
      filter_upwards [ht.eventually hx'.mem_iff] with y hy
      exact iff_of_true (hy.2 ⟨0, one_pos, rfl⟩) ha
    · have ht : Tendsto (fun y => (a, y)) l (𝓝 a ×ˢ l) := tendsto_const_nhds.prodMk tendsto_id
      refine ⟨fun _ => a, tendsto_const_nhds, ?_⟩
      filter_upwards [((tendsto_mk ⟨a, y₀⟩ hl).comp ht).eventually
        (hS.isOpen_compl.mem_nhds ha)] with y hy
      exact iff_of_false hy ha
  have hu2 : Tendsto (fun y => (u y, y)) l (𝓝 a ×ˢ l) := hu.prodMk tendsto_id
  filter_upwards [hu2.eventually ht, ((tendsto_mk ⟨a, y₀⟩ hl).comp hu2).eventually hh, hu']
    with y h1 h2 h3
  have h4 := hC.eq y (u y)
  rw [h1 h3, propext h3] at h4
  exact h4.trans (h2 h3)

/-- The colours of the rows slightly above or below an event. -/
theorem IsRowColours.isSide [NeBot l] (hC : IsRowColours S h b C) (hS : IsClosed S)
    (hr : ∀ z ∈ S, |z.re| < r) (hl : l ≤ 𝓝 q.im) (hfin : (row S q.im).Finite) (hq : q ∈ S)
    (hx : HasLegs S q l m x) (hreg : ∀ a ∈ row S q.im, a ≠ q.re → IsRegularAt S ⟨a, q.im⟩)
    (hh : ∀ a ≠ q.re, ∀ᶠ q' in 𝓝 (⟨a, q.im⟩ : ℂ), (q' ∈ S ↔ a ∈ row S q.im) → h q' = h ⟨a, q.im⟩)
    (hc : ∀ᶠ y in l, C y = c₀) : IsSide S h b q m c₀ where
  left a ha := by
    obtain ⟨y, hy, rfl⟩ := ((hC.eventually_eq hS hl (hh a ha.ne) (fun h => hreg a h ha.ne)
      (eventually_leftCount_left hS hr hl hfin hx hreg ha)).and hc).exists
    exact hy
  right a ha t ht := by
    have h1 := eventually_leftCount_right hS hr hl hfin hx hreg hq ha
    obtain ⟨y, hy, rfl⟩ := ((hC.eventually_eq (t := t) hS hl (hh a ha.ne')
      (fun h => hreg a h ha.ne') (h1.mono fun p hp hp' => by have := hp hp'; omega)).and hc).exists
    exact hy
  strand t j ht := by
    obtain ⟨y, hy, rfl⟩ := ((eventually_ncard_row hS hr hl hfin hx hreg hq).and hc).exists
    rw [← hC.strand y j]
    congr 1
    omega
  gap t j ht := by
    obtain ⟨y, hy, rfl⟩ := ((eventually_ncard_row hS hr hl hfin hx hreg hq).and hc).exists
    rw [← hC.gap y j]
    congr 1
    omega

/-- The colours on both sides of an event agree, except at the event. -/
theorem IsSide.agree (h₀ : IsSide S h b q m c₀) (h₁ : IsSide S h b q m' c₁) (hq : q ∈ S)
    (hfin : (row S q.im).Finite) :
    (∀ t ≤ leftCount S q, c₁ t False = c₀ t False) ∧ (∀ t < leftCount S q, c₁ t True = c₀ t True) ∧
      ∀ t, leftCount S q ≤ t → c₁ (t + m') False = c₀ (t + m) False ∧
        c₁ (t + m') True = c₀ (t + m) True := by
  have hright : ∀ a : ℝ, leftCount S q < leftCount S ⟨a, q.im⟩ → q.re < a := by
    intro a ha
    by_contra h
    refine ha.not_ge ?_
    rw [leftCount_eq, leftCount_eq]
    exact ncard_le_ncard (fun u hu => ⟨hu.1, lt_of_lt_of_le hu.2 (not_lt.1 h)⟩)
      (hfin.subset inter_subset_left)
  have hleft : ∀ a : ℝ, leftCount S ⟨a, q.im⟩ ≤ leftCount S q → a ≠ q.re → a < q.re := by
    intro a ha hne
    by_contra h
    have := leftCount_lt (z' := ⟨a, q.im⟩) hfin hq rfl (lt_of_le_of_ne (not_lt.1 h) hne.symm)
    omega
  have hpos : leftCount S q < (row S q.im).ncard := leftCount_lt_ncard hfin hq
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ⟨?_, ?_⟩⟩
  · obtain ⟨a, ha, hat⟩ := exists_notMem_ncard_eq hfin (t := t) (by omega)
    have h1 : leftCount S ⟨a, q.im⟩ = t := by rw [leftCount_eq]; exact hat
    have h2 : a < q.re := hleft a (by omega) fun h => ha (h ▸ hq)
    have h3 : ((⟨a, q.im⟩ : ℂ) ∈ S) = False := eq_false ha
    have h4 := h₀.left a h2
    have h5 := h₁.left a h2
    rw [h1, h3] at h4 h5
    rw [h4, h5]
  · obtain ⟨a, ha, hat⟩ := exists_mem_ncard_eq hfin (t := t) (by omega)
    have h1 : leftCount S ⟨a, q.im⟩ = t := by rw [leftCount_eq]; exact hat
    have h2 : a < q.re := hleft a (by omega) fun h => by
      subst h
      change leftCount S q = t at h1
      omega
    have h3 : ((⟨a, q.im⟩ : ℂ) ∈ S) = True := eq_true ha
    have h4 := h₀.left a h2
    have h5 := h₁.left a h2
    rw [h1, h3] at h4 h5
    rw [h4, h5]
  · by_cases htN : t + 1 ≤ (row S q.im).ncard
    · obtain ⟨a, ha, hat⟩ := exists_notMem_ncard_eq hfin htN
      have h1 : leftCount S ⟨a, q.im⟩ = t + 1 := by rw [leftCount_eq]; exact hat
      have h2 : q.re < a := hright a (by omega)
      have h3 : ((⟨a, q.im⟩ : ℂ) ∈ S) = False := eq_false ha
      have h4 := h₀.right a h2 (t + m) (by omega)
      have h5 := h₁.right a h2 (t + m') (by omega)
      rw [h3] at h4 h5
      rw [h4, h5]
    · rw [h₀.gap (t + m) (t - (row S q.im).ncard) (by omega),
        h₁.gap (t + m') (t - (row S q.im).ncard) (by omega)]
  · by_cases htN : t + 1 < (row S q.im).ncard
    · obtain ⟨a, ha, hat⟩ := exists_mem_ncard_eq hfin htN
      have h1 : leftCount S ⟨a, q.im⟩ = t + 1 := by rw [leftCount_eq]; exact hat
      have h2 : q.re < a := hright a (by omega)
      have h3 : ((⟨a, q.im⟩ : ℂ) ∈ S) = True := eq_true ha
      have h4 := h₀.right a h2 (t + m) (by omega)
      have h5 := h₁.right a h2 (t + m') (by omega)
      rw [h3] at h4 h5
      rw [h4, h5]
    · rw [h₀.strand (t + m) (t + 1 - (row S q.im).ncard) (by omega),
        h₁.strand (t + m') (t + 1 - (row S q.im).ncard) (by omega)]

/-- The value of `h` on a leg of an event which is not a vertex. -/
theorem IsRowColours.eq_leg [NeBot l] (hC : IsRowColours S h b C) (hS : IsClosed S)
    (hr : ∀ z ∈ S, |z.re| < r) (hl : l ≤ 𝓝 q.im) (hfin : (row S q.im).Finite) (hq : q ∈ S)
    (hx : HasLegs S q l m x) (hreg : ∀ a ∈ row S q.im, a ≠ q.re → IsRegularAt S ⟨a, q.im⟩)
    (hh : ∀ᶠ q' in 𝓝 q, (q' ∈ S ↔ q ∈ S) → h q' = h q) (hc : ∀ᶠ y in l, C y = c₀) {j : ℕ}
    (hj : j < m) : c₀ (leftCount S q + j) True = h q := by
  have ht : Tendsto (fun y => (x j y, y)) l (𝓝 q.re ×ˢ l) := (hx.tendsto j hj).prodMk tendsto_id
  obtain ⟨y, ⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩⟩ := ((((ht.eventually hx.mem_iff).and
    (((tendsto_mk q hl).comp ht).eventually hh)).and
    (eventually_leftCount_leg hS hr hl hfin hx hreg hq hj)).and hc).exists
  have h4 : (⟨x j y, y⟩ : ℂ) ∈ S := h1.2 ⟨j, hj, rfl⟩
  have h5 := hC.eq y (x j y)
  rw [h3, eq_true h4] at h5
  exact h5.trans (h2 (iff_of_true h4 hq))

/-- A ray from a point upwards or downwards, seen by its height. -/
theorem tendsto_im_ray {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun u : ℝ => (q + u * dir s).im) (𝓝[>] 0) (𝓝[>] q.im) := by
  simp_rw [ray_eq]
  exact tendsto_snd.comp (tendsto_ray q hs)

/-- The heights of the points right below `q` tend to the height of `q` from below. -/
theorem tendsto_im_below : Tendsto (fun u : ℝ => (q - u * Complex.I).im) (𝓝[>] 0) (𝓝[<] q.im) := by
  have h2 : Tendsto (fun u : ℝ => q.im - u) (𝓝[>] 0) (𝓝 q.im) := by
    have : Continuous fun u : ℝ => q.im - u := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h3 : (fun u : ℝ => (q - u * Complex.I).im) = fun u => q.im - u := funext fun u => by simp
  rw [h3]
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h2 ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [mem_Ioi] at hu
  rw [mem_Iio]
  linarith

/-- **The rules at an event**: the rows slightly below and above it obey the rules of its slice. -/
theorem IsRowColours.rules (hC : IsRowColours S h b C) (hS : IsClosed S)
    (hr : ∀ z ∈ S, |z.re| < r) {z : ℕ → ℂ} (hz : HasEvents X v w S z)
    (hfin : ∀ y, (row S y).Finite) (hh : IsPlaneColouring X v {i | i ∈ discs w} S d e c h) {k : ℕ}
    (hk : k < w.length) (h₀ : ∀ᶠ y in 𝓝[<] (z k).im, C y = c₀)
    (h₁ : ∀ᶠ y in 𝓝[>] (z k).im, C y = c₁) :
    GapRule X d w[k] (fun t => c₀ t False) (fun t => c₁ t False) ∧
      StrandRule X e w[k] (fun t => c₀ t True) (fun t => c₁ t True) := by
  have hev := hz.event k hk
  have hreg := hz.regular_row hk
  have hkS : z k ∈ S := hev.1
  have hvertex : ∀ a ≠ (z k).re, ∀ i ∈ {i | i ∈ discs w}, v i ≠ ⟨a, (z k).im⟩ := by
    intro a ha i hi h1
    obtain ⟨j, hj, h2, -⟩ := hz.exists_vertex hi
    rw [h2] at h1
    have h3 := hz.eq_of_im_eq hj hk (show (z j).im = (z k).im by rw [h1])
    rw [h3] at h1
    exact ha (congrArg Complex.re h1).symm
  have hloc : ∀ a ≠ (z k).re, ∀ᶠ q' in 𝓝 (⟨a, (z k).im⟩ : ℂ),
      (q' ∈ S ↔ a ∈ row S (z k).im) → h q' = h ⟨a, (z k).im⟩ := fun a ha =>
    hh.eventually_eq _ (hvertex a ha)
  obtain ⟨x, hx⟩ := hev.hasLegs_below
  obtain ⟨x', hx'⟩ := hev.hasLegs_above
  have hs₀ := hC.isSide hS hr nhdsWithin_le_nhds (hfin _) hkS hx hreg hloc h₀
  have hs₁ := hC.isSide hS hr nhdsWithin_le_nhds (hfin _) hkS hx' hreg hloc h₁
  obtain ⟨hg, hst, hright⟩ := hs₀.agree hs₁ hkS (hfin _)
  have hpos := hev.2.1
  rw [hpos] at hg hst hright
  have hleg₀ : (∀ i ∈ {i | i ∈ discs w}, v i ≠ z k) → ∀ j < w[k].inp,
      c₀ (w[k].pos + j) True = h (z k) := fun h1 j hj => by
    rw [← hpos]
    exact hC.eq_leg hS hr nhdsWithin_le_nhds (hfin _) hkS hx hreg (hh.eventually_eq _ h1) h₀ hj
  have hleg₁ : (∀ i ∈ {i | i ∈ discs w}, v i ≠ z k) → ∀ j < w[k].out X,
      c₁ (w[k].pos + j) True = h (z k) := fun h1 j hj => by
    rw [← hpos]
    exact hC.eq_leg hS hr nhdsWithin_le_nhds (hfin _) hkS hx' hreg (hh.eventually_eq _ h1) h₁ hj
  have hnv : (∀ p i, w[k] ≠ Slice.disc p i) → ∀ i ∈ {i | i ∈ discs w}, v i ≠ z k := by
    intro h1 i hi h2
    obtain ⟨j, hj, h3, p, h4⟩ := hz.exists_vertex hi
    rw [h3] at h2
    have h5 := hz.eq_of_im_eq hj hk (congrArg Complex.im h2)
    subst h5
    exact h1 p i h4
  have hmem : ∀ p i, w[k] = Slice.disc p i → i ∈ {i | i ∈ discs w} := fun p i h1 =>
    List.mem_filterMap.2 ⟨w[k], List.getElem_mem hk, by rw [h1]; rfl⟩
  generalize w[k] = g at *
  cases g with
  | min p =>
    refine ⟨⟨hg, fun t ht => (hright t ht).1, trivial⟩, hst, fun t ht => (hright t ht).2, ?_⟩
    have h1 := hnv fun p i => Slice.min_ne_disc
    exact (hleg₁ h1 0 two_pos).trans (hleg₁ h1 1 one_lt_two).symm
  | max p =>
    refine ⟨⟨hg, fun t ht => (hright t ht).1, trivial⟩, hst, fun t ht => (hright t ht).2, ?_⟩
    have h1 := hnv fun p i => Slice.max_ne_disc
    exact (hleg₀ h1 0 two_pos).trans (hleg₀ h1 1 one_lt_two).symm
  | disc p i =>
    obtain ⟨-, -, hvi, hvert⟩ := hev
    have hi := hmem p i rfl
    refine ⟨⟨hg, fun t ht => (hright t ht).1, ?_, fun m hm => ?_⟩, hst, fun t ht => (hright t ht).2,
      fun m hm => ?_⟩
    · obtain ⟨u, ⟨h1, h2, h3⟩, h4⟩ := (((hh.below i hi).and (hvert.eventually_below hS hr hkS
        (hfin _) hreg)).and (tendsto_im_below.eventually h₀)).exists
      rw [hvi] at h1
      have h5 := hC.eq (z k - u * Complex.I).im (z k - u * Complex.I).re
      rw [h4] at h5
      change c₀ (leftCount S (z k - u * Complex.I)) ((z k - u * Complex.I) ∈ S) = h _ at h5
      rw [h3, hpos, eq_false h2] at h5
      exact h1.symm.trans h5.symm
    · obtain ⟨u, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := ((((hh.gap i hi m hm).and (hvert.notMem_of_gap hm.le)).and
        (hvert.leftCount_gap hS hr hkS (hfin _) hreg hm.le)).and
        ((tendsto_im_ray (gap_mem hm.le)).eventually h₁)).exists
      rw [hvi] at h1
      have h5 := hC.eq (z k + u * gapDir (2 * (X i).2) m).im (z k + u * gapDir (2 * (X i).2) m).re
      rw [gapDir, h4, ← gapDir] at h5
      change c₁ (leftCount S (z k + u * gapDir (2 * (X i).2) m))
        ((z k + u * gapDir (2 * (X i).2) m) ∈ S) = h _ at h5
      rw [h3, hpos, eq_false h2] at h5
      exact h1.symm.trans h5.symm
    · obtain ⟨u, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := ((((hh.mark i hi m hm).and (hvert.mem_of_mark hm)).and
        (hvert.leftCount_mark hS hr hkS (hfin _) hreg hm)).and
        ((tendsto_im_ray (mark_mem hm)).eventually h₁)).exists
      rw [hvi] at h1
      have h5 := hC.eq (z k + u * markDir (2 * (X i).2) m).im (z k + u * markDir (2 * (X i).2) m).re
      rw [markDir_eq, h4, ← markDir_eq] at h5
      change c₁ (leftCount S (z k + u * markDir (2 * (X i).2) m))
        ((z k + u * markDir (2 * (X i).2) m) ∈ S) = h _ at h5
      rw [h3, hpos, eq_true h2] at h5
      exact h1.symm.trans h5.symm

/-- Away from the events the colours of the rows do not change. -/
theorem IsRowColours.eventually_eq_self (hC : IsRowColours S h b C) (hS : IsClosed S)
    (hr : ∀ z ∈ S, |z.re| < r) (hfin : (row S y₀).Finite)
    (hreg : ∀ a ∈ row S y₀, IsRegularAt S ⟨a, y₀⟩)
    (hh : ∀ a : ℝ, ∀ᶠ q in 𝓝 (⟨a, y₀⟩ : ℂ), (q ∈ S ↔ a ∈ row S y₀) → h q = h ⟨a, y₀⟩) :
    ∀ᶠ y in 𝓝 y₀, C y = C y₀ := by
  have key : ∀ a t, leftCount S ⟨a, y₀⟩ = t →
      ∀ᶠ y in 𝓝 y₀, C y t (a ∈ row S y₀) = C y₀ t (a ∈ row S y₀) := fun a t ht => by
    filter_upwards [hC.eventually_eq hS le_rfl (hh a) (hreg a)
      (eventually_leftCount_of_regular hS hr hfin hreg a)] with y hy
    rw [← ht, hy]
    exact (hC.eq y₀ a).symm
  have h1 : ∀ᶠ y in 𝓝 y₀, ∀ t ∈ {t | t ≤ (row S y₀).ncard}, C y t False = C y₀ t False := by
    rw [eventually_all_finite (finite_le_nat _)]
    intro t ht
    obtain ⟨a, ha, hat⟩ := exists_notMem_ncard_eq hfin ht
    have h2 := key a t (by rw [leftCount_eq]; exact hat)
    rwa [eq_false ha] at h2
  have h3 : ∀ᶠ y in 𝓝 y₀, ∀ t ∈ {t | t < (row S y₀).ncard}, C y t True = C y₀ t True := by
    rw [eventually_all_finite (finite_lt_nat _)]
    intro t ht
    obtain ⟨a, ha, hat⟩ := exists_mem_ncard_eq hfin ht
    have h2 := key a t (by rw [leftCount_eq]; exact hat)
    rwa [eq_true ha] at h2
  filter_upwards [h1, h3, eventually_ncard_row_of_regular hS hr hfin hreg] with y h1 h3 h4
  funext t p
  by_cases hp : p
  · rw [eq_true hp]
    by_cases ht : t < (row S y₀).ncard
    · exact h3 t ht
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 ht)
      rw [hC.strand, ← h4, hC.strand]
  · rw [eq_false hp]
    by_cases ht : t ≤ (row S y₀).ncard
    · exact h1 t ht
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.1 ht)
      rw [hC.gap, ← h4, hC.gap]

/-- The colour that a colouring `F` of the gaps and strands of `n` slices gives to a point at the
height of no event. -/
def rowColour (F : ℕ → ℕ → Prop → K) (z : ℕ → ℂ) (n : ℕ) (S : Set ℂ) (q : ℂ) : K :=
  F (storey z n q.im) (leftCount S q) (q ∈ S)

/-- **A function that is locally constant on the regions and strings of a drawing gives a colouring
of its list of slices.** -/
theorem IsPlaneColouring.exists_colouring {s t : ℝ} {A B : Set ℝ}
    (hD : IsDrawing X v s t r A w B S) {z : ℕ → ℂ} (hz : HasEvents X v w S z)
    (hh : IsPlaneColouring X v {i | i ∈ discs w} S d e c h) :
    ∃ F : ℕ → ℕ → Prop → K, IsGapColouring X w d (fun k t => F k t False) ∧
      IsStrandColouring X w e (fun k t => F k t True) ∧ F w.length = c ∧
      ∀ q : ℂ, (∀ k < w.length, (z k).im ≠ q.im) → rowColour F z w.length S q = h q := by
  have hS := hD.isClosed
  have hr := hD.abs_re_lt
  have hfin : ∀ y, (row S y).Finite := hD.finite_level
  have hvS : ∀ i ∈ {i | i ∈ discs w}, v i ∈ S := fun i hi => by
    obtain ⟨k, hk, h1, -⟩ := hz.exists_vertex hi
    rw [h1]
    exact (hz.event k hk).1
  -- the colours of the rows
  have hC : ∀ y, ∃ C : ℕ → Prop → K,
      (∀ a, C (row S y ∩ Iio a).ncard (a ∈ row S y) = h ⟨a, y⟩) ∧
      ∀ j, C ((row S y).ncard + j) True = c (B.ncard + j) True ∧
        C ((row S y).ncard + j + 1) False = c (B.ncard + (j + 1)) False := by
    intro y
    refine exists_row_colours (hfin y) (fun a ha => ?_) fun j => c (B.ncard + j)
    have hc : Tendsto (fun u : ℝ => (⟨u, y⟩ : ℂ)) (𝓝 a) (𝓝 ⟨a, y⟩) :=
      (Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_id.prodMk continuous_const)).tendsto' _ _ rfl
    have ha' : (⟨a, y⟩ : ℂ) ∉ S := ha
    filter_upwards [hc.eventually (hh.eventually_eq ⟨a, y⟩ fun i hi h1 => ha' (h1 ▸ hvS i hi)),
      hc.eventually (hS.isOpen_compl.mem_nhds ha')] with u h1 h2
    exact h1 (iff_of_false h2 ha)
  choose C hC1 hC2 using hC
  have hC : IsRowColours S h (fun j => c (B.ncard + j)) C :=
    ⟨fun y a => by rw [leftCount_eq]; exact hC1 y a, fun y j => (hC2 y j).1, fun y j => (hC2 y j).2⟩
  obtain ⟨F, hF⟩ := exists_storey_eq hz.im_lt (C := C) fun y₀ hy₀ => by
    have hne : ∀ a, ∀ k < w.length, (⟨a, y₀⟩ : ℂ) ≠ z k := fun a k hk h1 =>
      hy₀ k hk (by rw [← h1])
    refine hC.eventually_eq_self hS hr (hfin y₀) (fun a ha => hz.regular _ ha (hne a)) fun a =>
      hh.eventually_eq _ fun i hi h1 => ?_
    obtain ⟨k, hk, h2, -⟩ := hz.exists_vertex hi
    exact hne a k hk (h1.symm.trans h2)
  have hrules : ∀ k, (hk : k < w.length) →
      GapRule X d w[k] (fun t => F k t False) (fun t => F (k + 1) t False) ∧
      StrandRule X e w[k] (fun t => F k t True) (fun t => F (k + 1) t True) := by
    intro k hk
    have h1 := eventually_storey_near hz.im_lt hk
    refine hC.rules hS hr hz hfin hh hk ?_ ?_
    · filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy'
      rw [hF y (hy.1 hy').1, (hy.1 hy').2]
    · filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy'
      rw [hF y (hy.2 hy').1, (hy.2 hy').2]
  refine ⟨F, fun k hk => (hrules k hk).1, fun k hk => (hrules k hk).2, ?_, fun q hq => ?_⟩
  swap
  · rw [rowColour, ← hF _ hq]
    exact hC.eq q.im q.re
  -- the highest row
  have h1 : ∀ᶠ y in atTop, ∀ k ∈ {k | k < w.length}, (z k).im < y := by
    rw [eventually_all_finite (finite_lt_nat _)]
    exact fun k _ => eventually_gt_atTop _
  obtain ⟨y, ⟨h2, h3⟩, h4⟩ := ((h1.and hh.top).and (eventually_ge_atTop t)).exists
  have h5 : row S y = B := ext fun a => hD.above ⟨a, y⟩ h4
  have h6 : storey z w.length y = w.length :=
    storey_eq hz.im_lt le_rfl fun k hk => iff_of_true (h2 k hk) hk
  rw [← h6, ← hF y fun k hk => (h2 k hk).ne]
  funext j p
  by_cases hp : p
  · rw [eq_true hp]
    by_cases hj : j < B.ncard
    · obtain ⟨a, ha, haj⟩ := exists_mem_ncard_eq (hfin y) (h5 ▸ hj)
      have h7 : leftCount S ⟨a, y⟩ = j := by rw [leftCount_eq]; exact haj
      have h8 := (hC.eq y a).trans (h3 a)
      rwa [h7, eq_true (show (⟨a, y⟩ : ℂ) ∈ S from ha)] at h8
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hj)
      rw [← h5, hC.strand, h5]
  · rw [eq_false hp]
    by_cases hj : j ≤ B.ncard
    · obtain ⟨a, ha, haj⟩ := exists_notMem_ncard_eq (hfin y) (h5 ▸ hj)
      have h7 : leftCount S ⟨a, y⟩ = j := by rw [leftCount_eq]; exact haj
      have h8 := (hC.eq y a).trans (h3 a)
      rwa [h7, eq_false (show (⟨a, y⟩ : ℂ) ∉ S from ha)] at h8
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.1 hj)
      rw [← h5, hC.gap, h5, add_assoc]

end Strata

/-! ### Functions on the plane from colourings

A colouring of the gaps and strands of the list of slices of a drawing gives a function on the plane
that is locally constant on the regions of the drawing and along its strings. -/

section PlaneColouring

variable {ι : Type} {K : Type*} {X : ι → Colour} {v : ι → ℂ} {w : List (Slice ι)} {S : Set ℂ}
  {d e : ι → ℕ → K} {F : ℕ → ℕ → Prop → K} {z : ℕ → ℂ} {q : ℂ} {r : ℝ}

/-- Properties that hold near a point slightly below and slightly above it hold near it. -/
theorem eventually_of_below_above {P : ℂ → Prop}
    (h₀ : ∀ᶠ p in 𝓝 q.re ×ˢ 𝓝[<] q.im, P ⟨p.1, p.2⟩)
    (h₁ : ∀ᶠ p in 𝓝 q.re ×ˢ 𝓝[>] q.im, P ⟨p.1, p.2⟩) : ∀ᶠ q' in 𝓝 q, q'.im ≠ q.im → P q' := by
  have h2 : ∀ᶠ p in 𝓝 q.re ×ˢ 𝓝[≠] q.im, P ⟨p.1, p.2⟩ := by
    rw [← nhdsLT_sup_nhdsGT, prod_sup]
    exact eventually_sup.2 ⟨h₀, h₁⟩
  obtain ⟨p₁, hp₁, p₂, hp₂, h3⟩ := eventually_prod_iff.1 h2
  filter_upwards [(Complex.continuous_re.tendsto q).eventually hp₁,
    (Complex.continuous_im.tendsto q).eventually (eventually_nhdsWithin_iff.1 hp₂)] with q' h4 h5 h6
  exact h3 h4 (h5 h6)

/-- Near a point which is not a vertex there are points of the same kind at other heights. -/
theorem frequently_same (hz : HasEvents X v w S z) (hS : IsClosed S)
    (hq : ∀ i ∈ {i | i ∈ discs w}, v i ≠ q) (y : ℝ) :
    ∃ᶠ q' in 𝓝 q, q'.im ≠ q.im ∧ q'.im ≠ y ∧ (q' ∈ S ↔ q ∈ S) := by
  have key : ∀ (l : Filter ℝ) [NeBot l] (u : ℝ → ℝ), l ≤ 𝓝[≠] q.im → Tendsto u l (𝓝 q.re) →
      (∀ᶠ y in l, (⟨u y, y⟩ : ℂ) ∈ S ↔ q ∈ S) →
      ∃ᶠ q' in 𝓝 q, q'.im ≠ q.im ∧ q'.im ≠ y ∧ (q' ∈ S ↔ q ∈ S) := by
    intro l _ u hl hu hS'
    have ht : Tendsto (fun y => (⟨u y, y⟩ : ℂ)) l (𝓝 q) :=
      (tendsto_mk q (hl.trans nhdsWithin_le_nhds)).comp (hu.prodMk tendsto_id)
    have h1 : ∀ᶠ y' in l, y' ≠ q.im := hl self_mem_nhdsWithin
    have h2 : ∀ᶠ y' in l, y' ≠ y := by
      by_cases hy : y = q.im
      · rwa [hy]
      · exact (hl.trans nhdsWithin_le_nhds) (isOpen_compl_singleton.mem_nhds (Ne.symm hy))
    exact ht.frequently ((h1.and (h2.and hS')).frequently)
  have hlegs : ∀ (l : Filter ℝ) [NeBot l] (m : ℕ) (x : ℕ → ℝ → ℝ), l ≤ 𝓝[≠] q.im → q ∈ S →
      HasLegs S q l m x → 0 < m →
      ∃ᶠ q' in 𝓝 q, q'.im ≠ q.im ∧ q'.im ≠ y ∧ (q' ∈ S ↔ q ∈ S) := by
    intro l _ m x hl hqS hx hm
    have ht : Tendsto (fun y => (x 0 y, y)) l (𝓝 q.re ×ˢ l) := (hx.tendsto 0 hm).prodMk tendsto_id
    refine key l (x 0) hl (hx.tendsto 0 hm) ?_
    filter_upwards [ht.eventually hx.mem_iff] with y hy
    exact iff_of_true (hy.2 ⟨0, hm, rfl⟩) hqS
  have hgt : 𝓝[>] q.im ≤ 𝓝[≠] q.im := nhdsWithin_mono _ fun y hy => ne_of_gt hy
  have hlt : 𝓝[<] q.im ≤ 𝓝[≠] q.im := nhdsWithin_mono _ fun y hy => ne_of_lt hy
  by_cases hqS : q ∈ S
  · by_cases hreg : ∀ k < w.length, q ≠ z k
    · obtain ⟨x, hx⟩ := (hz.regular q hqS hreg).hasLegs hqS
      exact hlegs _ 1 x hgt hqS (hx.mono nhdsWithin_le_nhds) one_pos
    · push Not at hreg
      obtain ⟨k, hk, rfl⟩ := hreg
      have hev := hz.event k hk
      have hmem : ∀ p i, w[k] = Slice.disc p i → i ∈ {i | i ∈ discs w} := fun p i h1 =>
        List.mem_filterMap.2 ⟨w[k], List.getElem_mem hk, by rw [h1]; rfl⟩
      generalize w[k] = g at *
      cases g with
      | min p =>
        obtain ⟨x, hx⟩ := IsMinAt.hasLegs_above hqS hev.2.2
        exact hlegs _ 2 x hgt hqS hx two_pos
      | max p =>
        obtain ⟨x, hx⟩ := IsMaxAt.hasLegs_below hqS hev.2.2
        exact hlegs _ 2 x hlt hqS hx two_pos
      | disc p i => exact absurd hev.2.2.1 (hq i (hmem p i rfl))
  · refine key (𝓝[>] q.im) (fun _ => q.re) hgt tendsto_const_nhds ?_
    have ht : Tendsto (fun y => (q.re, y)) (𝓝[>] q.im) (𝓝 q.re ×ˢ 𝓝[>] q.im) :=
      tendsto_const_nhds.prodMk tendsto_id
    filter_upwards [((tendsto_mk q nhdsWithin_le_nhds).comp ht).eventually
      (hS.isOpen_compl.mem_nhds hqS)] with y hy
    exact iff_of_false hy hqS

/-- The storey of a point, the number of strands on its left and whether it lies on a strand
determine its colour. -/
theorem rowColour_eq {n k t : ℕ} {p : Prop} (h₁ : storey z n q.im = k) (h₂ : leftCount S q = t)
    (h₃ : q ∈ S ↔ p) : rowColour F z n S q = F k t p := by
  rw [rowColour, h₁, h₂, propext h₃]

section

variable (hz : HasEvents X v w S z) (hS : IsClosed S) (hr : ∀ z ∈ S, |z.re| < r)
  (hfin : ∀ y, (row S y).Finite)
include hz hS hr hfin

/-- The colour of a point does not change nearby, when there is no event at its height. -/
theorem eventually_rowColour_of_ne (hq : ∀ k < w.length, (z k).im ≠ q.im) :
    ∀ᶠ q' in 𝓝 q, (q' ∈ S ↔ q ∈ S) → rowColour F z w.length S q' = rowColour F z w.length S q := by
  have ht : Tendsto (fun q' : ℂ => (q'.re, q'.im)) (𝓝 q) (𝓝 q.re ×ˢ 𝓝 q.im) :=
    (Complex.continuous_re.tendsto q).prodMk (Complex.continuous_im.tendsto q)
  have hreg : ∀ a ∈ row S q.im, IsRegularAt S ⟨a, q.im⟩ := fun a ha =>
    hz.regular _ ha fun k hk h1 => hq k hk (by rw [← h1])
  filter_upwards [ht.eventually (eventually_leftCount_of_regular hS hr (hfin _) hreg q.re),
    (Complex.continuous_im.tendsto q).eventually (eventually_storey_of_ne hz.im_lt hq)]
    with q' h1 h2 h3
  exact rowColour_eq h2.2 (h1 h3) h3

variable (hG : IsGapColouring X w d fun k t => F k t False)
  (hT : IsStrandColouring X w e fun k t => F k t True)
include hG hT

/-- Near a point which is not a vertex, all points of the same kind at other heights have one
colour. -/
theorem exists_eventually_rowColour (hq : ∀ i ∈ {i | i ∈ discs w}, v i ≠ q) :
    ∃ κ, ∀ᶠ q' in 𝓝 q, q'.im ≠ q.im → (q' ∈ S ↔ q ∈ S) → rowColour F z w.length S q' = κ := by
  by_cases hne : ∀ k < w.length, (z k).im ≠ q.im
  · exact ⟨_, (eventually_rowColour_of_ne hz hS hr hfin hne).mono fun _ h _ => h⟩
  push Not at hne
  obtain ⟨k, hk, hkq⟩ := hne
  obtain ⟨a, y₀⟩ := q
  obtain rfl : (z k).im = y₀ := hkq
  have hev := hz.event k hk
  have hreg := hz.regular_row hk
  have hkS : z k ∈ S := hev.1
  have hG' := hG k hk
  have hT' := hT k hk
  obtain ⟨x, hx⟩ := hev.hasLegs_below
  obtain ⟨x', hx'⟩ := hev.hasLegs_above
  have hst := eventually_storey_near hz.im_lt hk
  have hst₀ : ∀ᶠ y in 𝓝[<] (z k).im, storey z w.length y = k := by
    filter_upwards [hst.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy'
    exact (hy.1 hy').2
  have hst₁ : ∀ᶠ y in 𝓝[>] (z k).im, storey z w.length y = k + 1 := by
    filter_upwards [hst.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy'
    exact (hy.2 hy').2
  have hpos := hev.2.1
  set q : ℂ := ⟨a, (z k).im⟩ with hqdef
  rcases lt_trichotomy a (z k).re with hlt | rfl | hgt
  · -- on the left of the event
    have hl₀ := eventually_leftCount_left hS hr nhdsWithin_le_nhds (hfin _) hx hreg hlt
    have hl₁ := eventually_leftCount_left hS hr nhdsWithin_le_nhds (hfin _) hx' hreg hlt
    have hrule : F (k + 1) (leftCount S q) (q ∈ S) = F k (leftCount S q) (q ∈ S) := by
      by_cases hqS : q ∈ S
      · rw [eq_true hqS]
        refine hT'.1 _ ?_
        rw [← hpos]
        exact leftCount_lt (hfin _) hqS rfl hlt
      · rw [eq_false hqS]
        refine hG'.1 _ ?_
        rw [← hpos, leftCount_eq, leftCount_eq]
        exact ncard_le_ncard (fun u hu => ⟨hu.1, lt_trans hu.2 hlt⟩)
          ((hfin _).subset inter_subset_left)
    refine ⟨F k (leftCount S q) (q ∈ S), eventually_of_below_above ?_ ?_⟩
    · filter_upwards [hl₀, tendsto_snd.eventually hst₀] with p h1 h2 h3
      exact rowColour_eq h2 (h1 h3) h3
    · filter_upwards [hl₁, tendsto_snd.eventually hst₁] with p h1 h2 h3
      exact (rowColour_eq h2 (h1 h3) h3).trans hrule
  · -- the event itself
    have hqS : q ∈ S := hkS
    have hl₀ := eventually_exists_leg hS hr nhdsWithin_le_nhds (hfin _) hx hreg hkS
    have hl₁ := eventually_exists_leg hS hr nhdsWithin_le_nhds (hfin _) hx' hreg hkS
    have hmem : ∀ p i, w[k] = Slice.disc p i → i ∈ {i | i ∈ discs w} := fun p i h1 =>
      List.mem_filterMap.2 ⟨w[k], List.getElem_mem hk, by rw [h1]; rfl⟩
    obtain ⟨κ, h₀, h₁⟩ : ∃ κ, (∀ j < w[k].inp, F k (w[k].pos + j) True = κ) ∧
        ∀ j < w[k].out X, F (k + 1) (w[k].pos + j) True = κ := by
      have h1 := hT'.2.2
      generalize w[k] = g at *
      cases g with
      | min p =>
        refine ⟨F (k + 1) p True, fun j hj => absurd hj (Nat.not_lt_zero j), fun j hj => ?_⟩
        change j < 2 at hj
        interval_cases j
        · rfl
        · exact h1.symm
      | max p =>
        refine ⟨F k p True, fun j hj => ?_, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
        change j < 2 at hj
        interval_cases j
        · rfl
        · exact h1.symm
      | disc p i => exact absurd hev.2.2.1 (hq i (hmem p i rfl))
    refine ⟨κ, eventually_of_below_above ?_ ?_⟩
    · filter_upwards [hl₀, tendsto_snd.eventually hst₀] with p h1 h2 h3
      have h4 : (⟨p.1, p.2⟩ : ℂ) ∈ S := h3.2 hqS
      obtain ⟨j, hj, h5⟩ := h1 h4
      change _ = leftCount S (z k) + j at h5
      rw [hpos] at h5
      exact (rowColour_eq h2 h5 (iff_of_true h4 trivial)).trans (h₀ j hj)
    · filter_upwards [hl₁, tendsto_snd.eventually hst₁] with p h1 h2 h3
      have h4 : (⟨p.1, p.2⟩ : ℂ) ∈ S := h3.2 hqS
      obtain ⟨j, hj, h5⟩ := h1 h4
      change _ = leftCount S (z k) + j at h5
      rw [hpos] at h5
      exact (rowColour_eq h2 h5 (iff_of_true h4 trivial)).trans (h₁ j hj)
  · -- on the right of the event
    have hl₀ := eventually_leftCount_right hS hr nhdsWithin_le_nhds (hfin _) hx hreg hkS hgt
    have hl₁ := eventually_leftCount_right hS hr nhdsWithin_le_nhds (hfin _) hx' hreg hkS hgt
    have hpq : w[k].pos < leftCount S q := by
      rw [← hpos]
      exact leftCount_lt (hfin _) hkS rfl hgt
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt hpq
    have hrule : F (k + 1) (w[k].pos + t + w[k].out X) (q ∈ S) =
        F k (w[k].pos + t + w[k].inp) (q ∈ S) := by
      by_cases hqS : q ∈ S
      · rw [eq_true hqS]
        exact hT'.2.1 _ (Nat.le_add_right _ _)
      · rw [eq_false hqS]
        exact hG'.2.1 _ (Nat.le_add_right _ _)
    refine ⟨F k (w[k].pos + t + w[k].inp) (q ∈ S), eventually_of_below_above ?_ ?_⟩
    · filter_upwards [hl₀, tendsto_snd.eventually hst₀] with p h1 h2 h3
      have h4 := h1 h3
      change _ + 1 = leftCount S q + _ at h4
      exact rowColour_eq h2 (by omega) h3
    · filter_upwards [hl₁, tendsto_snd.eventually hst₁] with p h1 h2 h3
      have h4 := h1 h3
      change _ + 1 = leftCount S q + _ at h4
      exact (rowColour_eq h2 (by omega) h3).trans hrule

end

/-- **A colouring of the list of slices of a drawing gives a function that is locally constant on
the regions and strings of the drawing.** -/
theorem exists_isPlaneColouring {s t : ℝ} {A B : Set ℝ} (hD : IsDrawing X v s t r A w B S)
    (hz : HasEvents X v w S z) (hG : IsGapColouring X w d fun k t => F k t False)
    (hT : IsStrandColouring X w e fun k t => F k t True) :
    ∃ h, IsPlaneColouring X v {i | i ∈ discs w} S d e (F w.length) h ∧
      ∀ q : ℂ, (∀ k < w.length, (z k).im ≠ q.im) → h q = rowColour F z w.length S q := by
  have hS := hD.isClosed
  have hr := hD.abs_re_lt
  have hfin : ∀ y, (row S y).Finite := hD.finite_level
  have hex : ∀ q, ∃ κ, (∀ i ∈ {i | i ∈ discs w}, v i ≠ q) → ∀ᶠ q' in 𝓝 q, q'.im ≠ q.im →
      (q' ∈ S ↔ q ∈ S) → rowColour F z w.length S q' = κ := fun q => by
    by_cases hq : ∀ i ∈ {i | i ∈ discs w}, v i ≠ q
    · obtain ⟨κ, hκ⟩ := exists_eventually_rowColour hz hS hr hfin hG hT hq
      exact ⟨κ, fun _ => hκ⟩
    · exact ⟨F 0 0 False, fun h => absurd h hq⟩
  choose h hh using hex
  have hnv : ∀ q : ℂ, (∀ k < w.length, (z k).im ≠ q.im) → ∀ i ∈ {i | i ∈ discs w}, v i ≠ q := by
    intro q hq i hi h1
    obtain ⟨k, hk, h2, -⟩ := hz.exists_vertex hi
    exact hq k hk (by rw [← h2, h1])
  have heq : ∀ q : ℂ, (∀ k < w.length, (z k).im ≠ q.im) → h q = rowColour F z w.length S q := by
    intro q hq
    obtain ⟨q', ⟨h1, -, h2⟩, h3, h4⟩ := ((frequently_same hz hS (hnv q hq) 0).and_eventually
      ((hh q (hnv q hq)).and (eventually_rowColour_of_ne hz hS hr hfin hq))).exists
    rw [← h3 h1 h2, h4 h2]
  have hvertex : ∀ i ∈ {i | i ∈ discs w}, ∃ k, ∃ hk : k < w.length, ∃ p, v i = z k ∧
      w[k] = Slice.disc p i ∧ leftCount S (z k) = p ∧ IsVertexAt (2 * (X i).2) S (z k) := by
    intro i hi
    obtain ⟨k, hk, h1, p, h2⟩ := hz.exists_vertex hi
    have h3 := hz.event k hk
    rw [h2] at h3
    exact ⟨k, hk, p, h1, h2, h3.2.1, h3.2.2.2⟩
  have hbelow : ∀ k < w.length, ∀ᶠ y in 𝓝[<] (z k).im, (∀ i < w.length, (z i).im ≠ y) ∧
      storey z w.length y = k := fun k hk => by
    filter_upwards [(eventually_storey_near hz.im_lt hk).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with y hy hy' using hy.1 hy'
  have habove : ∀ k < w.length, ∀ᶠ y in 𝓝[>] (z k).im, (∀ i < w.length, (z i).im ≠ y) ∧
      storey z w.length y = k + 1 := fun k hk => by
    filter_upwards [(eventually_storey_near hz.im_lt hk).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with y hy hy' using hy.2 hy'
  have hvfin : (v '' {i | i ∈ discs w}).Finite := (List.finite_toSet _).image v
  refine ⟨h, ⟨fun q hq => ?_, fun i hi => ?_, fun i hi m hm => ?_, fun i hi m hm => ?_, ?_⟩, heq⟩
  · have h1 : q ∉ v '' {i | i ∈ discs w} := fun ⟨i, hi, h1⟩ => hq i hi h1
    filter_upwards [eventually_eventually_nhds.2 (hh q hq), hvfin.isClosed.isOpen_compl.mem_nhds h1]
      with q' h2 h3 h4
    have h5 : ∀ i ∈ {i | i ∈ discs w}, v i ≠ q' := fun i hi h5 => h3 ⟨i, hi, h5⟩
    obtain ⟨q'', ⟨h6, h7, h8⟩, h9, h10⟩ := ((frequently_same hz hS h5 q.im).and_eventually
      (h2.and (hh q' h5))).exists
    rw [← h9 h7 (h8.trans h4), ← h10 h6 h8]
  · obtain ⟨k, hk, p, hvk, hwk, hpos, hvert⟩ := hvertex i hi
    have hrule := (hG k hk).2.2
    rw [hwk] at hrule
    rw [hvk]
    filter_upwards [hvert.eventually_below hS hr (hz.event k hk).1 (hfin _) (hz.regular_row hk),
      tendsto_im_below.eventually (hbelow k hk)] with u h1 h2
    rw [heq _ h2.1, rowColour_eq h2.2 (h1.2.trans hpos) (iff_of_false h1.1 not_false)]
    exact hrule.1.symm
  · obtain ⟨k, hk, p, hvk, hwk, hpos, hvert⟩ := hvertex i hi
    have hrule := (hG k hk).2.2
    rw [hwk] at hrule
    rw [hvk]
    filter_upwards [hvert.notMem_of_gap hm.le,
      hvert.leftCount_gap hS hr (hz.event k hk).1 (hfin _) (hz.regular_row hk) hm.le,
      (tendsto_im_ray (gap_mem hm.le)).eventually (habove k hk)] with u h1 h2 h3
    rw [← gapDir] at h3
    rw [heq _ h3.1, rowColour_eq h3.2 (h2.trans (by rw [hpos])) (iff_of_false h1 not_false)]
    exact (hrule.2 m hm).symm
  · obtain ⟨k, hk, p, hvk, hwk, hpos, hvert⟩ := hvertex i hi
    have hrule := (hT k hk).2.2
    rw [hwk] at hrule
    rw [hvk]
    filter_upwards [hvert.mem_of_mark hm,
      hvert.leftCount_mark hS hr (hz.event k hk).1 (hfin _) (hz.regular_row hk) hm,
      (tendsto_im_ray (mark_mem hm)).eventually (habove k hk)] with u h1 h2 h3
    rw [← markDir_eq] at h3
    rw [heq _ h3.1, rowColour_eq h3.2 (h2.trans (by rw [hpos])) (iff_of_true h1 trivial)]
    exact (hrule m hm).symm
  · have h1 : ∀ᶠ y in atTop, ∀ k ∈ {k | k < w.length}, (z k).im < y := by
      rw [eventually_all_finite (finite_lt_nat _)]
      exact fun k _ => eventually_gt_atTop _
    filter_upwards [h1] with y hy a
    rw [heq ⟨a, y⟩ fun k hk => (hy k hk).ne]
    exact rowColour_eq (storey_eq hz.im_lt le_rfl fun k hk => iff_of_true (hy k hk) hk) rfl Iff.rfl

end PlaneColouring

end FurtherNotions.PlanarIsotopy
