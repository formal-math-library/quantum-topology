/-
Two parallel strands along a ribbon, joined to one ribbon.
-/
import Canon.Lemmas.FurtherNotions.CubeReplace.AllCubes
import Canon.Lemmas.FurtherNotions.KirbyCable.Inside
import Canon.Lemmas.FurtherNotions.KirbyCable.JoinedArc

/-!
# Two parallel strands and one ribbon of their colour

A closed path in a ribbon diagram runs through coupons, and its ribbons have the colour of two
strands.  In another diagram two parallel strands take its place.  The value is the same.

## Main definitions

* `FurtherNotions.KirbyCable.IsCubes`: disjoint embedded cubes.
* `FurtherNotions.KirbyCable.arm`: two parallel strands that are joined near both ends of a box.

## Main results

* `FurtherNotions.KirbyCable.exists_presentedVal_eq_of_cabled`: the values are equal.
-/

open CategoryTheory Set RibbonGraphB
open FurtherNotions.KirbyPlug FurtherNotions.CubeReplace
open scoped ContDiff

noncomputable section

namespace FurtherNotions.KirbyCable

/-- The maps `Φ i` embed the unit cube into the cube of the diagrams, and their images are
disjoint. -/
structure IsCubes {ι : Type*} (Φ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  contDiff : ∀ i, ContDiff ℝ ∞ (Φ i)
  injOn : ∀ i, InjOn (Φ i) (Icc 0 1)
  mem_openCube : ∀ i, ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Φ i x ∈ openCube
  det_pos : ∀ i, ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, 0 < det3 (fderiv ℝ (Φ i) x (1, 0, 0))
    (fderiv ℝ (Φ i) x (0, 1, 0)) (fderiv ℝ (Φ i) x (0, 0, 1))
  disjoint : Pairwise fun i j => Disjoint (Φ i '' Icc 0 1) (Φ j '' Icc 0 1)

section Figures

variable {C : Type*} [Category* C]

/-- The ribbons and coupons of the figure `E` lie in the unit cube. -/
def InCube (E : Figure C) : Prop :=
  (∀ z ∈ E.1, z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1) ∧ ∀ w ∈ E.2, range w.1 ⊆ Icc (0 : ℝ × ℝ × ℝ) 1

variable {E E' : Figure C} {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The image under a map of a figure in the cube lies in the image of the cube. -/
theorem InCube.map (h : InCube E) (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) :
    (∀ z ∈ (E.map Φ).1, z.1 ∈ Φ '' Icc 0 1) ∧ ∀ w ∈ (E.map Φ).2, range w.1 ⊆ Φ '' Icc 0 1 := by
  constructor
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, h.1 z hz, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨q, rfl⟩
    exact ⟨_, h.2 w hw ⟨q, rfl⟩, rfl⟩

/-- The union of two figures in the cube lies in the cube. -/
theorem InCube.sup (h : InCube E) (h' : InCube E') : InCube (E ⊔ E') :=
  ⟨fun z hz => hz.elim (h.1 z) (h'.1 z), fun w hw => hw.elim (h.2 w) (h'.2 w)⟩

/-- The union of a family of figures in the cube lies in the cube. -/
theorem InCube.iSup {ι : Type*} {E : ι → Figure C} (h : ∀ i, InCube (E i)) :
    InCube (⨆ i, E i) := by
  constructor
  · intro z hz
    rw [Prod.fst_iSup] at hz
    obtain ⟨i, hz⟩ := mem_iUnion.1 hz
    exact (h i).1 z hz
  · intro w hw
    rw [Prod.snd_iSup] at hw
    obtain ⟨i, hw⟩ := mem_iUnion.1 hw
    exact (h i).2 w hw

/-- A vertical ribbon at a place in the unit interval, over heights in the unit interval, lies in
the cube. -/
theorem inCube_lineFigure {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (X : C) (b : Bool) {J : Set ℝ}
    (hJ : J ⊆ Icc 0 1) : InCube (lineFigure y X b J) := by
  refine ⟨?_, fun w hw => absurd hw (notMem_empty w)⟩
  rintro _ ⟨z, hz, a, -, c, -, e, rfl⟩
  have h := hJ hz
  exact ⟨⟨by norm_num, hy.1, h.1⟩, by norm_num, hy.2, h.2⟩

/-- The rectangle of a coupon over places and heights in the unit interval lies in the cube. -/
theorem range_couponBox_subset (up : Bool) {x l : ℝ × ℝ} (hx : 0 ≤ x.1 ∧ x.1 ≤ x.2 ∧ x.2 ≤ 1)
    (hl : 0 ≤ l.1 ∧ l.1 ≤ l.2 ∧ l.2 ≤ 1) : range (couponBox up x l) ⊆ Icc 0 1 := by
  rintro _ ⟨⟨q, hq⟩, rfl⟩
  have key : ∀ {u : ℝ} {a : ℝ × ℝ}, u ∈ Icc (0 : ℝ) 1 → 0 ≤ a.1 ∧ a.1 ≤ a.2 ∧ a.2 ≤ 1 →
      a.1 + u * (a.2 - a.1) ∈ Icc (0 : ℝ) 1 ∧ a.2 - u * (a.2 - a.1) ∈ Icc (0 : ℝ) 1 := by
    intro u a hu ha
    have h1 : 0 ≤ u * (a.2 - a.1) := mul_nonneg hu.1 (by linarith)
    have h2 : u * (a.2 - a.1) ≤ a.2 - a.1 := mul_le_of_le_one_left (by linarith) hu.2
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  obtain ⟨h1, h2⟩ := key hq.1 hx
  obtain ⟨h3, h4⟩ := key hq.2 hl
  have h5 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  cases up
  · exact ⟨⟨h5.1, h2.1, h4.1⟩, h5.2, h2.2, h4.2⟩
  · exact ⟨⟨h5.1, h1.1, h3.1⟩, h5.2, h1.2, h3.2⟩

/-- The part outside a set of a union of figures is the union of their parts outside the set. -/
theorem outside_iSup {ι : Sort*} (K : Set (ℝ × ℝ × ℝ)) (T : ι → Figure C) :
    outside K (⨆ i, T i) = ⨆ i, outside K (T i) := by
  refine Prod.ext ?_ ?_
  · ext z
    simp [outside, Prod.fst_iSup]
  · ext w
    simp [outside, Prod.snd_iSup]

variable {κ : Type*} {Ψ : κ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {T U : Figure C} {F : κ → Figure C}

/-- A figure consists of its part outside a union of sets and its parts in these sets. -/
theorem outside_sup_inside (L : κ → Set (ℝ × ℝ × ℝ)) :
    outside (⋃ k, L k) T ⊔ ⨆ k, inside (L k) T = T := by
  refine Prod.ext (Set.ext fun z => ⟨?_, fun hz => ?_⟩) (Set.ext fun w => ⟨?_, fun hw => ?_⟩)
  · rintro (hz | hz)
    · exact hz.1
    · rw [Prod.fst_iSup] at hz
      obtain ⟨k, hz⟩ := mem_iUnion.1 hz
      exact hz.1
  · rw [Prod.fst_sup, Prod.fst_iSup]
    by_cases h : z.1 ∈ ⋃ k, L k
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact Or.inr (mem_iUnion.2 ⟨k, hz, hk⟩)
    · exact Or.inl ⟨hz, h⟩
  · rintro (hw | hw)
    · exact hw.1
    · rw [Prod.snd_iSup] at hw
      obtain ⟨k, hw⟩ := mem_iUnion.1 hw
      exact hw.1
  · rw [Prod.snd_sup, Prod.snd_iSup]
    by_cases h : Disjoint (range w.1) (⋃ k, L k)
    · exact Or.inl ⟨hw, h⟩
    · rw [disjoint_iUnion_right, not_forall] at h
      obtain ⟨k, hk⟩ := h
      exact Or.inr (mem_iUnion.2 ⟨k, hw, not_disjoint_iff_nonempty_inter.1 hk⟩)

/-- The part of a figure in a cube. -/
theorem inside_eq_of_meetsIn {E : Figure C} {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (h : MeetsIn T Φ E) :
    inside (Φ '' Icc 0 1) T = E.map Φ :=
  Prod.ext h.1 h.2

/-- Figures put in disjoint cubes. -/
theorem meetsIn_outside_sup (hΨ : Pairwise fun i j => Disjoint (Ψ i '' Icc 0 1) (Ψ j '' Icc 0 1))
    (hF : ∀ k, InCube (F k)) (k : κ) :
    MeetsIn (outside (⋃ k, Ψ k '' Icc 0 1) U ⊔ ⨆ k, (F k).map (Ψ k)) (Ψ k) (F k) := by
  have hne : ∀ w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C, (range w.1).Nonempty := fun w =>
    ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩, rfl⟩
  refine ⟨Set.ext fun z => ⟨?_, fun hz => ?_⟩, Set.ext fun w => ⟨?_, fun hw => ?_⟩⟩
  · rintro ⟨hz | hz, h⟩
    · exact absurd (mem_iUnion.2 ⟨k, h⟩) hz.2
    · rw [Prod.fst_iSup] at hz
      obtain ⟨j, hz⟩ := mem_iUnion.1 hz
      obtain rfl := hΨ.eq (not_disjoint_iff.2 ⟨_, ((hF j).map _).1 z hz, h⟩)
      exact hz
  · refine ⟨Or.inr ?_, ((hF k).map _).1 z hz⟩
    rw [Prod.fst_iSup]
    exact mem_iUnion.2 ⟨k, hz⟩
  · rintro ⟨hw | hw, h⟩
    · exact absurd (hw.2.mono_right (subset_iUnion _ k)) (not_disjoint_iff_nonempty_inter.2 h)
    · rw [Prod.snd_iSup] at hw
      obtain ⟨j, hw⟩ := mem_iUnion.1 hw
      obtain ⟨x, hx, hxk⟩ := h
      obtain rfl := hΨ.eq (not_disjoint_iff.2 ⟨_, ((hF j).map _).2 w hw hx, hxk⟩)
      exact hw
  · refine ⟨Or.inr ?_, ?_⟩
    · rw [Prod.snd_iSup]
      exact mem_iUnion.2 ⟨k, hw⟩
    · obtain ⟨x, hx⟩ := hne w
      exact ⟨x, hx, ((hF k).map _).2 w hw hx⟩

/-- The part of a figure outside the cubes in which other figures have been put. -/
theorem outside_outside_sup (hF : ∀ k, InCube (F k)) : outside (⋃ k, Ψ k '' Icc 0 1)
    (outside (⋃ k, Ψ k '' Icc 0 1) U ⊔ ⨆ k, (F k).map (Ψ k)) =
      outside (⋃ k, Ψ k '' Icc 0 1) U := by
  have h : ∀ k, outside (⋃ k, Ψ k '' Icc 0 1) ((F k).map (Ψ k)) = ⊥ := by
    refine fun k => Prod.ext (eq_empty_of_forall_notMem ?_) (eq_empty_of_forall_notMem ?_)
    · exact fun z hz => hz.2 (mem_iUnion.2 ⟨k, ((hF k).map _).1 z hz.1⟩)
    · refine fun w hw => disjoint_left.1 hw.2 (mem_range_self ⟨0, ⟨le_rfl, zero_le_one⟩, le_rfl,
        zero_le_one⟩) (mem_iUnion.2 ⟨k, ((hF k).map _).2 w hw.1 (mem_range_self _)⟩)
  rw [outside_sup, outside_outside, union_self, outside_iSup]
  simp [h]

end Figures

attribute [local instance] KirbyValue.rightRigidCategory

variable {N : ℕ}

/-- A ribbon that is split into strands between two coupons lies in the cube. -/
theorem inCube_splitArc {n : ℕ} (up up' : Bool) {x l r : ℝ × ℝ}
    (hx : 0 < x.1 ∧ x.1 < x.2 ∧ x.2 < 1) (hl : 0 < l.1 ∧ l.1 < l.2) (hlr : l.2 < r.1)
    (hr : r.1 < r.2 ∧ r.2 < 1) {p : ℝ} (hp : p ∈ Ioo x.1 x.2) (d : Bool) {q : Fin n → ℝ}
    (hq : ∀ i, q i ∈ Ioo x.1 x.2) (b : Fin n → Bool) :
    InCube (splitArc up up' x l r p d q b : Figure (KirbyFeet N)) := by
  have hx' : ∀ {y}, y ∈ Ioo x.1 x.2 → y ∈ Icc (0 : ℝ) 1 := fun hy =>
    ⟨hx.1.le.trans hy.1.le, hy.2.le.trans hx.2.2.le⟩
  have h0 : 0 < l.2 := hl.1.trans hl.2
  have h1 : r.1 < 1 := hr.1.trans hr.2
  have h2 := h0.trans hlr
  have h3 := hlr.trans h1
  refine (((inCube_lineFigure (hx' hp) _ _ (Icc_subset_Icc_right (hl.2.trans h3).le)).sup
    (inCube_lineFigure (hx' hp) _ _ (Icc_subset_Icc_left (h2.trans hr.1).le))).sup
    (InCube.iSup fun i => inCube_lineFigure (hx' (hq i)) _ _ (Icc_subset_Icc h0.le h1.le))).sup
      ⟨fun z hz => absurd hz (notMem_empty z), ?_⟩
  rintro w (rfl | rfl)
  exacts [range_couponBox_subset _ ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩ ⟨hl.1.le, hl.2.le, h3.le⟩,
    range_couponBox_subset _ ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩ ⟨h2.le, hr.1.le, hr.2.le⟩]

section

variable {A B : Boundary (KirbyFeet N)} (hA : A.IsCentred) (hB : B.IsCentred) {κ : Type*} [Finite κ]
  {Ψ : κ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

include hA hB in
/-- **Arcs of parallel strands joined to ribbons**, in finitely many boxes. -/
theorem exists_joined_all {n : ℕ} (hΨ : IsCubes Ψ) (T : Diagram A B) (up up' : κ → Bool)
    {x l r : ℝ × ℝ} (hx : 0 < x.1 ∧ x.1 < x.2 ∧ x.2 < 1) (hl : 0 < l.1 ∧ l.1 < l.2)
    (hlr : l.2 < r.1) (hr : r.1 < r.2 ∧ r.2 < 1) {p : ℝ} (hp : p ∈ Ioo x.1 x.2) (d : Bool)
    {q : Fin n → ℝ} (hq : ∀ i, q i ∈ Ioo x.1 x.2) (hq' : StrictMono q) (b : Fin n → Bool)
    (hin : ∀ k, MeetsIn T.figure (Ψ k) (splitArc (up k) (up' k) x l r p d q b)) :
    ∃ T' : Diagram A B, T'.figure = outside (⋃ k, Ψ k '' Icc 0 1) T.figure ⊔
        ⨆ k, (lineFigure p (KirbyPlug.strands n : KirbyFeet N) d (Icc 0 1)).map (Ψ k) ∧
      T'.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB =
        T.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB := by
  classical
  have := Fintype.ofFinite κ
  let L : Figure (KirbyFeet N) := lineFigure p (KirbyPlug.strands n) d (Icc 0 1)
  have hx' : ∀ {y}, y ∈ Ioo x.1 x.2 → y ∈ Icc (0 : ℝ) 1 := fun hy =>
    ⟨hx.1.le.trans hy.1.le, hy.2.le.trans hx.2.2.le⟩
  have hL : InCube L := inCube_lineFigure (hx' hp) _ _ le_rfl
  suffices h : ∀ s : Finset κ, ∃ T' : Diagram A B, T'.figure =
      outside (⋃ k ∈ s, Ψ k '' Icc 0 1) T.figure ⊔ ⨆ k ∈ s, L.map (Ψ k) ∧
        T'.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB =
          T.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨T, ?_, rfl⟩
    rw [outside_eq_self (by simp) (by simp)]
    simp
  | insert j s hj ih =>
    obtain ⟨T', hf, hv⟩ := ih
    have hU : ∀ z ∈ (⨆ k ∈ s, L.map (Ψ k)).1, z.1 ∉ Ψ j '' Icc 0 1 := fun z hz hzj => by
      simp only [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
      obtain ⟨i, hi, hz⟩ := hz
      exact disjoint_left.1 (hΨ.disjoint (ne_of_mem_of_not_mem hi hj)) ((hL.map _).1 z hz) hzj
    have hU' : ∀ w ∈ (⨆ k ∈ s, L.map (Ψ k)).2, Disjoint (range w.1) (Ψ j '' Icc 0 1) :=
      fun w hw => by
        simp only [Prod.snd_iSup, iSup_eq_iUnion, mem_iUnion] at hw
        obtain ⟨i, hi, hw⟩ := hw
        exact (hΨ.disjoint (ne_of_mem_of_not_mem hi hj)).mono_left ((hL.map _).2 w hw)
    have hL' : Disjoint (Ψ j '' Icc 0 1) (⋃ k ∈ s, Ψ k '' Icc 0 1) :=
      disjoint_iUnion₂_right.2 fun i hi => hΨ.disjoint (ne_of_mem_of_not_mem hi hj).symm
    obtain ⟨T'', hf', hv'⟩ := exists_joined hA hB T' (hΨ.contDiff j) (hΨ.injOn j)
      (hΨ.mem_openCube j) (hΨ.det_pos j) (up j) (up' j) hx hl hlr hr hp d hq hq' b
      (hf ▸ (hin j).outside_sup ((inCube_splitArc (up j) (up' j) hx hl hlr hr hp d hq b).map _).2
        hL' hU hU')
    have h1 : T''.figure = outside (Ψ j '' Icc 0 1) T'.figure ⊔ L.map (Ψ j) := by
      refine hf'.trans (Prod.ext rfl ?_)
      change _ = _ ∪ _ '' ∅
      rw [image_empty, union_empty]
      rfl
    refine ⟨T'', ?_, hv'.trans hv⟩
    rw [h1, hf, outside_sup, outside_outside, outside_eq_self hU hU', Finset.set_biUnion_insert,
      Finset.iSup_insert, sup_assoc, sup_comm (a := L.map (Ψ j))]

end

variable (N) in
/-- Near the end `e` of a box a vertical ribbon is split into two strands.  The first strand runs
downwards and the second one upwards. -/
def armEnd (e up : Bool) : Figure (KirbyFeet N) :=
  lineFigure (3 / 4) (KirbyPlug.strands 2) true (if e then Icc (14 / 15) 1 else Icc 0 (1 / 15)) ⊔
    (⨆ i, lineFigure (![1 / 4, 3 / 4] i) (KirbyPlug.strands 1) (![false, true] i)
      (if e then Icc (2 / 3) (4 / 5) else Icc (1 / 5) (1 / 3))) ⊔
    (∅, {(couponBox up (1 / 8, 7 / 8) (if e then (4 / 5, 14 / 15) else (1 / 15, 1 / 5)),
      Arrow.mk (𝟙 (KirbyPlug.strands 2 : KirbyFeet N)))})

variable (N) in
/-- The two strands in the middle of the box. -/
def armMiddle : Figure (KirbyFeet N) :=
  ⨆ i, lineFigure (![1 / 4, 3 / 4] i) (KirbyPlug.strands 1) (![false, true] i) (Ioo (1 / 3) (2 / 3))

variable (N) in
/-- A vertical ribbon in a box that is split into two strands between two coupons. -/
def arm (up : Bool → Bool) : Figure (KirbyFeet N) :=
  splitArc (up false) (up true) (1 / 8, 7 / 8) (1 / 15, 1 / 5) (4 / 5, 14 / 15) (3 / 4) true
    ![1 / 4, 3 / 4] ![false, true]

/-- The ribbon that is split into two strands consists of the middle of the box and its two ends. -/
theorem arm_eq (up : Bool → Bool) :
    arm N up = armMiddle N ⊔ ⨆ e, armEnd N e (up e) := by
  have h1 : Icc (1 / 5 : ℝ) (4 / 5) = Ioo (1 / 3) (2 / 3) ∪ (Icc (2 / 3) (4 / 5) ∪
      Icc (1 / 5) (1 / 3)) := by
    ext x
    simp only [mem_union, mem_Icc, mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩
      rcases le_or_gt x (1 / 3) with h3 | h3
      · exact Or.inr (Or.inr ⟨h1, h3⟩)
      · rcases le_or_gt (2 / 3) x with h4 | h4
        · exact Or.inr (Or.inl ⟨h4, h2⟩)
        · exact Or.inl ⟨h3, h4⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  have h2 : ∀ a b : (unitSquare → ℝ × ℝ × ℝ) × Arrow (KirbyFeet N),
      ((∅, {a, b}) : Figure (KirbyFeet N)) = (∅, {b}) ⊔ (∅, {a}) := fun a b =>
    Prod.ext (union_self _).symm ((pair_comm a b).trans (insert_eq b {a}))
  rw [arm, splitArc, armMiddle, iSup_bool_eq, armEnd, armEnd, h2]
  simp only [h1, lineFigure_union, iSup_sup_eq, if_true, Bool.false_eq_true, if_false]
  ac_rfl

variable {A B : Boundary (KirbyFeet N)} (hA : A.IsCentred) (hB : B.IsCentred) {ι κ : Type*}
  [Finite ι] [Finite κ] {Φ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {Ψ : κ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

include hA hB in
/-- **Two parallel strands have the value of one ribbon.** -/
theorem exists_presentedVal_eq_of_cabled {D : Figure (KirbyFeet N)} {D' : Diagram A B}
    (hΦ : IsCubes Φ)
    {X Y : ι → Boundary (KirbyFeet N)} (hX : ∀ i, (X i).IsCentred) (hY : ∀ i, (Y i).IsCentred)
    (E F : ∀ i, Diagram (X i) (Y i)) (hE : ∀ i, MeetsIn D'.figure (Φ i) (E i).figure)
    (hup : ∀ i c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (fun q => Φ i ((F i).plaque c q)) q (0, 1)).2.2)
    (hEF : ∀ i, (E i).presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist)
      (hX i) (hY i) = (F i).presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist)
      (hX i) (hY i))
    (hΨ : IsCubes Ψ) (cube : κ × Bool → ι) (up : κ → Bool → Bool)
    (hF : ∀ i, (F i).figure.map (Φ i) = outside (⋃ k, Ψ k '' Icc 0 1) (inside (Φ i '' Icc 0 1)
      D) ⊔ ⨆ x ∈ cube ⁻¹' {i}, (armEnd N x.2 (up x.1 x.2)).map (Ψ x.1))
    (hD : ∀ k, MeetsIn D (Ψ k)
      (lineFigure (3 / 4) (KirbyPlug.strands 2 : KirbyFeet N) true (Icc 0 1)))
    (hDD' : outside (⋃ i, Φ i '' Icc 0 1) D'.figure =
      outside ((⋃ i, Φ i '' Icc 0 1) ∪ ⋃ k, Ψ k '' Icc 0 1) D ⊔
        ⨆ k, (armMiddle N).map (Ψ k)) :
    ∃ D₀ : Diagram A B, D₀.figure = D ∧
      D₀.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB =
        D'.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB := by
  have h0 : ∀ i : Fin 2, (![1 / 4, 3 / 4] i : ℝ) ∈ Ioo (1 / 8 : ℝ) (7 / 8) := by
    intro i
    fin_cases i <;> norm_num
  have harm : ∀ k, InCube (arm N (up k)) := fun k => inCube_splitArc _ _ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) true h0 _
  obtain ⟨T₁, hT₁, hv₁⟩ := exists_replaced_all
    (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hΦ.contDiff hΦ.injOn
    hΦ.mem_openCube hΦ.det_pos hΦ.disjoint hA hB hX hY D' E F hE hup hEF
  have h₁ : T₁.figure = outside (⋃ k, Ψ k '' Icc 0 1) D ⊔ ⨆ k, (arm N (up k)).map (Ψ k) := by
    have h2 := congrArg (outside (⋃ k, Ψ k '' Icc 0 1))
      (outside_sup_inside (T := D) fun i => Φ i '' Icc 0 1)
    rw [outside_sup, outside_outside, outside_iSup] at h2
    rw [hT₁, hDD', ← h2, union_comm]
    simp only [hF, iSup_sup_eq, arm_eq, Figure.map_sup, Figure.map_iSup]
    have h3 : ⨆ i, ⨆ x ∈ cube ⁻¹' {i}, (armEnd N x.2 (up x.1 x.2)).map (Ψ x.1) =
        ⨆ k, ⨆ e, (armEnd N e (up k e)).map (Ψ k) := by
      rw [iSup_comm]
      simp only [mem_preimage, mem_singleton_iff, iSup_iSup_eq_right]
      exact iSup_prod
    rw [h3]
    ac_rfl
  obtain ⟨T₂, hT₂, hv₂⟩ := exists_joined_all hA hB hΨ T₁ (fun k => up k false) (fun k => up k true)
    (x := (1 / 8, 7 / 8)) (l := (1 / 15, 1 / 5)) (r := (4 / 5, 14 / 15)) (p := 3 / 4)
    (q := ![1 / 4, 3 / 4]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    true h0 (by simp [StrictMono, Fin.forall_fin_two]; norm_num) ![false, true] fun k => by
      rw [h₁]
      exact meetsIn_outside_sup hΨ.disjoint harm k
  refine ⟨T₂, ?_, hv₂.trans hv₁⟩
  rw [hT₂, h₁, outside_outside_sup harm]
  conv_rhs => rw [← outside_sup_inside (T := D) fun k => Ψ k '' Icc 0 1]
  simp only [fun k => inside_eq_of_meetsIn (hD k)]

end FurtherNotions.KirbyCable

end
