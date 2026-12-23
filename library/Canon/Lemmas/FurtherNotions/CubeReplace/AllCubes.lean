/-
The contents of several cubes of a ribbon diagram replaced by other diagrams.
-/
import Canon.Lemmas.FurtherNotions.CubeReplace.Exists

/-!
# Replacing the contents of several cubes

A ribbon diagram consists, in finitely many disjoint embedded cubes, of given diagrams.  They are
replaced by diagrams of the same values, and the value of the whole diagram does not change.

## Main definitions

* `FurtherNotions.CubeReplace.outside`: the part of a figure outside a set.
* `FurtherNotions.CubeReplace.MeetsIn`: what a figure is in a cube.

## Main results

* `FurtherNotions.CubeReplace.exists_contents_replaced`: the new diagram, for contents with any values.
* `FurtherNotions.CubeReplace.exists_replaced_all`: the new diagram and its value.
* `FurtherNotions.CubeReplace.outside_and_meetsIn_of_figure_eq`: what this diagram is outside the cubes
  and in them.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherNotions.CubeReplace

section

variable {C : Type u} [Category.{v} C]

/-- The part of a figure outside a set. -/
def outside (K : Set (ℝ × ℝ × ℝ)) (T : Figure C) : Figure C :=
  ({z | z ∈ T.1 ∧ z.1 ∉ K}, {w | w ∈ T.2 ∧ Disjoint (range w.1) K})

/-- In the image of the cube under `Φ` the figure `T` is the image of the figure `E`. -/
def MeetsIn (T : Figure C) (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (E : Figure C) : Prop :=
  {z | z ∈ T.1 ∧ z.1 ∈ Φ '' Icc 0 1} = (E.map Φ).1 ∧
    {w | w ∈ T.2 ∧ (range w.1 ∩ Φ '' Icc 0 1).Nonempty} = (E.map Φ).2

variable {K L : Set (ℝ × ℝ × ℝ)} {T U : Figure C} {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {E : Figure C}

/-- The part outside a set of the union of two figures is the union of their parts outside the set.
-/
theorem outside_sup : outside K (T ⊔ U) = outside K T ⊔ outside K U :=
  Prod.ext (Set.ext fun _ => or_and_right) (Set.ext fun _ => or_and_right)

/-- The part outside `K` of the part outside `L` is the part outside the union of `K` and `L`. -/
theorem outside_outside : outside K (outside L T) = outside (K ∪ L) T := by
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
  · simp only [outside, mem_ofPred_eq, mem_union, not_or]
    tauto
  · simp only [outside, mem_ofPred_eq, disjoint_union_right]
    tauto

/-- A figure that does not meet a set is its own part outside the set. -/
theorem outside_eq_self (h : ∀ z ∈ T.1, z.1 ∉ K) (h' : ∀ w ∈ T.2, Disjoint (range w.1) K) :
    outside K T = T :=
  Prod.ext (Set.ext fun z => ⟨fun hz => hz.1, fun hz => ⟨hz, h z hz⟩⟩)
    (Set.ext fun w => ⟨fun hw => hw.1, fun hw => ⟨hw, h' w hw⟩⟩)

/-- What a figure is in a cube does not depend on its part outside the cube. -/
theorem MeetsIn.outside_sup (h : MeetsIn T Φ E) (hE : ∀ w ∈ (E.map Φ).2, range w.1 ⊆ Φ '' Icc 0 1)
    (hL : Disjoint (Φ '' Icc 0 1) L) (hU : ∀ z ∈ U.1, z.1 ∉ Φ '' Icc 0 1)
    (hU' : ∀ w ∈ U.2, Disjoint (range w.1) (Φ '' Icc 0 1)) : MeetsIn (outside L T ⊔ U) Φ E := by
  refine ⟨Eq.trans (Set.ext fun z => ⟨?_, fun hz => ?_⟩) h.1,
    Eq.trans (Set.ext fun w => ⟨?_, fun hw => ?_⟩) h.2⟩
  · rintro ⟨hz | hz, hz'⟩
    exacts [⟨hz.1, hz'⟩, absurd hz' (hU z hz)]
  · exact ⟨Or.inl ⟨hz.1, disjoint_left.1 hL hz.2⟩, hz.2⟩
  · rintro ⟨hw | hw, hw'⟩
    exacts [⟨hw.1, hw'⟩, absurd (hU' w hw).inter_eq hw'.ne_empty]
  · exact ⟨Or.inl ⟨hw.1, hL.mono_left (hE w (h.2 ▸ hw))⟩, hw.2⟩

end

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The image of a diagram lies in the image of the cube. -/
theorem map_subset {X Y : Boundary C} (F : Diagram X Y) (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) :
    (∀ z ∈ (F.figure.map Φ).1, z.1 ∈ Φ '' Icc 0 1) ∧
      ∀ w ∈ (F.figure.map Φ).2, range w.1 ⊆ Φ '' Icc 0 1 := by
  constructor
  · rintro _ ⟨_, ⟨r, s, hs, -, -, -, -, -, rfl⟩, rfl⟩
    exact ⟨_, Data.strand_mem_Icc F r hs, rfl⟩
  · rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩ _ ⟨q, rfl⟩
    exact ⟨_, openCube_subset_Icc (F.plaque_mem_openCube c q q.2), rfl⟩

/-- When the contents of disjoint cubes of a figure are replaced, the figure is the old one outside
the cubes, and in the cubes it has the new contents. -/
theorem outside_and_meetsIn_of_figure_eq {ι : Type*} {Φ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hdisj : Pairwise fun i j => Disjoint (Φ i '' Icc 0 1) (Φ j '' Icc 0 1)) {X Y : ι → Boundary C}
    {F : ∀ i, Diagram (X i) (Y i)} {T T' : Figure C}
    (h : T' = outside (⋃ i, Φ i '' Icc 0 1) T ⊔ ⨆ i, (F i).figure.map (Φ i)) :
    outside (⋃ i, Φ i '' Icc 0 1) T' = outside (⋃ i, Φ i '' Icc 0 1) T ∧
      ∀ i, MeetsIn T' (Φ i) (F i).figure := by
  have h1 (z) : z ∈ T'.1 ↔ (z ∈ T.1 ∧ z.1 ∉ ⋃ i, Φ i '' Icc 0 1) ∨
      ∃ i, z ∈ ((F i).figure.map (Φ i)).1 := by
    rw [h]
    simp [outside, Prod.fst_iSup]
  have h2 (w) : w ∈ T'.2 ↔ (w ∈ T.2 ∧ Disjoint (range w.1) (⋃ i, Φ i '' Icc 0 1)) ∨
      ∃ i, w ∈ ((F i).figure.map (Φ i)).2 := by
    rw [h]
    simp [outside, Prod.snd_iSup]
  have h3 {i} {w} (hw : w ∈ ((F i).figure.map (Φ i)).2) : (range w.1 ∩ Φ i '' Icc 0 1).Nonempty :=
    have h4 := mem_range_self (f := w.1) ⟨0, ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
    ⟨_, h4, (map_subset _ _).2 w hw h4⟩
  refine ⟨Prod.ext (Set.ext fun z => ⟨fun hz => ?_, fun hz => ⟨(h1 z).2 (.inl hz), hz.2⟩⟩)
    (Set.ext fun w => ⟨fun hw => ?_, fun hw => ⟨(h2 w).2 (.inl hw), hw.2⟩⟩), fun i => ⟨Set.ext
      fun z => ⟨fun hz => ?_, fun hz => ⟨(h1 z).2 (.inr ⟨i, hz⟩), (map_subset _ _).1 z hz⟩⟩, Set.ext
        fun w => ⟨fun hw => ?_, fun hw => ⟨(h2 w).2 (.inr ⟨i, hw⟩), h3 hw⟩⟩⟩⟩
  · obtain h4 | ⟨i, h4⟩ := (h1 z).1 hz.1
    exacts [h4, absurd (mem_iUnion.2 ⟨i, (map_subset _ _).1 z h4⟩) hz.2]
  · obtain h4 | ⟨i, h4⟩ := (h2 w).1 hw.1
    exacts [h4, absurd (hw.2.mono_right (subset_iUnion _ i))
      (not_disjoint_iff_nonempty_inter.2 (h3 h4))]
  · obtain h4 | ⟨j, h4⟩ := (h1 z).1 hz.1
    · exact absurd (mem_iUnion.2 ⟨i, hz.2⟩) h4.2
    · by_cases h5 : i = j
      exacts [h5 ▸ h4, absurd ((map_subset _ _).1 z h4) (disjoint_left.1 (hdisj h5) hz.2)]
  · obtain h4 | ⟨j, h4⟩ := (h2 w).1 hw.1
    · exact absurd (h4.2.mono_right (subset_iUnion _ i)) (not_disjoint_iff_nonempty_inter.2 hw.2)
    · by_cases h5 : i = j
      · exact h5 ▸ h4
      · obtain ⟨x, hx, hx'⟩ := hw.2
        exact absurd ((map_subset _ _).2 w h4 hx) (disjoint_left.1 (hdisj h5) hx')

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ) {ι : Type*} [Finite ι] {Φ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  (hΦ : ∀ i, ContDiff ℝ ∞ (Φ i)) (hinj : ∀ i, InjOn (Φ i) (Icc 0 1))
  (hmem : ∀ i, ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Φ i x ∈ openCube)
  (hdet : ∀ i, ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, 0 < det3 (fderiv ℝ (Φ i) x (1, 0, 0))
    (fderiv ℝ (Φ i) x (0, 1, 0)) (fderiv ℝ (Φ i) x (0, 0, 1)))
  (hdisj : Pairwise fun i j => Disjoint (Φ i '' Icc 0 1) (Φ j '' Icc 0 1)) {A B : Boundary C}
  (hA : A.IsCentred) (hB : B.IsCentred) {X Y : ι → Boundary C} (hX : ∀ i, (X i).IsCentred)
  (hY : ∀ i, (Y i).IsCentred) (T : Diagram A B) (E F : ∀ i, Diagram (X i) (Y i))
  (hin : ∀ i, MeetsIn T.figure (Φ i) (E i).figure)
  (hup : ∀ i c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (fun q => Φ i ((F i).plaque c q)) q (0, 1)).2.2)

include hΦ hinj hmem hdet hdisj hin hup

/-- **The contents of disjoint cubes replaced.**  If the new contents have the same values, so has
the new diagram. -/
theorem exists_contents_replaced :
    ∃ T' : Diagram A B,
      T'.figure = outside (⋃ i, Φ i '' Icc 0 1) T.figure ⊔ ⨆ i, (F i).figure.map (Φ i) ∧
        ((∀ i, (E i).presentedVal hθ (hX i) (hY i) = (F i).presentedVal hθ (hX i) (hY i)) →
          T'.presentedVal hθ hA hB = T.presentedVal hθ hA hB) := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ T' : Diagram A B, T'.figure =
      outside (⋃ i ∈ s, Φ i '' Icc 0 1) T.figure ⊔ ⨆ i ∈ s, (F i).figure.map (Φ i) ∧
        ((∀ i ∈ s, (E i).presentedVal hθ (hX i) (hY i) = (F i).presentedVal hθ (hX i) (hY i)) →
          T'.presentedVal hθ hA hB = T.presentedVal hθ hA hB) by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨T, ?_, fun _ => rfl⟩
    rw [outside_eq_self (by simp) (by simp)]
    simp
  | insert j s hj ih =>
    obtain ⟨T', hf, hv⟩ := ih
    have hU : ∀ z ∈ (⨆ i ∈ s, (F i).figure.map (Φ i)).1, z.1 ∉ Φ j '' Icc 0 1 := fun z hz hzj => by
      simp only [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
      obtain ⟨i, hi, hz⟩ := hz
      exact disjoint_left.1 (hdisj (ne_of_mem_of_not_mem hi hj)) ((map_subset _ _).1 z hz) hzj
    have hU' : ∀ w ∈ (⨆ i ∈ s, (F i).figure.map (Φ i)).2, Disjoint (range w.1) (Φ j '' Icc 0 1) :=
      fun w hw => by
        simp only [Prod.snd_iSup, iSup_eq_iUnion, mem_iUnion] at hw
        obtain ⟨i, hi, hw⟩ := hw
        exact (hdisj (ne_of_mem_of_not_mem hi hj)).mono_left ((map_subset _ _).2 w hw)
    have hL : Disjoint (Φ j '' Icc 0 1) (⋃ i ∈ s, Φ i '' Icc 0 1) :=
      disjoint_iUnion₂_right.2 fun i hi => hdisj (ne_of_mem_of_not_mem hi hj).symm
    have h0 := hf ▸ (hin j).outside_sup (map_subset _ _).2 hL hU hU'
    obtain ⟨T'', hf', hv'⟩ : ∃ T'' : Diagram A B, T''.figure =
        outside (Φ j '' Icc 0 1) T'.figure ⊔ (F j).figure.map (Φ j) ∧
          ((E j).presentedVal hθ (hX j) (hY j) = (F j).presentedVal hθ (hX j) (hY j) →
            T''.presentedVal hθ hA hB = T'.presentedVal hθ hA hB) := by
      by_cases h : (E j).presentedVal hθ (hX j) (hY j) = (F j).presentedVal hθ (hX j) (hY j)
      · obtain ⟨T'', h1, h2⟩ := exists_replaced_presentedVal_eq hθ (hΦ j) (hinj j) (hmem j) (hdet j)
          hA hB (hX j) (hY j) T' (E j) (F j) h0 (hup j) h
        exact ⟨T'', h1, fun _ => h2⟩
      · obtain ⟨T'', h1⟩ := exists_replaced (hΦ j) (hinj j) (hmem j) (hdet j) T' (E j) (F j) h0
          (hup j)
        exact ⟨T'', h1, fun h2 => absurd h2 h⟩
    refine ⟨T'', (hf'.trans (congrArg (fun U => outside (Φ j '' Icc 0 1) U ⊔
      (F j).figure.map (Φ j)) hf)).trans ?_, fun h => (hv' (h j (Finset.mem_insert_self j s))).trans
        (hv fun i hi => h i (Finset.mem_insert_of_mem hi))⟩
    rw [outside_sup, outside_outside, outside_eq_self hU hU', Finset.set_biUnion_insert,
      Finset.iSup_insert, sup_assoc, sup_comm (a := (F j).figure.map (Φ j))]

/-- **The contents of disjoint cubes replaced** by contents with the same values. -/
theorem exists_replaced_all
    (hE : ∀ i, (E i).presentedVal hθ (hX i) (hY i) = (F i).presentedVal hθ (hX i) (hY i)) :
    ∃ T' : Diagram A B,
      T'.figure = outside (⋃ i, Φ i '' Icc 0 1) T.figure ⊔ ⨆ i, (F i).figure.map (Φ i) ∧
        T'.presentedVal hθ hA hB = T.presentedVal hθ hA hB :=
  (exists_contents_replaced hθ hΦ hinj hmem hdet hdisj hA hB hX hY T E F hin hup).imp fun _ h =>
    ⟨h.1, h.2 hE⟩

end FurtherNotions.CubeReplace

end
