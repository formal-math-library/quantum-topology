/-
The sphere divided by a circle of wall, with room for an equator.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.CircleWall

/-!
# A circle between two apices

The double cone from `8` and `6` over the circle `0, 2, 4` is a sphere, which the circle divides
into the first region of a wall around `8` and the second around `6`; every vertex of the circle
is joined to both apices by edges in the two regions.

## Main results

* `FurtherTheory.RTDefect.isDefectSphere_of_link`: with a surface label a shaded sphere is a
  decorated sphere if its links are the models.
* `FurtherTheory.RTDefect.isDefectSphere_bipyramid`: the double cone with a surface label.
-/

open Finset

noncomputable section

universe u

namespace FurtherTheory.RTDefect

open DefectTQFT DefectTQFT.RTDefect DefectTQFT.StratifiedComplex

/-- The shade of a simplex. -/
def coneShade (s : Finset ℕ) : Option (Σ i, Shade i) :=
  if s.Nonempty ∧ s ⊆ ({0, 2, 4, 6, 8} : Finset ℕ) ∧ ¬ ({0, 2, 4} : Finset ℕ) ⊆ s ∧
      ¬ ({6, 8} : Finset ℕ) ⊆ s then
    if s ⊆ ({0, 2, 4} : Finset ℕ) then some wallShade else some (regionShade (decide (6 ∈ s)))
  else none

/-- The signs: the circle runs `0, 2, 4` with the apex `8` on its left. -/
def coneSign (s : Finset ℕ) : ℤˣ :=
  (if 6 ∈ s then -1 else 1) * if ({0, 4} : Finset ℕ) ⊆ s then -1 else 1

/-- Where there is a simplex. -/
theorem isSome_coneShade {s : Finset ℕ} :
    (coneShade s).isSome ↔ s.Nonempty ∧ s ⊆ ({0, 2, 4, 6, 8} : Finset ℕ) ∧
      ¬ ({0, 2, 4} : Finset ℕ) ⊆ s ∧ ¬ ({6, 8} : Finset ℕ) ⊆ s := by
  unfold coneShade
  split_ifs with h <;> simp [h]

/-- The shaded double cone. -/
def bipyramid : StratifiedComplex Shade 1 where
  label := coneShade
  label_empty := by simp [coneShade]
  finite_faces := (({0, 2, 4, 6, 8} : Finset ℕ).powerset.finite_toSet).subset fun s hs =>
    mem_powerset.2 (isSome_coneShade.1 hs).2.1
  isSome_of_subset s t hs hts ht :=
    have h := isSome_coneShade.1 hs
    isSome_coneShade.2 ⟨ht, hts.trans h.2.1, fun h' => h.2.2.1 (h'.trans hts),
      fun h' => h.2.2.2 (h'.trans hts)⟩
  card_le s x hx := by
    have key : ∀ s ∈ ({0, 2, 4, 6, 8} : Finset ℕ).powerset,
        ((coneShade s).all fun x => decide (s.card + 1 ≤ (x.1 : ℕ) + 1)) = true := by
      decide +kernel
    have h := key s (mem_powerset.2 (isSome_coneShade.1 (by rw [hx]; rfl)).2.1)
    rw [hx] at h
    simpa using h
  orient := topOrient coneShade 1 coneSign
  orient_eq_one := topOrient_eq_one _ _ _

/-- Its signs. -/
theorem hasSigns_bipyramid : HasSigns bipyramid coneSign :=
  fun _ ⟨x, hx, hc⟩ => if_pos ⟨x, hx, hc⟩

/-- Its vertices. -/
theorem liesIn_bipyramid : LiesIn bipyramid {0, 2, 4, 6, 8} :=
  fun _ hs => (isSome_coneShade.1 hs).2.1

/-- The circle around a point of a region. -/
abbrev apexModel (b : Bool) (o : ℤˣ) : StratifiedComplex Shade 2 :=
  joinSphere 2 (regionShade b) o (StratifiedComplex.empty Shade 4)

/-- Its signs. -/
theorem hasSigns_apexModel (b : Bool) (o : ℤˣ) : HasSigns (apexModel b o) fun u =>
    o * (-1) ^ ((range 3 \ evenPart u).sum id) * (if oddPart u = ∅ then 1 else -1) *
      shuffleSign ((oddPart u).image (2 * · + 1)) ((evenPart u).image (2 * ·)) :=
  HasSigns.joinSphere (c := 2) (x := regionShade b) (gS := fun _ => 1) (fun _ => rfl) o

/-- Its vertices. -/
theorem liesIn_apexModel (b : Bool) (o : ℤˣ) : LiesIn (apexModel b o) {0, 2, 4} := fun u hu =>
  (LiesIn.joinSphere (c := 2) (x := regionShade b) (S := StratifiedComplex.empty Shade 4)
    (V := ∅) (fun s hs => by simp [mem_faces, StratifiedComplex.empty] at hs) o u hu).trans
    (by cases b <;> decide)

/-- The link of an apex is a circle in its region. -/
theorem exists_link_apex : ∀ v ∈ ({6, 8} : Finset ℕ), ∃ o : ℤˣ,
    Equivalent (bipyramid.link v) (apexModel (decide (v = 6)) o) := by
  intro v hv
  refine ⟨if v = 6 then -1 else 1, equivalent_of_table (hasSigns_bipyramid.link v)
    (hasSigns_apexModel _ _) (liesIn_bipyramid.link v) (liesIn_apexModel _ _)
    (f := fun w => if w = 6 ∨ w = 8 then 20 else w) ?_ ?_ ?_⟩
  all_goals revert v; decide +kernel

/-- The names in the link of a vertex of the circle. -/
def coneNames (a w : ℕ) : ℕ :=
  if w = 8 then 1 else if w = 6 then 3 else if w = (2 * a + 2) % 6 then 0
  else if w = (2 * a + 4) % 6 then 2 else w + 10

/-- The link of a vertex of the circle is the square of the wall and its two sides. -/
theorem exists_link_circle : ∀ a < 3, ∃ o : ℤˣ,
    Equivalent (bipyramid.link (2 * a)) (circleModel o) := by
  intro a ha
  refine ⟨1, equivalent_of_table (hasSigns_bipyramid.link (2 * a)) (hasSigns_circleModel _)
    (liesIn_bipyramid.link (2 * a)) (liesIn_circleModel _) (f := coneNames a) ?_ ?_ ?_⟩
  all_goals interval_cases a <;> decide +kernel

/-- The label of the whole interior in dimension three. -/
abbrev interiorLabel : Σ i, bulkLabels.{u} 3 i :=
  ⟨Fin.last 3, ⟨⟨⟩, rfl⟩⟩

/-- The boundary of the tetrahedron in the interior. -/
abbrev interiorModel (o : ℤˣ) : StratifiedComplex (bulkLabels.{0} 3) 1 :=
  joinSphere 1 interiorLabel.{0} o (StratifiedComplex.empty (bulkLabels.{0} 3) 4)

/-- Its signs. -/
theorem hasSigns_interiorModel (o : ℤˣ) : HasSigns (interiorModel o) fun u =>
    o * (-1) ^ ((range 4 \ evenPart u).sum id) * (if oddPart u = ∅ then 1 else -1) *
      shuffleSign ((oddPart u).image (2 * · + 1)) ((evenPart u).image (2 * ·)) :=
  HasSigns.joinSphere (c := 1) (x := interiorLabel.{0}) (gS := fun _ => 1) (fun _ => rfl) o

/-- Its vertices. -/
theorem liesIn_interiorModel (o : ℤˣ) : LiesIn (interiorModel o) {0, 2, 4, 6} := fun u hu =>
  (LiesIn.joinSphere (c := 1) (x := interiorLabel.{0})
    (S := StratifiedComplex.empty (bulkLabels.{0} 3) 4) (V := ∅)
    (fun s hs => by simp [mem_faces, StratifiedComplex.empty] at hs) o u hu).trans (by decide)

section Underlying

variable {K : StratifiedComplex Shade 1}

/-- The signs of the underlying surface of a shaded one. -/
theorem hasSigns_underlying {g : Finset ℕ → ℤˣ} (h : HasSigns K g) : HasSigns K.underlying g := by
  rintro s ⟨x, hx, hc⟩
  refine (if_pos ⟨x, hx, hc⟩).trans (h s ?_)
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
  refine ⟨y, hy, le_antisymm (K.card_le hy) ?_⟩
  have := y.1.isLt
  simp only [Fin.val_last] at hc
  omega

/-- Its vertices. -/
theorem liesIn_underlying {V : Finset ℕ} (h : LiesIn K V) : LiesIn K.underlying V :=
  fun s hs => h s (by simpa [mem_faces, underlying] using hs)

end Underlying

/-- The double cone is the tetrahedron with an edge cut. -/
theorem equivalent_underlying_bipyramid : Equivalent bipyramid.underlying (interiorModel 1) := by
  refine equivalence_equivalent.trans ?_ (equivalence_equivalent.symm
    (equivalent_starEdge (p := 4) (q := 6) (w := 8) (by decide +kernel)))
  refine equivalent_of_table (hasSigns_underlying hasSigns_bipyramid)
    ((hasSigns_interiorModel 1).starEdge 4 6 8) (liesIn_underlying liesIn_bipyramid)
    ((liesIn_interiorModel 1).starEdge 4 6 8)
    (f := fun w => ([0, 2, 8, 4, 6] : List ℕ).getD (w / 2) 0) ?_ ?_ ?_
  all_goals decide +kernel

variable {D : DefectData.{u} 3} {x : D.Label 2} {a b : D.Label 3}

/-- With a surface label a shaded sphere whose links are the models is a decorated sphere. -/
theorem isDefectSphere_of_link {K : StratifiedComplex Shade 1}
    (hK : ∀ v ∈ K.vertices, ∃ o : ℤˣ,
      (∃ c, K.label {v} = some (regionShade c) ∧ Equivalent (K.link v) (apexModel c o)) ∨
        K.label {v} = some wallShade ∧ Equivalent (K.link v) (circleModel o))
    {o : ℤˣ} (hS : Equivalent K.underlying (interiorModel o))
    (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere a b)) :
    IsDefectSphere D.adjacency (i := 0) (K.mapLabel (shadeMap x a b)) := by
  refine ⟨fun v hv => ?_, ?_⟩
  · rw [show (K.mapLabel (shadeMap x a b)).vertices = K.vertices by
      simp [vertices, faces_mapLabel]] at hv
    obtain ⟨o, ⟨c, hl, h⟩ | ⟨hl, h⟩⟩ := hK v hv
    · refine ⟨⟨3, if c then b else a⟩, o,
        by simp [StratifiedComplex.mapLabel, hl, shadeMap], by norm_num,
        Or.inl ⟨rfl, fun h' => absurd (show (3 : ℕ) = 1 from h') (by norm_num), ?_⟩⟩
      rw [link_mapLabel]
      exact (congrArg (Equivalent _) (joinSphere_mapLabel (shadeMap x a b) 2 (regionShade c) o
        (StratifiedComplex.empty Shade 4))).mp (h.mapLabel (shadeMap x a b))
    · refine ⟨⟨2, x⟩, o, ?_, by norm_num, Or.inr ⟨2, x, 1, twoPointSphere a b, rfl, hx.symm,
        fun h' => absurd h' (by decide), fun _ => rfl, fun h' => absurd h' (by decide), ?_⟩⟩
      · simp only [StratifiedComplex.mapLabel, hl, Option.map_some]
        rfl
      · have h' := h.mapLabel (shadeMap x a b)
        rw [joinSphere_mapLabel, ← link_mapLabel] at h'
        have e : shadePair.mapLabel (shadeMap x a b) = twoPointSphere a b := by
          simp only [StratifiedComplex.mapLabel, twoPointSphere, StratifiedComplex.mk.injEq,
            and_true]
          funext s
          split_ifs <;> rfl
        exact (congrArg (fun S : StratifiedComplex D.Label 3 =>
          Equivalent _ (joinSphere 2 (⟨2, x⟩ : Σ i, D.Label i) o S)) e).mp h'
  · let g : ∀ i, bulkLabels.{0} 3 i → bulkLabels.{u} 3 i := fun _ y => ⟨⟨⟩, y.2⟩
    have e : (K.mapLabel (shadeMap x a b)).underlying = K.underlying.mapLabel g := by
      have hl : ∀ s, (K.mapLabel (shadeMap x a b)).underlying.label s =
          (K.underlying.mapLabel g).label s := fun s => by
        simp [underlying, StratifiedComplex.mapLabel, Function.comp_def, g]
      refine StratifiedComplex.ext (funext hl) (funext fun s => ?_)
      simp [topOrient, StratifiedComplex.mapLabel, Function.comp_def, underlying]
    refine ⟨o, ?_⟩
    rw [e]
    have h' := hS.mapLabel g
    rwa [joinSphere_mapLabel] at h'

/-- With a surface label the double cone is a decorated sphere. -/
theorem isDefectSphere_bipyramid (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere a b)) :
    IsDefectSphere D.adjacency (i := 0) (bipyramid.mapLabel (shadeMap x a b)) := by
  refine isDefectSphere_of_link (fun v hv => ?_) equivalent_underlying_bipyramid hx
  have hv5 := liesIn_bipyramid {v} hv (mem_singleton_self v)
  by_cases h68 : v ∈ ({6, 8} : Finset ℕ)
  · obtain ⟨o, h⟩ := exists_link_apex v h68
    have key : ∀ w ∈ ({6, 8} : Finset ℕ),
        bipyramid.label {w} = some (regionShade (decide (w = 6))) := by decide +kernel
    exact ⟨o, Or.inl ⟨_, key v h68, h⟩⟩
  · simp only [mem_insert, mem_singleton] at hv5 h68
    obtain ⟨i, hi, rfl⟩ : ∃ i < 3, v = 2 * i := ⟨v / 2, by omega, by omega⟩
    obtain ⟨o, h⟩ := exists_link_circle i hi
    exact ⟨o, Or.inr ⟨by interval_cases i <;> decide +kernel, h⟩⟩

end FurtherTheory.RTDefect

end
