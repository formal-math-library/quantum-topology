import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RealizationCohomology.CellularHomology
import Mathlib.Topology.CWComplex.Classical.Subcomplex

/-!
# Parts of a realisation over sets of elements

The cubes of a realisation lie over the elements of the sets of the cube functor. A set of elements
that contains all elements at the vertices below those of its members gives a subcomplex of the
realisation, whose cells are the base point and the cubes over its members.

## Main results

* `Published3.Links.CellularClasses.part`: the subcomplex.
* `Published3.Links.CellularClasses.cellChain_mem_part`: the chains of its cubes lie in it.
-/

noncomputable section

open Set Metric Topology
open Canon Canon.LinkHomology Canon.LinkHomology.RealizationCohomology
open scoped unitInterval

namespace Published3.Links.CellularClasses

variable {n k : ℕ} {F : BurnsideCubeFunctor n} (r : Canon.LinkHomology.SpatialRefinement F k)

/-- The element over which a cube of the realisation lies. -/
abbrev element {q : ℕ} (z : CubeIndex F k q) : Σ v, F.obj v := ⟨z.1.1, z.1.2.2.2⟩

/-- A set of elements that contains the elements at the lower vertices. -/
def IsLower (P : Set (Σ v, F.obj v)) : Prop := ∀ a ∈ P, ∀ b : Σ v, F.obj v, b.1 < a.1 → b ∈ P

/-- A point of a cube is the base point or inside a cube over the same or a lower element. -/
theorem exists_interior {P : Set (Σ v, F.obj v)} (hP : IsLower P) {q : ℕ} (z : CubeIndex F k q)
    (y : Fin q → ℝ) (hz : element z ∈ P) :
    cubeMap r z y = base r ∨ ∃ (j : ℕ) (z' : CubeIndex F k j) (y' : Fin j → ℝ), element z' ∈ P ∧
      (∀ i, 0 < y' i ∧ y' i < 1) ∧ cubeMap r z y = cubeMap r z' y' := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    obtain ⟨⟨v, m, c, x⟩, h⟩ := z
    dsimp only at h
    have e : cubeMap r ⟨⟨v, m, c, x⟩, h⟩ y =
      Quot.mk _ (cellPoint r c x (timesOf h y) (sphereOf h y)) := rfl
    have low : ∀ {a : CubePlus n} {m' : ℕ} (c' : Chain a m') (t : Fin m' → I)
        (p : r.diagram.space a), m' + k < q → (∀ w (y : F.obj w), a = CubePlus.vertex w →
          (⟨w, y⟩ : Σ v, F.obj v) ∈ P) →
        (Quot.mk _ (.inl ⟨⟨a, m', c'⟩, (t, p)⟩) : r.Realization) = base r ∨
          ∃ (j : ℕ) (z' : CubeIndex F k j) (y' : Fin j → ℝ), element z' ∈ P ∧
            (∀ i, 0 < y' i ∧ y' i < 1) ∧
              (Quot.mk _ (.inl ⟨⟨a, m', c'⟩, (t, p)⟩) : r.Realization) = cubeMap r z' y' := by
      intro a m' c' t p hm ha
      have hb : p = r.diagram.base a →
          (Quot.mk _ (.inl ⟨⟨a, m', c'⟩, (t, p)⟩) : r.Realization) = base r := by
        rintro rfl
        exact mk_base_eq r ⟨a, m', c'⟩ t
      obtain rfl | ⟨w, rfl⟩ := eq_star_or_vertex a
      · exact Or.inl (hb rfl)
      rcases SphereWedge.exists_mk_or_eq_base p with hp | ⟨x', p', rfl⟩
      · exact Or.inl (hb hp)
      · have e' := cellPoint_eq_cubeMap r c' x' rfl t p'
        have := ih (m' + k) hm (CubeIndex.mk c' x' rfl) (cubeCoords rfl t p') (ha w x' rfl)
        rwa [← e'] at this
    rw [e]
    by_cases hp : ∃ j, sphereOf h y j = 0 ∨ sphereOf h y j = 1
    · obtain ⟨j, hj⟩ := hp
      exact Or.inl (cubeMap_eq_base r c x h hj)
    by_cases h1 : ∃ i, timesOf h y i = 1
    · obtain ⟨i, hi⟩ := h1
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := i.2; omega⟩
      have e₁ : (Quot.mk _ (cellPoint r c x (timesOf h y) (sphereOf h y)) : r.Realization) = _ :=
        Quot.sound (.inl ⟨_, m, c.1, c.2.1, c.2.2, i, _, _, hi, rfl, rfl⟩)
      rw [e₁.trans (cellPoint_eq_cubeMap r (c.erase i) x rfl (timesOf h y ∘ i.succAbove) _)]
      exact ih (m + k) (by omega) _ _ hz
    by_cases h0 : ∃ i, timesOf h y i = 0
    · obtain ⟨i, hi⟩ := h0
      have e₀ : (Quot.mk _ (cellPoint r c x (timesOf h y) (sphereOf h y)) : r.Realization) = _ :=
        Quot.sound (.inr (.inl ⟨chainOf c, i, _, _, hi, rfl, rfl⟩))
      rw [e₀]
      refine low (a := c.1 i) ⟨_, fun _ => ?_, fun _ _ hjl => ?_⟩ _ _ ?_ fun w y hw => ?_
      · exact c.2.2 _ _ (by simp only [Fin.lt_def]; omega)
      · exact c.2.2 _ _ (by simp only [Fin.lt_def] at hjl ⊢; omega)
      · show m - (i + 1) + k < q
        have := i.2
        omega
      · exact hP _ hz _ (CubePlus.vertex_lt_vertex.1 (hw ▸ c.2.1 i))
    · refine Or.inr ⟨q, ⟨⟨v, m, c, x⟩, h⟩, cubeCoords h (timesOf h y) (sphereOf h y), hz,
        fun i => ?_, cellPoint_eq_cubeMap r c x h _ _⟩
      push Not at hp h0 h1
      rcases coord_cases h i with hi | ⟨j, rfl⟩
      · rw [cubeCoords, dif_pos hi]
        exact ⟨unitInterval.pos_iff_ne_zero.2 (h0 _), unitInterval.lt_one_iff_ne_one.2 (h1 _)⟩
      · rw [cubeCoords, dif_neg (by simp)]
        exact ⟨unitInterval.pos_iff_ne_zero.2 (hp _).1, unitInterval.lt_one_iff_ne_one.2 (hp _).2⟩

/-- The subcomplex of the base point and the cubes over the members of a lower set. -/
def part (P : Set (Σ v, F.obj v)) (hP : IsLower P) :
    CWComplex.Subcomplex (univ : Set r.Realization) :=
  CWComplex.Subcomplex.mk' univ
    ({base r} ∪ ⋃ (q : ℕ) (z : {z : CubeIndex F k q // element z ∈ P}), range (cubeMap r z.1))
    (fun q => {a : RealizationCell F k q | ∀ z, a = .inl z → element z ∈ P})
    (fun q a => by
      obtain ⟨a | _, ha⟩ := a
      · rintro _ ⟨y, -, rfl⟩
        exact Or.inr (mem_iUnion₂.2 ⟨q, ⟨a, ha a rfl⟩, ⟨toUnitCube q y, rfl⟩⟩)
      · rintro _ ⟨y, -, rfl⟩
        exact Or.inl rfl)
    (by
      refine subset_antisymm (iUnion₂_subset fun q a => ?_) ?_
      · obtain ⟨a | _, ha⟩ := a
        · rintro _ ⟨y, -, rfl⟩
          exact Or.inr (mem_iUnion₂.2 ⟨q, ⟨a, ha a rfl⟩, ⟨toUnitCube q y, rfl⟩⟩)
        · rintro _ ⟨y, -, rfl⟩
          exact Or.inl rfl
      · have hb : base r ∈ ⋃ (q : ℕ) (a : {a : RealizationCell F k q | ∀ z, a = .inl z →
            element z ∈ P}), RelCWComplex.openCell (C := (univ : Set r.Realization)) q a.1 :=
          mem_iUnion₂.2 ⟨0, ⟨.inr ⟨rfl⟩, fun _ h => nomatch h⟩, 0, mem_ball_self zero_lt_one, rfl⟩
        rintro w (rfl | hw)
        · exact hb
        obtain ⟨q, ⟨z, hz⟩, y, rfl⟩ := mem_iUnion₂.1 hw
        obtain e | ⟨j, z', y', hz', hy', e⟩ := exists_interior r hP z y hz
        · exact e ▸ hb
        have hy : toUnitCube j (fun i => 2 * y' i - 1) = y' := funext fun i => by simp [toUnitCube]
        exact mem_iUnion₂.2 ⟨j, ⟨.inl z', fun _ h => Sum.inl.inj h ▸ hz'⟩, fun i => 2 * y' i - 1,
          toUnitCube_mem_ball_iff.2 (by rwa [hy]), (congrArg (cubeMap r z') hy).trans e.symm⟩)

variable {P Q : Set (Σ v, F.obj v)} {hP : IsLower P} {hQ : IsLower Q}

/-- The base point lies in every part. -/
theorem base_mem_part : base r ∈ (part r P hP : Set r.Realization) :=
  Or.inl rfl

/-- The cubes over the members lie in the part. -/
theorem cubeMap_mem_part {q : ℕ} {z : CubeIndex F k q} (hz : element z ∈ P) (y : Fin q → ℝ) :
    cubeMap r z y ∈ (part r P hP : Set r.Realization) :=
  Or.inr (mem_iUnion₂.2 ⟨q, ⟨z, hz⟩, ⟨y, rfl⟩⟩)

/-- A part over a smaller set is smaller. -/
theorem part_mono (h : P ⊆ Q) :
    (part r P hP : Set r.Realization) ⊆ (part r Q hQ : Set r.Realization) := by
  rintro w (rfl | hw)
  · exact base_mem_part r
  · obtain ⟨q, ⟨z, hz⟩, y, rfl⟩ := mem_iUnion₂.1 hw
    exact cubeMap_mem_part r (h hz) y

/-- The chain of a combination of cubes over the members lies in the part. -/
theorem cellChain_mem_part {q : ℕ} {y : CubeIndex F k q →₀ ℤ}
    (hy : y ∈ ElementComplex.supportedOn fun z => element z ∈ P) :
    cellChain r q y ∈ chainsWithin (part r P hP : Set r.Realization) q :=
  ElementComplex.map_mem_of_mem_supportedOn _ (fun z hz => by
    rw [cellChain_single]
    exact pushChain_mem _ (cubeMap_mem_part r hz) _) hy

end Published3.Links.CellularClasses
