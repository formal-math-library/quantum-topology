/-
The combinatorial integral is group-like, and its term of degree one records the framing.
-/
import Canon.Kontsevich.Combinatorial.Integral
import Canon.Lemmas.Diagram.SlicedOrientable
import Canon.Lemmas.Kontsevich.Combinatorial.SubstituteCoherence
import Canon.Lemmas.NonAssocWordSubst
import Canon.Lemmas.FurtherNotions.SelfSign
import Canon.Lemmas.StrandChord.ClosuresDegreeOne
import Canon.Lemmas.StrandChord.GroupLikeSeries
import Canon.Lemmas.Tangle.Parenthesized

/-!
# Group-likeness of the combinatorial integral

Let `Φ` be a series on three strands that begins with `1`, has no term of degree one and has
coproduct equal to its square.  Then every level of a decomposed parenthesised diagram carries
such a series, up to the term of degree one of its crossing, so the integral of the diagram
begins with the diagram without chords, its coproduct is its square, and in degree one the
coefficient of the chord with both feet on a component is half of the self-writhe of that
component.

## Main results

* `Kontsevich.ParenthesizedDiagram.componentOf_eq_iff`: the component through a point of a cut.
* `Kontsevich.ParenthesizedDiagram.combinatorialIntegral_apply_zero`,
  `Kontsevich.ParenthesizedDiagram.comul_combinatorialIntegral`,
  `Kontsevich.ParenthesizedDiagram.onlyOn_combinatorialIntegral_one`.
-/

open scoped TensorProduct
open StrandChord StrandChord.CompletedChordAlgebra GradedCompletion

namespace Diagram.Sliced

/-- A consistently directed row has as many directions above it as it has ends on top. -/
theorem length_eq_simpleEnds_of_orientedRow :
    ∀ {s : List Elementary} {t b : List Bool}, orientedRow s t b = true →
      t.length = simpleEnds s true := by
  intro s
  induction s with
  | nil =>
    intro t b h
    match t, b with
    | [], [] => rfl
    | [], _ :: _ => simp [orientedRow] at h
    | _ :: _, _ => simp [orientedRow] at h
  | cons e s ih =>
    intro t b h
    cases e with
    | id =>
      match t, b with
      | [], _ => simp [orientedRow] at h
      | _ :: _, [] => simp [orientedRow] at h
      | x :: t, y :: b =>
        simp only [orientedRow, Bool.and_eq_true] at h
        have := ih h.2
        simp [simpleEnds] at this ⊢
        rw [show Elementary.id.ends true = 1 from rfl]
        omega
    | crossPos =>
      match t, b with
      | [], _ => simp [orientedRow] at h
      | [_], _ => simp [orientedRow] at h
      | _ :: _ :: _, [] => simp [orientedRow] at h
      | _ :: _ :: _, [_] => simp [orientedRow] at h
      | x₀ :: x₁ :: t, y₀ :: y₁ :: b =>
        simp only [orientedRow, Bool.and_eq_true] at h
        have := ih h.2
        simp [simpleEnds] at this ⊢
        rw [show Elementary.crossPos.ends true = 2 from rfl]
        omega
    | crossNeg =>
      match t, b with
      | [], _ => simp [orientedRow] at h
      | [_], _ => simp [orientedRow] at h
      | _ :: _ :: _, [] => simp [orientedRow] at h
      | _ :: _ :: _, [_] => simp [orientedRow] at h
      | x₀ :: x₁ :: t, y₀ :: y₁ :: b =>
        simp only [orientedRow, Bool.and_eq_true] at h
        have := ih h.2
        simp [simpleEnds] at this ⊢
        rw [show Elementary.crossNeg.ends true = 2 from rfl]
        omega
    | max =>
      match t, b with
      | _, [] => simp [orientedRow] at h
      | _, [_] => simp [orientedRow] at h
      | t, y₀ :: y₁ :: b =>
        simp only [orientedRow, Bool.and_eq_true] at h
        have := ih h.2
        simp [simpleEnds] at this ⊢
        rw [show Elementary.max.ends true = 0 from rfl]
        omega
    | min =>
      match t, b with
      | [], _ => simp [orientedRow] at h
      | [_], _ => simp [orientedRow] at h
      | x₀ :: x₁ :: t, b =>
        simp only [orientedRow, Bool.and_eq_true] at h
        have := ih h.2
        simp [simpleEnds] at this ⊢
        rw [show Elementary.min.ends true = 2 from rfl]
        omega

/-- Every row of an oriented word is directed consistently by the lines above and below it. -/
theorem IsOrientation.orientedRow_getD :
    ∀ {w : List (List Elementary)} {o : List (List Bool)}, IsOrientation w o →
      ∀ {j : ℕ} (hj : j < w.length), orientedRow w[j] (o.getD j []) (o.getD (j + 1) []) = true := by
  intro w
  induction w with
  | nil => intro o _ j hj; simp at hj
  | cons s w ih =>
    intro o h j hj
    match o, h with
    | t :: b :: o, h =>
      cases j with
      | zero => exact h.1
      | succ j => exact ih h.2 (j := j) (by simpa using hj)

end Diagram.Sliced

namespace Kontsevich.ParenthesizedDiagram

variable {k : ℕ} (D : ParenthesizedDiagram k)

/-- The points of the cuts are those given by a number of a cut and a place on it. -/
theorem mem_cutPoints {x : ℕ × ℕ} :
    x ∈ Level.cutPoints D.dirs D.levels.length ↔
      x.1 < D.levels.length ∧ x.2 < (D.dirs.getD x.1 []).length := by
  obtain ⟨a, b⟩ := x
  simp only [Level.cutPoints, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, i, hi, rfl, rfl⟩
    exact ⟨hj, hi⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a, ha, b, hb, rfl, rfl⟩

/-- No point of a cut is listed twice. -/
theorem nodup_cutPoints : (Level.cutPoints D.dirs D.levels.length).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun j _ => List.Nodup.map (fun a b h => (Prod.mk.inj h).2)
    List.nodup_range, ?_⟩
  refine List.Pairwise.imp ?_ (List.nodup_range (n := D.levels.length))
  intro a b hab x hxa hxb
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hxa
  obtain ⟨i', -, h⟩ := List.mem_map.mp hxb
  exact hab (Prod.mk.inj h).1.symm

/-- The walks of all components together list no point twice. -/
theorem nodup_flatten_walk : (List.ofFn D.walk).flatten.Nodup :=
  D.covers.nodup_iff.mpr D.nodup_cutPoints

/-- A walk lists no point twice. -/
theorem nodup_walk (c : Fin k) : (D.walk c).Nodup :=
  (List.nodup_flatten.mp D.nodup_flatten_walk).1 _ ((List.mem_ofFn' _ _).mpr ⟨c, rfl⟩)

/-- Two walks have no point in common. -/
theorem eq_of_mem_walk {x : ℕ × ℕ} {c c' : Fin k} (h : x ∈ D.walk c) (h' : x ∈ D.walk c') :
    c = c' := by
  have hp := List.pairwise_ofFn.mp (List.nodup_flatten.mp D.nodup_flatten_walk).2
  rcases lt_trichotomy c c' with hlt | rfl | hgt
  · exact absurd h' (hp hlt h)
  · rfl
  · exact absurd h (hp hgt h')

/-- The component through a point of a cut is the one whose walk contains the point. -/
theorem componentOf_eq_iff (s : D.Strand) (c : Fin k) : D.componentOf s = c ↔ s.1 ∈ D.walk c := by
  have hmem : s.1 ∈ D.walk (D.componentOf s) := by
    have hlt : (List.ofFn D.walk).findIdx (fun l => decide (s.1 ∈ l)) < (List.ofFn D.walk).length :=
      (D.findIdx_walk_lt s).trans_eq List.length_ofFn.symm
    have h := List.findIdx_getElem (w := hlt)
    rw [decide_eq_true_eq, List.getElem_ofFn] at h
    exact h
  exact ⟨fun h => h ▸ hmem, fun h => D.eq_of_mem_walk hmem h⟩

/-- The strands along a component are those of the component. -/
theorem mem_strandsAlong_iff (s : D.Strand) (c : Fin k) :
    s ∈ D.strandsAlong c ↔ D.componentOf s = c := by
  rw [componentOf_eq_iff, strandsAlong, List.mem_pmap]
  exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx, fun h => ⟨s.1, h, rfl⟩⟩

/-- No strand is listed twice along a component. -/
theorem nodup_strandsAlong (c : Fin k) : (D.strandsAlong c).Nodup :=
  (D.nodup_walk c).pmap fun _ _ _ _ h => congrArg Subtype.val h

/-- The cut above a crossing carries the two points of the crossing. -/
theorem crossing_points {j : Fin D.levels.length} {pos : Bool} {t : FreeMagma Unit} {i : ℕ}
    {hi : i < t.length} (hl : D.levels[j] = .crossing pos t i (hi := hi)) :
    i + 1 < (Level.Shape.crossing pos t i (hi := hi)).width ∧
      ((j : ℕ), i) ∈ Level.cutPoints D.dirs D.levels.length ∧
      ((j : ℕ), i + 1) ∈ Level.cutPoints D.dirs D.levels.length := by
  have hw : (Level.Shape.crossing pos t i (hi := hi)).width = t.length + 1 := by
    have h := NonAssocWord.length_substAt Level.Shape.pair t i hi
    have hp : Level.Shape.pair.length = 2 := rfl
    rw [hp] at h
    change (NonAssocWord.substAt Level.Shape.pair t i).length = _
    omega
  have hlen : (D.dirs.getD j []).length = t.length + 1 := by
    have hj : (j : ℕ) < (D.levels.map Level.Shape.row).length := by
      rw [List.length_map]
      exact j.2
    have h := Diagram.Sliced.length_eq_simpleEnds_of_orientedRow
      (D.isOrientation.orientedRow_getD hj)
    have hr : (D.levels.map Level.Shape.row)[(j : ℕ)] = Level.Shape.row (.crossing pos t i (hi := hi)) := by
      rw [List.getElem_map]
      exact congrArg Level.Shape.row hl
    rw [hr] at h
    rw [h]
    have e1 : _root_.Diagram.Elementary.id.ends true = 1 := rfl
    have e2 : _root_.Diagram.Elementary.crossPos.ends true = 2 := rfl
    have e3 : _root_.Diagram.Elementary.crossNeg.ends true = 2 := rfl
    cases pos <;> simp [Level.Shape.row, _root_.Diagram.simpleEnds, e1, e2, e3] <;> omega
  refine ⟨by omega, D.mem_cutPoints.mpr ⟨j.2, ?_⟩, D.mem_cutPoints.mpr ⟨j.2, ?_⟩⟩
  · show i < (D.dirs.getD j []).length
    omega
  · show i + 1 < (D.dirs.getD j []).length
    omega

section Values

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- The element of a level begins with `1`. -/
theorem component_zero_value (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (l : Level.Shape) : component (ChordAlgebra.degreePart R (Fin l.width)) 0 (Level.Shape.value Φ l) = 1 := by
  cases l with
  | @crossing pos t i hp =>
    simp only [Level.Shape.value]
    split_ifs
    · exact component_zero_rMatrix R _ _
    · exact component_zero_exp _
    · exact component_zero_one
  | @cap t i hp => exact component_zero_one
  | @cup t i hp => exact component_zero_one
  | @move rev t i A B C hp =>
    cases rev
    · exact component_zero_pull_eq_one R _ h0
    · exact component_zero_pull_eq_one R _ (component_zero_ringInverse h0)

/-- The element of a level without crossing has no term of degree one. -/
theorem component_one_value_eq_zero (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (h1 : component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0) (l : Level.Shape)
    (hl : ∀ pos t i hi, l ≠ .crossing pos t i (hi := hi)) :
    component (ChordAlgebra.degreePart R (Fin l.width)) 1 (Level.Shape.value Φ l) = 0 := by
  cases l with
  | @crossing pos t i hi => exact absurd rfl (hl pos t i hi)
  | @cap t i hi =>
    exact (component_one (𝒜 := ChordAlgebra.degreePart R _) 1).trans (if_neg one_ne_zero)
  | @cup t i hi =>
    exact (component_one (𝒜 := ChordAlgebra.degreePart R _) 1).trans (if_neg one_ne_zero)
  | @move rev t i A B C hi =>
    simp only [Level.Shape.value, component_pull]
    cases rev
    · rw [if_neg Bool.false_ne_true, h1, map_zero]
    · rw [if_pos rfl, component_one_ringInverse h0, h1, neg_zero, map_zero]

/-- The element of a level has coproduct equal to its square. -/
theorem isComulSquare_value (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (hΦ : IsComulSquare R Φ) (l : Level.Shape) : IsComulSquare R (Level.Shape.value Φ l) := by
  cases l with
  | @crossing pos t i hp =>
    simp only [Level.Shape.value]
    split_ifs
    · exact isComulSquare_rMatrix _ _
    · exact isComulSquare_rMatrix_inv _ _
    · exact isComulSquare_one R _
  | @cap t i hp => exact isComulSquare_one R _
  | @cup t i hp => exact isComulSquare_one R _
  | @move rev t i A B C hp =>
    cases rev
    · exact hΦ.pull _
    · exact (hΦ.of_mul_eq_one (Ring.mul_inverse_cancel Φ
        (isUnit_of_component_zero_eq_one Φ h0)) (Ring.inverse_mul_cancel Φ
        (isUnit_of_component_zero_eq_one Φ h0))).pull _

/-- The product of the elements of all levels begins with `1`. -/
theorem component_zero_prod_levelValue
    (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    ∀ X ∈ List.ofFn (D.levelValue Φ),
      component (ChordAlgebra.degreePart R D.Strand) 0 X = 1 := by
  intro X hX
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hX
  exact component_zero_pull_eq_one R _ (component_zero_value h0 _)

/-- The composed element begins with `1`. -/
theorem component_zero_composite (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    component (ChordAlgebra.degreePart R D.Strand) 0 (D.composite Φ) = 1 := by
  rw [composite, component_glue,
    component_zero_list_prod (D.component_zero_prod_levelValue h0)]
  exact ChordAlgebra.glue_one (fun _ _ h => (Prod.mk.inj h).1) _

/-- The composed element has coproduct equal to its square. -/
theorem isComulSquare_composite (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (hΦ : IsComulSquare R Φ) : IsComulSquare R (D.composite Φ) := by
  refine (IsComulSquare.list_prod fun X hX => ?_).glue _ _
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hX
  exact (isComulSquare_value h0 hΦ _).pull _

/-- The integral begins with the diagram without chords. -/
theorem combinatorialIntegral_apply_zero
    (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    (D.combinatorialIntegral Φ 0 : ChordDiagram.Space R k) =
      ChordDiagram.Space.ofWords R fun _ => [] := by
  show ChordAlgebra.closures R D.componentOf D.strandsAlong _ = _
  rw [D.component_zero_composite h0]
  exact ChordAlgebra.closures_one R D.mem_strandsAlong_iff D.nodup_strandsAlong

/-- **The combinatorial integral of an element with coproduct equal to its square has coproduct
equal to its square**, degree by degree. -/
theorem comul_combinatorialIntegral (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (hΦ : IsComulSquare R Φ) (n : ℕ) :
    ChordDiagram.comul R k (D.combinatorialIntegral Φ n : ChordDiagram.Space R k) =
      ∑ p ∈ Finset.antidiagonal n, (D.combinatorialIntegral Φ p.1 : ChordDiagram.Space R k) ⊗ₜ[R]
        (D.combinatorialIntegral Φ p.2 : ChordDiagram.Space R k) :=
  (D.isComulSquare_composite h0 hΦ).comul_closures D.componentOf D.strandsAlong n

/-- In degree one the level `j` gives half of its contribution to the self-writhe to the
coefficient of the chord with both feet on a component. -/
theorem onlyOn_closures_glue_levelValue
    (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (h1 : component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0) (c : Fin k)
    (j : Fin D.levels.length) :
    ChordDiagram.onlyOn R c (fun _ => (1 : R))
        (ChordAlgebra.closures R D.componentOf D.strandsAlong
          (ChordAlgebra.glue R (fun s : D.Strand => (s, 0)) (fun s => D.isUp s.1)
            (component (ChordAlgebra.degreePart R D.Strand) 1 (D.levelValue Φ j)))) =
      algebraMap ℚ R ((D.selfSign c j D.levels[j] : ℚ) / 2) := by
  rw [levelValue, component_pull]
  suffices key : ∀ l, D.levels[j] = l →
      ChordDiagram.onlyOn R c (fun _ => (1 : R))
          (ChordAlgebra.closures R D.componentOf D.strandsAlong
            (ChordAlgebra.glue R (fun s : D.Strand => (s, 0)) (fun s => D.isUp s.1)
              (ChordAlgebra.pull R (fun s : D.Strand =>
                  if h : s.1.1 = (j : ℕ) ∧ s.1.2 < l.width then some ⟨s.1.2, h.2⟩ else none)
                (component (ChordAlgebra.degreePart R (Fin l.width)) 1 (Level.Shape.value Φ l))))) =
        algebraMap ℚ R ((D.selfSign c j l : ℚ) / 2) from key _ rfl
  intro l hl
  cases l with
  | @crossing pos t i hi =>
    obtain ⟨hw, ha, hb⟩ := D.crossing_points hl
    obtain ⟨f, hf⟩ :
        ∃ f : D.Strand → Option (Fin (Level.Shape.crossing pos t i (hi := hi)).width),
        f = fun s : D.Strand => if h : s.1.1 = (j : ℕ) ∧ s.1.2 < (Level.Shape.crossing pos t
            i (hi := hi)).width
          then some ⟨s.1.2, h.2⟩ else none := ⟨_, rfl⟩
    have hfil : ∀ (m : ℕ) (hm : m < (Level.Shape.crossing pos t i (hi := hi)).width)
        (hmem : ((j : ℕ), m) ∈ Level.cutPoints D.dirs D.levels.length),
        (Finset.univ.filter fun s : D.Strand => f s = some ⟨m, hm⟩) = {⟨((j : ℕ), m), hmem⟩} := by
      intro m hm hmem
      ext s
      rw [Finset.mem_filter, Finset.mem_singleton, hf]
      refine ⟨fun hs => ?_, fun hs => ⟨Finset.mem_univ _, ?_⟩⟩
      · have hs' := hs.2
        dsimp only at hs'
        split_ifs at hs' with h
        exact Subtype.ext (Prod.ext h.1 (Fin.mk.inj (Option.some.inj hs')))
      · subst hs
        dsimp only
        rw [dif_pos ⟨rfl, hm⟩]
    have hne : (⟨i, by omega⟩ : Fin (Level.Shape.crossing pos t i (hi := hi)).width) ≠
        ⟨i + 1, hw⟩ := by
      simp [Fin.ext_iff]
    have hab : (⟨((j : ℕ), i), ha⟩ : D.Strand) ≠ ⟨((j : ℕ), i + 1), hb⟩ := by
      simp [Subtype.ext_iff]
    have hval : component (ChordAlgebra.degreePart R (Fin (Level.Shape.crossing pos t
        i (hi := hi)).width)) 1
        (Level.Shape.value Φ (.crossing pos t i (hi := hi))) =
          algebraMap ℚ R (if pos then 2⁻¹ else -2⁻¹) •
            ChordAlgebra.of R _ (Diagram.chord ⟨i, by omega⟩ ⟨i + 1, hw⟩) := by
      simp only [Level.Shape.value, dif_pos hw]
      cases pos
      · show component _ 1 (GradedCompletion.exp (-halfChord R _ _)) = _
        rw [component_one_exp, map_neg, component_halfChord, if_pos rfl,
          if_neg Bool.false_ne_true, map_neg, neg_smul]
      · exact component_one_rMatrix R _ _
    rw [← hf, hval, map_smul, map_smul, map_smul, map_smul, ChordAlgebra.pull_of_chord R f hne,
      hfil i (by omega) ha, hfil (i + 1) hw hb, Finset.sum_singleton, Finset.sum_singleton,
      ChordAlgebra.glue_of_chord_keep R _ hab, map_zsmul, map_zsmul,
      ChordAlgebra.onlyOn_closures_of_chord R D.mem_strandsAlong_iff D.nodup_strandsAlong hab]
    simp only [selfSign, componentOf_eq_iff]
    by_cases hc : ((j : ℕ), i) ∈ D.walk c ∧ ((j : ℕ), i + 1) ∈ D.walk c
    · rw [if_pos hc, if_pos hc]
      cases pos <;> by_cases hr : D.isUp ((j : ℕ), i) = D.isUp ((j : ℕ), i + 1) <;>
        simp [hr, div_eq_mul_inv]
    · rw [if_neg hc, if_neg hc]
      simp
  | @cap t i hi =>
    rw [component_one_value_eq_zero h0 h1 (.cap t i (hi := hi)) (by simp)]
    simp [selfSign]
  | @cup t i hi =>
    rw [component_one_value_eq_zero h0 h1 (.cup t i (hi := hi)) (by simp)]
    simp [selfSign]
  | @move rev t i A B C hi =>
    rw [component_one_value_eq_zero h0 h1 (.move rev t i A B C (hi := hi)) (by simp)]
    simp [selfSign]

/-- **The framing in degree one**: the coefficient of the chord with both feet on a component in
the term of degree one of the integral is half of the self-writhe of the component. -/
theorem onlyOn_combinatorialIntegral_one
    (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (h1 : component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0) (c : Fin k) :
    ChordDiagram.onlyOn R c (fun _ => (1 : R))
        (D.combinatorialIntegral Φ 1 : ChordDiagram.Space R k) =
      algebraMap ℚ R ((D.selfWrithe c : ℚ) / 2) := by
  show ChordDiagram.onlyOn R c (fun _ => (1 : R))
    (ChordAlgebra.closures R D.componentOf D.strandsAlong _) = _
  rw [composite, component_glue, component_one_list_prod (D.component_zero_prod_levelValue h0),
    List.map_ofFn, List.sum_ofFn, map_sum, map_sum, map_sum, selfWrithe, List.sum_ofFn,
    Int.cast_sum, Finset.sum_div, map_sum]
  exact Finset.sum_congr rfl fun j _ => D.onlyOn_closures_glue_levelValue h0 h1 c j

end Values

end Kontsevich.ParenthesizedDiagram
