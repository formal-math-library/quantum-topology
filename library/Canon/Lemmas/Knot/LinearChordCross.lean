/-
Linear chord diagrams with at most two chords, and the weight of two crossed chords on the
algebra of chord diagrams modulo the one-term and four-term relations.
-/
import Canon.Topology.Knot.FiniteType.Vassiliev
import Mathlib.Algebra.DualNumber

/-!
# Small linear chord diagrams and the weight of two crossed chords

A linear chord diagram without chords is the empty one, a diagram with one chord has an isolated
chord, and a diagram with two chords is parallel, crossed or nested
(`LinearChordDiagram.degree_two_cases`).  The diagram `LinearChordDiagram.parallel n` of `n`
chords side by side has an isolated chord as soon as `n` is positive.

The function that is `1` on the empty diagram, `ε` on the diagram of two crossed chords and `0`
on every other diagram respects the relations of the algebra `Aʳ` of chord diagrams modulo the
one-term and four-term relations, so it gives an algebra map
`LinearChordDiagram.crossHom : Aʳ → ℚ[ε]`.  Hence the class of two crossed chords is not a
multiple of the unit (`LinearChordDiagram.smul_one_ne_mkAlgHom_of_pair_zero`).  The classes of the
linear chord diagrams span `Aʳ` (`LinearChordDiagram.span_range_mkAlgHom`).
-/

noncomputable section

namespace LinearChordDiagram

/-- The partner of an endpoint of a chord is an endpoint of a chord. -/
theorem pair_lt (D : LinearChordDiagram) {i : ℕ} (hi : i < 2 * D.degree) :
    D.pair i < 2 * D.degree := by
  by_contra h
  have := (D.pair_eq_self (D.pair i)).2 (by omega)
  rw [D.pair_pair] at this
  omega

/-- A linear chord diagram without chords is the empty diagram. -/
theorem eq_empty_of_degree_eq_zero (D : LinearChordDiagram) (h : D.degree = 0) : D = empty :=
  LinearChordDiagram.ext h (funext fun i => (D.pair_eq_self i).2 (by omega))

/-- A linear chord diagram with two chords is parallel, crossed or nested. -/
theorem degree_two_cases (D : LinearChordDiagram) (h : D.degree = 2) :
    (D.pair 0 = 1 ∧ D.pair 1 = 0 ∧ D.pair 2 = 3 ∧ D.pair 3 = 2) ∨
      (D.pair 0 = 2 ∧ D.pair 1 = 3 ∧ D.pair 2 = 0 ∧ D.pair 3 = 1) ∨
      (D.pair 0 = 3 ∧ D.pair 1 = 2 ∧ D.pair 2 = 1 ∧ D.pair 3 = 0) := by
  have key : ∀ i j, D.pair i = j → D.pair j = i := fun i j e => by rw [← e, D.pair_pair]
  have lt : ∀ i < 4, D.pair i < 4 := fun i hi => by
    have := pair_lt D (i := i) (by omega)
    omega
  have ne : ∀ i < 4, D.pair i ≠ i := fun i hi e => by
    have := (D.pair_eq_self i).1 e
    omega
  have l0 := lt 0 (by norm_num); have l1 := lt 1 (by norm_num)
  have l2 := lt 2 (by norm_num); have l3 := lt 3 (by norm_num)
  have n0 := ne 0 (by norm_num); have n1 := ne 1 (by norm_num)
  have n2 := ne 2 (by norm_num); have n3 := ne 3 (by norm_num)
  rcases (by omega : D.pair 0 = 1 ∨ D.pair 0 = 2 ∨ D.pair 0 = 3) with e | e | e
  · have e1 := key 0 1 e
    have k20 := key 2 0; have k21 := key 2 1; have k23 := key 2 3
    exact Or.inl (by omega)
  · have e1 := key 0 2 e
    have k10 := key 1 0; have k12 := key 1 2; have k13 := key 1 3
    exact Or.inr (Or.inl (by omega))
  · have e1 := key 0 3 e
    have k10 := key 1 0; have k12 := key 1 2; have k13 := key 1 3
    exact Or.inr (Or.inr (by omega))

/-- Two linear chord diagrams with two chords whose first chord is `{0, 2}` are equal: both are
the diagram of two crossed chords. -/
theorem eq_of_degree_two_of_pair_zero {D E : LinearChordDiagram} (hD : D.degree = 2)
    (hE : E.degree = 2) (h0 : D.pair 0 = 2) (h0' : E.pair 0 = 2) : D = E := by
  refine LinearChordDiagram.ext (hD.trans hE.symm) (funext fun i => ?_)
  rcases degree_two_cases D hD with ⟨e, -⟩ | ⟨-, d1, d2, d3⟩ | ⟨e, -⟩
  · omega
  · rcases degree_two_cases E hE with ⟨e, -⟩ | ⟨-, e1, e2, e3⟩ | ⟨e, -⟩
    · omega
    · by_cases hi : i < 4
      · interval_cases i <;> omega
      · rw [(D.pair_eq_self i).2 (by omega), (E.pair_eq_self i).2 (by omega)]
    · omega
  · omega

/-- A diagram with one chord has an isolated chord. -/
theorem hasIsolatedChord_of_degree_eq_one (D : LinearChordDiagram) (h : D.degree = 1) :
    D.HasIsolatedChord := by
  have h0 : D.pair 0 ≠ 0 := fun e => by have := (D.pair_eq_self 0).1 e; omega
  have h1 := pair_lt D (i := 0) (by omega)
  exact ⟨0, by omega, fun k hk hk' => by omega⟩

/-- A diagram with two chords whose first chord is not `{0, 2}` has an isolated chord: it is
parallel or nested. -/
theorem hasIsolatedChord_of_degree_two_of_pair_zero_ne (D : LinearChordDiagram)
    (h : D.degree = 2) (h0 : D.pair 0 ≠ 2) : D.HasIsolatedChord := by
  rcases degree_two_cases D h with ⟨e0, -, -, -⟩ | ⟨e0, -⟩ | ⟨-, e1, -, -⟩
  · exact ⟨0, by omega, fun k hk hk' => by omega⟩
  · exact absurd e0 h0
  · exact ⟨1, by omega, fun k hk hk' => by omega⟩

/-- A diagram with two chords whose first chord is `{0, 2}` is crossed: it has no isolated
chord. -/
theorem not_hasIsolatedChord_of_pair_zero (D : LinearChordDiagram) (h : D.degree = 2)
    (h0 : D.pair 0 = 2) : ¬ D.HasIsolatedChord := by
  rintro ⟨i, hi, hk⟩
  rcases degree_two_cases D h with ⟨e, -⟩ | ⟨-, e1, e2, e3⟩ | ⟨e, -⟩
  · omega
  · by_cases h4 : i < 4
    · interval_cases i
      · have := (hk 1 (by norm_num) (by omega)).2
        omega
      · have := (hk 2 (by norm_num) (by omega)).1
        omega
      · omega
      · omega
    · have := (D.pair_eq_self i).2 (by omega)
      omega
  · omega

/-- The linear chord diagram of `n` chords side by side: the chords `{0, 1}, {2, 3}, …`. -/
def parallel (n : ℕ) : LinearChordDiagram where
  degree := n
  pair i := if i < 2 * n then (if i % 2 = 0 then i + 1 else i - 1) else i
  pair_pair i := by
    by_cases hi : i < 2 * n
    · by_cases h2 : i % 2 = 0
      · rw [if_pos hi, if_pos h2, if_pos (by omega), if_neg (by omega)]
        omega
      · rw [if_pos hi, if_neg h2, if_pos (by omega), if_pos (by omega)]
        omega
    · rw [if_neg hi, if_neg hi]
  pair_eq_self i := by
    by_cases hi : i < 2 * n
    · rw [if_pos hi]
      split_ifs <;> omega
    · rw [if_neg hi]
      omega

/-- The number of chords of `parallel n` is `n`. -/
theorem parallel_degree (n : ℕ) : (parallel n).degree = n := rfl

/-- The first chord of `parallel n`, for positive `n`, is isolated. -/
theorem hasIsolatedChord_parallel {n : ℕ} (hn : 0 < n) : (parallel n).HasIsolatedChord := by
  have h0 : (parallel n).pair 0 = 1 := by
    show (if 0 < 2 * n then (if 0 % 2 = 0 then 0 + 1 else 0 - 1) else 0) = 1
    rw [if_pos (by omega), if_pos rfl]
  exact ⟨0, by omega, fun k hk hk' => by omega⟩

/-- The weight of a diagram in the dual numbers `ℚ[ε]`: `1` for the diagram without chords, `ε`
for the diagram of two crossed chords, `0` otherwise. -/
def crossWeight (D : LinearChordDiagram) : DualNumber ℚ :=
  if D.degree = 0 then 1 else if D.degree = 2 ∧ D.pair 0 = 2 then DualNumber.eps else 0

/-- The algebra map on the free module of linear chord diagrams given by `crossWeight`. -/
def crossMap : MonoidAlgebra ℚ LinearChordDiagram →ₐ[ℚ] DualNumber ℚ :=
  liftMul ℚ crossWeight (show crossWeight empty = 1 from if_pos rfl)
    (show ∀ D E, crossWeight (D.concat E) = crossWeight D * crossWeight E from fun D E => by
      have hd : (D.concat E).degree = D.degree + E.degree := rfl
      have hp : (D.concat E).pair 0 =
          if 0 < 2 * D.degree then D.pair 0 else E.pair (0 - 2 * D.degree) + 2 * D.degree := rfl
      unfold crossWeight
      rw [hd, hp]
      by_cases hD : D.degree = 0
      · simp [hD]
      · by_cases hE : E.degree = 0
        · simp [hD, hE, Nat.pos_of_ne_zero hD]
        · have h1 : ¬ (D.degree + E.degree = 0) := by omega
          have h2 : (0 : ℕ) < 2 * D.degree := by omega
          rw [if_neg hD, if_neg hE, if_neg h1, if_pos h2]
          have h3 : ¬ (D.degree + E.degree = 2 ∧ D.pair 0 = 2) := by
            rintro ⟨h4, h5⟩
            have := pair_lt D (i := 0) (by omega)
            omega
          rw [if_neg h3]
          split_ifs <;> simp [DualNumber.eps_mul_eps])

/-- The algebra map `Aʳ → ℚ[ε]` that sends the empty diagram to `1`, the diagram of two crossed
chords to `ε` and every other diagram to `0`. -/
def crossHom : ReducedChordDiagramAlgebra ℚ →ₐ[ℚ] DualNumber ℚ :=
  RingQuot.liftAlgHom ℚ ⟨crossMap, fun {x y} h => by
    refine reducedRel.map_eq crossMap ?_ ?_ ?_ h
    · intro D₁ D₂ D₃ D₄ hF
      simp only [crossMap, liftMul_of]
      obtain ⟨h2, h3, h4, a, b, ha, hab, hb, e2, e3, e4⟩ := hF
      unfold crossWeight
      rw [h2, h3, h4]
      by_cases hd : D₁.degree = 2
      · have ha4 : a < 4 := by
          by_contra h'
          have := (D₁.pair_eq_self a).2 (by omega)
          omega
        have hb4 : b < 4 := by
          have := pair_lt D₁ (i := a) (by omega)
          omega
        rcases degree_two_cases D₁ hd with
            ⟨p0, p1, p2, p3⟩ | ⟨p0, p1, p2, p3⟩ | ⟨p0, p1, p2, p3⟩ <;>
          interval_cases a <;> interval_cases b <;>
          first
            | omega
            | simp [hd, e2, e3, e4, Equiv.swap_apply_def, p0, p1]
      · by_cases hd0 : D₁.degree = 0
        · simp [hd0]
        · simp [hd, hd0]
    · intro D E hr
      simp only [crossMap, liftMul_of]
      unfold crossWeight
      rw [hr.1]
      by_cases hd : D.degree = 2
      · have h0 := hr.2 0 (by omega)
        rw [hd] at h0
        rcases degree_two_cases D hd with ⟨p0, p1, -, -⟩ | ⟨p0, p1, -, -⟩ | ⟨p0, p1, -, -⟩ <;>
          simp [hd, h0, p0, p1]
      · simp [hd]
    · intro D hD
      simp only [crossMap, liftMul_of]
      unfold crossWeight
      have h0 : D.degree ≠ 0 := fun h0 => by
        obtain ⟨i, hi, -⟩ := hD
        have := (D.pair_eq_self i).2 (by omega)
        omega
      rw [if_neg h0, if_neg]
      rintro ⟨h2, h3⟩
      exact not_hasIsolatedChord_of_pair_zero D h2 h3 hD⟩

/-- The value of `crossHom` at the class of a diagram. -/
theorem crossHom_mkAlgHom (D : LinearChordDiagram) :
    crossHom (RingQuot.mkAlgHom ℚ (reducedRel ℚ)
        (MonoidAlgebra.of ℚ LinearChordDiagram D)) = crossWeight D := by
  rw [crossHom, RingQuot.liftAlgHom_mkAlgHom_apply, crossMap, liftMul_of]

/-- The class in `Aʳ` of a diagram with an isolated chord is zero. -/
theorem mkAlgHom_eq_zero_of_hasIsolatedChord (R : Type*) [CommRing R]
    {D : LinearChordDiagram} (h : D.HasIsolatedChord) :
    RingQuot.mkAlgHom R (reducedRel R) (MonoidAlgebra.of R LinearChordDiagram D) = 0 := by
  rw [RingQuot.mkAlgHom_rel R (reducedRel.isolated h), map_zero]

/-- The class in `Aʳ` of the empty diagram is the unit. -/
theorem mkAlgHom_empty (R : Type*) [CommRing R] :
    RingQuot.mkAlgHom R (reducedRel R) (MonoidAlgebra.of R LinearChordDiagram empty) = 1 := by
  rw [of_empty, map_one]

/-- The class in `Aʳ` of the diagram of two crossed chords is not a multiple of the unit; in
particular it is not zero. -/
theorem smul_one_ne_mkAlgHom_of_pair_zero {D : LinearChordDiagram} (hD : D.degree = 2)
    (h0 : D.pair 0 = 2) (c : ℚ) :
    c • (1 : ReducedChordDiagramAlgebra ℚ) ≠
      RingQuot.mkAlgHom ℚ (reducedRel ℚ) (MonoidAlgebra.of ℚ LinearChordDiagram D) := fun h => by
  have h1 := congrArg crossHom h
  rw [crossHom_mkAlgHom, map_smul, map_one] at h1
  have h2 : crossWeight D = DualNumber.eps := by
    unfold crossWeight
    rw [if_neg (by omega), if_pos ⟨hD, h0⟩]
  rw [h2] at h1
  have h3 := congrArg TrivSqZeroExt.snd h1
  simp at h3

/-- The algebra `Aʳ` is spanned, as a module, by the classes of the linear chord diagrams. -/
theorem span_range_mkAlgHom (R : Type*) [CommRing R] :
    Submodule.span R (Set.range fun D : LinearChordDiagram =>
      RingQuot.mkAlgHom R (reducedRel R) (MonoidAlgebra.of R LinearChordDiagram D)) = ⊤ := by
  set S : Submodule R (ReducedChordDiagramAlgebra R) := Submodule.span R (Set.range fun D =>
    RingQuot.mkAlgHom R (reducedRel R) (MonoidAlgebra.of R LinearChordDiagram D)) with hS
  rw [eq_top_iff]
  rintro x -
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R (reducedRel R) x
  induction y using MonoidAlgebra.induction_on with
  | of D => exact Submodule.subset_span ⟨D, rfl⟩
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r a ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

end LinearChordDiagram
