import Canon.ChordDiagram.ExpTheta
import Canon.Lemmas.Links2.ClosedBraid.TwoStrands
import Canon.Lemmas.StrandChord.ClosuresDegreeOne
import Canon.Lemmas.StrandChord.TwistInduction
import Canon.Published2.ClosedBraid.Closing

/-!
# The first terms of the closing map

For an invertible series on three strands that begins with `1` and has no term of degree one, as an
associator, the moves of brackets do not contribute to the term of degree one of a closed series. On
two strands that form one circle their contribution to the term of degree two is computed.
-/

noncomputable section

namespace Published2.ClosedBraid.Terms

open StrandChord CompletedChordAlgebra GradedCompletion TwoStrands
open StrandChord.Diagram (chord)

variable {R : Type*} [CommRing R]

/-- The term of degree two of a product of two series that begin with `1`. -/
theorem component_two_mul {A : Type*} [Ring A] [Algebra R A] {𝒜 : ℕ → Submodule R A}
    [SetLike.GradedMonoid 𝒜] {x y : GradedCompletion 𝒜} (x0 : component 𝒜 0 x = 1)
    (y0 : component 𝒜 0 y = 1) : component 𝒜 2 (x * y) =
      component 𝒜 2 x + component 𝒜 1 x * component 𝒜 1 y + component 𝒜 2 y := by
  rw [component_mul, show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} from rfl,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [x0, y0, one_mul, mul_one]
  abel

/-- The terms up to degree two of a product of three series that begin with `1`, the outer ones without
a term of degree one. -/
theorem component_mul_mul {ι : Type*} [DecidableEq ι] {u x v : CompletedChordAlgebra R ι}
    (u0 : component (ChordAlgebra.degreePart R ι) 0 u = 1)
    (u1 : component (ChordAlgebra.degreePart R ι) 1 u = 0)
    (x0 : component (ChordAlgebra.degreePart R ι) 0 x = 1)
    (v0 : component (ChordAlgebra.degreePart R ι) 0 v = 1)
    (v1 : component (ChordAlgebra.degreePart R ι) 1 v = 0) :
    component (ChordAlgebra.degreePart R ι) 1 (u * x * v) = component (ChordAlgebra.degreePart R ι) 1 x ∧
      component (ChordAlgebra.degreePart R ι) 2 (u * x * v) =
        component (ChordAlgebra.degreePart R ι) 2 u + component (ChordAlgebra.degreePart R ι) 2 x +
          component (ChordAlgebra.degreePart R ι) 2 v := by
  have ux0 : component (ChordAlgebra.degreePart R ι) 0 (u * x) = 1 := by
    rw [component_zero_mul, u0, x0, one_mul]
  constructor
  · rw [component_one_mul_eq_add ux0 v0, component_one_mul_eq_add u0 x0, u1, v1, zero_add, add_zero]
  · rw [component_two_mul ux0 v0, component_two_mul u0 x0, u1, v1, zero_mul, mul_zero, add_zero,
      add_zero]

/-- The first terms of the inverse of a series that begins with `1` and has no term of degree one. -/
theorem component_inv {ι : Type*} [DecidableEq ι] {u : (CompletedChordAlgebra R ι)ˣ}
    (u0 : component (ChordAlgebra.degreePart R ι) 0 u.val = 1)
    (u1 : component (ChordAlgebra.degreePart R ι) 1 u.val = 0) :
    component (ChordAlgebra.degreePart R ι) 0 u⁻¹.val = 1 ∧
      component (ChordAlgebra.degreePart R ι) 1 u⁻¹.val = 0 ∧
      component (ChordAlgebra.degreePart R ι) 2 u⁻¹.val =
        -component (ChordAlgebra.degreePart R ι) 2 u.val := by
  have v0 := component_zero_inv u0
  have v1 : component (ChordAlgebra.degreePart R ι) 1 u⁻¹.val = 0 := by
    have h := congrArg (component (ChordAlgebra.degreePart R ι) 1) u.mul_inv
    rwa [component_one_mul_eq_add u0 v0, u1, zero_add, component_one, if_neg one_ne_zero] at h
  refine ⟨v0, v1, ?_⟩
  have h := congrArg (component (ChordAlgebra.degreePart R ι) 2) u.mul_inv
  rw [component_two_mul u0 v0, u1, zero_mul, add_zero, component_one, if_neg (by decide)] at h
  exact eq_neg_of_add_eq_zero_right h

/-- The first terms of the moves of brackets under the maxima. -/
theorem component_underMaxima {Φ : (CompletedChordAlgebra R (Fin 3))ˣ}
    (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ.val = 1)
    (h1 : component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ.val = 0) (n : ℕ) :
    component (ChordAlgebra.degreePart R (Strand n)) 0 (underMaxima Φ n).val = 1 ∧
      component (ChordAlgebra.degreePart R (Strand n)) 1 (underMaxima Φ n).val = 0 := by
  have e : (underMaxima Φ n).val = ((List.finRange n).tail.map fun i =>
      StrandCabling.cabling R (words i) Φ.val).prod := by
    rw [underMaxima, ← Units.coeHom_apply, map_list_prod, List.map_map]
    rfl
  have p0 : ∀ x ∈ (List.finRange n).tail.map fun i => StrandCabling.cabling R (words i) Φ.val,
      component (ChordAlgebra.degreePart R (Strand n)) 0 x = 1 := fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact (component_pull R _ 0 Φ.val).trans (by rw [h0, map_one])
  refine ⟨?_, ?_⟩
  · rw [e, component_zero_list_prod p0]
  · rw [e, component_one_list_prod p0, List.map_map]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact (component_pull R _ 1 Φ.val).trans (by rw [h1, map_zero])

/-- The term of degree one of a closed series. -/
theorem term_one_closing {Φ : (CompletedChordAlgebra R (Fin 3))ˣ}
    (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ.val = 1)
    (h1 : component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ.val = 0) {n k : ℕ}
    (s : Equiv.Perm (Fin n)) (b : Fin k → Fin n) (hb : ∀ i, ∃! c, s.SameCycle (b c) i)
    {x : CompletedChordAlgebra R (Fin n)}
    (x0 : component (ChordAlgebra.degreePart R (Fin n)) 0 x = 1) :
    (closing Φ s b hb x).term 1 = (pattern s b hb).closure R
      (StrandPlacement.place R Function.Embedding.inl
        (component (ChordAlgebra.degreePart R (Fin n)) 1 x)) := by
  obtain ⟨u0, u1⟩ := component_underMaxima h0 h1 n
  obtain ⟨v0, v1, -⟩ := component_inv u0 u1
  change (pattern s b hb).closure R (component _ 1 (_ * _ * permute R _ _)) = _
  refine congrArg _ ((component_mul_mul u0 u1 ((component_pull R _ 0 _).trans (by rw [x0, map_one]))
    ((component_pull R _ 0 _).trans (by rw [v0, map_one]))
    ((component_pull R _ 1 _).trans (by rw [v1, map_zero]))).1.trans ?_)
  exact component_pull R _ 1 x

/-- The strands of the braid are run through downwards. -/
theorem exists_mem_walk {n k : ℕ} (s : Equiv.Perm (Fin n)) (b : Fin k → Fin n)
    (hb : ∀ i, ∃! c, s.SameCycle (b c) i) (a : Fin n) :
    ∃ c, (.inl a, false) ∈ (pattern s b hb).walk c := by
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (((pattern s b hb).sum_count (.inl a)).trans_ne one_ne_zero)
  obtain ⟨⟨-, d⟩, hd, rfl⟩ := List.mem_map.1
    ((@List.count_pos_iff _ instBEqOfDecidableEq _ _ _).1 (Nat.pos_of_ne_zero hc))
  refine ⟨c, ?_⟩
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hd
  simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and, List.not_mem_nil, or_false] at hi
  exact hi.2 ▸ hd

/-- A chord between two strands that are run through downwards has the sign `1` after closing. -/
theorem closure_chord {ι : Type*} [DecidableEq ι] {k : ℕ} (P : ClosingPattern ι k) {a c : ι}
    (h : a ≠ c) (ha : ∃ i, (a, false) ∈ P.walk i) (hc : ∃ i, (c, false) ∈ P.walk i) :
    P.closure R (ChordAlgebra.of R _ (chord a c)) = ChordDiagram.Space.of R (P.close (chord a c)) := by
  have hd : downEnds P (chord a c) = 2 := by
    rw [downEnds, Diagram.chords_chord h, Raw.points_singleton, Finset.filter_true_of_mem]
    · exact Finset.card_pair fun e => h (Prod.mk.inj e).1
    · intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      exacts [ha, hc]
  rw [ClosingPattern.closure_of, ← downEnds, hd, Even.neg_one_pow even_two, one_smul]

/-- A chord between two strands of a braid that closes to one circle becomes the diagram with one
chord. -/
theorem closure_chord_one {n : ℕ} (s : Equiv.Perm (Fin n)) (b : Fin 1 → Fin n)
    (hb : ∀ i, ∃! c, s.SameCycle (b c) i) {a c : Fin n} (h : a ≠ c) :
    (pattern s b hb).closure R (ChordAlgebra.of R _ (chord (.inl a) (.inl c))) =
      ChordDiagram.Space.of R ChordDiagram.theta := by
  have ho : ((pattern s b hb).close (chord (.inl a) (.inl c))).order = 1 :=
    ((pattern s b hb).order_close _).trans (Diagram.degree_chord _ _)
  have key : ∀ D ∈ ChordDiagram.OnCircles.ofOrder 1 1, D = ChordDiagram.theta := by decide
  rw [closure_chord _ (fun e => h (Sum.inl_injective e)) (exists_mem_walk s b hb a)
    (exists_mem_walk s b hb c), key _ (ChordDiagram.OnCircles.mem_ofOrder.2 ho)]

/-- The strands of a braid that exchanges its two strands form one circle. -/
theorem pattern_swap : pattern (Equiv.swap 0 1) (fun _ => 0) isOneCircle = circle := by
  refine pattern_ext (funext fun c => ?_)
  change strandsAlong _ ((List.range (Function.minimalPeriod _ 0)).map _) = _
  rw [minimalPeriod_swap]
  decide +revert

/-- The coefficient of two crossing chords in the closure of a diagram. -/
theorem coefficient_closure {ι : Type*} [DecidableEq ι] (P : ClosingPattern ι 1) (D : Diagram ι) :
    CrossedChords.coefficient R (ChordSeries.unframe R 1 (P.closure R (ChordAlgebra.of R ι D))) =
      (-1) ^ downEnds P D * if P.close D = CrossedChords.crossed then 1 else 0 := by
  have hc : ∀ D, CrossedChords.coefficient R (ChordSeries.unframe R 1 (ChordDiagram.Space.of R D)) =
      if D = CrossedChords.crossed then 1 else 0 := fun _ => Finsupp.single_apply
  rw [ClosingPattern.closure_of, map_zsmul, map_zsmul, hc, zsmul_eq_mul, downEnds]
  norm_num

/-- The coefficient of two crossing chords for a braid that exchanges its two strands: two parallel
chords between the strands cross on the circle, and each of the two moves of brackets contributes the
coefficient `γ` of the commutator in the associator. -/
theorem crossing_closing {Φ : (CompletedChordAlgebra R (Fin 3))ˣ}
    (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ.val = 1)
    (h1 : component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ.val = 0) {γ : R}
    (h2 : component (ChordAlgebra.degreePart R (Fin 3)) 2 Φ.val =
      γ • (ChordAlgebra.of R _ (chord 0 1 * chord 1 2) - ChordAlgebra.of R _ (chord 1 2 * chord 0 1)))
    {x : CompletedChordAlgebra R (Fin 2)} {c : R}
    (x0 : component (ChordAlgebra.degreePart R (Fin 2)) 0 x = 1)
    (x2 : component (ChordAlgebra.degreePart R (Fin 2)) 2 x =
      c • ChordAlgebra.of R _ (chord 0 1 * chord 0 1)) :
    crossing (closing Φ (Equiv.swap 0 1) (fun _ => 0) isOneCircle x) = c - 2 * γ := by
  obtain ⟨u0, u1⟩ := component_underMaxima h0 h1 2
  obtain ⟨v0, v1, v2⟩ := component_inv u0 u1
  have hU : (underMaxima Φ 2).val = StrandPlacement.placeSeries R moved Φ.val := by
    rw [StrandPlacement.placeSeries_eq_pull (f := words (1 : Fin 2)) R
      (fun i a => by revert i a; decide)]
    exact congrArg Units.val (mul_one _)
  have hp : ∀ (e : Fin 3 ↪ Strand 2), component (ChordAlgebra.degreePart R (Strand 2)) 2
      (StrandPlacement.placeSeries R e Φ.val) = γ • (ChordAlgebra.of R _
        (StrandPlacement.placeDiagram e (chord 0 1 * chord 1 2)) -
          ChordAlgebra.of R _ (StrandPlacement.placeDiagram e (chord 1 2 * chord 0 1))) := fun e => by
    refine (component_pull R _ 2 _).trans ?_
    rw [h2, map_smul, map_sub]
    exact congrArg (γ • ·) (congrArg₂ (· - ·) (StrandPlacement.place_of R e _)
      (StrandPlacement.place_of R e _))
  have hx : component (ChordAlgebra.degreePart R (Strand 2)) 2
      (StrandPlacement.placeSeries R Function.Embedding.inl x) = c • ChordAlgebra.of R _
        (StrandPlacement.placeDiagram Function.Embedding.inl (chord 0 1 * chord 0 1)) := by
    refine (component_pull R _ 2 _).trans ?_
    rw [x2, map_smul]
    exact congrArg (c • ·) (StrandPlacement.place_of R _ _)
  have hv : component (ChordAlgebra.degreePart R (Strand 2)) 2
      (permute R ((Equiv.swap 0 1).sumCongr 1) (underMaxima Φ 2)⁻¹.val) =
        -component (ChordAlgebra.degreePart R (Strand 2)) 2 (StrandPlacement.placeSeries R
          (moved.trans (Equiv.Perm.sumCongr (Equiv.swap 0 1) 1).toEmbedding) Φ.val) := by
    rw [← permute_placeSeries, ← hU, permute, component_pull, component_pull, v2, map_neg]
  have hc : crossing (closing Φ (Equiv.swap 0 1) (fun _ => 0) isOneCircle x) =
      CrossedChords.coefficient R (ChordSeries.unframe R 1
        ((pattern (Equiv.swap 0 1) (fun _ => 0) isOneCircle).closure R
          (component (ChordAlgebra.degreePart R (Strand 2)) 2 ((underMaxima Φ 2).val *
            StrandPlacement.placeSeries R Function.Embedding.inl x *
              permute R ((Equiv.swap 0 1).sumCongr 1) (underMaxima Φ 2)⁻¹.val)))) := rfl
  have px0 : component (ChordAlgebra.degreePart R (Strand 2)) 0
      (StrandPlacement.placeSeries R Function.Embedding.inl x) = 1 :=
    (component_pull R _ 0 _).trans (by rw [x0, map_one])
  have pv0 : component (ChordAlgebra.degreePart R (Strand 2)) 0
      (permute R ((Equiv.swap 0 1).sumCongr 1) (underMaxima Φ 2)⁻¹.val) = 1 :=
    (component_pull R _ 0 _).trans (by rw [v0, map_one])
  have pv1 : component (ChordAlgebra.degreePart R (Strand 2)) 1
      (permute R ((Equiv.swap 0 1).sumCongr 1) (underMaxima Φ 2)⁻¹.val) = 0 :=
    (component_pull R _ 1 _).trans (by rw [v1, map_zero])
  rw [hc, pattern_swap, (component_mul_mul u0 u1 px0 pv0 pv1).2, hv, hU, hp, hp, hx]
  obtain ⟨e, he⟩ : ∃ e : Fin 3 ↪ Strand 2,
      e = moved.trans (Equiv.Perm.sumCongr (Equiv.swap 0 1) 1).toEmbedding := ⟨_, rfl⟩
  have d : downEnds circle (StrandPlacement.placeDiagram moved (chord 0 1 * chord 1 2)) = 3 ∧
      downEnds circle (StrandPlacement.placeDiagram e (chord 1 2 * chord 0 1)) = 3 ∧
      downEnds circle (StrandPlacement.placeDiagram Function.Embedding.inl
        (chord (0 : Fin 2) 1 * chord 0 1)) = 4 := by
    rw [he]
    decide
  have c : circle.close (StrandPlacement.placeDiagram moved (chord 0 1 * chord 1 2)) =
        CrossedChords.crossed ∧
      circle.close (StrandPlacement.placeDiagram moved (chord 1 2 * chord 0 1)) ≠
        CrossedChords.crossed ∧
      circle.close (StrandPlacement.placeDiagram e (chord 0 1 * chord 1 2)) ≠
        CrossedChords.crossed ∧
      circle.close (StrandPlacement.placeDiagram e (chord 1 2 * chord 0 1)) =
        CrossedChords.crossed ∧
      circle.close (StrandPlacement.placeDiagram Function.Embedding.inl
        (chord (0 : Fin 2) 1 * chord 0 1)) = CrossedChords.crossed := by
    rw [he]
    decide
  rw [← he]
  simp only [map_add, map_neg, map_smul, map_sub, coefficient_closure, if_pos c.1, if_neg c.2.1,
    if_neg c.2.2.1, if_pos c.2.2.2.1, if_pos c.2.2.2.2, d.1, d.2.1, d.2.2]
  simp only [smul_eq_mul]
  ring

end Published2.ClosedBraid.Terms

end
