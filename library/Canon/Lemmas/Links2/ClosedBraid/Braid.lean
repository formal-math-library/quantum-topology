import Canon.Braid.ExponentSum
import Canon.Lemmas.Links2.ClosedBraid.Terms
import Canon.Lemmas.StrandChord.DrinfeldSeries
import Canon.Published2.AssociatorBraid.Representation
import Canon.Published2.HorizontalChords

/-!
# The first terms of the series of a braid

A Drinfeld associator has no term of degree one, so every crossing contributes half a chord between
its two strands, with its sign. For the powers of the generator of the braid group on two strands
the term of degree two is computed as well.
-/

noncomputable section

namespace Published2.ClosedBraid.Terms

open GradedCompletion AssociatorBraid ChordDiagram ChordDiagram.HorizontalAlgebra Braid PowerSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]
  {Φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2))}

/-- The first terms of the value of an associator. -/
theorem component_value (hΦ : Associator.IsDrinfeldAssociator (1 : R) Φ) {n : ℕ}
    (a b : gradedPart R n 1) :
    component (gradedPart R n) 0 (value hΦ a b).val = 1 ∧
      component (gradedPart R n) 1 (value hΦ a b).val = 0 :=
  ⟨hΦ.coeff_zero_eval _ _,
    (Associator.coeff_eval Φ _ _ 1).trans (by rw [hΦ.component_one, map_zero])⟩

/-- The first terms of the exponential of half a combination of chords. -/
theorem component_expHalf {n : ℕ} (a : gradedPart R n 1) :
    component (gradedPart R n) 0 (expHalf a).val = 1 ∧
      component (gradedPart R n) 1 (expHalf a).val =
        algebraMap ℚ R 2⁻¹ • (a : HorizontalAlgebra R n) ∧
      component (gradedPart R n) 2 (expHalf a).val =
        algebraMap ℚ R 8⁻¹ • ((a : HorizontalAlgebra R n) * a) := by
  have h : ∀ d, component (gradedPart R n) d (expHalf a).val =
      PowerSeries.coeff d (halfExp R (a : HorizontalAlgebra R n)) := fun d => by
    rw [← coe_exp_half]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [h, coeff_halfExp]
    norm_num
  · rw [h, coeff_halfExp]
    norm_num
  · rw [h, coeff_halfExp, pow_two (a : HorizontalAlgebra R n)]
    norm_num [Nat.factorial]

/-- The first terms of the series of a crossing. -/
theorem component_crossing (hΦ : Associator.IsDrinfeldAssociator (1 : R) Φ) (n : ℕ)
    (i : Fin (n - 1)) :
    component (gradedPart R n) 0 (crossing hΦ n i).left.val = 1 ∧
      component (gradedPart R n) 1 (crossing hΦ n i).left.val = algebraMap ℚ R 2⁻¹ •
        chord R (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩ (by simp) := by
  obtain ⟨a, ha⟩ : ∃ a : Fin n, a = ⟨i.val, by omega⟩ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin n, b = ⟨i.val + 1, by omega⟩ := ⟨_, rfl⟩
  have hab : a ≠ b := by simp [ha, hb]
  obtain ⟨u0, u1⟩ := component_value hΦ (chordSum R {a} {b}) (chordSum R (Finset.Iio a) {a})
  obtain ⟨v0, v1⟩ := component_value hΦ (chordSum R (Finset.Iio a) {a}) (chordSum R {a} {b})
  obtain ⟨x0, x1, -⟩ := component_expHalf (chordSum R {a} {b})
  have e : (crossing hΦ n i).left.val =
      (value hΦ (chordSum R {a} {b}) (chordSum R (Finset.Iio a) {a})).val *
        (expHalf (chordSum R {a} {b})).val * relabel R (BraidGroup.adjSwap n i)
          (value hΦ (chordSum R (Finset.Iio a) {a}) (chordSum R {a} {b})).val := by
    rw [ha, hb, crossing, associatorUnit_cab hΦ (by omega) (by omega),
      blockBraiding_pair (by omega) (by omega)]
    rfl
  have w0 : component (gradedPart R n) 0 (relabel R (BraidGroup.adjSwap n i)
      (value hΦ (chordSum R (Finset.Iio a) {a}) (chordSum R {a} {b})).val) = 1 := by
    rw [relabel, component_map, v0, map_one]
  have w1 : component (gradedPart R n) 1 (relabel R (BraidGroup.adjSwap n i)
      (value hΦ (chordSum R (Finset.Iio a) {a}) (chordSum R {a} {b})).val) = 0 := by
    rw [relabel, component_map, v1, map_zero]
  have ux0 : component (gradedPart R n) 0 ((value hΦ (chordSum R {a} {b})
      (chordSum R (Finset.Iio a) {a})).val * (expHalf (chordSum R {a} {b})).val) = 1 := by
    rw [component_zero_mul, u0, x0, one_mul]
  rw [e]
  refine ⟨by rw [component_zero_mul, ux0, w0, one_mul], ?_⟩
  rw [component_one_mul_eq_add ux0 w0, component_one_mul_eq_add u0 x0, u1, w1, x1, zero_add,
    add_zero, chordSum_singleton hab]
  simp only [ha, hb]

/-- The value of a linear map at the term of degree one of the series of a braid, if the map takes
the same value at all chords: half the exponent sum times this value. -/
theorem map_component_representation (hΦ : Associator.IsDrinfeldAssociator (1 : R) Φ) {n : ℕ}
    {M : Type*} [AddCommGroup M] [Module R M] {v : M} (β : BraidGroup n) :
    component (gradedPart R n) 0 (representation hΦ n β).left.val = 1 ∧
      ∀ f : HorizontalAlgebra R n →ₗ[R] M, (∀ a b h, f (chord R a b h) = v) →
        f (component (gradedPart R n) 1 (representation hΦ n β).left.val) =
          algebraMap ℚ R ((BraidGroup.exponentSum n β).toAdd / 2) • v := by
  have hmul : ∀ x y : (GradedCompletion (gradedPart R n))ˣ ⋊[relabelUnits R n] Equiv.Perm (Fin n),
      (x * y).left.val = x.left.val * relabel R x.right y.left.val := fun _ _ => rfl
  have hp : ∀ (s : Equiv.Perm (Fin n)) (d : ℕ) (x : GradedCompletion (gradedPart R n)),
      component (gradedPart R n) d (relabel R s x) = permute R s (component (gradedPart R n) d x) :=
    fun s d x => by rw [relabel, component_map]
  have hf : ∀ (s : Equiv.Perm (Fin n)) (f : HorizontalAlgebra R n →ₗ[R] M),
      (∀ a b h, f (chord R a b h) = v) →
        ∀ a b h, (f ∘ₗ (permute R s).toLinearMap) (chord R a b h) = v := fun s f hf a b h =>
    (congrArg f (permute_chord R s a b h)).trans (hf _ _ _)
  have hβ : β ∈ Subgroup.closure (Set.range (BraidGroup.σ : Fin (n - 1) → BraidGroup n)) := by
    rw [BraidGroup.closure_range_σ]
    trivial
  induction hβ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨h0, h1⟩ := component_crossing hΦ n i
    rw [representation, BraidGroup.exponentSum, BraidGroup.lift_σ, BraidGroup.lift_σ]
    refine ⟨h0, fun f hf => ?_⟩
    rw [h1, map_smul, hf, toAdd_ofAdd, Int.cast_one, one_div]
  | one =>
    rw [map_one, map_one]
    refine ⟨component_zero_one, fun f _ => ?_⟩
    change f (component (gradedPart R n) 1 1) = _
    rw [component_one, if_neg one_ne_zero, map_zero, toAdd_one, Int.cast_zero, zero_div, map_zero,
      zero_smul]
  | mul x y _ _ hx hy =>
    have h0 : component (gradedPart R n) 0 (relabel R (representation hΦ n x).right
        (representation hΦ n y).left.val) = 1 := by rw [hp, hy.1, map_one]
    rw [map_mul, map_mul, hmul]
    refine ⟨by rw [component_zero_mul, hx.1, h0, one_mul], fun f h => ?_⟩
    rw [component_one_mul_eq_add hx.1 h0, map_add, hx.2 f h, hp]
    refine (congrArg (_ + ·) (hy.2 _ (hf _ f h))).trans ?_
    rw [← add_smul, ← map_add, toAdd_mul, Int.cast_add, add_div]
  | inv x _ hx =>
    have h : (representation hΦ n x).left.val * relabel R (representation hΦ n x).right
        (representation hΦ n x⁻¹).left.val = 1 := by
      rw [← hmul, ← map_mul, mul_inv_cancel, map_one]
      rfl
    have h0 : component (gradedPart R n) 0 (relabel R (representation hΦ n x).right
        (representation hΦ n x⁻¹).left.val) = 1 := by
      have := congrArg (component (gradedPart R n) 0) h
      rwa [component_zero_mul, hx.1, one_mul, component_zero_one] at this
    refine ⟨?_, fun f h' => ?_⟩
    · rw [hp] at h0
      have := congrArg (permute R (representation hΦ n x).right⁻¹) h0
      rwa [← permute_mul_apply, inv_mul_cancel, permute_one_apply, map_one] at this
    · have h1 := congrArg (component (gradedPart R n) 1) h
      rw [component_one_mul_eq_add hx.1 h0, component_one, if_neg one_ne_zero, hp] at h1
      have h2 := congrArg (f ∘ₗ (permute R (representation hΦ n x).right⁻¹).toLinearMap) h1
      rw [map_add, hx.2 _ (hf _ f h'), map_zero] at h2
      change _ + f (permute R _ (permute R _ _)) = 0 at h2
      rw [← permute_mul_apply, inv_mul_cancel, permute_one_apply] at h2
      rw [eq_neg_of_add_eq_zero_right h2, map_inv, toAdd_inv, Int.cast_neg, neg_div, map_neg,
        neg_smul]

/-- The terms up to degree two of the series of a power of the generator on two strands. -/
theorem component_representation_pow (hΦ : Associator.IsDrinfeldAssociator (1 : R) Φ) (m : ℕ) :
    component (gradedPart R 2) 0
        (representation hΦ 2 (BraidGroup.σ ⟨0, by decide⟩ ^ m)).left.val = 1 ∧
      component (gradedPart R 2) 1
        (representation hΦ 2 (BraidGroup.σ ⟨0, by decide⟩ ^ m)).left.val =
          algebraMap ℚ R (m / 2) • chord R 0 1 (by decide) ∧
      component (gradedPart R 2) 2
        (representation hΦ 2 (BraidGroup.σ ⟨0, by decide⟩ ^ m)).left.val =
          algebraMap ℚ R (m ^ 2 / 8) • (chord R 0 1 (by decide) * chord R 0 1 (by decide)) := by
  have hs : ∀ s : Equiv.Perm (Fin 2),
      permute R s (chord R 0 1 (by decide)) = chord R 0 1 (by decide) := fun s => by
    rw [permute_chord]
    have h : (s 0 = 0 ∧ s 1 = 1) ∨ (s 0 = 1 ∧ s 1 = 0) := by decide +revert
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    · simp only [h, h']
    · simp only [h, h']
      exact chord_comm R 1 0 (by decide)
  have hp : ∀ (s : Equiv.Perm (Fin 2)) (d : ℕ) (x : GradedCompletion (gradedPart R 2)),
      component (gradedPart R 2) d (relabel R s x) = permute R s (component (gradedPart R 2) d x) :=
    fun s d x => by rw [relabel, component_map]
  have hσ : (representation hΦ 2 (BraidGroup.σ ⟨0, by decide⟩)).left =
      expHalf (chordSum R {0} {1}) := by
    rw [representation, BraidGroup.lift_σ]
    exact congrArg SemidirectProduct.left (crossing_first hΦ 0)
  obtain ⟨y0, y1, y2⟩ := component_expHalf (chordSum R {(0 : Fin 2)} {1})
  have ht : (chordSum R {(0 : Fin 2)} {1} : HorizontalAlgebra R 2) = chord R 0 1 (by decide) := by
    rw [chordSum_singleton (by decide)]
  rw [ht] at y1 y2
  induction m with
  | zero =>
    rw [pow_zero, map_one]
    change component _ 0 1 = 1 ∧ component _ 1 1 = _ ∧ component _ 2 1 = _
    rw [component_zero_one, component_one, component_one, if_neg (by decide), if_neg (by decide)]
    norm_num
  | succ m ih =>
    obtain ⟨x0, x1, x2⟩ := ih
    have e : (representation hΦ 2 (BraidGroup.σ ⟨0, by decide⟩ ^ (m + 1))).left.val =
        (representation hΦ 2 (BraidGroup.σ ⟨0, by decide⟩ ^ m)).left.val * relabel R
          (representation hΦ 2 (BraidGroup.σ ⟨0, by decide⟩ ^ m)).right
            (expHalf (chordSum R {0} {1})).val := by
      rw [pow_succ, map_mul, ← hσ]
      rfl
    obtain ⟨s, h⟩ : ∃ s, s = (representation hΦ 2 (BraidGroup.σ ⟨0, by decide⟩ ^ m)).right :=
      ⟨_, rfl⟩
    rw [← h] at e
    have z0 : component (gradedPart R 2) 0
        (relabel R s (expHalf (chordSum R {0} {1})).val) = 1 := by
      rw [hp, y0, map_one]
    rw [e, component_zero_mul, component_one_mul_eq_add x0 z0, component_two_mul x0 z0, x0, x1, x2,
      z0, hp, hp, y1, y2, map_smul, map_smul, map_mul, hs]
    refine ⟨one_mul 1, ?_, ?_⟩
    · rw [← add_smul, ← map_add]
      congr 2
      push_cast
      ring
    · rw [smul_mul_smul_comm, ← map_mul, ← add_smul, ← map_add, ← add_smul, ← map_add]
      congr 2
      push_cast
      ring

omit [Algebra ℚ R] in
/-- The terms of a series of horizontal chord diagrams among all chord diagrams. -/
theorem component_toCompleted (n d : ℕ) (x : GradedCompletion (gradedPart R n)) :
    component (StrandChord.ChordAlgebra.degreePart R (Fin n)) d
        (HorizontalChords.toCompletedChordAlgebra R n x) =
      HorizontalChords.toChordAlgebra R n (component (gradedPart R n) d x) :=
  component_map _ _ d x

omit [Algebra ℚ R] in
/-- A horizontal diagram with one chord among all chord diagrams. -/
theorem toChordAlgebra_chord {n : ℕ} (a b : Fin n) (h : a ≠ b) :
    HorizontalChords.toChordAlgebra R n (chord R a b h) =
      StrandChord.ChordAlgebra.of R (Fin n) (StrandChord.Diagram.chord a b) :=
  liftFamily_chord _ _ _ _ a b h

/-- The term of degree one of the closure of the series of a braid. -/
theorem term_one_closing_representation (hΦ : Associator.IsDrinfeldAssociator (1 : R) Φ)
    {Ψ : (StrandChord.CompletedChordAlgebra R (Fin 3))ˣ}
    (h0 : component (StrandChord.ChordAlgebra.degreePart R (Fin 3)) 0 Ψ.val = 1)
    (h1 : component (StrandChord.ChordAlgebra.degreePart R (Fin 3)) 1 Ψ.val = 0) {n k : ℕ}
    (s : Equiv.Perm (Fin n)) (b : Fin k → Fin n) (hb : ∀ i, ∃! c, s.SameCycle (b c) i)
    (β : BraidGroup n) {v : Space R k}
    (hv : ∀ a c, a ≠ c → (pattern s b hb).closure R (StrandChord.ChordAlgebra.of R _
      (StrandChord.Diagram.chord (.inl a) (.inl c))) = v) :
    (closing Ψ s b hb (HorizontalChords.toCompletedChordAlgebra R n
      (representation hΦ n β).left)).term 1 =
        algebraMap ℚ R ((BraidGroup.exponentSum n β).toAdd / 2) • v := by
  obtain ⟨x0, x1⟩ := map_component_representation hΦ (v := v) β
  rw [term_one_closing h0 h1 s b hb (by rw [component_toCompleted, x0, map_one]),
    component_toCompleted]
  refine x1 ((pattern s b hb).closure R ∘ₗ
    (StrandPlacement.place R Function.Embedding.inl).toLinearMap ∘ₗ
      (HorizontalChords.toChordAlgebra R n).toLinearMap) fun a c h => ?_
  refine (congrArg ((pattern s b hb).closure R) ?_).trans (hv a c h)
  refine (congrArg _ (toChordAlgebra_chord a c h)).trans ((StrandPlacement.place_of R _ _).trans ?_)
  exact congrArg _ (StrandPlacement.placeDiagram_chord Function.Embedding.inl a c)

end Published2.ClosedBraid.Terms

end
