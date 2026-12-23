/-
The products of the chords from a point of the axis of a thin knot and those to it.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisSteps
import Canon.Lemmas.FurtherProofs.KnotContact.Point.Frame

/-!
# Products at the slices of a thin knot

The products of the chords from a point of the axis with those to it, both at the same slice, are
given by those at the next slice and by the steps of the chords.

## Main results

* `KnotContact.Thin.IsAxisTriple.exists_leftEquiv`,
  `KnotContact.Thin.IsAxisTriple.exists_rightEquiv`: the values before a step and after it.
* `KnotContact.Thin.IsAxisTriple.product_iff`: the products at a slice and at the next one.
-/

open Multiplicative MulOpposite Braid NgDGA Set

noncomputable section

namespace KnotContact.Thin

open Cord

variable {n m q : ℕ} {A₀ A₁ B₀ B₁ C₁ C₂ : Type} {N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂}
  {C : AxisChoice n m} {β : Blocks n} {T : TripleValues A₀ A₁ B₀ B₁ C₁ C₂}
  {S H H' : Type} [Ring S] [AddCommGroup H] [Module S H] [AddCommGroup H'] [Module Sᵐᵒᵖ H']
  {φ : ChordAlgebra A₀ →+* S} {μ : H →+ H' →+ S} {s : ZMod (2 * m)}

/-- The relations of the left module give the values after a step from those before it. -/
theorem IsAxisTriple.exists_leftEquiv (h : IsAxisTriple N C β q T) (H : Type) [AddCommGroup H]
    [Module S H] (hφ : ∀ p, φ (T.pure (N.pure (.inl (s, p)))) = 0) :
    ∃ f : (Fin n → H) ≃ (Fin n → H), ∀ v v', T.IsLeftStep N φ s v v' ↔ f v = v' := by
  obtain ⟨ν, ζ, hs⟩ := h.exists_isLeftStep_iff s
  obtain ⟨f, hf⟩ := IsStep.exists_equiv (β.letter q s) (β.renumber q s)
    (fun i => signed (classes φ) (C.sign s i, C.passage s i))
    (fun g => ν • N.leftCord C φ s (outward g)) H
  exact ⟨f, fun v v' => ((hs (fun _ => rfl) hφ).2).trans (hf v v')⟩

/-- The relations of the right module give the values after a step from those before it. -/
theorem IsAxisTriple.exists_rightEquiv (h : IsAxisTriple N C β q T) (H : Type) [AddCommGroup H]
    [Module Sᵐᵒᵖ H] (hφ : ∀ p, φ (T.pure (N.pure (.inl (s, p)))) = 0) :
    ∃ f : (Fin n → H) ≃ (Fin n → H), ∀ u u', T.IsRightStep N φ s u u' ↔ f u = u' := by
  obtain ⟨x, ν, ζ, hs⟩ := h.exists_isRightStep_iff s
  obtain ⟨f, hf⟩ := IsStep.exists_equiv (β.letter q s) (β.renumber q s)
    (fun i => signed (opClasses (classes φ)) (x i, C.passage s i))
    (fun g => ν • N.rightCord C φ s (inward g)) H
  exact ⟨f, fun v v' => ((hs (fun _ => rfl) hφ).2).trans (hf v v')⟩

theorem extendProduct_single (P : B₀ → C₁ → ChordAlgebra A₀) (b : B₀) (c : C₁) :
    extendProduct P (Finsupp.single b 1) (Finsupp.single c 1) = P b c := by
  simp [extendProduct, Finsupp.sum_single_index]

/-- The products with a combination of chords to the point. -/
theorem exists_leftProduct (P : B₀ → C₁ → ChordAlgebra A₀) (φ : ChordAlgebra A₀ →+* S)
    (y : C₁ →₀ ChordAlgebra A₀) :
    ∃ E : (B₀ →₀ ChordAlgebra A₀) →ₛₗ[φ] S, ∀ x, E x = φ (extendProduct P x y) :=
  ⟨{  toFun := fun x => φ (extendProduct P x y)
      map_add' := fun x x' => by
        rw [← map_add, extendProduct, Finsupp.sum_add_index' (by simp)]
        · rfl
        · intro a r r'
          simp only [add_mul, Finsupp.sum_add]
      map_smul' := fun r x => by
        rw [smul_eq_mul, ← map_mul, extendProduct, extendProduct, Finsupp.sum_smul_index' (by simp),
          Finsupp.mul_sum]
        simp only [Finsupp.mul_sum, smul_eq_mul, mul_assoc] }, fun _ => rfl⟩

/-- The products with a combination of chords from the point. -/
theorem exists_rightProduct (P : B₀ → C₁ → ChordAlgebra A₀) (φ : ChordAlgebra A₀ →+* S)
    (x : B₀ →₀ ChordAlgebra A₀) :
    ∃ E : (C₁ →₀ ChordAlgebra A₀) →ₛₗ[RingHom.op φ] S, ∀ y, E y = φ (extendProduct P x y) :=
  ⟨{  toFun := fun y => φ (extendProduct P x y)
      map_add' := fun y y' => by
        rw [← map_add]
        simp only [extendProduct, ← Finsupp.sum_add]
        exact congrArg φ (Finsupp.sum_congr fun b _ =>
          Finsupp.sum_add_index' (by simp) (by simp [mul_add]))
      map_smul' := fun r y => by
        obtain ⟨r, rfl⟩ := op_surjective r
        refine Eq.trans ?_ (map_mul φ _ r)
        simp only [extendProduct, Finsupp.sum_mul]
        refine congrArg φ (Finsupp.sum_congr fun b _ => ?_)
        rw [Finsupp.sum_smul_index' (by simp)]
        simp only [op_smul_eq_mul, mul_assoc] }, fun _ => rfl⟩

/-- The products with a vector are linear. -/
theorem exists_leftPairing (hμ : IsPairing μ) (y : H') : ∃ f : H →ₗ[S] S, ∀ x, f x = μ x y :=
  ⟨⟨⟨fun x => μ x y, by simp⟩, fun r x => hμ.smul_left r x y⟩, fun _ => rfl⟩

/-- The products with a covector are linear. -/
theorem exists_rightPairing (hμ : IsPairing μ) (x : H) : ∃ f : H' →ₗ[Sᵐᵒᵖ] S, ∀ y, f y = μ x y :=
  ⟨⟨⟨fun y => μ x y, by simp⟩, fun r y => hμ.smul_right r.unop x y⟩, fun _ => rfl⟩

/-- Products with a vector. -/
theorem TripleValues.IsLeftStep.pair (hμ : IsPairing μ) {v v' : Fin n → H}
    (hv : T.IsLeftStep N φ s v v') (y : H') :
    T.IsLeftStep N φ s (fun i => μ (v i) y) fun i => μ (v' i) y := by
  obtain ⟨f, hf⟩ := exists_leftPairing hμ y
  simpa only [hf] using hv.map f

/-- Products with a covector. -/
theorem TripleValues.IsRightStep.pair (hμ : IsPairing μ) {u u' : Fin n → H'}
    (hu : T.IsRightStep N φ s u u') (x : H) :
    T.IsRightStep N φ s (fun i => μ x (u i)) fun i => μ x (u' i) := by
  obtain ⟨f, hf⟩ := exists_rightPairing hμ x
  simpa only [hf] using hu.map f

/-- **The products at a slice give those at the next one.** -/
theorem IsAxisTriple.product_iff (h : IsAxisTriple N C β q T) (hμ : IsPairing μ)
    (hφ : ∀ z ∈ T.nearIdeal N q s, φ z = 0) {v v' : Fin n → H} {u u' : Fin n → H'}
    (hv : T.IsLeftStep N φ s v v') (hu : T.IsRightStep N φ s u u') :
    (∀ i j, φ (T.product (N.toNarrow (s, i)) (N.fromNarrow (s, j))) = μ (v i) (u j)) ↔
      ∀ i j, φ (T.product (N.toNarrow (s + 1, i)) (N.fromNarrow (s + 1, j))) = μ (v' i) (u' j) := by
  have h0 (p) : φ (T.pure (N.pure (.inl (s, p)))) = 0 :=
    hφ _ (TwoSidedIdeal.subset_span ⟨0, p, by simp, by simp⟩)
  obtain ⟨f, hf⟩ := h.exists_leftEquiv S h0
  obtain ⟨f', hf'⟩ := h.exists_rightEquiv S h0
  have h1 (j) : f (fun i => φ (T.product (N.toNarrow (s, i)) (N.fromNarrow (s, j)))) =
      fun i => φ (T.product (N.toNarrow (s + 1, i)) (N.fromNarrow (s, j))) := by
    obtain ⟨E, hE⟩ := exists_leftProduct T.product φ (Finsupp.single (N.fromNarrow (s, j)) 1)
    exact (hf _ _).1 ⟨E, fun i => ⟨by rw [hE, extendProduct_single], by
      rw [hE, extendProduct_single], by rw [hE, hφ _ (h.near_left s i j)]⟩⟩
  have h2 (i) : f' (fun j => φ (T.product (N.toNarrow (s + 1, i)) (N.fromNarrow (s, j)))) =
      fun j => φ (T.product (N.toNarrow (s + 1, i)) (N.fromNarrow (s + 1, j))) := by
    obtain ⟨E, hE⟩ := exists_rightProduct T.product φ (Finsupp.single (N.toNarrow (s + 1, i)) 1)
    exact (hf' _ _).1 ⟨E, fun j => ⟨by rw [hE, extendProduct_single], by
      rw [hE, extendProduct_single], by rw [hE, hφ _ (h.near_right s i j)]⟩⟩
  have h3 (j) : f (fun i => μ (v i) (u j)) = fun i => μ (v' i) (u j) :=
    (hf _ _).1 (hv.pair hμ _)
  have h4 (i) : f' (fun j => μ (v' i) (u j)) = fun j => μ (v' i) (u' j) :=
    (hf' _ _).1 (hu.pair hμ _)
  have h5 (j) : (∀ i, φ (T.product (N.toNarrow (s, i)) (N.fromNarrow (s, j))) = μ (v i) (u j)) ↔
      ∀ i, φ (T.product (N.toNarrow (s + 1, i)) (N.fromNarrow (s, j))) = μ (v' i) (u j) := by
    rw [← funext_iff, ← funext_iff, ← h1, ← h3, f.apply_eq_iff_eq]
  have h6 (i) :
      (∀ j, φ (T.product (N.toNarrow (s + 1, i)) (N.fromNarrow (s, j))) = μ (v' i) (u j)) ↔
      ∀ j, φ (T.product (N.toNarrow (s + 1, i)) (N.fromNarrow (s + 1, j))) = μ (v' i) (u' j) := by
    rw [← funext_iff, ← funext_iff, ← h2, ← h4, f'.apply_eq_iff_eq]
  exact forall_comm.trans ((forall_congr' h5).trans (forall_comm.trans (forall_congr' h6)))

end KnotContact.Thin

end
