/-
The relations of the chords between a thin knot and a point, as steps.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisSolve

/-!
# Steps of a thin knot

The relations of the chords from the point, and of those to it, move their values from one slice of
a thin knot to the next one by steps.

## Main definitions

* `KnotContact.Thin.TripleValues.IsLeftStep`, `KnotContact.Thin.TripleValues.IsRightStep`: values at
  two slices that solve the relations.

## Main results

* `KnotContact.Thin.IsAxisTriple.exists_isLeftStep_iff`,
  `KnotContact.Thin.IsAxisTriple.exists_isRightStep_iff`: they are related by steps.
* `KnotContact.Thin.IsAxisTriple.map_toKnot_eq_zero`,
  `KnotContact.Thin.IsAxisTriple.map_fromKnot_eq_zero`: the relations only see two slices.
-/

open Multiplicative MulOpposite Braid NgDGA Set

noncomputable section

namespace KnotContact.Thin

variable {n m q : ℕ} {A₀ A₁ B₀ B₁ C₁ C₂ : Type} {N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂}
  {C : AxisChoice n m} {β : Blocks n} {T : TripleValues A₀ A₁ B₀ B₁ C₁ C₂}

/-! ### The relations -/

/-- The relations of the left module. -/
private theorem IsAxisTriple.exists_toKnot_eq (h : IsAxisTriple N C β q T) (s : ZMod (2 * m)) :
    ∃ (x : Fin n → Bool → ℤˣ) (ν : Bool → Bool → ℤ), (∀ i, -(x i false * x i true) = C.sign s i) ∧
      ∀ i, T.toKnot (N.toWide (s, i)) = ∑ b, (x i b : ℤ) • N.toAt C β q s i b +
        (β.letter q s).elim 0 fun g => if i = outer g then ∑ b, ∑ c, ν b c •
          (N.shortAt C β q s (outward g) b * C.turnAt β q s (outward g) b) •
            N.toAt C β q s (inner g) c else 0 := by
  have h1 (i) (x : ℤˣ) : ((x : ℤ) • (N.toAt C β q s i false - (C.sign s i : ℤ) •
      N.toAt C β q s i true)) = ∑ b, ((bif b then -(x * C.sign s i) else x : ℤˣ) : ℤ) •
        N.toAt C β q s i b := by
    simp only [Fintype.sum_bool, cond_true, cond_false, Units.val_neg, Units.val_mul, smul_sub,
      smul_smul, neg_smul]
    abel
  have h2 (i) (x : ℤˣ) : -((bif false then -(x * C.sign s i) else x) *
      (bif true then -(x * C.sign s i) else x)) = C.sign s i := by
    rw [cond_false, cond_true, mul_neg, neg_neg, ← mul_assoc, Int.units_mul_self, one_mul]
  cases hg : β.letter q s with
  | none =>
    choose x hx using fun i => h.toKnot s i (by simp [hg])
    exact ⟨fun i b => bif b then -(x i * C.sign s i) else x i, 0, fun i => h2 i (x i), fun i => by
      rw [hx, h1, Option.elim_none, add_zero]⟩
  | some g =>
    obtain ⟨x₀, ν, h0⟩ := h.toKnot_outer s g hg
    have key (i) : ∃ x : ℤˣ, T.toKnot (N.toWide (s, i)) = (x : ℤ) • (N.toAt C β q s i false -
        (C.sign s i : ℤ) • N.toAt C β q s i true) + if i = outer g then ∑ b, ∑ c, ν b c •
          (N.shortAt C β q s (outward g) b * C.turnAt β q s (outward g) b) •
            N.toAt C β q s (inner g) c else 0 := by
      by_cases hi : i = outer g
      · subst hi
        exact ⟨x₀, by rw [if_pos rfl, h0]⟩
      · obtain ⟨x, hx⟩ := h.toKnot s i fun g' hg' => by
          rw [hg, Option.some.injEq] at hg'
          exact hg' ▸ hi
        exact ⟨x, by rw [if_neg hi, hx, add_zero]⟩
    choose x hx using key
    exact ⟨fun i b => bif b then -(x i * C.sign s i) else x i, ν, fun i => h2 i (x i), fun i => by
      rw [hx, h1, Option.elim_some]⟩

/-- The relations of the right module. -/
private theorem IsAxisTriple.exists_fromKnot_eq (h : IsAxisTriple N C β q T) (s : ZMod (2 * m)) :
    ∃ (x : Fin n → Bool → ℤˣ) (ν : Bool → Bool → ℤ),
      ∀ i, T.fromKnot (N.fromWide (s, i)) = ∑ b, (x i b : ℤ) • N.fromAt C β q s i b +
        (β.letter q s).elim 0 fun g => if i = outer g then ∑ b, ∑ c, ν b c •
          op (C.turnAt β q s (inward g) b * N.shortAt C β q s (inward g) b) •
            N.fromAt C β q s (inner g) c else 0 := by
  cases hg : β.letter q s with
  | none =>
    choose x hx using fun i => h.fromKnot s i (by simp [hg])
    exact ⟨x, 0, fun i => by rw [hx, Option.elim_none, add_zero]⟩
  | some g =>
    obtain ⟨x₀, ν, h0⟩ := h.fromKnot_outer s g hg
    have key (i) : ∃ x : Bool → ℤˣ, T.fromKnot (N.fromWide (s, i)) =
        ∑ b, (x b : ℤ) • N.fromAt C β q s i b + if i = outer g then ∑ b, ∑ c, ν b c •
          op (C.turnAt β q s (inward g) b * N.shortAt C β q s (inward g) b) •
            N.fromAt C β q s (inner g) c else 0 := by
      by_cases hi : i = outer g
      · subst hi
        exact ⟨x₀, by rw [if_pos rfl, h0]⟩
      · obtain ⟨x, hx⟩ := h.fromKnot s i fun g' hg' => by
          rw [hg, Option.some.injEq] at hg'
          exact hg' ▸ hi
        exact ⟨x, by rw [if_neg hi, hx, add_zero]⟩
    choose x hx using key
    exact ⟨x, ν, fun i => by rw [hx, Option.elim_some]⟩

/-! ### Values -/

section Values

variable {S H : Type} [Ring S] [AddCommGroup H]

/-- The values `v` at the slice `s` and `v'` at the next one solve the relations of the left
module. -/
def TripleValues.IsLeftStep [Module S H] (T : TripleValues A₀ A₁ B₀ B₁ C₁ C₂)
    (N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂) (φ : ChordAlgebra A₀ →+* S) (s : ZMod (2 * m))
    (v v' : Fin n → H) : Prop :=
  ∃ E : (B₀ →₀ ChordAlgebra A₀) →ₛₗ[φ] H, ∀ i, E (Finsupp.single (N.toNarrow (s, i)) 1) = v i ∧
    E (Finsupp.single (N.toNarrow (s + 1, i)) 1) = v' i ∧ E (T.toKnot (N.toWide (s, i))) = 0

/-- The values `u` at the slice `s` and `u'` at the next one solve the relations of the right
module. -/
def TripleValues.IsRightStep [Module Sᵐᵒᵖ H] (T : TripleValues A₀ A₁ B₀ B₁ C₁ C₂)
    (N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂) (φ : ChordAlgebra A₀ →+* S) (s : ZMod (2 * m))
    (u u' : Fin n → H) : Prop :=
  ∃ E : (C₁ →₀ ChordAlgebra A₀) →ₛₗ[RingHom.op φ] H,
    ∀ i, E (Finsupp.single (N.fromNarrow (s, i)) 1) = u i ∧
      E (Finsupp.single (N.fromNarrow (s + 1, i)) 1) = u' i ∧ E (T.fromKnot (N.fromWide (s, i))) = 0

/-- Linear maps of the values. -/
theorem TripleValues.IsLeftStep.map {H' : Type} [AddCommGroup H'] [Module S H] [Module S H']
    {φ : ChordAlgebra A₀ →+* S} {s : ZMod (2 * m)} {v v' : Fin n → H}
    (h : T.IsLeftStep N φ s v v') (f : H →ₗ[S] H') :
    T.IsLeftStep N φ s (fun i => f (v i)) fun i => f (v' i) := by
  obtain ⟨E, hE⟩ := h
  exact ⟨f.comp E, fun i => ⟨congrArg f (hE i).1, congrArg f (hE i).2.1,
    (congrArg f (hE i).2.2).trans (map_zero f)⟩⟩

/-- Linear maps of the values. -/
theorem TripleValues.IsRightStep.map {H' : Type} [AddCommGroup H'] [Module Sᵐᵒᵖ H]
    [Module Sᵐᵒᵖ H'] {φ : ChordAlgebra A₀ →+* S} {s : ZMod (2 * m)} {u u' : Fin n → H}
    (h : T.IsRightStep N φ s u u') (f : H →ₗ[Sᵐᵒᵖ] H') :
    T.IsRightStep N φ s (fun i => f (u i)) fun i => f (u' i) := by
  obtain ⟨E, hE⟩ := h
  exact ⟨f.comp E, fun i => ⟨congrArg f (hE i).1, congrArg f (hE i).2.1,
    (congrArg f (hE i).2.2).trans (map_zero f)⟩⟩

/-- The short chord `p` at the slice `s` as it acts on the chords from the point. -/
def AxisNames.leftCord (N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂) (C : AxisChoice n m)
    (φ : ChordAlgebra A₀ →+* S) (s : ZMod (2 * m)) (p : OffDiag (Fin n)) : S :=
  φ (wordElement (chordLetter (N.short (s, p)))) * φ (classElement (ofAdd (0, -C.down s p)))

/-- The short chord `p` at the slice `s` as it acts on the chords to the point. -/
def AxisNames.rightCord (N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂) (C : AxisChoice n m)
    (φ : ChordAlgebra A₀ →+* S) (s : ZMod (2 * m)) (p : OffDiag (Fin n)) : Sᵐᵒᵖ :=
  op (φ (classElement (ofAdd (0, -C.down s p))) * φ (wordElement (chordLetter (N.short (s, p)))))

/-- Values on the basis of a free left module give a semilinear map. -/
theorem exists_leftValue [Module S H] (φ : ChordAlgebra A₀ →+* S) (W : B₀ → H) :
    ∃ E : (B₀ →₀ ChordAlgebra A₀) →ₛₗ[φ] H, ∀ x, E x = x.sum fun b r => φ r • W b :=
  ⟨Finsupp.lsum ℕ fun b => (LinearMap.toSpanSingleton S H (W b)).comp φ.toSemilinearMap,
    fun _ => rfl⟩

/-- Values on the basis of a free right module give a semilinear map. -/
theorem exists_rightValue [Module Sᵐᵒᵖ H] (φ : ChordAlgebra A₀ →+* S) (W : C₁ → H) :
    ∃ E : (C₁ →₀ ChordAlgebra A₀) →ₛₗ[RingHom.op φ] H, ∀ x, E x = x.sum fun c r => op (φ r) • W c :=
  ⟨Finsupp.lsum ℕ fun c => (LinearMap.toSpanSingleton Sᵐᵒᵖ H (W c)).comp
    (⟨⟨fun r => op (φ r), fun r r' => congrArg op (map_add φ r r')⟩,
      fun r r' => congrArg op (map_mul φ r' r.unop)⟩ : ChordAlgebra A₀ →ₛₗ[RingHom.op φ] Sᵐᵒᵖ),
    fun _ => rfl⟩

omit [AddCommGroup H] in
private theorem exists_values {B : Type} (e : ZMod (2 * m) × Fin n ≃ B) (s : ZMod (2 * m))
    (v v' : Fin n → H) : ∃ W : B → H, ∀ i, W (e (s, i)) = v i ∧ W (e (s + 1, i)) = v' i := by
  classical
  refine ⟨fun b => if (e.symm b).1 = s then v (e.symm b).2 else v' (e.symm b).2, fun i => ?_⟩
  have := ZMod.nontrivial_iff.2 (show 2 * m ≠ 1 by omega)
  simp

end Values

/-- **The relations of the left module are steps.** -/
theorem IsAxisTriple.exists_isLeftStep_iff (h : IsAxisTriple N C β q T) (s : ZMod (2 * m)) :
    ∃ (ν : ℤ) (ζ : ℤˣ), ∀ {S : Type} [Ring S] {τ : Multiplicative (ℤ × ℤ) →* S}
      {φ : ChordAlgebra A₀ →+* S}, (∀ γ, φ (classElement γ) = τ γ) →
      (∀ p, φ (T.pure (N.pure (.inl (s, p)))) = 0) →
      (∀ g ∈ β.letter q s, N.leftCord C φ s (outward g) = (ζ : ℤ) • (τ (C.passage s (outer g)) *
        N.leftCord C φ (s + 1) (pairMap (β.renumber q s) (outward g)) *
          τ (C.passage s (inner g))⁻¹)) ∧
      ∀ {H : Type} [AddCommGroup H] [Module S H] {v v' : Fin n → H},
        T.IsLeftStep N φ s v v' ↔ IsStep (β.letter q s) (β.renumber q s)
          (fun i => signed τ (C.sign s i, C.passage s i))
          (fun g => ν • N.leftCord C φ s (outward g)) v v' := by
  obtain ⟨x, ν, hx, hr⟩ := h.exists_toKnot_eq s
  have h1 : ∃ y : Bool → ℤˣ, ∀ g ∈ β.letter q s, ∃ γ, T.pure (N.pure (.inl (s, outward g))) =
      (∑ b, (y b : ℤ) • (N.shortAt C β q s (outward g) b * C.turnAt β q s (outward g) b)) *
        classElement γ := by
    cases hg : β.letter q s with
    | none => exact ⟨1, by simp⟩
    | some g =>
      obtain ⟨y, γ, hy⟩ := h.short_outward s g hg
      exact ⟨y, fun g' hg' => ⟨γ, by rw [← Option.some.inj hg', hy]⟩⟩
  obtain ⟨y, hy⟩ := h1
  obtain ⟨M, hM⟩ := exists_isStep_iff (β.letter q s) x ν y
  refine ⟨M, -(y false * y true), fun {S} _ {τ φ} hτ hφ => ?_⟩
  have h2 : ∀ g ∈ β.letter q s, ∑ b, (y b : ℤ) • (φ (N.shortAt C β q s (outward g) b) *
      φ (C.turnAt β q s (outward g) b)) = 0 := fun g hg => by
    obtain ⟨γ, hγ⟩ := hy g hg
    have h2 := congrArg (fun z => φ z * φ (classElement γ⁻¹)) hγ
    simp only [map_mul] at h2
    rw [hφ, zero_mul, mul_assoc, ← map_mul φ (classElement γ), ← classElement_mul, mul_inv_cancel,
      classElement_one, map_one, mul_one, map_sum] at h2
    simpa using h2.symm
  have h3 {H : Type} [AddCommGroup H] [Module S H] {v v' : Fin n → H}
      (E : (B₀ →₀ ChordAlgebra A₀) →ₛₗ[φ] H)
      (hv : ∀ i, E (Finsupp.single (N.toNarrow (s, i)) 1) = v i ∧
        E (Finsupp.single (N.toNarrow (s + 1, i)) 1) = v' i) := hM (E := E.toAddMonoidHom)
      (ρ := β.renumber q s) (p := fun i => τ (C.passage s i))
      (e := fun i => signed τ (C.sign s i, C.passage s i)) (w := v) (w' := v')
      (r := fun g b => φ (N.shortAt C β q s (outward g) b) * φ (C.turnAt β q s (outward g) b))
      (t := fun g b z => (N.shortAt C β q s (outward g) b * C.turnAt β q s (outward g) b) • z)
      (u := fun i b => N.toAt C β q s i b) (v := fun i => T.toKnot (N.toWide (s, i)))
      (fun i => by rw [coe_signed, hx]) h2 (fun i => ⟨(hv i).1, by
        rw [← (hv (β.renumber q s i)).2, ← hτ, ← map_smulₛₗ, Finsupp.smul_single, smul_eq_mul,
          mul_one]
        rfl⟩)
      (fun g i b c => (map_smulₛₗ E _ _).trans (congrArg (· • _) (map_mul φ _ _))) hr
  refine ⟨fun g hg => ?_, fun {H} _ _ {v v'} => ⟨fun ⟨E, hE⟩ => ?_, fun hE => ?_⟩⟩
  · have h4 := (relation_eq_zero_iff (c := 0)).1 ((add_zero _).trans (h2 g hg))
    rw [smul_zero, add_zero] at h4
    refine h4.trans (congrArg _ ?_)
    simp only [AxisNames.shortAt, AxisChoice.turnAt, AxisNames.leftCord, map_mul, hτ, mul_assoc]
    rw [← map_mul, mul_comm (C.passage _ _)⁻¹, map_mul]
    rfl
  · exact (h3 E fun i => ⟨(hE i).1, (hE i).2.1⟩).1 fun i => (hE i).2.2
  · obtain ⟨W, hW⟩ := exists_values N.toNarrow s v v'
    obtain ⟨E, hE'⟩ := exists_leftValue φ W
    have h4 (i) : E (Finsupp.single (N.toNarrow (s, i)) 1) = v i ∧
        E (Finsupp.single (N.toNarrow (s + 1, i)) 1) = v' i := by
      simp [hE', hW]
    exact ⟨E, fun i => ⟨(h4 i).1, (h4 i).2, (h3 E h4).2 hE i⟩⟩

/-- **The relations of the right module are steps.** -/
theorem IsAxisTriple.exists_isRightStep_iff (h : IsAxisTriple N C β q T) (s : ZMod (2 * m)) :
    ∃ (x : Fin n → ℤˣ) (ν : ℤ) (ζ : ℤˣ), ∀ {S : Type} [Ring S] {τ : Multiplicative (ℤ × ℤ) →* S}
      {φ : ChordAlgebra A₀ →+* S}, (∀ γ, φ (classElement γ) = τ γ) →
      (∀ p, φ (T.pure (N.pure (.inl (s, p)))) = 0) →
      (∀ g ∈ β.letter q s, N.rightCord C φ s (inward g) = (ζ : ℤ) •
        (opClasses τ (C.passage s (outer g)) *
          N.rightCord C φ (s + 1) (pairMap (β.renumber q s) (inward g)) *
            opClasses τ (C.passage s (inner g))⁻¹)) ∧
      ∀ {H : Type} [AddCommGroup H] [Module Sᵐᵒᵖ H] {u u' : Fin n → H},
        T.IsRightStep N φ s u u' ↔ IsStep (β.letter q s) (β.renumber q s)
          (fun i => signed (opClasses τ) (x i, C.passage s i))
          (fun g => ν • N.rightCord C φ s (inward g)) u u' := by
  obtain ⟨x, ν, hr⟩ := h.exists_fromKnot_eq s
  have h1 : ∃ y : Bool → ℤˣ, ∀ g ∈ β.letter q s, ∃ γ, T.pure (N.pure (.inl (s, inward g))) =
      classElement γ * ∑ b, (y b : ℤ) • (C.turnAt β q s (inward g) b *
        N.shortAt C β q s (inward g) b) := by
    cases hg : β.letter q s with
    | none => exact ⟨1, by simp⟩
    | some g =>
      obtain ⟨y, γ, hy⟩ := h.short_inward s g hg
      exact ⟨y, fun g' hg' => ⟨γ, by rw [← Option.some.inj hg', hy]⟩⟩
  obtain ⟨y, hy⟩ := h1
  obtain ⟨M, hM⟩ := exists_isStep_iff (β.letter q s) x ν y
  refine ⟨fun i => -(x i false * x i true), M, -(y false * y true), fun {S} _ {τ φ} hτ hφ => ?_⟩
  have h2 : ∀ g ∈ β.letter q s, ∑ b, (y b : ℤ) • op (φ (C.turnAt β q s (inward g) b) *
      φ (N.shortAt C β q s (inward g) b)) = 0 := fun g hg => by
    obtain ⟨γ, hγ⟩ := hy g hg
    have h2 := congrArg (fun z => φ (classElement γ⁻¹) * φ z) hγ
    simp only [map_mul] at h2
    rw [hφ, mul_zero, ← mul_assoc, ← map_mul φ (classElement _), ← classElement_mul, inv_mul_cancel,
      classElement_one, map_one, one_mul, map_sum] at h2
    have h3 := congrArg (opAddEquiv : S ≃+ Sᵐᵒᵖ) h2.symm
    rw [map_sum, map_zero] at h3
    refine (Finset.sum_congr rfl fun b _ => ?_).trans h3
    rw [map_zsmul, map_zsmul, map_mul]
    rfl
  have h3 {H : Type} [AddCommGroup H] [Module Sᵐᵒᵖ H] {v v' : Fin n → H}
      (E : (C₁ →₀ ChordAlgebra A₀) →ₛₗ[RingHom.op φ] H)
      (hv : ∀ i, E (Finsupp.single (N.fromNarrow (s, i)) 1) = v i ∧
        E (Finsupp.single (N.fromNarrow (s + 1, i)) 1) = v' i) := hM (E := E.toAddMonoidHom)
      (ρ := β.renumber q s) (p := fun i => opClasses τ (C.passage s i))
      (e := fun i => signed (opClasses τ) (-(x i false * x i true), C.passage s i))
      (w := v) (w' := v')
      (r := fun g b => op (φ (C.turnAt β q s (inward g) b) * φ (N.shortAt C β q s (inward g) b)))
      (t := fun g b z => op (C.turnAt β q s (inward g) b * N.shortAt C β q s (inward g) b) • z)
      (u := fun i b => N.fromAt C β q s i b) (v := fun i => T.fromKnot (N.fromWide (s, i)))
      (fun i => by rw [coe_signed]) h2 (fun i => ⟨(hv i).1, by
        refine Eq.trans ?_ (congrArg (op · • _) (hτ _))
        rw [← (hv (β.renumber q s i)).2]
        refine Eq.trans ?_ (map_smulₛₗ E (op _) _)
        rw [Finsupp.smul_single, op_smul_eq_mul, one_mul]
        rfl⟩)
      (fun g i b c => (map_smulₛₗ E _ _).trans (congrArg (op · • _) (map_mul φ _ _))) hr
  refine ⟨fun g hg => ?_, fun {H} _ _ {v v'} => ⟨fun ⟨E, hE⟩ => ?_, fun hE => ?_⟩⟩
  · have h4 := (relation_eq_zero_iff (c := 0)).1 ((add_zero _).trans (h2 g hg))
    rw [smul_zero, add_zero] at h4
    refine h4.trans (congrArg _ ?_)
    simp only [AxisNames.shortAt, AxisChoice.turnAt, AxisNames.rightCord, map_mul, hτ]
    refine congrArg op (?_ : _ = τ (C.passage s (inner g))⁻¹⁻¹ * (_ * τ (C.passage s (outer g))⁻¹))
    rw [inv_inv, ← mul_assoc, ← mul_assoc, ← mul_assoc, unop_op, ← mul_assoc, ← map_mul τ,
      ← map_mul τ, mul_comm (C.passage _ _)]
    rfl
  · exact (h3 E fun i => ⟨(hE i).1, (hE i).2.1⟩).1 fun i => (hE i).2.2
  · obtain ⟨W, hW⟩ := exists_values N.fromNarrow s v v'
    obtain ⟨E, hE'⟩ := exists_rightValue φ W
    have h4 (i) : E (Finsupp.single (N.fromNarrow (s, i)) 1) = v i ∧
        E (Finsupp.single (N.fromNarrow (s + 1, i)) 1) = v' i := by
      simp [hE', hW]
    exact ⟨E, fun i => ⟨(h4 i).1, (h4 i).2, (h3 E h4).2 hE i⟩⟩

section Relations

variable {S H : Type} [Ring S] [AddCommGroup H] {φ : ChordAlgebra A₀ →+* S} {s : ZMod (2 * m)}

/-- The relations of the left module only see the values at the two slices next to them. -/
theorem IsAxisTriple.map_toKnot_eq_zero (h : IsAxisTriple N C β q T) [Module S H]
    {E : (B₀ →₀ ChordAlgebra A₀) →ₛₗ[φ] H} (hE : T.IsLeftStep N φ s
      (fun i => E (Finsupp.single (N.toNarrow (s, i)) 1))
      fun i => E (Finsupp.single (N.toNarrow (s + 1, i)) 1)) (i : Fin n) :
    E (T.toKnot (N.toWide (s, i))) = 0 := by
  obtain ⟨E', hE'⟩ := hE
  obtain ⟨x, ν, -, hr⟩ := h.exists_toKnot_eq s
  have h1 (i b) : E (N.toAt C β q s i b) = E' (N.toAt C β q s i b) := by
    cases b
    · exact (hE' i).1.symm
    · have h1 : N.toAt C β q s i true = (classElement (C.passage s i) : ChordAlgebra A₀) •
          Finsupp.single (N.toNarrow (s + 1, β.renumber q s i)) 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one, AxisNames.toAt]
      rw [h1, map_smulₛₗ, map_smulₛₗ, (hE' _).2.1]
  rw [← (hE' i).2.2, hr]
  cases β.letter q s with
  | none => simp only [map_add, map_sum, map_zsmul, h1, Option.elim_none, map_zero]
  | some g =>
    by_cases hi : i = outer g
    · simp only [map_add, map_sum, map_zsmul, map_smulₛₗ, h1, Option.elim_some, if_pos hi]
    · simp only [map_add, map_sum, map_zsmul, h1, Option.elim_some, if_neg hi, map_zero]

/-- The relations of the right module only see the values at the two slices next to them. -/
theorem IsAxisTriple.map_fromKnot_eq_zero (h : IsAxisTriple N C β q T) [Module Sᵐᵒᵖ H]
    {E : (C₁ →₀ ChordAlgebra A₀) →ₛₗ[RingHom.op φ] H} (hE : T.IsRightStep N φ s
      (fun i => E (Finsupp.single (N.fromNarrow (s, i)) 1))
      fun i => E (Finsupp.single (N.fromNarrow (s + 1, i)) 1)) (i : Fin n) :
    E (T.fromKnot (N.fromWide (s, i))) = 0 := by
  obtain ⟨E', hE'⟩ := hE
  obtain ⟨x, ν, hr⟩ := h.exists_fromKnot_eq s
  have h1 (i b) : E (N.fromAt C β q s i b) = E' (N.fromAt C β q s i b) := by
    cases b
    · exact (hE' i).1.symm
    · have h1 : N.fromAt C β q s i true = op (classElement (C.passage s i)⁻¹ : ChordAlgebra A₀) •
          Finsupp.single (N.fromNarrow (s + 1, β.renumber q s i)) 1 := by
        rw [Finsupp.smul_single, op_smul_eq_mul, one_mul, AxisNames.fromAt]
      rw [h1, map_smulₛₗ, map_smulₛₗ, (hE' _).2.1]
  rw [← (hE' i).2.2, hr]
  cases β.letter q s with
  | none => simp only [map_add, map_sum, map_zsmul, h1, Option.elim_none, map_zero]
  | some g =>
    by_cases hi : i = outer g
    · simp only [map_add, map_sum, map_zsmul, map_smulₛₗ, h1, Option.elim_some, if_pos hi]
    · simp only [map_add, map_sum, map_zsmul, h1, Option.elim_some, if_neg hi, map_zero]

end Relations

end KnotContact.Thin

end
