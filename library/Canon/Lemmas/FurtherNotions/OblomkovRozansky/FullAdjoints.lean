/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.SliceInduction
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.RightAdjointUnit

/-!
# The adjoints of the restriction to a parabolic subgroup, on the full space

The points `(X, g, Y₁, Y₂)` of `𝒳_2°` with `X` and `g` block upper triangular are reached by one
equation at a time: first the entries of `X` below the diagonal blocks vanish, then those of `g`.
So the restriction of factorizations to these points has both adjoints, and they differ by the
characters of these entries.

## Main results

* `FurtherNotions.OblomkovRozansky.hasTwistedAdjoints_fullLocus`
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace MvPolynomial OblomkovRozansky
open FurtherTheory
open FurtherTheory.GSlice (SlicePoint sliceSpace)

namespace FurtherNotions.OblomkovRozansky

section Coordinates

variable {σ P : Type*} {R : Subalgebra ℂ (P → ℂ)} {φ : P → σ → ℂ} {D : MvPolynomial σ ℂ} {K : Set σ}

/-- The coordinates `φ` identify the points with the solutions of the equations `x v = 0`, for `v`
in `K`, and `D ≠ 0`.  The regular functions are the polynomials divided by powers of `D`. -/
structure IsOpenCoordinates (R : Subalgebra ℂ (P → ℂ)) (φ : P → σ → ℂ) (D : MvPolynomial σ ℂ)
    (K : Set σ) : Prop where
  eval_ne_zero : ∀ z, eval (φ z) D ≠ 0
  apply_eq_zero : ∀ z, ∀ v ∈ K, φ z v = 0
  exists_eq : ∀ x : σ → ℂ, (∀ v ∈ K, x v = 0) → eval x D ≠ 0 → ∃ z, φ z = x
  mem : ∀ p k, (fun z => eval (φ z) p * (eval (φ z) D)⁻¹ ^ k) ∈ R
  exists_mul_pow : ∀ f ∈ R, ∃ k p, ∀ z, f z * eval (φ z) D ^ k = eval (φ z) p

namespace IsOpenCoordinates

variable (h : IsOpenCoordinates R φ D K) {v : σ} {f : P → ℂ}

include h

/-- A polynomial that vanishes at all points where some more coordinates do lies in the ideal of
these coordinates, if there is such a point. -/
theorem mem_span {L : Set σ} {z₀ : P} (h₀ : ∀ v ∈ L, φ z₀ v = 0) {p : MvPolynomial σ ℂ}
    (hp : ∀ z, (∀ v ∈ L, φ z v = 0) → eval (φ z) p = 0) : p ∈ Ideal.span (X '' (K ∪ L)) := by
  refine mem_span_of_vanishing (D := D) (fun e => h.eval_ne_zero z₀ ?_) fun x hx hD => ?_
  · rw [← eval_killVars_of_eq_zero (K := K ∪ L) (fun v hv => hv.elim (h.apply_eq_zero z₀ v) (h₀ v)),
      e, map_zero]
  · obtain ⟨z, rfl⟩ := h.exists_eq x (fun v hv => hx v (.inl hv)) hD
    exact hp z fun v hv => hx v (.inr hv)

theorem eval_eq_zero {p : MvPolynomial σ ℂ} (hp : p ∈ Ideal.span (X '' K)) (z : P) :
    eval (φ z) p = 0 :=
  (Ideal.span_le.2 (by
    rintro _ ⟨v, hv, rfl⟩
    exact (eval_X v).trans (h.apply_eq_zero z v hv)) : Ideal.span _ ≤ RingHom.ker (eval (φ z))) hp

/-- A function that vanishes where a coordinate does is a multiple of the coordinate. -/
theorem exists_eq_mul {z₀ : P} (h₀ : φ z₀ v = 0) (hf : f ∈ R) (hv : ∀ z, φ z v = 0 → f z = 0) :
    ∃ g ∈ R, ∀ z, f z = φ z v * g z := by
  obtain ⟨k, p, hp⟩ := h.exists_mul_pow f hf
  have hmem : p ∈ Ideal.span (X '' (K ∪ {v})) := h.mem_span (z₀ := z₀) (by simpa using h₀)
    fun z hz => by rw [← hp, hv z (hz v rfl), zero_mul]
  rw [Set.image_union, Set.image_singleton, Ideal.span_union] at hmem
  obtain ⟨r, hr, q, hq, rfl⟩ := Submodule.mem_sup.1 hmem
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hq
  refine ⟨_, h.mem q k, fun z => ?_⟩
  have e := hp z
  rw [map_add, h.eval_eq_zero hr, zero_add, map_mul, eval_X] at e
  rw [inv_pow, ← mul_assoc, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero k (h.eval_ne_zero z)), e, mul_comm]

/-- Another coordinate is no zero divisor. -/
theorem eq_zero_of_mul (hv : v ∉ K) (hf : f ∈ R) (h' : ∀ z, φ z v * f z = 0) : f = 0 := by
  obtain ⟨k, p, hp⟩ := h.exists_mul_pow f hf
  funext z
  have hker : Ideal.span (X '' K) ≤ RingHom.ker (killVars (B := ℂ) K) := Ideal.span_le.2 <| by
    rintro _ ⟨w, hw, rfl⟩
    show killVars K (X w) = 0
    rw [killVars, aeval_X, Set.indicator_of_notMem (not_not.2 hw)]
  have hmem : X v * p ∈ Ideal.span (X '' K) := by
    simpa using h.mem_span (L := ∅) (z₀ := z) (by simp) (p := X v * p) fun z _ => by
      rw [map_mul, eval_X, ← hp, ← mul_assoc, h', zero_mul]
  have h0 : killVars K (X v * p) = 0 := hker hmem
  rw [map_mul, killVars_X_of_notMem hv] at h0
  have h1 := sub_killVars_mem K p
  rw [(mul_eq_zero.1 h0).resolve_left (X_ne_zero v), sub_zero] at h1
  have e := hp z
  rw [h.eval_eq_zero h1] at e
  exact (mul_eq_zero.1 e).resolve_right (pow_ne_zero k (h.eval_ne_zero z))

end IsOpenCoordinates

end Coordinates

variable {n : ℕ}

/-- The coordinates of `𝒳_2°`: the entries of `X`, of `g` and of `Y₁` and `Y₂`. -/
abbrev SliceIndex (n : ℕ) : Type :=
  (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ (Fin 2 × Fin n × Fin n)

/-- The values of the coordinates at a point. -/
def sliceCoordinates (z : SlicePoint n 1) : SliceIndex n → ℂ :=
  Sum.elim (fun p => z.X p.1 p.2)
    (Sum.elim (fun p => (z.g 0).val p.1 p.2) fun p => z.Y p.1 p.2.1 p.2.2)

/-- The determinant of `g`, as a polynomial. -/
def sliceDet (n : ℕ) : MvPolynomial (SliceIndex n) ℂ :=
  (Matrix.of fun i j => X (Sum.inr (Sum.inl (i, j)))).det

theorem eval_sliceDet (x : SliceIndex n → ℂ) :
    eval x (sliceDet n) = (Matrix.of fun i j => x (Sum.inr (Sum.inl (i, j)))).det := by
  rw [sliceDet, RingHom.map_det]
  congr 1
  ext i j
  simp

theorem eval_sliceCoordinates_sliceDet (z : SlicePoint n 1) :
    eval (sliceCoordinates z) (sliceDet n) = (z.g 0).val.det :=
  eval_sliceDet _

/-- A regular function is a polynomial divided by a power of the determinant. -/
theorem exists_mul_sliceDet_pow {f : SlicePoint n 1 → ℂ} (hf : f ∈ SlicePoint.functions n 1) :
    ∃ (k : ℕ) (p : MvPolynomial (SliceIndex n) ℂ),
      ∀ z, f z * eval (sliceCoordinates z) (sliceDet n) ^ k = eval (sliceCoordinates z) p := by
  have hd (z : SlicePoint n 1) : (z.g 0).val.det ≠ 0 := (Matrix.isUnits_det_units (z.g 0)).ne_zero
  simp only [eval_sliceCoordinates_sliceDet]
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨p, rfl⟩ | ⟨⟨k, p⟩, rfl⟩) | ⟨k, rfl⟩) | ⟨p, rfl⟩
    · exact ⟨0, X (Sum.inl p), fun z => by simp [sliceCoordinates]⟩
    · obtain rfl := Subsingleton.elim k 0
      exact ⟨0, X (Sum.inr (Sum.inl p)), fun z => by simp [sliceCoordinates]⟩
    · obtain rfl := Subsingleton.elim k 0
      exact ⟨1, 1, fun z => by simp [inv_mul_cancel₀ (hd z)]⟩
    · exact ⟨0, X (Sum.inr (Sum.inr p)), fun z => by simp [sliceCoordinates]⟩
  | algebraMap c => exact ⟨0, C c, fun z => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨k, p, hp⟩ := hf
    obtain ⟨l, q, hq⟩ := hg
    refine ⟨k + l, p * sliceDet n ^ l + q * sliceDet n ^ k, fun z => ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, eval_sliceCoordinates_sliceDet, ← hp, ← hq,
      Pi.add_apply]
    ring
  | mul f g _ _ hf hg =>
    obtain ⟨k, p, hp⟩ := hf
    obtain ⟨l, q, hq⟩ := hg
    refine ⟨k + l, p * q, fun z => ?_⟩
    rw [map_mul, ← hp, ← hq, Pi.mul_apply]
    ring

theorem eval_sliceCoordinates_mem (p : MvPolynomial (SliceIndex n) ℂ) :
    (fun z => eval (sliceCoordinates z) p) ∈ SlicePoint.functions n 1 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C]
    exact Subalgebra.algebraMap_mem _ c
  | add p q hp hq =>
    simp only [map_add]
    exact add_mem hp hq
  | mul_X p v hp =>
    simp only [map_mul, eval_X]
    refine mul_mem hp ?_
    rcases v with p | p | p
    · exact SlicePoint.X_mem p.1 p.2
    · exact SlicePoint.g_mem 0 p.1 p.2
    · exact SlicePoint.Y_mem p.1 p.2.1 p.2.2

section Locus

variable (b : Fin n → ℕ) (hb : Monotone b) (A : Finset (Root n 1)) (hA : IsWideClosed A)

/-- The points of `𝒳_2°` with `X` block upper triangular where the entries of `g` opposite to the
positions in `A` vanish. -/
def lowerFullLocus : SubMulAction (EquivGroup Unit n 2) (sliceSpace n 1).Point where
  carrier := {z : SlicePoint n 1 | z.X.BlockTriangular b ∧ ∀ a ∈ A, (z.g 0).val a.col a.row = 0}
  smul_mem' u z hz := by
    have hu (v : borelSubgroup n) : (v : GL (Fin n) ℂ).val.BlockTriangular b :=
      blockTriangular_label hb v.2
    refine ⟨fun i j hij => (congrArg (((u.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) * ·)
      ((((hu (u.2.1 0)).mul hz.1).mul (hu (u.2.1 0)⁻¹)) hij)).trans (mul_zero _), fun a ha => ?_⟩
    exact (mul_mul_apply_corner (u.2.1 0).2 ((u.2.1 1)⁻¹).2 fun p q hp hq _ =>
      hz.2 ⟨0, q, p, lt_of_le_of_lt hq (lt_of_lt_of_le a.row_lt_col hp)⟩ (hA a ha _ hq hp)).trans
        (by rw [show (SlicePoint.g z 0).val a.col a.row = 0 from hz.2 a ha, mul_zero, zero_mul])

instance : Fact ((sliceSpace n 1).IsClosedLocus (lowerFullLocus b hb A hA)) :=
  ⟨fun _ h => ⟨fun i j hij => h _ (SlicePoint.X_mem i j) fun _ hy => hy.1 hij,
    fun a ha => h _ (SlicePoint.g_mem 0 a.col a.row) fun _ hy => hy.2 a ha⟩⟩

/-- The space of these points. -/
abbrev lowerFullSpace : BorelSpace Unit unitFunctions n 2 :=
  (sliceSpace n 1).restrictSpace (lowerFullLocus b hb A hA)

/-- The coordinates that vanish on this space. -/
def killedSliceIndices : Set (SliceIndex n) :=
  {v | Sum.elim (fun p => b p.2 < b p.1) (Sum.elim (fun p => ∃ a ∈ A, p = (a.col, a.row))
    fun p => p.2.2 ≤ p.2.1) v}

theorem isOpenCoordinates_lowerFullSpace : IsOpenCoordinates (lowerFullSpace b hb A hA).ring
    (fun z => sliceCoordinates z.1) (sliceDet n) (killedSliceIndices b A) where
  eval_ne_zero z e := (Matrix.isUnits_det_units (SlicePoint.g z.1 0)).ne_zero
    ((eval_sliceCoordinates_sliceDet z.1).symm.trans e)
  apply_eq_zero z v hv := by
    rcases v with p | p | p
    · exact z.2.1 hv
    · obtain ⟨a, ha, rfl⟩ := hv
      exact z.2.2 a ha
    · exact SlicePoint.Y_strict z.1 _ _ _ hv
  exists_eq x hx hD := by
    rw [eval_sliceDet] at hD
    let z : SlicePoint n 1 :=
      { X := Matrix.of fun i j => x (Sum.inl (i, j))
        g := fun _ => GeneralLinearGroup.mkOfDetNeZero _ hD
        Y := fun k => Matrix.of fun i j => x (Sum.inr (Sum.inr (k, i, j)))
        Y_strict := fun k i j hij => hx (Sum.inr (Sum.inr (k, i, j))) hij }
    refine ⟨⟨z, fun i j hij => hx (Sum.inl (i, j)) hij,
      fun a ha => hx (Sum.inr (Sum.inl (a.col, a.row))) ⟨a, ha, rfl⟩⟩, funext fun v => ?_⟩
    rcases v with p | p | p <;> rfl
  mem p k := by
    have h : (fun z : SlicePoint n 1 => (eval (sliceCoordinates z) (sliceDet n))⁻¹) ∈
        SlicePoint.functions n 1 := by
      simp only [eval_sliceCoordinates_sliceDet]
      exact SlicePoint.detInv_mem 0
    exact ⟨_, mul_mem (eval_sliceCoordinates_mem p) (pow_mem h k), rfl⟩
  exists_mul_pow := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨k, p, hp⟩ := exists_mul_sliceDet_pow hf
    exact ⟨k, p, fun z => hp z.1⟩

end Locus

section Step

variable {b : Fin n → ℕ} {hb : Monotone b} {A : Finset (Root n 1)} {hA : IsWideClosed A}
  {a : Root n 1} (ha : a ∈ A) (hB : IsWideClosed (A.erase a))

/-- The inclusion of the points where one more entry of `g` vanishes. -/
def lowerFullIncl (b : Fin n → ℕ) (hb : Monotone b) (A : Finset (Root n 1)) (hA : IsWideClosed A)
    {a : Root n 1} (hB : IsWideClosed (A.erase a)) (z : (lowerFullSpace b hb A hA).Point) :
    (lowerFullSpace b hb (A.erase a) hB).Point :=
  ⟨z.1, z.2.1, fun c hc => z.2.2 c (Finset.mem_of_mem_erase hc)⟩

/-- One more entry of `g` vanishes, with an extension of functions. -/
def lowerFullStep (lift : (lowerFullSpace b hb A hA).ring →ₗ[ℂ]
      (lowerFullSpace b hb (A.erase a) hB).ring)
    (lift_smul : ∀ (s : StrongGroup Unit n 2) (c d : (lowerFullSpace b hb A hA).ring),
      (∀ z, d.1 z = c.1 (strongIncl Unit n 2 s • z)) →
        ∀ z, (lift d).1 z = (lift c).1 (strongIncl Unit n 2 s • z))
    (lift_toFun : ∀ c z, (lift c).1 (lowerFullIncl b hb A hA hB z) = c.1 z) :
    Equation (lowerFullSpace b hb A hA) (lowerFullSpace b hb (A.erase a) hB) where
  toFun := lowerFullIncl b hb A hA hB
  regular := by
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨c, hc, rfl⟩
  map_smul _ _ := rfl
  eqn z := (SlicePoint.g z.1 0).val a.col a.row
  eqn_mem := ⟨_, SlicePoint.g_mem 0 a.col a.row, rfl⟩
  character := lowerCharacter a
  character_mem := lowerCharacter_mem a
  eqn_smul h z := by
    refine (mul_mul_apply_corner (h.2.1 0).2 ((h.2.1 1)⁻¹).2 fun p q hp hq hne => ?_).trans ?_
    · exact z.2.2 ⟨0, q, p, lt_of_le_of_lt hq (lt_of_lt_of_le a.row_lt_col hp)⟩
        (Finset.mem_erase.2 ⟨fun e => hne ⟨congrArg Root.col e, congrArg Root.row e⟩,
          hA a ha _ hq hp⟩)
    · have e : (((h.2.1 1)⁻¹ : borelSubgroup n) : GL (Fin n) ℂ).val a.row a.row =
          (((copyEntry Unit 1 a.row h)⁻¹ : ℂˣ) : ℂ) := by
        rw [← map_inv]
        rfl
      rw [e, mul_right_comm]
      rfl
  eqn_toFun z := z.2.2 a ha
  lift := lift
  lift_smul := lift_smul
  lift_toFun := lift_toFun
  exists_eq_mul f hf hz := by
    let z₀ : SlicePoint n 1 := ⟨0, 1, 0, fun _ _ _ _ => rfl⟩
    have h₀ (c : Root n 1) : (z₀.g 0).val c.col c.row = 0 := Matrix.one_apply_ne c.row_lt_col.ne'
    exact (isOpenCoordinates_lowerFullSpace b hb _ hB).exists_eq_mul
      (v := .inr (.inl (a.col, a.row))) (z₀ := ⟨z₀, blockTriangular_zero, fun c _ => h₀ c⟩) (h₀ a)
        hf fun z h => hz ⟨z.1, z.2.1, fun c hc =>
          if e : c = a then e ▸ h else z.2.2 c (Finset.mem_erase.2 ⟨e, hc⟩)⟩
  eq_zero f hf hz := (isOpenCoordinates_lowerFullSpace b hb _ hB).eq_zero_of_mul
    (v := .inr (.inl (a.col, a.row))) (fun ⟨c, hc, e⟩ => Finset.ne_of_mem_erase hc
      (Root.ext' (Subsingleton.elim _ _) (Prod.ext_iff.1 e).2.symm (Prod.ext_iff.1 e).1.symm)) hf hz

end Step

variable {b : Fin n → ℕ} (hb : Monotone b)

/-- The inclusion of the points with `X` block upper triangular. -/
theorem hasTwistedAdjoints_lowerFullLocus_empty :
    HasTwistedAdjoints ((sliceSpace n 1).inclusion (lowerFullLocus b hb ∅ isWideClosed_empty))
      (∏ a ∈ outerRoots b, sliceCharacter a * ((MonoidHom.snd ℂˣ ℂˣ).comp
        ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)))⁻¹) (outerRoots b).card := by
  have h := isEntryFamily_slice (Z := sliceSpace n 1) (f := fun z => z)
    (ρ := fun a : outerRoots b => a.1) (fun _ _ h => h) (fun _ _ => rfl)
    (fun a => ⟨fun h => ⟨a, h, fun _ => rfl⟩, fun ⟨_, hb, e⟩ => by rwa [funext e]⟩)
    Subtype.val_injective (fun _ _ _ => rfl) fun i _ c h₁ h₂ hc =>
      absurd ⟨⟨c, isWideClosed_outerRoots hb _ i.2 c h₁ h₂⟩, rfl⟩ hc
  have H := h.hasTwistedAdjoints (V := lowerFullLocus b hb ∅ isWideClosed_empty) fun z =>
    ⟨fun hz a => hz.1 (Finset.mem_filter.1 a.2).2, fun hz => ⟨fun i j hij =>
      hz ⟨⟨0, j, i, hb.reflect_lt hij⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩⟩,
        fun _ h => absurd h (Finset.notMem_empty _)⟩⟩
  rw [Fintype.card_coe] at H
  convert H using 1
  exact (Finset.prod_coe_sort _ _).symm

theorem hasTwistedAdjoints_lowerFullLocus (A : Finset (Root n 1)) (hA : IsWideClosed A) :
    HasTwistedAdjoints ((sliceSpace n 1).inclusion (lowerFullLocus b hb A hA))
      (outerCharacter Unit A * ∏ a ∈ outerRoots b, sliceCharacter a * ((MonoidHom.snd ℂˣ ℂˣ).comp
        ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)))⁻¹) (A.card + (outerRoots b).card) := by
  induction A using Finset.strongInduction with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · rw [Finset.card_empty, zero_add, outerCharacter, Finset.prod_empty, one_mul]
      exact hasTwistedAdjoints_lowerFullLocus_empty hb
    · obtain ⟨a, ha, hB⟩ := exists_isWideClosed_erase hA hne
      obtain ⟨lift, h₁, h₂, -⟩ := exists_equivariantLift (lowerFullIncl b hb A hA hB)
        (by
          rintro _ ⟨b, hb, rfl⟩
          exact ⟨b, hb, rfl⟩)
        (by
          rintro _ ⟨b, hb, rfl⟩
          exact ⟨_, ⟨b, hb, rfl⟩, fun _ => rfl⟩) (fun _ _ => rfl) (fun k : Empty => k.elim)
        (fun k => k.elim) linearIndependent_empty_type
      rw [outerCharacter, ← Finset.mul_prod_erase A _ ha, ← Finset.card_erase_add_one ha,
        add_comm (A.erase a).card 1, mul_assoc, add_assoc]
      exact (lowerFullStep ha hB lift h₁ h₂).hasTwistedAdjoints.comp
        (ih _ (Finset.erase_ssubset ha) hB)

theorem lowerFullLocus_outerRoots :
    lowerFullLocus b hb (outerRoots b) (isWideClosed_outerRoots hb) = fullLocus b hb := by
  ext z
  refine and_congr_right fun _ => ⟨fun hz i j hij => ?_, fun hz a ha => ?_⟩
  · exact hz ⟨0, j, i, hb.reflect_lt hij⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩)
  · exact hz (Finset.mem_filter.1 ha).2

/-- **The adjoints of the restriction to the points with `X` and `g` block upper triangular** differ
by the characters of the entries of `X` and `g` below the diagonal blocks. -/
theorem hasTwistedAdjoints_fullLocus :
    HasTwistedAdjoints ((sliceSpace n 1).inclusion (fullLocus b hb))
      (outerCharacter Unit (outerRoots b) * ∏ a ∈ outerRoots b, sliceCharacter a *
        ((MonoidHom.snd ℂˣ ℂˣ).comp ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)))⁻¹)
      ((outerRoots b).card + (outerRoots b).card) :=
  (hasTwistedAdjoints_lowerFullLocus hb _ (isWideClosed_outerRoots hb)).of_eq
    (lowerFullLocus_outerRoots hb)

end FurtherNotions.OblomkovRozansky
