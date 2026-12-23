/-
Homotopy equivalences of based complexes, cancellation of a matching, and naturality.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# Homotopy equivalences of based complexes and natural cancellation

A finite based complex is given by a matrix `A` on its generators, acting on row vectors, with a
label of the generators that `A` keeps (a second grading) and a height that `A` raises by one.

Cancelling a matching with unit entries gives a homotopy equivalence by explicit matrices
(`Homology.LabelledHtpyEquiv.ofMatching`).  These matrices are natural: a map of based complexes
that joins the sources, the targets and the other generators of one matching only to those of the
other matching commutes with the chain maps and with the homotopies
(`Homology.LabelledHtpyEquiv.Intertwines.ofMatching`).  So a family of such equivalences commutes
with any operators of this kind, for example the action of an algebra.

## Main definitions and results

* `Homology.LabelledHtpyEquiv`, with `refl`, `symm`, `trans` and `ofScaleEquiv`;
* `Homology.LabelledHtpyEquiv.ofMatching`: cancelling a matching with unit entries;
* `Homology.LabelledHtpyEquiv.Intertwines`: a pair of maps commutes with two equivalences, with
  `refl`, `symm`, `trans`, `ofScaleEquiv` and `ofMatching`.
-/

namespace Homology

open Matrix

variable {R : Type*} [CommRing R] {L : Type*}

/-- The entries of `M` are non-zero only at pairs of generators related by `P`. -/
def Supported {G H : Type*} (M : Matrix G H R) (P : G → H → Prop) : Prop :=
  ∀ g h, M g h ≠ 0 → P g h

section Supported

variable {G H K : Type*}

/-- The entries of a product are supported on the composites of the two supports. -/
theorem Supported.mul [Fintype H] {M : Matrix G H R} {N : Matrix H K R} {P : G → H → Prop}
    {P' : H → K → Prop} {P'' : G → K → Prop} (hM : Supported M P) (hN : Supported N P')
    (hP : ∀ g h k, P g h → P' h k → P'' g k) : Supported (M * N) P'' := by
  intro g k hne
  rw [Matrix.mul_apply] at hne
  obtain ⟨h, -, hh⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact hP g h k (hM g h (left_ne_zero_of_mul hh)) (hN h k (right_ne_zero_of_mul hh))

/-- The entries of a sum are supported where the entries of the two summands are. -/
theorem Supported.add {M N : Matrix G H R} {P : G → H → Prop} (hM : Supported M P)
    (hN : Supported N P) : Supported (M + N) P := by
  intro g h hne
  by_cases h1 : M g h = 0
  · exact hN g h (by simpa [h1] using hne)
  · exact hM g h h1

/-- The entries of a difference are supported where the entries of the two terms are. -/
theorem Supported.sub {M N : Matrix G H R} {P : G → H → Prop} (hM : Supported M P)
    (hN : Supported N P) : Supported (M - N) P := by
  intro g h hne
  by_cases h1 : M g h = 0
  · exact hN g h (by simpa [h1] using hne)
  · exact hM g h h1

/-- The identity matrix is supported on a reflexive relation. -/
theorem supported_one [DecidableEq G] {P : G → G → Prop} (hP : ∀ g, P g g) :
    Supported (1 : Matrix G G R) P := by
  intro g g' hne
  by_cases h : g = g'
  · subst h
    exact hP g
  · exact absurd (Matrix.one_apply_ne h) hne

end Supported

/-- A homotopy equivalence of the based complexes `A` and `B` in which all four maps keep the
label, the chain maps keep the height and the homotopies lower it by one. -/
structure LabelledHtpyEquiv {G H : Type*} [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (A : Matrix G G R) (B : Matrix H H R) (lab : G → L) (lab' : H → L) (ht : G → ℤ)
    (ht' : H → ℤ) where
  /-- The chain map from the first complex to the second. -/
  hom : Matrix G H R
  /-- The chain map from the second complex to the first. -/
  inv : Matrix H G R
  /-- The homotopy on the first complex. -/
  htpy : Matrix G G R
  /-- The homotopy on the second complex. -/
  htpy' : Matrix H H R
  hom_comm : A * hom = hom * B
  inv_comm : B * inv = inv * A
  hom_inv : hom * inv + (A * htpy + htpy * A) = 1
  inv_hom : inv * hom + (B * htpy' + htpy' * B) = 1
  hom_supp : Supported hom fun g h => lab g = lab' h ∧ ht' h = ht g
  inv_supp : Supported inv fun h g => lab' h = lab g ∧ ht g = ht' h
  htpy_supp : Supported htpy fun g g' => lab g = lab g' ∧ ht g' + 1 = ht g
  htpy'_supp : Supported htpy' fun h h' => lab' h = lab' h' ∧ ht' h' + 1 = ht' h

namespace LabelledHtpyEquiv

section Groupoid

variable {G H K : Type*} [Fintype G] [Fintype H] [Fintype K] [DecidableEq G] [DecidableEq H]
  [DecidableEq K] {A : Matrix G G R} {B : Matrix H H R} {C : Matrix K K R} {lab : G → L}
  {lab' : H → L} {lab'' : K → L} {ht : G → ℤ} {ht' : H → ℤ} {ht'' : K → ℤ}

/-- The identity equivalence. -/
def refl (A : Matrix G G R) (lab : G → L) (ht : G → ℤ) :
    LabelledHtpyEquiv A A lab lab ht ht where
  hom := 1
  inv := 1
  htpy := 0
  htpy' := 0
  hom_comm := by simp
  inv_comm := by simp
  hom_inv := by simp
  inv_hom := by simp
  hom_supp := supported_one fun _ => ⟨rfl, rfl⟩
  inv_supp := supported_one fun _ => ⟨rfl, rfl⟩
  htpy_supp := fun _ _ h => absurd rfl h
  htpy'_supp := fun _ _ h => absurd rfl h

/-- The inverse equivalence. -/
def symm (E : LabelledHtpyEquiv A B lab lab' ht ht') :
    LabelledHtpyEquiv B A lab' lab ht' ht where
  hom := E.inv
  inv := E.hom
  htpy := E.htpy'
  htpy' := E.htpy
  hom_comm := E.inv_comm
  inv_comm := E.hom_comm
  hom_inv := E.inv_hom
  inv_hom := E.hom_inv
  hom_supp := E.inv_supp
  inv_supp := E.hom_supp
  htpy_supp := E.htpy'_supp
  htpy'_supp := E.htpy_supp

omit [DecidableEq H] in
/-- The homotopy of a composite, in an identity of matrices. -/
theorem trans_aux [DecidableEq H] (A : Matrix G G R) (B : Matrix H H R) (f : Matrix G H R)
    (g : Matrix H G R) (k : Matrix G G R) (t : Matrix H H R) (u : Matrix H H R)
    (hf : A * f = f * B) (hg : B * g = g * A) (h1 : f * g + (A * k + k * A) = 1)
    (h2 : u + (B * t + t * B) = 1) :
    f * u * g + (A * (k + f * t * g) + (k + f * t * g) * A) = 1 := by
  have e1 : A * (f * t * g) = f * (B * t) * g := by
    rw [← Matrix.mul_assoc A, ← Matrix.mul_assoc A, hf, Matrix.mul_assoc f B t]
  have e2 : f * t * g * A = f * (t * B) * g := by
    rw [Matrix.mul_assoc (f * t) g A, ← hg, ← Matrix.mul_assoc (f * t) B g, Matrix.mul_assoc f t B]
  calc f * u * g + (A * (k + f * t * g) + (k + f * t * g) * A)
      = f * (u + (B * t + t * B)) * g + (A * k + k * A) := by
        rw [Matrix.mul_add, Matrix.add_mul, e1, e2]
        simp only [Matrix.mul_add, Matrix.add_mul]
        abel
    _ = 1 := by rw [h2, Matrix.mul_one, h1]

/-- The composite of two equivalences. -/
def trans (E : LabelledHtpyEquiv A B lab lab' ht ht')
    (F : LabelledHtpyEquiv B C lab' lab'' ht' ht'') :
    LabelledHtpyEquiv A C lab lab'' ht ht'' where
  hom := E.hom * F.hom
  inv := F.inv * E.inv
  htpy := E.htpy + E.hom * F.htpy * E.inv
  htpy' := F.htpy' + F.inv * E.htpy' * F.hom
  hom_comm := by
    rw [← Matrix.mul_assoc, E.hom_comm, Matrix.mul_assoc, F.hom_comm, Matrix.mul_assoc]
  inv_comm := by
    rw [← Matrix.mul_assoc, F.inv_comm, Matrix.mul_assoc, E.inv_comm, Matrix.mul_assoc]
  hom_inv := by
    have key := trans_aux A B E.hom E.inv E.htpy F.htpy (F.hom * F.inv) E.hom_comm E.inv_comm
      E.hom_inv F.hom_inv
    simp only [Matrix.mul_assoc] at key ⊢
    exact key
  inv_hom := by
    have key := trans_aux C B F.inv F.hom F.htpy' E.htpy' (E.inv * E.hom) F.inv_comm F.hom_comm
      F.inv_hom E.inv_hom
    simp only [Matrix.mul_assoc] at key ⊢
    exact key
  hom_supp := E.hom_supp.mul F.hom_supp fun _ _ _ h1 h2 =>
    ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩
  inv_supp := F.inv_supp.mul E.inv_supp fun _ _ _ h1 h2 =>
    ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩
  htpy_supp := E.htpy_supp.add <|
    (E.hom_supp.mul F.htpy_supp (P'' := fun g h => lab g = lab' h ∧ ht' h + 1 = ht g)
      fun _ _ _ h1 h2 => ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩).mul E.inv_supp
      fun _ _ _ h1 h2 => ⟨h1.1.trans h2.1, by omega⟩
  htpy'_supp := F.htpy'_supp.add <|
    (F.inv_supp.mul E.htpy'_supp (P'' := fun k h => lab'' k = lab' h ∧ ht' h + 1 = ht'' k)
      fun _ _ _ h1 h2 => ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩).mul F.hom_supp
      fun _ _ _ h1 h2 => ⟨h1.1.trans h2.1, by omega⟩

/-- A bijection of generators with unit factors, keeping labels and heights, that carries one
differential to the other is an equivalence. -/
def ofScaleEquiv (β : H ≃ G) (u : H → Rˣ)
    (h : ∀ x y, (u x : R) * A (β x) (β y) = B x y * (u y : R))
    (hlab : ∀ x, lab (β x) = lab' x) (hht : ∀ x, ht (β x) = ht' x) :
    LabelledHtpyEquiv A B lab lab' ht ht' where
  hom := Matrix.of fun g x => if β x = g then (((u x)⁻¹ : Rˣ) : R) else 0
  inv := Matrix.of fun x g => if β x = g then (u x : R) else 0
  htpy := 0
  htpy' := 0
  hom_comm := by
    ext g y
    obtain ⟨x, rfl⟩ := β.surjective g
    simp only [Matrix.mul_apply, Matrix.of_apply, mul_ite, ite_mul, mul_zero, zero_mul,
      EmbeddingLike.apply_eq_iff_eq, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    calc A (β x) (β y) * (((u y)⁻¹ : Rˣ) : R)
        = (((u x)⁻¹ : Rˣ) : R) * ((u x : R) * A (β x) (β y)) * (((u y)⁻¹ : Rˣ) : R) := by
          rw [← mul_assoc ((((u x)⁻¹ : Rˣ)) : R), Units.inv_mul, one_mul]
      _ = (((u x)⁻¹ : Rˣ) : R) * B x y := by
          rw [h, mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  inv_comm := by
    ext x g
    obtain ⟨y, rfl⟩ := β.surjective g
    simp only [Matrix.mul_apply, Matrix.of_apply, mul_ite, ite_mul, mul_zero, zero_mul,
      EmbeddingLike.apply_eq_iff_eq, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    exact (h x y).symm
  hom_inv := by
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
    ext g g'
    obtain ⟨x, rfl⟩ := β.surjective g
    obtain ⟨y, rfl⟩ := β.surjective g'
    simp [Matrix.mul_apply, Matrix.one_apply, eq_comm]
  inv_hom := by
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
    ext x y
    rcases eq_or_ne x y with rfl | hxy
    · simp [Matrix.mul_apply]
    · simp [Matrix.mul_apply, Matrix.one_apply_ne hxy]
      exact fun h => absurd h hxy
  hom_supp := fun g x hne => by
    simp only [Matrix.of_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hne
    rw [← hne.1]
    exact ⟨hlab x, (hht x).symm⟩
  inv_supp := fun x g hne => by
    simp only [Matrix.of_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hne
    rw [← hne.1]
    exact ⟨(hlab x).symm, hht x⟩
  htpy_supp := fun _ _ h => absurd rfl h
  htpy'_supp := fun _ _ h => absurd rfl h

end Groupoid

section Matching

variable {G U W : Type*} [Fintype G] [DecidableEq G] [Fintype U] [DecidableEq U]

/-- The homotopy of a matching: it sends the target of a matched pair to its source, with the
inverse of the entry of the pair. -/
def matchingHtpy (e : U ⊕ U ⊕ W ≃ G) (ε : U → Rˣ) : Matrix G G R :=
  (1 : Matrix G G R).submatrix id (fun k => e (Sum.inr (Sum.inl k))) *
    Matrix.diagonal (fun k => (((ε k)⁻¹ : Rˣ) : R)) *
    (1 : Matrix G G R).submatrix (fun k => e (Sum.inl k)) id

/-- The chain map from a complex to what is left after cancelling a matching. -/
def matchingHom (A : Matrix G G R) (e : U ⊕ U ⊕ W ≃ G) (ε : U → Rˣ) : Matrix G W R :=
  (1 - matchingHtpy e ε * A) *
    (1 : Matrix G G R).submatrix id (fun w => e (Sum.inr (Sum.inr w)))

/-- The chain map to a complex from what is left after cancelling a matching. -/
def matchingInv (A : Matrix G G R) (e : U ⊕ U ⊕ W ≃ G) (ε : U → Rˣ) : Matrix W G R :=
  (1 : Matrix G G R).submatrix (fun w => e (Sum.inr (Sum.inr w))) id *
    (1 - A * matchingHtpy e ε)

omit [Fintype G] in
/-- The only non-zero entries of the homotopy of a matching go from the targets to the sources. -/
theorem matchingHtpy_ne_zero {e : U ⊕ U ⊕ W ≃ G} {ε : U → Rˣ} {x y : G}
    (hne : matchingHtpy e ε x y ≠ 0) :
    ∃ k, x = e (Sum.inr (Sum.inl k)) ∧ y = e (Sum.inl k) := by
  simp only [matchingHtpy, Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.one_apply,
    Matrix.diagonal_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at hne
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at hk
  exact ⟨k, hk.2.1, hk.1.symm⟩

variable [Fintype W] [DecidableEq W] {A : Matrix G G R}

omit [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W] in
/-- The projection to the sources of a matching kills the inclusion of the targets. -/
theorem source_mul_target (e : U ⊕ U ⊕ W ≃ G) :
    (1 : Matrix G G R).submatrix (fun k => e (Sum.inl k)) id *
      (1 : Matrix G G R).submatrix id (fun k => e (Sum.inr (Sum.inl k))) = 0 := by
  ext k k'
  simp [Matrix.mul_apply, Matrix.one_apply]

omit [Fintype G] in
/-- The identity is the sum of the projections to sources, targets and other generators. -/
theorem sum_projections (e : U ⊕ U ⊕ W ≃ G) :
    (1 : Matrix G G R).submatrix id (fun k => e (Sum.inl k)) *
        (1 : Matrix G G R).submatrix (fun k => e (Sum.inl k)) id +
      (1 : Matrix G G R).submatrix id (fun k => e (Sum.inr (Sum.inl k))) *
        (1 : Matrix G G R).submatrix (fun k => e (Sum.inr (Sum.inl k))) id +
      (1 : Matrix G G R).submatrix id (fun w => e (Sum.inr (Sum.inr w))) *
        (1 : Matrix G G R).submatrix (fun w => e (Sum.inr (Sum.inr w))) id = 1 := by
  ext g g'
  obtain ⟨t, rfl⟩ := e.surjective g
  obtain ⟨t', rfl⟩ := e.surjective g'
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.one_apply,
    e.injective.eq_iff]
  rcases t with k | k | w <;> rcases t' with k' | k' | w' <;> simp [eq_comm]

omit [Fintype U] [Fintype W] [DecidableEq W] in
/-- The block of the differential from the sources to the targets is diagonal. -/
theorem source_mul_mul_target {e : U ⊕ U ⊕ W ≃ G} {ε : U → Rˣ}
    (hε : ∀ k k', A (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) =
      if k = k' then (ε k : R) else 0) :
    (1 : Matrix G G R).submatrix (fun k => e (Sum.inl k)) id * A *
      (1 : Matrix G G R).submatrix id (fun k => e (Sum.inr (Sum.inl k))) =
      Matrix.diagonal fun k => (ε k : R) := by
  ext k k'
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, hε, Matrix.diagonal_apply]

omit [Fintype W] [DecidableEq W] in
/-- The homotopy of a matching is inverse to the differential on the matched pairs. -/
theorem matchingHtpy_mul_self_mul {e : U ⊕ U ⊕ W ≃ G} {ε : U → Rˣ}
    (hε : ∀ k k', A (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) =
      if k = k' then (ε k : R) else 0) :
    matchingHtpy e ε * A * matchingHtpy e ε = matchingHtpy e ε := by
  unfold matchingHtpy
  set iU := (1 : Matrix G G R).submatrix (fun k => e (Sum.inl k)) id
  set jV := (1 : Matrix G G R).submatrix id (fun k => e (Sum.inr (Sum.inl k)))
  set ψ := Matrix.diagonal fun k => (((ε k)⁻¹ : Rˣ) : R)
  have hψl : ψ * (iU * A * jV) = 1 := by
    rw [source_mul_mul_target hε, Matrix.diagonal_mul_diagonal]
    simp
  calc jV * ψ * iU * A * (jV * ψ * iU)
      = jV * (ψ * (iU * A * jV)) * (ψ * iU) := by simp only [Matrix.mul_assoc]
    _ = jV * ψ * iU := by rw [hψl, Matrix.mul_one, Matrix.mul_assoc]

/-- The composite of the two chain maps of a matching is the identity less the boundary of the
homotopy. -/
theorem matchingHom_mul_matchingInv {e : U ⊕ U ⊕ W ≃ G} {ε : U → Rˣ} (hA : A * A = 0)
    (hε : ∀ k k', A (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) =
      if k = k' then (ε k : R) else 0) :
    matchingHom A e ε * matchingInv A e ε =
      1 - (A * matchingHtpy e ε + matchingHtpy e ε * A) := by
  unfold matchingHom matchingInv
  have hsum := sum_projections (R := R) e
  have hblock := source_mul_mul_target (R := R) hε
  set jU := (1 : Matrix G G R).submatrix id (fun k => e (Sum.inl k))
  set iU := (1 : Matrix G G R).submatrix (fun k => e (Sum.inl k)) id
  set jV := (1 : Matrix G G R).submatrix id (fun k => e (Sum.inr (Sum.inl k)))
  set iV := (1 : Matrix G G R).submatrix (fun k => e (Sum.inr (Sum.inl k))) id
  set jW := (1 : Matrix G G R).submatrix id (fun w => e (Sum.inr (Sum.inr w)))
  set iW := (1 : Matrix G G R).submatrix (fun w => e (Sum.inr (Sum.inr w))) id
  set h := matchingHtpy e ε with hh
  set ψ := Matrix.diagonal fun k => (((ε k)⁻¹ : Rˣ) : R)
  have hψl : ψ * (iU * A * jV) = 1 := by
    rw [hblock, Matrix.diagonal_mul_diagonal]
    simp
  have hψr : iU * A * jV * ψ = 1 := by
    rw [hblock, Matrix.diagonal_mul_diagonal]
    simp
  have h1 : (1 - h * A) * jV = 0 := by
    rw [hh, matchingHtpy, Matrix.sub_mul, Matrix.one_mul,
      show jV * ψ * iU * A * jV = jV * (ψ * (iU * A * jV)) by simp only [Matrix.mul_assoc],
      hψl, Matrix.mul_one, sub_self]
  have h2 : iU * (1 - A * h) = 0 := by
    rw [hh, matchingHtpy, Matrix.mul_sub, Matrix.mul_one,
      show iU * (A * (jV * ψ * iU)) = iU * A * jV * ψ * iU by simp only [Matrix.mul_assoc],
      hψr, Matrix.one_mul, sub_self]
  calc (1 - h * A) * jW * (iW * (1 - A * h))
      = (1 - h * A) * (jU * iU + jV * iV + jW * iW) * (1 - A * h) := by
        simp only [Matrix.mul_add, Matrix.add_mul]
        rw [show (1 - h * A) * (jV * iV) * (1 - A * h) = (1 - h * A) * jV * (iV * (1 - A * h))
            by simp only [Matrix.mul_assoc], h1,
          show (1 - h * A) * (jU * iU) * (1 - A * h) = (1 - h * A) * jU * (iU * (1 - A * h))
            by simp only [Matrix.mul_assoc], h2]
        simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_assoc]
    _ = 1 - (A * h + h * A) := by
        have hAA : ∀ M : Matrix G G R, A * (A * M) = 0 := fun M => by
          rw [← Matrix.mul_assoc, hA, Matrix.zero_mul]
        rw [hsum, Matrix.mul_one]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
          Matrix.mul_assoc, hAA, Matrix.mul_zero]
        abel

omit [Fintype W] in
/-- The other composite of the two chain maps of a matching is the identity. -/
theorem matchingInv_mul_matchingHom (A : Matrix G G R) (e : U ⊕ U ⊕ W ≃ G) (ε : U → Rˣ) :
    matchingInv A e ε * matchingHom A e ε = 1 := by
  unfold matchingHom matchingInv matchingHtpy
  set iU := (1 : Matrix G G R).submatrix (fun k => e (Sum.inl k)) id
  set jV := (1 : Matrix G G R).submatrix id (fun k => e (Sum.inr (Sum.inl k)))
  set jW := (1 : Matrix G G R).submatrix id (fun w => e (Sum.inr (Sum.inr w)))
  set iW := (1 : Matrix G G R).submatrix (fun w => e (Sum.inr (Sum.inr w))) id
  set ψ := Matrix.diagonal fun k => (((ε k)⁻¹ : Rˣ) : R)
  have hWV : ∀ X : Matrix U W R, iW * (jV * X) = 0 := fun X => by
    rw [← Matrix.mul_assoc,
      show iW * jV = 0 by ext w k; simp [iW, jV, Matrix.mul_apply, Matrix.one_apply],
      Matrix.zero_mul]
  have hUW : iU * jW = 0 := by ext k w; simp [iU, jW, Matrix.mul_apply, Matrix.one_apply]
  have hWW : iW * jW = 1 := by ext w w'; simp [iW, jW, Matrix.mul_apply, Matrix.one_apply]
  have hUV : ∀ X : Matrix U W R, iU * (jV * X) = 0 := fun X => by
    rw [← Matrix.mul_assoc, source_mul_target, Matrix.zero_mul]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc,
    hWV, hUV, hUW, hWW, Matrix.mul_zero, sub_zero]

omit [Fintype W] [DecidableEq W] in
/-- What is left of the differential after cancelling a matching is its conjugate by the two
chain maps. -/
theorem eq_matchingInv_mul_mul {e : U ⊕ U ⊕ W ≃ G} {ε : U → Rˣ}
    (hε : ∀ k k', A (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) =
      if k = k' then (ε k : R) else 0)
    {B : Matrix W W R}
    (hB : ∀ w w', B w w' = A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inr w'))) -
      ∑ k, A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl k))) * (((ε k)⁻¹ : Rˣ) : R) *
        A (e (Sum.inl k)) (e (Sum.inr (Sum.inr w')))) :
    B = matchingInv A e ε * A * matchingHom A e ε := by
  have hhAh := matchingHtpy_mul_self_mul hε
  unfold matchingHom matchingInv
  set jW := (1 : Matrix G G R).submatrix id (fun w => e (Sum.inr (Sum.inr w)))
  set iW := (1 : Matrix G G R).submatrix (fun w => e (Sum.inr (Sum.inr w))) id
  set h := matchingHtpy e ε with hh
  have e2 : (1 - A * h) * A * (1 - h * A) = A - A * h * A := by
    have e3 : A * h * A * h = A * h := by
      rw [show A * h * A * h = A * (h * A * h) by simp only [Matrix.mul_assoc], hhAh]
    calc (1 - A * h) * A * (1 - h * A)
        = A - A * h * A - A * h * A + A * h * A * h * A := by noncomm_ring
      _ = A - A * h * A := by rw [e3]; abel
  rw [show iW * (1 - A * h) * A * ((1 - h * A) * jW) = iW * ((1 - A * h) * A * (1 - h * A)) * jW
    by simp only [Matrix.mul_assoc], e2]
  ext w w'
  rw [hB]
  set iU := (1 : Matrix G G R).submatrix (fun k => e (Sum.inl k)) id
  set jV := (1 : Matrix G G R).submatrix id (fun k => e (Sum.inr (Sum.inl k)))
  set ψ := Matrix.diagonal fun k => (((ε k)⁻¹ : Rˣ) : R)
  have e4 : iW * (A - A * h * A) * jW = iW * A * jW - iW * A * jV * ψ * (iU * A * jW) := by
    simp only [hh, matchingHtpy, iU, jV, ψ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [e4, Matrix.sub_apply]
  simp only [Matrix.mul_apply, iW, iU, jW, jV, ψ, Matrix.submatrix_apply, id, Matrix.one_apply,
    Matrix.diagonal_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **Cancelling a matching.**  Let `A * A = 0`, let the generators be divided into the sources
and the targets of matched pairs, with entry a unit `ε k` on the pair `k` and zero between
different pairs, and into the remaining generators `w`, and let `A` keep the labels and raise
the height by one.  Then `A` is equivalent to the matrix left on the remaining generators. -/
def ofMatching [Nontrivial R] {lab : G → L} {ht : G → ℤ} (hA : A * A = 0)
    (hAs : Supported A fun g g' => lab g = lab g' ∧ ht g' = ht g + 1) (e : U ⊕ U ⊕ W ≃ G)
    (ε : U → Rˣ)
    (hε : ∀ k k', A (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) =
      if k = k' then (ε k : R) else 0)
    (B : Matrix W W R)
    (hB : ∀ w w', B w w' = A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inr w'))) -
      ∑ k, A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl k))) * (((ε k)⁻¹ : Rˣ) : R) *
        A (e (Sum.inl k)) (e (Sum.inr (Sum.inr w'))))
    {lab' : W → L} {ht' : W → ℤ} (hlab : ∀ w, lab (e (Sum.inr (Sum.inr w))) = lab' w)
    (hht : ∀ w, ht (e (Sum.inr (Sum.inr w))) = ht' w) :
    LabelledHtpyEquiv A B lab lab' ht ht' :=
  have hAA : ∀ M : Matrix G G R, A * (A * M) = 0 := fun M => by
    rw [← Matrix.mul_assoc, hA, Matrix.zero_mul]
  have hfg := matchingHom_mul_matchingInv hA hε
  have hgf := matchingInv_mul_matchingHom A e ε
  have hBeq := eq_matchingInv_mul_mul hε hB
  have hfg_comm : A * (matchingHom A e ε * matchingInv A e ε) =
      matchingHom A e ε * matchingInv A e ε * A := by
    rw [hfg]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc, hA, hAA, Matrix.mul_zero, zero_add, add_zero]
  have hh_supp : Supported (matchingHtpy e ε)
      fun x y => lab x = lab y ∧ ht y + 1 = ht x := by
    intro x y hne
    obtain ⟨k, rfl, rfl⟩ := matchingHtpy_ne_zero hne
    have h := hAs (e (Sum.inl k)) (e (Sum.inr (Sum.inl k))) (by
      rw [hε, if_pos rfl]
      exact (ε k).ne_zero)
    exact ⟨h.1.symm, h.2.symm⟩
  have hone : Supported (1 : Matrix G G R) fun x y => lab x = lab y ∧ ht y = ht x :=
    supported_one fun _ => ⟨rfl, rfl⟩
  have hW : Supported ((1 : Matrix G G R).submatrix id fun w => e (Sum.inr (Sum.inr w)))
      fun g w => lab g = lab' w ∧ ht' w = ht g := fun g w hne => by
    have h := hone g (e (Sum.inr (Sum.inr w))) hne
    exact ⟨h.1.trans (hlab w), (hht w).symm.trans h.2⟩
  have hW' : Supported ((1 : Matrix G G R).submatrix (fun w => e (Sum.inr (Sum.inr w))) id)
      fun w g => lab' w = lab g ∧ ht g = ht' w := fun w g hne => by
    have h := hone (e (Sum.inr (Sum.inr w))) g hne
    exact ⟨(hlab w).symm.trans h.1, h.2.trans (hht w)⟩
  { hom := matchingHom A e ε
    inv := matchingInv A e ε
    htpy := matchingHtpy e ε
    htpy' := 0
    hom_comm := by
      calc A * matchingHom A e ε
          = A * matchingHom A e ε * (matchingInv A e ε * matchingHom A e ε) := by
            rw [hgf, Matrix.mul_one]
        _ = A * (matchingHom A e ε * matchingInv A e ε) * matchingHom A e ε := by
            simp only [Matrix.mul_assoc]
        _ = matchingHom A e ε * B := by
            rw [hfg_comm, hBeq]
            simp only [Matrix.mul_assoc]
    inv_comm := by
      calc B * matchingInv A e ε
          = matchingInv A e ε * (A * (matchingHom A e ε * matchingInv A e ε)) := by
            rw [hBeq]
            simp only [Matrix.mul_assoc]
        _ = matchingInv A e ε * A := by
            rw [hfg_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hgf, Matrix.one_mul]
    hom_inv := by
      rw [hfg]
      exact sub_add_cancel _ _
    inv_hom := by
      rw [hgf]
      simp
    hom_supp := ((hone.sub (hh_supp.mul hAs fun _ _ _ h1 h2 =>
      ⟨h1.1.trans h2.1, by omega⟩))).mul hW fun _ _ _ h1 h2 =>
      ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩
    inv_supp := hW'.mul (hone.sub (hAs.mul hh_supp fun _ _ _ h1 h2 =>
      ⟨h1.1.trans h2.1, by omega⟩)) fun _ _ _ h1 h2 => ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩
    htpy_supp := hh_supp
    htpy'_supp := fun _ _ h => absurd rfl h }

end Matching

section Intertwines

variable {G H K G' H' K' : Type*} [Fintype G] [Fintype H] [Fintype K] [Fintype G'] [Fintype H']
  [Fintype K'] [DecidableEq G] [DecidableEq H] [DecidableEq K] [DecidableEq G'] [DecidableEq H']
  [DecidableEq K'] {A : Matrix G G R} {B : Matrix H H R} {C : Matrix K K R}
  {A' : Matrix G' G' R} {B' : Matrix H' H' R} {C' : Matrix K' K' R}
  {lab : G → L} {lab₁ : H → L} {lab₂ : K → L} {ht : G → ℤ} {ht₁ : H → ℤ} {ht₂ : K → ℤ}
  {lab' : G' → L} {lab₁' : H' → L} {lab₂' : K' → L} {ht' : G' → ℤ} {ht₁' : H' → ℤ}
  {ht₂' : K' → ℤ}

/-- The maps `M` and `N` commute with the chain maps and the homotopies of two equivalences. -/
structure Intertwines (E : LabelledHtpyEquiv A B lab lab₁ ht ht₁)
    (E' : LabelledHtpyEquiv A' B' lab' lab₁' ht' ht₁') (M : Matrix G G' R) (N : Matrix H H' R) :
    Prop where
  hom : M * E'.hom = E.hom * N
  inv : N * E'.inv = E.inv * M
  htpy : M * E'.htpy = E.htpy * M
  htpy' : N * E'.htpy' = E.htpy' * N

/-- The identity equivalences commute with every map. -/
theorem Intertwines.refl (A : Matrix G G R) (A' : Matrix G' G' R) (M : Matrix G G' R) :
    Intertwines (LabelledHtpyEquiv.refl A lab ht) (LabelledHtpyEquiv.refl A' lab' ht') M M := by
  constructor <;> simp [LabelledHtpyEquiv.refl]

variable {E : LabelledHtpyEquiv A B lab lab₁ ht ht₁}
  {E' : LabelledHtpyEquiv A' B' lab' lab₁' ht' ht₁'} {M : Matrix G G' R} {N : Matrix H H' R}

/-- Inverse equivalences commute with the same maps. -/
theorem Intertwines.symm (h : Intertwines E E' M N) : Intertwines E.symm E'.symm N M :=
  ⟨h.inv, h.hom, h.htpy', h.htpy⟩

/-- Composite equivalences commute with the maps with which the two factors commute. -/
theorem Intertwines.trans {F : LabelledHtpyEquiv B C lab₁ lab₂ ht₁ ht₂}
    {F' : LabelledHtpyEquiv B' C' lab₁' lab₂' ht₁' ht₂'} {P : Matrix K K' R}
    (h : Intertwines E E' M N) (h' : Intertwines F F' N P) :
    Intertwines (E.trans F) (E'.trans F') M P where
  hom := by
    show M * (E'.hom * F'.hom) = E.hom * F.hom * P
    rw [← Matrix.mul_assoc, h.hom, Matrix.mul_assoc, h'.hom, Matrix.mul_assoc]
  inv := by
    show P * (F'.inv * E'.inv) = F.inv * E.inv * M
    rw [← Matrix.mul_assoc, h'.inv, Matrix.mul_assoc, h.inv, Matrix.mul_assoc]
  htpy := by
    show M * (E'.htpy + E'.hom * F'.htpy * E'.inv) = (E.htpy + E.hom * F.htpy * E.inv) * M
    rw [Matrix.mul_add, Matrix.add_mul, h.htpy]
    congr 1
    calc M * (E'.hom * F'.htpy * E'.inv)
        = E.hom * (N * F'.htpy) * E'.inv := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.hom, Matrix.mul_assoc E.hom N]
      _ = E.hom * F.htpy * (N * E'.inv) := by
          rw [h'.htpy]
          simp only [Matrix.mul_assoc]
      _ = E.hom * F.htpy * E.inv * M := by rw [h.inv, Matrix.mul_assoc _ E.inv M]
  htpy' := by
    show P * (F'.htpy' + F'.inv * E'.htpy' * F'.hom) = (F.htpy' + F.inv * E.htpy' * F.hom) * P
    rw [Matrix.mul_add, Matrix.add_mul, h'.htpy']
    congr 1
    calc P * (F'.inv * E'.htpy' * F'.hom)
        = F.inv * (N * E'.htpy') * F'.hom := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h'.inv, Matrix.mul_assoc F.inv N]
      _ = F.inv * E.htpy' * (N * F'.hom) := by
          rw [h.htpy']
          simp only [Matrix.mul_assoc]
      _ = F.inv * E.htpy' * F.hom * P := by rw [h'.hom, Matrix.mul_assoc _ F.hom P]

/-- Renamings of generators with unit factors commute with maps whose entries correspond. -/
theorem Intertwines.ofScaleEquiv {β : H ≃ G} {u : H → Rˣ} {β' : H' ≃ G'} {u' : H' → Rˣ}
    {h : ∀ x y, (u x : R) * A (β x) (β y) = B x y * (u y : R)}
    {h' : ∀ x y, (u' x : R) * A' (β' x) (β' y) = B' x y * (u' y : R)}
    {hlab : ∀ x, lab (β x) = lab₁ x} {hlab' : ∀ x, lab' (β' x) = lab₁' x}
    {hht : ∀ x, ht (β x) = ht₁ x} {hht' : ∀ x, ht' (β' x) = ht₁' x}
    (hMN : ∀ x y, (u x : R) * M (β x) (β' y) = N x y * (u' y : R)) :
    Intertwines (LabelledHtpyEquiv.ofScaleEquiv β u h hlab hht)
      (LabelledHtpyEquiv.ofScaleEquiv β' u' h' hlab' hht') M N where
  hom := by
    ext g y
    obtain ⟨x, rfl⟩ := β.surjective g
    simp only [LabelledHtpyEquiv.ofScaleEquiv, Matrix.mul_apply, Matrix.of_apply, mul_ite,
      ite_mul, mul_zero, zero_mul, EmbeddingLike.apply_eq_iff_eq, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    calc M (β x) (β' y) * (((u' y)⁻¹ : Rˣ) : R)
        = (((u x)⁻¹ : Rˣ) : R) * ((u x : R) * M (β x) (β' y)) * (((u' y)⁻¹ : Rˣ) : R) := by
          rw [← mul_assoc ((((u x)⁻¹ : Rˣ)) : R), Units.inv_mul, one_mul]
      _ = (((u x)⁻¹ : Rˣ) : R) * N x y := by
          rw [hMN, mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  inv := by
    ext x g
    obtain ⟨y, rfl⟩ := β'.surjective g
    simp only [LabelledHtpyEquiv.ofScaleEquiv, Matrix.mul_apply, Matrix.of_apply, mul_ite,
      ite_mul, mul_zero, zero_mul, EmbeddingLike.apply_eq_iff_eq, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact (hMN x y).symm
  htpy := by simp [LabelledHtpyEquiv.ofScaleEquiv]
  htpy' := by simp [LabelledHtpyEquiv.ofScaleEquiv]

end Intertwines

section IntertwinesMatching

variable {G G' U U' W W' : Type*} [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G']
  [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] [Fintype W] [DecidableEq W]
  [Fintype W'] [DecidableEq W']

/-- Whether a generator is the source or the target of a matched pair, or neither. -/
def matchingKind {U W : Type*} : U ⊕ U ⊕ W → Fin 3 :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => 2)

/-- A map that joins sources only to sources, targets to targets and the other generators to
each other, on the projections to these. -/
theorem blocks_of_matchingKind {M : Matrix G G' R} {e : U ⊕ U ⊕ W ≃ G}
    {e' : U' ⊕ U' ⊕ W' ≃ G'}
    (hM : ∀ a b, M (e a) (e' b) ≠ 0 → matchingKind a = matchingKind b) :
    M * (1 : Matrix G' G' R).submatrix id (fun k => e' (Sum.inr (Sum.inl k))) =
        (1 : Matrix G G R).submatrix id (fun k => e (Sum.inr (Sum.inl k))) *
          M.submatrix (fun k => e (Sum.inr (Sum.inl k))) (fun k => e' (Sum.inr (Sum.inl k))) ∧
      (1 : Matrix G G R).submatrix (fun k => e (Sum.inl k)) id * M =
        M.submatrix (fun k => e (Sum.inl k)) (fun k => e' (Sum.inl k)) *
          (1 : Matrix G' G' R).submatrix (fun k => e' (Sum.inl k)) id ∧
      M * (1 : Matrix G' G' R).submatrix id (fun w => e' (Sum.inr (Sum.inr w))) =
        (1 : Matrix G G R).submatrix id (fun w => e (Sum.inr (Sum.inr w))) *
          M.submatrix (fun w => e (Sum.inr (Sum.inr w))) (fun w => e' (Sum.inr (Sum.inr w))) ∧
      (1 : Matrix G G R).submatrix (fun w => e (Sum.inr (Sum.inr w))) id * M =
        M.submatrix (fun w => e (Sum.inr (Sum.inr w))) (fun w => e' (Sum.inr (Sum.inr w))) *
          (1 : Matrix G' G' R).submatrix (fun w => e' (Sum.inr (Sum.inr w))) id := by
  have h0 : ∀ a b, matchingKind a ≠ matchingKind b → M (e a) (e' b) = 0 := fun a b h =>
    by_contra fun hne => h (hM a b hne)
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext g k'
    obtain ⟨t, rfl⟩ := e.surjective g
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero, e.injective.eq_iff, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rcases t with k | k | w
    · rw [h0 _ _ (by simp [matchingKind]), Finset.sum_eq_zero]
      simp
    · simp [Sum.inr.injEq, Sum.inl.injEq]
    · rw [h0 _ _ (by simp [matchingKind]), Finset.sum_eq_zero]
      simp
  · ext k g
    obtain ⟨t, rfl⟩ := e'.surjective g
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero, e'.injective.eq_iff, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    rcases t with k' | k' | w'
    · simp [Sum.inl.injEq]
    · rw [h0 _ _ (by simp [matchingKind]), Finset.sum_eq_zero]
      simp
    · rw [h0 _ _ (by simp [matchingKind]), Finset.sum_eq_zero]
      simp
  · ext g w'
    obtain ⟨t, rfl⟩ := e.surjective g
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero, e.injective.eq_iff, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rcases t with k | k | w
    · rw [h0 _ _ (by simp [matchingKind]), Finset.sum_eq_zero]
      simp
    · rw [h0 _ _ (by simp [matchingKind]), Finset.sum_eq_zero]
      simp
    · simp [Sum.inr.injEq]
  · ext w g
    obtain ⟨t, rfl⟩ := e'.surjective g
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero, e'.injective.eq_iff, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    rcases t with k' | k' | w'
    · rw [h0 _ _ (by simp [matchingKind]), Finset.sum_eq_zero]
      simp
    · rw [h0 _ _ (by simp [matchingKind]), Finset.sum_eq_zero]
      simp
    · simp [Sum.inr.injEq]

/-- **Cancellation is natural.**  A chain map between two complexes with matchings that joins
sources only to sources, targets to targets and the other generators to each other commutes,
together with its block on the other generators, with the two cancellations. -/
theorem Intertwines.ofMatching [Nontrivial R] {A : Matrix G G R} {A' : Matrix G' G' R}
    {lab : G → L} {ht : G → ℤ} {lab' : G' → L} {ht' : G' → ℤ} {hA : A * A = 0}
    {hA' : A' * A' = 0} {hAs : Supported A fun g g' => lab g = lab g' ∧ ht g' = ht g + 1}
    {hAs' : Supported A' fun g g' => lab' g = lab' g' ∧ ht' g' = ht' g + 1}
    {e : U ⊕ U ⊕ W ≃ G} {ε : U → Rˣ} {e' : U' ⊕ U' ⊕ W' ≃ G'} {ε' : U' → Rˣ}
    {hε : ∀ k k', A (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) =
      if k = k' then (ε k : R) else 0}
    {hε' : ∀ k k', A' (e' (Sum.inl k)) (e' (Sum.inr (Sum.inl k'))) =
      if k = k' then (ε' k : R) else 0}
    {B : Matrix W W R} {B' : Matrix W' W' R}
    {hB : ∀ w w', B w w' = A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inr w'))) -
      ∑ k, A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl k))) * (((ε k)⁻¹ : Rˣ) : R) *
        A (e (Sum.inl k)) (e (Sum.inr (Sum.inr w')))}
    {hB' : ∀ w w', B' w w' = A' (e' (Sum.inr (Sum.inr w))) (e' (Sum.inr (Sum.inr w'))) -
      ∑ k, A' (e' (Sum.inr (Sum.inr w))) (e' (Sum.inr (Sum.inl k))) *
        (((ε' k)⁻¹ : Rˣ) : R) * A' (e' (Sum.inl k)) (e' (Sum.inr (Sum.inr w')))}
    {labW : W → L} {htW : W → ℤ} {labW' : W' → L} {htW' : W' → ℤ}
    {hlab : ∀ w, lab (e (Sum.inr (Sum.inr w))) = labW w}
    {hht : ∀ w, ht (e (Sum.inr (Sum.inr w))) = htW w}
    {hlab' : ∀ w, lab' (e' (Sum.inr (Sum.inr w))) = labW' w}
    {hht' : ∀ w, ht' (e' (Sum.inr (Sum.inr w))) = htW' w}
    {M : Matrix G G' R} {N : Matrix W W' R} (hM : A * M = M * A')
    (hblock : ∀ a b, M (e a) (e' b) ≠ 0 → matchingKind a = matchingKind b)
    (hN : ∀ w w', M (e (Sum.inr (Sum.inr w))) (e' (Sum.inr (Sum.inr w'))) = N w w') :
    Intertwines (LabelledHtpyEquiv.ofMatching hA hAs e ε hε B hB hlab hht)
      (LabelledHtpyEquiv.ofMatching hA' hAs' e' ε' hε' B' hB' hlab' hht') M N := by
  obtain rfl : M.submatrix (fun w => e (Sum.inr (Sum.inr w)))
      (fun w => e' (Sum.inr (Sum.inr w))) = N := Matrix.ext hN
  obtain ⟨hV, hU, hW, hW'⟩ := blocks_of_matchingKind hblock
  have hD := source_mul_mul_target (R := R) hε
  have hD' := source_mul_mul_target (R := R) hε'
  have hh : M * matchingHtpy e' ε' = matchingHtpy e ε * M := by
    unfold matchingHtpy
    set iU := (1 : Matrix G G R).submatrix (fun k => e (Sum.inl k)) id
    set jV := (1 : Matrix G G R).submatrix id (fun k => e (Sum.inr (Sum.inl k)))
    set iU' := (1 : Matrix G' G' R).submatrix (fun k => e' (Sum.inl k)) id
    set jV' := (1 : Matrix G' G' R).submatrix id (fun k => e' (Sum.inr (Sum.inl k)))
    set ψ := Matrix.diagonal fun k => (((ε k)⁻¹ : Rˣ) : R)
    set ψ' := Matrix.diagonal fun k => (((ε' k)⁻¹ : Rˣ) : R)
    set MU := M.submatrix (fun k => e (Sum.inl k)) (fun k => e' (Sum.inl k))
    set MV := M.submatrix (fun k => e (Sum.inr (Sum.inl k))) (fun k => e' (Sum.inr (Sum.inl k)))
    have hpair : iU * A * jV * MV = MU * (iU' * A' * jV') := by
      rw [Matrix.mul_assoc, ← hV, ← Matrix.mul_assoc, Matrix.mul_assoc iU A M, hM,
        ← Matrix.mul_assoc, hU]
      simp only [Matrix.mul_assoc]
    have hψ : MV * ψ' = ψ * MU := by
      have hl : ψ * (iU * A * jV) = 1 := by
        rw [hD, Matrix.diagonal_mul_diagonal]
        simp
      have hr : iU' * A' * jV' * ψ' = 1 := by
        rw [hD', Matrix.diagonal_mul_diagonal]
        simp
      calc MV * ψ' = ψ * (iU * A * jV * MV) * ψ' := by
            rw [← Matrix.mul_assoc ψ, hl, Matrix.one_mul]
        _ = ψ * MU * (iU' * A' * jV' * ψ') := by
            rw [hpair]
            simp only [Matrix.mul_assoc]
        _ = ψ * MU := by rw [hr, Matrix.mul_one]
    calc M * (jV' * ψ' * iU') = jV * (MV * ψ') * iU' := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hV, Matrix.mul_assoc jV]
      _ = jV * ψ * (iU * M) := by
          rw [hψ, hU]
          simp only [Matrix.mul_assoc]
      _ = jV * ψ * iU * M := (Matrix.mul_assoc _ _ _).symm
  refine ⟨?_, ?_, hh, ?_⟩
  · show M * matchingHom A' e' ε' = matchingHom A e ε * _
    unfold matchingHom
    rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hh,
      Matrix.mul_assoc (matchingHtpy e ε) M A', ← hM, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ _ (M.submatrix _ _), ← hW]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  · show _ * matchingInv A' e' ε' = matchingInv A e ε * M
    unfold matchingInv
    rw [← Matrix.mul_assoc, ← hW', Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.sub_mul 1 (A * matchingHtpy e ε) M, Matrix.one_mul,
      Matrix.mul_assoc A (matchingHtpy e ε) M, ← hh, ← Matrix.mul_assoc A M, hM,
      Matrix.mul_assoc M A', Matrix.mul_sub M 1, Matrix.mul_one]
  · show _ * (0 : Matrix W' W' R) = (0 : Matrix W W R) * _
    simp

end IntertwinesMatching

end LabelledHtpyEquiv

end Homology
