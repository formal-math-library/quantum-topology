import Canon.Lemmas.KTheory.IdemOperations

/-!
# Classes of the modules cut out by single idempotents

For an idempotent `e` of degree `0` of a graded ring `A`, the module `A e {a}` is cut out by
the matrix of size one with entry `e` (`IdemModule.Datum.single`). Its class in the
Grothendieck group vanishes for `e = 0`, is additive on orthogonal idempotents, and has the
graded trace `χ(e) T ^ a`. The module itself is the left ideal `A e` with the grading of `A`
shifted up by `a`.
-/

universe u w

namespace KTheory

namespace GradedK0

open IdemModule Matrix

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- The class of `A e {a}` depends only on `e` and `a`. -/
theorem ofIdem_single_congr {e f : A} (h : e = f) (he : e * e = e) (hdeg : e ∈ 𝒜 0)
    (hf : f * f = f) (hdeg' : f ∈ 𝒜 0) (a : ℤ) :
    ofIdem (Datum.single e he hdeg a) = ofIdem (Datum.single f hf hdeg' a) := by
  subst h
  rfl

/-- The class of the module cut out by the idempotent `0` vanishes. -/
theorem ofIdem_single_zero (h0 : (0 : A) * 0 = 0) (hdeg : (0 : A) ∈ 𝒜 0) (a : ℤ) :
    ofIdem (Datum.single (0 : A) h0 hdeg a) = 0 := by
  have h : Subsingleton (carrier (Matrix.of fun _ _ : Unit => (0 : A))) := by
    refine ⟨fun x y => Subtype.ext ?_⟩
    have hx := x.2
    have hy := y.2
    rw [mem_carrier] at hx hy
    rw [← hx, ← hy]
    funext i
    simp [Matrix.vecMul, dotProduct]
  have : Subsingleton (Datum.single (0 : A) h0 hdeg a).obj.obj := h
  exact of_eq_zero (Datum.single (0 : A) h0 hdeg a).obj

/-- For orthogonal idempotents `e`, `f` of degree `0`, the module `A (e + f)` is the direct sum
of `A e` and `A f`. -/
theorem ofIdem_single_add {e f : A} (he : e * e = e) (hf : f * f = f) (hef : e * f = 0)
    (hfe : f * e = 0) (hde : e ∈ 𝒜 0) (hdf : f ∈ 𝒜 0) (hef' : (e + f) * (e + f) = e + f)
    (hdef : e + f ∈ 𝒜 0) (a : ℤ) :
    ofIdem (Datum.single (e + f) hef' hdef a) =
      ofIdem (Datum.single e he hde a) + ofIdem (Datum.single f hf hdf a) := by
  rw [← ofIdem_sum]
  refine ofIdem_eq_of_equivalent ?_
  refine ⟨Matrix.of fun _ j => Sum.elim (fun _ => e) (fun _ => f) j,
    Matrix.of fun i _ => Sum.elim (fun _ => e) (fun _ => f) i, ?_, ?_, ?_, ?_⟩
  · rintro i (j | j)
    · change e ∈ 𝒜 (a - a)
      rwa [sub_self]
    · change f ∈ 𝒜 (a - a)
      rwa [sub_self]
  · rintro (i | i) j
    · change e ∈ 𝒜 (a - a)
      rwa [sub_self]
    · change f ∈ 𝒜 (a - a)
      rwa [sub_self]
  · ext i j
    simp [Matrix.mul_apply, Datum.single, he, hf]
  · ext (i | i) (j | j) <;>
      simp [Matrix.mul_apply, Datum.sum, Datum.single, he, hf, hef, hfe]

/-- For pairwise orthogonal idempotents `e x` of degree `0`, the module cut out by their sum
over a finite set is the direct sum of the modules `A (e x)`. -/
theorem ofIdem_single_sum {α : Type*} (e : α → A) (he : ∀ x, e x * e x = e x)
    (horth : ∀ x y, x ≠ y → e x * e y = 0) (hdeg : ∀ x, e x ∈ 𝒜 0) (a : ℤ) (s : Finset α)
    (hs : (∑ x ∈ s, e x) * (∑ x ∈ s, e x) = ∑ x ∈ s, e x) (hds : ∑ x ∈ s, e x ∈ 𝒜 0) :
    ofIdem (Datum.single (∑ x ∈ s, e x) hs hds a) =
      ∑ x ∈ s, ofIdem (Datum.single (e x) (he x) (hdeg x) a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ((ofIdem_single_congr Finset.sum_empty hs hds (mul_zero 0) (zero_mem _) a).trans
      (ofIdem_single_zero _ _ a)).trans Finset.sum_empty.symm
  | insert y s hy ih =>
    have h1 : (∑ x ∈ s, e x) * (∑ x ∈ s, e x) = ∑ x ∈ s, e x := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.sum_eq_single x (fun z _ hz => horth x z hz.symm) (fun h => absurd hx h), he]
    have h2 : ∑ x ∈ s, e x ∈ 𝒜 0 := sum_mem fun x _ => hdeg x
    have h3 : e y * ∑ x ∈ s, e x = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun x hx => horth y x (fun h => hy (h ▸ hx))
    have h4 : (∑ x ∈ s, e x) * e y = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun x hx => horth x y (fun h => hy (h ▸ hx))
    have h5 : (e y + ∑ x ∈ s, e x) * (e y + ∑ x ∈ s, e x) = e y + ∑ x ∈ s, e x := by
      rw [← Finset.sum_insert hy]
      exact hs
    have h6 : e y + ∑ x ∈ s, e x ∈ 𝒜 0 := by
      rw [← Finset.sum_insert hy]
      exact hds
    refine (ofIdem_single_congr (Finset.sum_insert hy) hs hds h5 h6 a).trans ?_
    rw [ofIdem_single_add (he y) h1 h3 h4 (hdeg y) h2 h5 h6 a, ih h1 h2, Finset.sum_insert hy]

variable {K : Type*} [CommRing K]

/-- The graded trace of the class of `A e {a}` is `χ(e) T ^ a`. -/
theorem gradedTrace_ofIdem_single (χ : A →+* K)
    (hχ : ∀ (m : ℤ) (x : A), m ≠ 0 → x ∈ 𝒜 m → χ x = 0) {e : A} (he : e * e = e)
    (hdeg : e ∈ 𝒜 0) (a : ℤ) :
    gradedTrace χ hχ (ofIdem (Datum.single e he hdeg a)) =
      LaurentPolynomial.C (χ e) * LaurentPolynomial.T a := by
  rw [ofIdem_eq_ofMatrix, gradedTrace_ofMatrix]
  simp [Datum.single]

/-- The class of `A e {a}` is `T ^ a` times the class of `A e`. -/
theorem T_smul_ofIdem_single {e : A} (he : e * e = e) (hdeg : e ∈ 𝒜 0) (a : ℤ) :
    (LaurentPolynomial.T a : LaurentPolynomial ℤ) • ofIdem (Datum.single e he hdeg 0) =
      ofIdem (Datum.single e he hdeg a) := by
  rw [T_smul_ofIdem]
  refine congrArg ofIdem (Datum.ext' ?_ rfl)
  funext i
  simp [Datum.shiftBy, Datum.single]

end GradedK0

end KTheory

namespace IdemModule

/-- The matrix of size one with an idempotent entry is idempotent. -/
theorem single_mul_self {A : Type u} [Ring A] {e : A} (he : e * e = e) :
    (Matrix.of fun _ _ : Unit => e) * (Matrix.of fun _ _ : Unit => e) =
      Matrix.of fun _ _ : Unit => e := by
  ext i j
  simp [Matrix.mul_apply, he]

/-- The matrix of size one with an entry of degree `0` is homogeneous for every shift. -/
theorem isHomog_single {A : Type u} {σ : Type w} [SetLike σ A] (𝒜 : ℤ → σ) {e : A}
    (hdeg : e ∈ 𝒜 0) (a : ℤ) :
    IsHomog 𝒜 (fun _ : Unit => a) (fun _ : Unit => a) (Matrix.of fun _ _ : Unit => e) := by
  intro i j
  change e ∈ 𝒜 (a - a)
  rwa [sub_self]

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]

namespace Datum

open Matrix

variable {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- The module `A e {a}` cut out by an idempotent `e` of degree `0` is the left ideal `A e`
with the grading of `A` shifted up by `a`: there is a linear isomorphism onto the ideal under
which the elements of degree `n` are the elements of the ideal that have degree `n - a` in
`A`. -/
theorem exists_linearEquiv_single {e : A} (he : e * e = e) (hdeg : e ∈ 𝒜 0) (a : ℤ) :
    ∃ φ : (single e he hdeg a).obj.obj ≃ₗ[A] Submodule.span A {e},
      ∀ (n : ℤ) (x : (single e he hdeg a).obj.obj),
        x ∈ (single e he hdeg a).obj.obj.deg n ↔ (φ x : A) ∈ 𝒜 (n - a) := by
  have hv : ∀ v : Unit → A, v ᵥ* (Matrix.of fun _ _ : Unit => e) = v ↔ v () * e = v () := by
    intro v
    constructor
    · intro h
      have := congrFun h ()
      simpa [Matrix.vecMul, dotProduct] using this
    · intro h
      funext i
      simpa [Matrix.vecMul, dotProduct] using h
  have hspan : ∀ y : A, y ∈ Submodule.span A {e} ↔ y * e = y := by
    intro y
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨b, rfl⟩
      rw [smul_eq_mul, mul_assoc, he]
    · intro h
      exact ⟨y, h⟩
  let φ : carrier (Matrix.of fun _ _ : Unit => e) ≃ₗ[A] Submodule.span A {e} :=
    { toFun := fun x => ⟨(x : Unit → A) (), (hspan _).2 ((hv _).1 x.2)⟩
      map_add' := fun x y => rfl
      map_smul' := fun b x => rfl
      invFun := fun y => ⟨fun _ => (y : A), (hv _).2 ((hspan _).1 y.2)⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  refine ⟨φ, fun n x => ?_⟩
  constructor
  · intro h
    exact h ()
  · intro h i
    exact h

end Datum

end IdemModule
