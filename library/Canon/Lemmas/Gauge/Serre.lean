/-
The Lie algebra of a Cartan matrix: generators, universal property, and the types `A₁`, `A₂`.
-/
import Mathlib.Algebra.Lie.SerreConstruction
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.LinearAlgebra.Span.Basic
import Canon.Lemmas.Gauge.SpecialUnitary

/-!
# The Lie algebra of a Cartan matrix and the Lie algebras of matrix groups

Mathlib's `Matrix.ToLieAlgebra ℂ A` is the quotient of the free Lie algebra on generators
`H i`, `E i`, `F i` by the relations of Chevalley and Serre.

The first part of this file names the images of the generators in the quotient, records the
relations they satisfy, proves that a subspace which contains the generators and is closed
under the bracket is everything (`CartanMatrix.serre_eq_top`), and gives the universal property
for maps into an associative algebra with the commutator as bracket
(`CartanMatrix.exists_serre_lift`).

The second part treats the Cartan matrix `(2)` of type `A₁`: its Lie algebra is spanned by its
three generators, and it maps isomorphically onto the complex `2 × 2` matrices of trace zero,
the generators going to the standard matrices `h`, `e`, `f`.  The matrices of trace zero are
the complex span of the Lie algebra of `SU(2)`.

* `Gauge.exists_serre_lift_sl2`: the map to `2 × 2` matrices.
* `Gauge.serreA1_span_eq_top`: the three generators span.
* `Gauge.exists_serre_iso_sl2`: an injective complex-linear map from the Lie algebra of type
  `A₁` to the `2 × 2` matrices which takes brackets to commutators and whose image is the
  complex span of the Lie algebra of `SU(2)`.
* `Gauge.exists_serre_lift_sl3`: the map from the Lie algebra of type `A₂` to the `3 × 3`
  matrices that sends the generators to the Chevalley generators of `sl(3)`.
* `Gauge.not_injective_of_serre_A2`: the Lie algebra of type `A₂` does not embed linearly in
  the `2 × 2` matrices.

The third part treats the Cartan matrix of type `A₂`: by the relations of Serre its Lie algebra
is spanned by the six generators and the brackets `[E₁, E₂]`, `[F₁, F₂]`, and it maps
isomorphically onto the complex `3 × 3` matrices of trace zero, the complex span of the Lie
algebra of `SU(3)`.

* `CartanMatrix.serre_eq_top_of_lie_mem`: a subspace which contains the generators and is stable
  under the brackets with the generators is everything.
* `Gauge.serreA2_span_eq_top`: the eight elements span.
* `Gauge.mem_span_lieAlgebra_specialUnitaryGroup_iff`: the complex span of the Lie algebra of
  `SU(n)` is the space of matrices of trace zero, of dimension `n² - 1`
  (`Gauge.finrank_span_lieAlgebra_specialUnitaryGroup`).
* `Gauge.exists_serre_iso_sl3`: an injective complex-linear map from the Lie algebra of type
  `A₂` to the `3 × 3` matrices which takes brackets to commutators and whose image is the
  complex span of the Lie algebra of `SU(3)`.
-/

open CartanMatrix

noncomputable section

namespace CartanMatrix

variable {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℤ)

/-- The image in `Matrix.ToLieAlgebra ℂ A` of an element of the free Lie algebra. -/
def serreMk (x : FreeLieAlgebra ℂ (Generators ι)) : Matrix.ToLieAlgebra ℂ A :=
  LieSubmodule.Quotient.mk (N := Relations.toIdeal ℂ A) x

/-- The generator `H i` of the Lie algebra of the Cartan matrix `A`. -/
def serreH (i : ι) : Matrix.ToLieAlgebra ℂ A :=
  serreMk A (FreeLieAlgebra.of ℂ (Generators.H i))

/-- The generator `E i` of the Lie algebra of the Cartan matrix `A`. -/
def serreE (i : ι) : Matrix.ToLieAlgebra ℂ A :=
  serreMk A (FreeLieAlgebra.of ℂ (Generators.E i))

/-- The generator `F i` of the Lie algebra of the Cartan matrix `A`. -/
def serreF (i : ι) : Matrix.ToLieAlgebra ℂ A :=
  serreMk A (FreeLieAlgebra.of ℂ (Generators.F i))

/-- Every element of the Lie algebra of a Cartan matrix is the image of an element of the free
Lie algebra on the generators. -/
theorem serreMk_surjective : Function.Surjective (serreMk A) :=
  LieSubmodule.Quotient.surjective_mk' (Relations.toIdeal ℂ A)

/-- The projection from the free Lie algebra takes brackets to brackets. -/
theorem serreMk_lie (x y : FreeLieAlgebra ℂ (Generators ι)) :
    serreMk A ⁅x, y⁆ = ⁅serreMk A x, serreMk A y⁆ :=
  LieSubmodule.Quotient.mk_bracket (I := Relations.toIdeal ℂ A) x y

/-- The projection from the free Lie algebra is additive. -/
theorem serreMk_add (x y : FreeLieAlgebra ℂ (Generators ι)) :
    serreMk A (x + y) = serreMk A x + serreMk A y := rfl

/-- The projection from the free Lie algebra takes differences to differences. -/
theorem serreMk_sub (x y : FreeLieAlgebra ℂ (Generators ι)) :
    serreMk A (x - y) = serreMk A x - serreMk A y := rfl

/-- The projection from the free Lie algebra commutes with complex scalars. -/
theorem serreMk_smul (c : ℂ) (x : FreeLieAlgebra ℂ (Generators ι)) :
    serreMk A (c • x) = c • serreMk A x := rfl

/-- A relation of Chevalley and Serre has image zero in the Lie algebra of the Cartan matrix. -/
theorem serreMk_eq_zero_of_mem {x : FreeLieAlgebra ℂ (Generators ι)}
    (hx : x ∈ Relations.toSet ℂ A) : serreMk A x = 0 :=
  (LieSubmodule.Quotient.mk_eq_zero' (N := Relations.toIdeal ℂ A)).mpr
    (LieSubmodule.subset_lieSpan hx)

/-! ### The relations -/

/-- The relation `[H i, H j] = 0`. -/
theorem serre_lie_H_H (i j : ι) : ⁅serreH A i, serreH A j⁆ = 0 := by
  rw [serreH, serreH, ← serreMk_lie]
  apply serreMk_eq_zero_of_mem
  refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨(i, j), rfl⟩))))

/-- The relation `[E i, F j] = δ_{ij} H i`. -/
theorem serre_lie_E_F (i j : ι) :
    ⁅serreE A i, serreF A j⁆ = if i = j then serreH A i else 0 := by
  have hmem : Relations.EF ℂ (i, j) ∈ Relations.toSet ℂ A :=
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(i, j), rfl⟩))))
  have h := serreMk_eq_zero_of_mem A hmem
  simp only [Relations.EF, Function.uncurry_apply_pair] at h
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl] at h ⊢
    rw [serreMk_sub, serreMk_lie, sub_eq_zero] at h
    exact h
  · rw [if_neg hij] at h ⊢
    rw [serreMk_lie] at h
    exact h

/-- The relation `[H i, E j] = A i j • E j`. -/
theorem serre_lie_H_E (i j : ι) : ⁅serreH A i, serreE A j⁆ = A i j • serreE A j := by
  have hmem : Relations.HE ℂ A (i, j) ∈ Relations.toSet ℂ A :=
    Or.inl (Or.inl (Or.inl (Or.inr ⟨(i, j), rfl⟩)))
  have h := serreMk_eq_zero_of_mem A hmem
  simp only [Relations.HE, Function.uncurry_apply_pair] at h
  rw [serreMk_sub, serreMk_lie, sub_eq_zero] at h
  exact h

/-- The relation `[H i, F j] = -A i j • F j`. -/
theorem serre_lie_H_F (i j : ι) : ⁅serreH A i, serreF A j⁆ = -(A i j • serreF A j) := by
  have hmem : Relations.HF ℂ A (i, j) ∈ Relations.toSet ℂ A :=
    Or.inl (Or.inl (Or.inr ⟨(i, j), rfl⟩))
  have h := serreMk_eq_zero_of_mem A hmem
  simp only [Relations.HF, Function.uncurry_apply_pair] at h
  rw [serreMk_add, serreMk_lie, add_eq_zero_iff_eq_neg] at h
  exact h

/-- The relation of Serre `[E i, [E i, E j]] = 0` for two indices with `A i j = -1`. -/
theorem serre_lie_E_E_E {i j : ι} (h : A i j = -1) :
    ⁅serreE A i, ⁅serreE A i, serreE A j⁆⁆ = 0 := by
  have hmem : Relations.adE ℂ A (i, j) ∈ Relations.toSet ℂ A :=
    Or.inl (Or.inr ⟨(i, j), rfl⟩)
  have h0 := serreMk_eq_zero_of_mem A hmem
  simp only [Relations.adE, Function.uncurry_apply_pair, h, neg_neg, Int.toNat_one, pow_one,
    LieAlgebra.ad_apply, Function.comp_apply] at h0
  rw [serreMk_lie, serreMk_lie] at h0
  exact h0

/-- The relation of Serre `[F i, [F i, F j]] = 0` for two indices with `A i j = -1`. -/
theorem serre_lie_F_F_F {i j : ι} (h : A i j = -1) :
    ⁅serreF A i, ⁅serreF A i, serreF A j⁆⁆ = 0 := by
  have hmem : Relations.adF ℂ A (i, j) ∈ Relations.toSet ℂ A :=
    Or.inr ⟨(i, j), rfl⟩
  have h0 := serreMk_eq_zero_of_mem A hmem
  simp only [Relations.adF, Function.uncurry_apply_pair, h, neg_neg, Int.toNat_one, pow_one,
    LieAlgebra.ad_apply, Function.comp_apply] at h0
  rw [serreMk_lie, serreMk_lie] at h0
  exact h0

/-! ### Generation -/

/-- A subspace of the Lie algebra of a Cartan matrix which contains the generators and is closed
under the bracket is the whole Lie algebra. -/
theorem serre_eq_top (W : Submodule ℂ (Matrix.ToLieAlgebra ℂ A))
    (hH : ∀ i, serreH A i ∈ W) (hE : ∀ i, serreE A i ∈ W) (hF : ∀ i, serreF A i ∈ W)
    (hW : ∀ x ∈ W, ∀ y ∈ W, ⁅x, y⁆ ∈ W) : W = ⊤ := by
  let S : LieSubalgebra ℂ (FreeLieAlgebra ℂ (Generators ι)) :=
    { carrier := {x | serreMk A x ∈ W}
      add_mem' := fun {x y} hx hy => by
        show serreMk A (x + y) ∈ W
        rw [serreMk_add]
        exact W.add_mem hx hy
      zero_mem' := by
        show serreMk A 0 ∈ W
        exact W.zero_mem
      smul_mem' := fun c {x} hx => by
        show serreMk A (c • x) ∈ W
        rw [serreMk_smul]
        exact W.smul_mem c hx
      lie_mem' := fun {x y} hx hy => by
        show serreMk A ⁅x, y⁆ ∈ W
        rw [serreMk_lie]
        exact hW _ hx _ hy }
  have hgen : ∀ g : Generators ι, FreeLieAlgebra.of ℂ g ∈ S := by
    intro g
    cases g with
    | H i => exact hH i
    | E i => exact hE i
    | F i => exact hF i
  let F : FreeLieAlgebra ℂ (Generators ι) →ₗ⁅ℂ⁆ S :=
    FreeLieAlgebra.lift ℂ fun g => ⟨FreeLieAlgebra.of ℂ g, hgen g⟩
  have hid : S.incl.comp F = LieHom.id := by
    apply FreeLieAlgebra.hom_ext
    intro g
    simp [F]
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := serreMk_surjective A y
  have hx : x = (F x : FreeLieAlgebra ℂ (Generators ι)) := by
    have := congrArg (fun G : FreeLieAlgebra ℂ (Generators ι) →ₗ⁅ℂ⁆ _ => G x) hid
    simpa using this.symm
  rw [hx]
  exact (F x).2

/-- A subspace of the Lie algebra of a Cartan matrix which contains the generators and is stable
under the brackets with the generators is the whole Lie algebra. -/
theorem serre_eq_top_of_lie_mem (W : Submodule ℂ (Matrix.ToLieAlgebra ℂ A))
    (hH : ∀ i, serreH A i ∈ W) (hE : ∀ i, serreE A i ∈ W) (hF : ∀ i, serreF A i ∈ W)
    (hadH : ∀ i, ∀ w ∈ W, ⁅serreH A i, w⁆ ∈ W) (hadE : ∀ i, ∀ w ∈ W, ⁅serreE A i, w⁆ ∈ W)
    (hadF : ∀ i, ∀ w ∈ W, ⁅serreF A i, w⁆ ∈ W) : W = ⊤ := by
  let N : Submodule ℂ (Matrix.ToLieAlgebra ℂ A) :=
    { carrier := {x | ∀ w ∈ W, ⁅x, w⁆ ∈ W}
      add_mem' := fun {x y} hx hy w hw => by
        rw [add_lie]
        exact W.add_mem (hx w hw) (hy w hw)
      zero_mem' := fun w _ => by
        rw [zero_lie]
        exact W.zero_mem
      smul_mem' := fun c {x} hx w hw => by
        rw [smul_lie]
        exact W.smul_mem c (hx w hw) }
  have hN : N = ⊤ := serre_eq_top A N hadH hadE hadF fun x hx y hy w hw => by
    rw [lie_lie]
    exact W.sub_mem (hx _ (hy w hw)) (hy _ (hx w hw))
  refine serre_eq_top A W hH hE hF fun x _ y hy => ?_
  have hx : x ∈ N := by
    rw [hN]
    exact Submodule.mem_top
  exact hx y hy

/-! ### The universal property for associative algebras -/

section Lift

attribute [local instance] LieRing.ofAssociativeRing

variable {R : Type*} [Ring R] [Algebra ℂ R]

omit [DecidableEq ι] in
/-- A homomorphism of Lie algebras from the free Lie algebra to an associative algebra takes the
iterated adjoint action `(ad x) ^ k y` to the iterated commutator with the image of `x`. -/
theorem lieHom_ad_pow (G : FreeLieAlgebra ℂ (Generators ι) →ₗ⁅ℂ⁆ R)
    (x y : FreeLieAlgebra ℂ (Generators ι)) (k : ℕ) :
    G ((LieAlgebra.ad ℂ _ x ^ k) y) = (fun z => G x * z - z * G x)^[k] (G y) := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih, Function.iterate_succ_apply, LieAlgebra.ad_apply,
      LieHom.map_lie, LieRing.of_associative_ring_bracket]

/-- The universal property of the Lie algebra of a Cartan matrix `A` for maps to an associative
algebra `R`, with the commutator as bracket: elements `h i`, `e i`, `f i` of `R` that satisfy
the relations of Chevalley and Serre are the images of the generators under a linear map that
takes brackets to commutators. -/
theorem exists_serre_lift (h e f : ι → R)
    (hHH : ∀ i j, h i * h j - h j * h i = 0)
    (hEF : ∀ i j, e i * f j - f j * e i = if i = j then h i else 0)
    (hHE : ∀ i j, h i * e j - e j * h i = A i j • e j)
    (hHF : ∀ i j, h i * f j - f j * h i = -(A i j • f j))
    (hadE : ∀ i j, (fun z => e i * z - z * e i)^[(-A i j).toNat] (e i * e j - e j * e i) = 0)
    (hadF : ∀ i j, (fun z => f i * z - z * f i)^[(-A i j).toNat] (f i * f j - f j * f i) = 0) :
    ∃ φ : Matrix.ToLieAlgebra ℂ A →ₗ[ℂ] R,
      (∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) ∧
        (∀ i, φ (serreH A i) = h i) ∧ (∀ i, φ (serreE A i) = e i) ∧
          ∀ i, φ (serreF A i) = f i := by
  let g : Generators ι → R := fun x =>
    match x with
    | Generators.H i => h i
    | Generators.E i => e i
    | Generators.F i => f i
  let G : FreeLieAlgebra ℂ (Generators ι) →ₗ⁅ℂ⁆ R := FreeLieAlgebra.lift ℂ g
  have hGH : ∀ i, G (FreeLieAlgebra.of ℂ (Generators.H i)) = h i := fun i => by simp [G, g]
  have hGE : ∀ i, G (FreeLieAlgebra.of ℂ (Generators.E i)) = e i := fun i => by simp [G, g]
  have hGF : ∀ i, G (FreeLieAlgebra.of ℂ (Generators.F i)) = f i := fun i => by simp [G, g]
  have hker : Relations.toIdeal ℂ A ≤ G.ker := by
    rw [Relations.toIdeal, LieSubmodule.lieSpan_le]
    intro x hx
    rw [SetLike.mem_coe, LieHom.mem_ker]
    rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
    · obtain ⟨⟨i, j⟩, rfl⟩ := hx
      simp only [Relations.HH, Function.uncurry_apply_pair, Function.comp_apply, LieHom.map_lie,
        hGH, LieRing.of_associative_ring_bracket]
      exact hHH i j
    · obtain ⟨⟨i, j⟩, rfl⟩ := hx
      simp only [Relations.EF, Function.uncurry_apply_pair, Function.comp_apply]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, map_sub, LieHom.map_lie, hGE, hGF, hGH,
          LieRing.of_associative_ring_bracket, hEF, if_pos rfl, sub_self]
      · rw [if_neg hij, LieHom.map_lie, hGE, hGF, LieRing.of_associative_ring_bracket, hEF,
          if_neg hij]
    · obtain ⟨⟨i, j⟩, rfl⟩ := hx
      simp only [Relations.HE, Function.uncurry_apply_pair, Function.comp_apply]
      rw [map_sub, LieHom.map_lie, map_zsmul, hGH, hGE, LieRing.of_associative_ring_bracket, hHE,
        sub_self]
    · obtain ⟨⟨i, j⟩, rfl⟩ := hx
      simp only [Relations.HF, Function.uncurry_apply_pair, Function.comp_apply]
      rw [map_add, LieHom.map_lie, map_zsmul, hGH, hGF, LieRing.of_associative_ring_bracket, hHF,
        neg_add_cancel]
    · obtain ⟨⟨i, j⟩, rfl⟩ := hx
      simp only [Relations.adE, Function.uncurry_apply_pair, Function.comp_apply]
      rw [lieHom_ad_pow, LieHom.map_lie, hGE, hGE, LieRing.of_associative_ring_bracket]
      exact hadE i j
    · obtain ⟨⟨i, j⟩, rfl⟩ := hx
      simp only [Relations.adF, Function.uncurry_apply_pair, Function.comp_apply]
      rw [lieHom_ad_pow, LieHom.map_lie, hGF, hGF, LieRing.of_associative_ring_bracket]
      exact hadF i j
  have hker' : (Relations.toIdeal ℂ A).toSubmodule ≤ LinearMap.ker (G : _ →ₗ[ℂ] R) := by
    intro x hx
    exact LieHom.mem_ker.mp (hker hx)
  let φ : Matrix.ToLieAlgebra ℂ A →ₗ[ℂ] R :=
    Submodule.liftQ (Relations.toIdeal ℂ A).toSubmodule (G : _ →ₗ[ℂ] R) hker'
  have hφ : ∀ x, φ (serreMk A x) = G x := fun x => rfl
  refine ⟨φ, ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · intro x y
    obtain ⟨a, rfl⟩ := serreMk_surjective A x
    obtain ⟨b, rfl⟩ := serreMk_surjective A y
    rw [← serreMk_lie, hφ, hφ, hφ, LieHom.map_lie, LieRing.of_associative_ring_bracket]
  · rw [serreH, hφ, hGH]
  · rw [serreE, hφ, hGE]
  · rw [serreF, hφ, hGF]

end Lift

end CartanMatrix

open CartanMatrix Matrix
open scoped Matrix.Norms.L2Operator

namespace Gauge

/-- The Chevalley generator `h` of `sl(2)`. -/
def sl2H : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The Chevalley generator `e` of `sl(2)`. -/
def sl2E : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- The Chevalley generator `f` of `sl(2)`. -/
def sl2F : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- The Cartan matrix of type `A₁` is the `1 × 1` matrix with entry `2`. -/
theorem cartanA_one_apply (i j : Fin 1) : CartanMatrix.A 1 i j = 2 := by
  fin_cases i
  fin_cases j
  simp [CartanMatrix.A]

/-- The linear map from the Lie algebra with Cartan matrix of type `A₁` to the `2 × 2` matrices
that sends the generators to `h`, `e`, `f` and brackets to commutators. -/
theorem exists_serre_lift_sl2 :
    ∃ φ : Matrix.ToLieAlgebra ℂ (CartanMatrix.A 1) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      (∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) ∧
        φ (serreH (CartanMatrix.A 1) 0) = sl2H ∧ φ (serreE (CartanMatrix.A 1) 0) = sl2E ∧
          φ (serreF (CartanMatrix.A 1) 0) = sl2F := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := exists_serre_lift (CartanMatrix.A 1)
    (fun _ => sl2H) (fun _ => sl2E) (fun _ => sl2F)
    (by intro i j; simp)
    (by
      intro i j
      rw [if_pos (Subsingleton.elim i j)]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [sl2H, sl2E, sl2F])
    (by
      intro i j
      rw [cartanA_one_apply]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [sl2H, sl2E]
      norm_num)
    (by
      intro i j
      rw [cartanA_one_apply]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [sl2H, sl2F]
      norm_num)
    (by
      intro i j
      rw [cartanA_one_apply]
      simp)
    (by
      intro i j
      rw [cartanA_one_apply]
      simp)
  exact ⟨φ, h1, h2 0, h3 0, h4 0⟩

/-- In a Lie algebra, the span of a set is closed under the bracket as soon as the brackets of
its elements lie in the span. -/
theorem lie_mem_span_of_forall_mem {L : Type*} [LieRing L] [LieAlgebra ℂ L] (s : Set L)
    (h : ∀ x ∈ s, ∀ y ∈ s, ⁅x, y⁆ ∈ Submodule.span ℂ s) :
    ∀ x ∈ Submodule.span ℂ s, ∀ y ∈ Submodule.span ℂ s, ⁅x, y⁆ ∈ Submodule.span ℂ s := by
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => simp
    | add y z _ _ hy hz =>
      rw [lie_add]
      exact Submodule.add_mem _ hy hz
    | smul c y _ hy =>
      rw [lie_smul]
      exact Submodule.smul_mem _ c hy
  | zero => simp
  | add x z _ _ hx hz =>
    rw [add_lie]
    exact Submodule.add_mem _ hx hz
  | smul c x _ hx =>
    rw [smul_lie]
    exact Submodule.smul_mem _ c hx

/-- The three generators span the Lie algebra with Cartan matrix of type `A₁`. -/
theorem serreA1_span_eq_top :
    Submodule.span ℂ ({serreH (CartanMatrix.A 1) 0, serreE (CartanMatrix.A 1) 0,
      serreF (CartanMatrix.A 1) 0} : Set (Matrix.ToLieAlgebra ℂ (CartanMatrix.A 1))) = ⊤ := by
  set H := serreH (CartanMatrix.A 1) 0 with hH
  set E := serreE (CartanMatrix.A 1) 0 with hE
  set F := serreF (CartanMatrix.A 1) 0 with hF
  have hHE : ⁅H, E⁆ = (2 : ℤ) • E := by
    rw [hH, hE, serre_lie_H_E, cartanA_one_apply]
  have hHF : ⁅H, F⁆ = -((2 : ℤ) • F) := by
    rw [hH, hF, serre_lie_H_F, cartanA_one_apply]
  have hEF : ⁅E, F⁆ = H := by
    rw [hE, hF, serre_lie_E_F, if_pos rfl]
  have hmemH : H ∈ Submodule.span ℂ ({H, E, F} : Set _) :=
    Submodule.subset_span (by simp)
  have hmemE : E ∈ Submodule.span ℂ ({H, E, F} : Set _) :=
    Submodule.subset_span (by simp)
  have hmemF : F ∈ Submodule.span ℂ ({H, E, F} : Set _) :=
    Submodule.subset_span (by simp)
  apply serre_eq_top
  · intro i
    rw [Subsingleton.elim i 0]
    exact hmemH
  · intro i
    rw [Subsingleton.elim i 0]
    exact hmemE
  · intro i
    rw [Subsingleton.elim i 0]
    exact hmemF
  · apply lie_mem_span_of_forall_mem
    intro x hx y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · rw [lie_self]
      exact Submodule.zero_mem _
    · rw [hHE]
      exact Submodule.smul_of_tower_mem _ _ hmemE
    · rw [hHF]
      exact Submodule.neg_mem _ (Submodule.smul_of_tower_mem _ _ hmemF)
    · rw [← lie_skew, hHE]
      exact Submodule.neg_mem _ (Submodule.smul_of_tower_mem _ _ hmemE)
    · rw [lie_self]
      exact Submodule.zero_mem _
    · rw [hEF]
      exact hmemH
    · rw [← lie_skew, hHF, neg_neg]
      exact Submodule.smul_of_tower_mem _ _ hmemF
    · rw [← lie_skew, hEF]
      exact Submodule.neg_mem _ hmemH
    · rw [lie_self]
      exact Submodule.zero_mem _

/-- A linear map from the Lie algebra of type `A₁` that sends the generators to `h`, `e`, `f` is
injective. -/
theorem injective_of_serre_lift_sl2
    (φ : Matrix.ToLieAlgebra ℂ (CartanMatrix.A 1) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hH : φ (serreH (CartanMatrix.A 1) 0) = sl2H) (hE : φ (serreE (CartanMatrix.A 1) 0) = sl2E)
    (hF : φ (serreF (CartanMatrix.A 1) 0) = sl2F) : Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hmem : x ∈ Submodule.span ℂ ({serreH (CartanMatrix.A 1) 0, serreE (CartanMatrix.A 1) 0,
      serreF (CartanMatrix.A 1) 0} : Set (Matrix.ToLieAlgebra ℂ (CartanMatrix.A 1))) := by
    rw [serreA1_span_eq_top]
    exact Submodule.mem_top
  obtain ⟨a, b, c, rfl⟩ := Submodule.mem_span_triple.mp hmem
  rw [map_add, map_add, map_smul, map_smul, map_smul, hH, hE, hF] at hx
  have h00 := congrFun (congrFun hx 0) 0
  have h01 := congrFun (congrFun hx 0) 1
  have h10 := congrFun (congrFun hx 1) 0
  simp [sl2H, sl2E, sl2F] at h00 h01 h10
  rw [h00, h01, h10]
  simp

/-- The complex span of `h`, `e`, `f` is the space of matrices of trace zero. -/
theorem span_sl2_eq (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M ∈ Submodule.span ℂ ({sl2H, sl2E, sl2F} : Set (Matrix (Fin 2) (Fin 2) ℂ)) ↔
      M.trace = 0 := by
  rw [Submodule.mem_span_triple]
  constructor
  · rintro ⟨a, b, c, rfl⟩
    simp [sl2H, sl2E, sl2F, Matrix.trace_fin_two]
  · intro h
    refine ⟨M 0 0, M 0 1, M 1 0, ?_⟩
    rw [Matrix.trace_fin_two] at h
    have h11 : M 1 1 = -M 0 0 := by linear_combination h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sl2H, sl2E, sl2F, h11]

/-- The complex span of the Lie algebra of `SU(2)` is the space of matrices of trace zero. -/
theorem mem_span_lieAlgebra_specialUnitaryGroup_two (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M ∈ Submodule.span ℂ (lieAlgebra (specialUnitaryGroup (Fin 2) ℂ)) ↔ M.trace = 0 := by
  constructor
  · intro hM
    induction hM using Submodule.span_induction with
    | mem X hX => exact ((mem_lieAlgebra_specialUnitaryGroup_iff X).mp hX).2
    | zero => simp
    | add X Y _ _ hX hY => rw [Matrix.trace_add, hX, hY, add_zero]
    | smul c X _ hX => rw [Matrix.trace_smul, hX, smul_zero]
  · intro hM
    have h1 : Complex.I • sl2H ∈ lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) := by
      rw [mem_lieAlgebra_specialUnitaryGroup_iff]
      refine ⟨?_, ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [sl2H, Matrix.conjTranspose_apply]
      · simp [sl2H, Matrix.trace_fin_two]
    have h2 : sl2E - sl2F ∈ lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) := by
      rw [mem_lieAlgebra_specialUnitaryGroup_iff]
      refine ⟨?_, ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [sl2E, sl2F, Matrix.conjTranspose_apply]
      · simp [sl2E, sl2F, Matrix.trace_fin_two]
    have h3 : Complex.I • (sl2E + sl2F) ∈ lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) := by
      rw [mem_lieAlgebra_specialUnitaryGroup_iff]
      refine ⟨?_, ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [sl2E, sl2F, Matrix.conjTranspose_apply]
      · simp [sl2E, sl2F, Matrix.trace_fin_two]
    have hH : sl2H ∈ Submodule.span ℂ (lieAlgebra (specialUnitaryGroup (Fin 2) ℂ)) := by
      have : sl2H = (-Complex.I) • (Complex.I • sl2H) := by
        rw [smul_smul]
        simp
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span h1)
    have hE : sl2E ∈ Submodule.span ℂ (lieAlgebra (specialUnitaryGroup (Fin 2) ℂ)) := by
      have : sl2E = (1 / 2 : ℂ) • (sl2E - sl2F) +
          (-Complex.I / 2) • (Complex.I • (sl2E + sl2F)) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [sl2E, sl2F] <;> norm_num <;>
          linear_combination (1 / 2 : ℂ) * Complex.I_mul_I
      rw [this]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span h2))
        (Submodule.smul_mem _ _ (Submodule.subset_span h3))
    have hF : sl2F ∈ Submodule.span ℂ (lieAlgebra (specialUnitaryGroup (Fin 2) ℂ)) := by
      have : sl2F = (-1 / 2 : ℂ) • (sl2E - sl2F) +
          (-Complex.I / 2) • (Complex.I • (sl2E + sl2F)) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [sl2E, sl2F] <;> norm_num <;>
          linear_combination (1 / 2 : ℂ) * Complex.I_mul_I
      rw [this]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span h2))
        (Submodule.smul_mem _ _ (Submodule.subset_span h3))
    have hle : Submodule.span ℂ ({sl2H, sl2E, sl2F} : Set (Matrix (Fin 2) (Fin 2) ℂ)) ≤
        Submodule.span ℂ (lieAlgebra (specialUnitaryGroup (Fin 2) ℂ)) := by
      rw [Submodule.span_le]
      intro X hX
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
      rcases hX with rfl | rfl | rfl
      · exact hH
      · exact hE
      · exact hF
    exact hle ((span_sl2_eq M).mpr hM)

/-- The Lie algebra with Cartan matrix of type `A₁` is isomorphic to the complexified Lie algebra
of `SU(2)`: there is an injective complex-linear map from it to the `2 × 2` matrices that takes
brackets to commutators and whose image is the complex span of the Lie algebra of `SU(2)`. -/
theorem exists_serre_iso_sl2 :
    ∃ φ : Matrix.ToLieAlgebra ℂ (CartanMatrix.A 1) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      (∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) ∧ Function.Injective φ ∧
        (LinearMap.range φ : Set (Matrix (Fin 2) (Fin 2) ℂ)) =
          Submodule.span ℂ (lieAlgebra (specialUnitaryGroup (Fin 2) ℂ)) := by
  obtain ⟨φ, hφ, hH, hE, hF⟩ := exists_serre_lift_sl2
  refine ⟨φ, hφ, injective_of_serre_lift_sl2 φ hH hE hF, ?_⟩
  have hrange : LinearMap.range φ =
      Submodule.span ℂ ({sl2H, sl2E, sl2F} : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [← Submodule.map_top, ← serreA1_span_eq_top, Submodule.map_span]
    congr 1
    simp [Set.image_insert_eq, hH, hE, hF]
  ext M
  rw [hrange, SetLike.mem_coe, SetLike.mem_coe, span_sl2_eq,
    mem_span_lieAlgebra_specialUnitaryGroup_two]

/-- The generator `H` of the Lie algebra with Cartan matrix of type `A₁` is not zero. -/
theorem serreH_A1_ne_zero : serreH (CartanMatrix.A 1) 0 ≠ 0 := by
  obtain ⟨φ, -, hH, -, -⟩ := exists_serre_lift_sl2
  intro h0
  rw [h0, map_zero] at hH
  have := congrFun (congrFun hH 0) 0
  simp [sl2H] at this

/-- A linear map from the Lie algebra with Cartan matrix of type `A₁` to square matrices which
takes brackets to commutators has values of trace zero. -/
theorem trace_eq_zero_of_serre_lift_A1 {n : Type*} [Fintype n] [DecidableEq n]
    (φ : Matrix.ToLieAlgebra ℂ (CartanMatrix.A 1) →ₗ[ℂ] Matrix n n ℂ)
    (hφ : ∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) (x : Matrix.ToLieAlgebra ℂ (CartanMatrix.A 1)) :
    (φ x).trace = 0 := by
  have hcomm : ∀ a b : Matrix.ToLieAlgebra ℂ (CartanMatrix.A 1), (φ ⁅a, b⁆).trace = 0 := by
    intro a b
    rw [hφ, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  have hH : (φ (serreH (CartanMatrix.A 1) 0)).trace = 0 := by
    have h := serre_lie_E_F (CartanMatrix.A 1) 0 0
    rw [if_pos rfl] at h
    rw [← h]
    exact hcomm _ _
  have hE : (φ (serreE (CartanMatrix.A 1) 0)).trace = 0 := by
    have h := serre_lie_H_E (CartanMatrix.A 1) 0 0
    rw [cartanA_one_apply] at h
    have h2 := hcomm (serreH (CartanMatrix.A 1) 0) (serreE (CartanMatrix.A 1) 0)
    rw [h, map_zsmul, Matrix.trace_smul] at h2
    simpa using h2
  have hF : (φ (serreF (CartanMatrix.A 1) 0)).trace = 0 := by
    have h := serre_lie_H_F (CartanMatrix.A 1) 0 0
    rw [cartanA_one_apply] at h
    have h2 := hcomm (serreH (CartanMatrix.A 1) 0) (serreF (CartanMatrix.A 1) 0)
    rw [h, map_neg, map_zsmul, Matrix.trace_neg, Matrix.trace_smul] at h2
    simpa using h2
  have hx : x ∈ Submodule.span ℂ ({serreH (CartanMatrix.A 1) 0, serreE (CartanMatrix.A 1) 0,
      serreF (CartanMatrix.A 1) 0} : Set (Matrix.ToLieAlgebra ℂ (CartanMatrix.A 1))) := by
    rw [serreA1_span_eq_top]
    exact Submodule.mem_top
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact hH
    · exact hE
    · exact hF
  · simp
  · intro y z _ _ hy hz
    rw [map_add, Matrix.trace_add, hy, hz, add_zero]
  · intro c y _ hy
    rw [map_smul, Matrix.trace_smul, hy, smul_zero]

/-! ### The Cartan matrix of type `A₂` -/

/-- The Chevalley generators `h₁`, `h₂` of `sl(3)`. -/
def sl3H : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![1, 0, 0; 0, -1, 0; 0, 0, 0], !![0, 0, 0; 0, 1, 0; 0, 0, -1]]

/-- The Chevalley generators `e₁`, `e₂` of `sl(3)`. -/
def sl3E : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 1; 0, 0, 0]]

/-- The Chevalley generators `f₁`, `f₂` of `sl(3)`. -/
def sl3F : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![0, 0, 0; 1, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 0; 0, 1, 0]]

/-- The linear map from the Lie algebra with Cartan matrix of type `A₂` to the `3 × 3` matrices
that sends the generators to the Chevalley generators of `sl(3)` and brackets to commutators. -/
theorem exists_serre_lift_sl3 :
    ∃ φ : Matrix.ToLieAlgebra ℂ (CartanMatrix.A 2) →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ,
      (∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) ∧
        (∀ i, φ (serreH (CartanMatrix.A 2) i) = sl3H i) ∧
        (∀ i, φ (serreE (CartanMatrix.A 2) i) = sl3E i) ∧
          ∀ i, φ (serreF (CartanMatrix.A 2) i) = sl3F i := by
  refine exists_serre_lift (CartanMatrix.A 2) sl3H sl3E sl3F ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [sl3H]
  · intro i j
    fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [sl3H, sl3E, sl3F]
  · intro i j
    fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [sl3H, sl3E, CartanMatrix.A] <;> norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [sl3H, sl3F, CartanMatrix.A] <;> norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [sl3E, CartanMatrix.A]
  · intro i j
    fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [sl3F, CartanMatrix.A]

/-- The Lie algebra with Cartan matrix of type `A₂` has no injective linear map to the space of
`2 × 2` matrices: it has five elements whose images in the `3 × 3` matrices are linearly
independent, and the `2 × 2` matrices have dimension four. -/
theorem not_injective_of_serre_A2 (φ : Matrix.ToLieAlgebra ℂ (CartanMatrix.A 2) →ₗ[ℂ]
    Matrix (Fin 2) (Fin 2) ℂ) : ¬ Function.Injective φ := by
  intro hinj
  obtain ⟨ψ, -, hH, hE, hF⟩ := exists_serre_lift_sl3
  have : FiniteDimensional ℂ (Matrix.ToLieAlgebra ℂ (CartanMatrix.A 2)) :=
    FiniteDimensional.of_injective φ hinj
  have h4 : Module.finrank ℂ (Matrix.ToLieAlgebra ℂ (CartanMatrix.A 2)) ≤ 4 := by
    have := LinearMap.finrank_le_finrank_of_injective hinj
    simpa [Module.finrank_matrix] using this
  -- five coordinates on the `3 × 3` matrices
  let Θ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] (Fin 5 → ℂ) :=
    { toFun := fun M => ![M 0 0, M 2 2, M 0 1, M 1 2, M 1 0]
      map_add' := fun M N => by
        ext k
        fin_cases k <;> simp
      map_smul' := fun c M => by
        ext k
        fin_cases k <;> simp }
  have hsurj : Function.Surjective (Θ ∘ₗ ψ) := by
    intro v
    refine ⟨v 0 • serreH (CartanMatrix.A 2) 0 - v 1 • serreH (CartanMatrix.A 2) 1 +
      v 2 • serreE (CartanMatrix.A 2) 0 + v 3 • serreE (CartanMatrix.A 2) 1 +
      v 4 • serreF (CartanMatrix.A 2) 0, ?_⟩
    ext k
    simp only [LinearMap.comp_apply, map_add, map_sub, map_smul, hH, hE, hF]
    fin_cases k <;> simp [Θ, sl3H, sl3E, sl3F]
  have h5 : Module.finrank ℂ (Fin 5 → ℂ) ≤
      Module.finrank ℂ (Matrix.ToLieAlgebra ℂ (CartanMatrix.A 2)) :=
    LinearMap.finrank_le_finrank_of_surjective hsurj
  simp at h5
  omega

/-- In a Lie algebra, six elements `h₁, h₂, e₁, e₂, f₁, f₂` which satisfy the relations of
Chevalley and Serre for the Cartan matrix of type `A₂` span, together with `[e₁, e₂]` and
`[f₁, f₂]`, a subspace which is stable under the brackets with the six elements. -/
theorem lie_mem_span_of_serre_relations_A2 {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (H0 H1 E0 E1 F0 F1 : L) (hHH : ⁅H0, H1⁆ = 0)
    (hH0E0 : ⁅H0, E0⁆ = (2 : ℤ) • E0) (hH0E1 : ⁅H0, E1⁆ = (-1 : ℤ) • E1)
    (hH1E0 : ⁅H1, E0⁆ = (-1 : ℤ) • E0) (hH1E1 : ⁅H1, E1⁆ = (2 : ℤ) • E1)
    (hH0F0 : ⁅H0, F0⁆ = -((2 : ℤ) • F0)) (hH0F1 : ⁅H0, F1⁆ = -((-1 : ℤ) • F1))
    (hH1F0 : ⁅H1, F0⁆ = -((-1 : ℤ) • F0)) (hH1F1 : ⁅H1, F1⁆ = -((2 : ℤ) • F1))
    (hE0F0 : ⁅E0, F0⁆ = H0) (hE0F1 : ⁅E0, F1⁆ = 0) (hE1F0 : ⁅E1, F0⁆ = 0)
    (hE1F1 : ⁅E1, F1⁆ = H1) (hS1 : ⁅E0, ⁅E0, E1⁆⁆ = 0) (hS2 : ⁅E1, ⁅E1, E0⁆⁆ = 0)
    (hS3 : ⁅F0, ⁅F0, F1⁆⁆ = 0) (hS4 : ⁅F1, ⁅F1, F0⁆⁆ = 0) :
    ∀ g ∈ ({H0, H1, E0, E1, F0, F1} : Set L),
      ∀ w ∈ Submodule.span ℂ ({H0, H1, E0, E1, F0, F1, ⁅E0, E1⁆, ⁅F0, F1⁆} : Set L),
        ⁅g, w⁆ ∈ Submodule.span ℂ ({H0, H1, E0, E1, F0, F1, ⁅E0, E1⁆, ⁅F0, F1⁆} : Set L) := by
  set W := Submodule.span ℂ ({H0, H1, E0, E1, F0, F1, ⁅E0, E1⁆, ⁅F0, F1⁆} : Set L) with hW
  have mH0 : H0 ∈ W := Submodule.subset_span (by simp)
  have mH1 : H1 ∈ W := Submodule.subset_span (by simp)
  have mE0 : E0 ∈ W := Submodule.subset_span (by simp)
  have mE1 : E1 ∈ W := Submodule.subset_span (by simp)
  have mF0 : F0 ∈ W := Submodule.subset_span (by simp)
  have mF1 : F1 ∈ W := Submodule.subset_span (by simp)
  have mE : ⁅E0, E1⁆ ∈ W := Submodule.subset_span (by simp)
  have mF : ⁅F0, F1⁆ ∈ W := Submodule.subset_span (by simp)
  have zs : ∀ (k : ℤ) {x : L}, x ∈ W → k • x ∈ W := fun k x hx =>
    Submodule.smul_of_tower_mem W k hx
  have key : ∀ g : L, (∀ w ∈ ({H0, H1, E0, E1, F0, F1, ⁅E0, E1⁆, ⁅F0, F1⁆} : Set L),
      ⁅g, w⁆ ∈ W) → ∀ w ∈ W, ⁅g, w⁆ ∈ W := by
    intro g hg w hw
    induction hw using Submodule.span_induction with
    | mem w hw => exact hg w hw
    | zero =>
      rw [lie_zero]
      exact W.zero_mem
    | add x y _ _ hx hy =>
      rw [lie_add]
      exact W.add_mem hx hy
    | smul c x _ hx =>
      rw [lie_smul]
      exact W.smul_mem c hx
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with h | h | h | h | h | h <;> rw [h]
  · refine key _ fun w hw => ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [lie_self]
      exact W.zero_mem
    · rw [hHH]
      exact W.zero_mem
    · rw [hH0E0]
      exact zs _ mE0
    · rw [hH0E1]
      exact zs _ mE1
    · rw [hH0F0]
      exact W.neg_mem (zs _ mF0)
    · rw [hH0F1]
      exact W.neg_mem (zs _ mF1)
    · rw [leibniz_lie, hH0E0, hH0E1, smul_lie, lie_smul]
      exact W.add_mem (zs _ mE) (zs _ mE)
    · rw [leibniz_lie, hH0F0, hH0F1, neg_lie, lie_neg, smul_lie, lie_smul]
      exact W.add_mem (W.neg_mem (zs _ mF)) (W.neg_mem (zs _ mF))
  · refine key _ fun w hw => ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [← lie_skew, hHH, neg_zero]
      exact W.zero_mem
    · rw [lie_self]
      exact W.zero_mem
    · rw [hH1E0]
      exact zs _ mE0
    · rw [hH1E1]
      exact zs _ mE1
    · rw [hH1F0]
      exact W.neg_mem (zs _ mF0)
    · rw [hH1F1]
      exact W.neg_mem (zs _ mF1)
    · rw [leibniz_lie, hH1E0, hH1E1, smul_lie, lie_smul]
      exact W.add_mem (zs _ mE) (zs _ mE)
    · rw [leibniz_lie, hH1F0, hH1F1, neg_lie, lie_neg, smul_lie, lie_smul]
      exact W.add_mem (W.neg_mem (zs _ mF)) (W.neg_mem (zs _ mF))
  · refine key _ fun w hw => ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [← lie_skew, hH0E0]
      exact W.neg_mem (zs _ mE0)
    · rw [← lie_skew, hH1E0]
      exact W.neg_mem (zs _ mE0)
    · rw [lie_self]
      exact W.zero_mem
    · exact mE
    · rw [hE0F0]
      exact mH0
    · rw [hE0F1]
      exact W.zero_mem
    · rw [hS1]
      exact W.zero_mem
    · rw [leibniz_lie, hE0F0, hE0F1, lie_zero, add_zero, hH0F1]
      exact W.neg_mem (zs _ mF1)
  · refine key _ fun w hw => ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [← lie_skew, hH0E1]
      exact W.neg_mem (zs _ mE1)
    · rw [← lie_skew, hH1E1]
      exact W.neg_mem (zs _ mE1)
    · rw [← lie_skew]
      exact W.neg_mem mE
    · rw [lie_self]
      exact W.zero_mem
    · rw [hE1F0]
      exact W.zero_mem
    · rw [hE1F1]
      exact mH1
    · rw [← lie_skew E0 E1, lie_neg, hS2, neg_zero]
      exact W.zero_mem
    · rw [leibniz_lie, hE1F0, zero_lie, zero_add, hE1F1, ← lie_skew, hH1F0]
      exact W.neg_mem (W.neg_mem (zs _ mF0))
  · refine key _ fun w hw => ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [← lie_skew, hH0F0]
      exact W.neg_mem (W.neg_mem (zs _ mF0))
    · rw [← lie_skew, hH1F0]
      exact W.neg_mem (W.neg_mem (zs _ mF0))
    · rw [← lie_skew, hE0F0]
      exact W.neg_mem mH0
    · rw [← lie_skew, hE1F0, neg_zero]
      exact W.zero_mem
    · rw [lie_self]
      exact W.zero_mem
    · exact mF
    · rw [leibniz_lie, ← lie_skew F0 E0, hE0F0, ← lie_skew F0 E1, hE1F0, neg_zero, lie_zero,
        add_zero, neg_lie, hH0E1]
      exact W.neg_mem (zs _ mE1)
    · rw [hS3]
      exact W.zero_mem
  · refine key _ fun w hw => ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [← lie_skew, hH0F1]
      exact W.neg_mem (W.neg_mem (zs _ mF1))
    · rw [← lie_skew, hH1F1]
      exact W.neg_mem (W.neg_mem (zs _ mF1))
    · rw [← lie_skew, hE0F1, neg_zero]
      exact W.zero_mem
    · rw [← lie_skew, hE1F1]
      exact W.neg_mem mH1
    · rw [← lie_skew]
      exact W.neg_mem mF
    · rw [lie_self]
      exact W.zero_mem
    · rw [leibniz_lie, ← lie_skew F1 E0, hE0F1, neg_zero, zero_lie, zero_add, ← lie_skew F1 E1,
        hE1F1, lie_neg, ← lie_skew E0 H1, neg_neg, hH1E0]
      exact zs _ mE0
    · rw [← lie_skew F0 F1, lie_neg, hS4, neg_zero]
      exact W.zero_mem

/-- The entries of the Cartan matrix of type `A₂`. -/
theorem cartanA_two_apply :
    CartanMatrix.A 2 0 0 = 2 ∧ CartanMatrix.A 2 0 1 = -1 ∧ CartanMatrix.A 2 1 0 = -1 ∧
      CartanMatrix.A 2 1 1 = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [CartanMatrix.A]

/-- The Lie algebra with Cartan matrix of type `A₂` is spanned by its six generators and the two
brackets `[E₁, E₂]` and `[F₁, F₂]`. -/
theorem serreA2_span_eq_top :
    Submodule.span ℂ ({serreH (CartanMatrix.A 2) 0, serreH (CartanMatrix.A 2) 1,
      serreE (CartanMatrix.A 2) 0, serreE (CartanMatrix.A 2) 1, serreF (CartanMatrix.A 2) 0,
      serreF (CartanMatrix.A 2) 1, ⁅serreE (CartanMatrix.A 2) 0, serreE (CartanMatrix.A 2) 1⁆,
      ⁅serreF (CartanMatrix.A 2) 0, serreF (CartanMatrix.A 2) 1⁆} :
        Set (Matrix.ToLieAlgebra ℂ (CartanMatrix.A 2))) = ⊤ := by
  obtain ⟨a00, a01, a10, a11⟩ := cartanA_two_apply
  have hclosed := lie_mem_span_of_serre_relations_A2
    (serreH (CartanMatrix.A 2) 0) (serreH (CartanMatrix.A 2) 1) (serreE (CartanMatrix.A 2) 0)
    (serreE (CartanMatrix.A 2) 1) (serreF (CartanMatrix.A 2) 0) (serreF (CartanMatrix.A 2) 1)
    (serre_lie_H_H _ 0 1)
    (by rw [serre_lie_H_E, a00]) (by rw [serre_lie_H_E, a01])
    (by rw [serre_lie_H_E, a10]) (by rw [serre_lie_H_E, a11])
    (by rw [serre_lie_H_F, a00]) (by rw [serre_lie_H_F, a01])
    (by rw [serre_lie_H_F, a10]) (by rw [serre_lie_H_F, a11])
    (by rw [serre_lie_E_F, if_pos rfl]) (by rw [serre_lie_E_F, if_neg (by decide)])
    (by rw [serre_lie_E_F, if_neg (by decide)]) (by rw [serre_lie_E_F, if_pos rfl])
    (serre_lie_E_E_E _ a01) (serre_lie_E_E_E _ a10) (serre_lie_F_F_F _ a01)
    (serre_lie_F_F_F _ a10)
  refine serre_eq_top_of_lie_mem _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    fin_cases i <;> exact Submodule.subset_span (by simp)
  · intro i
    fin_cases i <;> exact Submodule.subset_span (by simp)
  · intro i
    fin_cases i <;> exact Submodule.subset_span (by simp)
  · intro i
    fin_cases i <;> exact hclosed _ (by simp)
  · intro i
    fin_cases i <;> exact hclosed _ (by simp)
  · intro i
    fin_cases i <;> exact hclosed _ (by simp)

/-- The root vector `[e₁, e₂]` of `sl(3)`. -/
def sl3E12 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 0, 0, 0; 0, 0, 0]

/-- The root vector `[f₁, f₂]` of `sl(3)`. -/
def sl3F12 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, 0, 0; -1, 0, 0]

/-- The commutator of the Chevalley generators `e₁`, `e₂` of `sl(3)`. -/
theorem sl3E_mul_sub : sl3E 0 * sl3E 1 - sl3E 1 * sl3E 0 = sl3E12 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [sl3E, sl3E12]

/-- The commutator of the Chevalley generators `f₁`, `f₂` of `sl(3)`. -/
theorem sl3F_mul_sub : sl3F 0 * sl3F 1 - sl3F 1 * sl3F 0 = sl3F12 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [sl3F, sl3F12]

/-- A linear map from the Lie algebra of type `A₂` to the `3 × 3` matrices that takes brackets
to commutators and sends the generators to the Chevalley generators of `sl(3)` is injective. -/
theorem injective_of_serre_lift_sl3
    (φ : Matrix.ToLieAlgebra ℂ (CartanMatrix.A 2) →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ)
    (hφ : ∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x)
    (hH : ∀ i, φ (serreH (CartanMatrix.A 2) i) = sl3H i)
    (hE : ∀ i, φ (serreE (CartanMatrix.A 2) i) = sl3E i)
    (hF : ∀ i, φ (serreF (CartanMatrix.A 2) i) = sl3F i) : Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hmem : x ∈ Submodule.span ℂ ({serreH (CartanMatrix.A 2) 0, serreH (CartanMatrix.A 2) 1,
      serreE (CartanMatrix.A 2) 0, serreE (CartanMatrix.A 2) 1, serreF (CartanMatrix.A 2) 0,
      serreF (CartanMatrix.A 2) 1, ⁅serreE (CartanMatrix.A 2) 0, serreE (CartanMatrix.A 2) 1⁆,
      ⁅serreF (CartanMatrix.A 2) 0, serreF (CartanMatrix.A 2) 1⁆} :
        Set (Matrix.ToLieAlgebra ℂ (CartanMatrix.A 2))) := by
    rw [serreA2_span_eq_top]
    exact Submodule.mem_top
  obtain ⟨c1, z1, hz1, rfl⟩ := Submodule.mem_span_insert.1 hmem
  obtain ⟨c2, z2, hz2, rfl⟩ := Submodule.mem_span_insert.1 hz1
  obtain ⟨c3, z3, hz3, rfl⟩ := Submodule.mem_span_insert.1 hz2
  obtain ⟨c4, z4, hz4, rfl⟩ := Submodule.mem_span_insert.1 hz3
  obtain ⟨c5, z5, hz5, rfl⟩ := Submodule.mem_span_insert.1 hz4
  obtain ⟨c6, z6, hz6, rfl⟩ := Submodule.mem_span_insert.1 hz5
  obtain ⟨c7, z7, hz7, rfl⟩ := Submodule.mem_span_insert.1 hz6
  obtain ⟨c8, rfl⟩ := Submodule.mem_span_singleton.1 hz7
  simp only [map_add, map_smul, hφ, hH, hE, hF, sl3E_mul_sub, sl3F_mul_sub] at hx
  have h00 := congrFun (congrFun hx 0) 0
  have h22 := congrFun (congrFun hx 2) 2
  have h01 := congrFun (congrFun hx 0) 1
  have h12 := congrFun (congrFun hx 1) 2
  have h10 := congrFun (congrFun hx 1) 0
  have h21 := congrFun (congrFun hx 2) 1
  have h02 := congrFun (congrFun hx 0) 2
  have h20 := congrFun (congrFun hx 2) 0
  simp [sl3H, sl3E, sl3F, sl3E12, sl3F12] at h00 h22 h01 h12 h10 h21 h02 h20
  rw [h00, h22, h01, h12, h10, h21, h02, h20]
  simp

/-- The complex span of the Chevalley generators of `sl(3)` and the two root vectors
`[e₁, e₂]`, `[f₁, f₂]` is the space of `3 × 3` matrices of trace zero. -/
theorem span_sl3_eq (M : Matrix (Fin 3) (Fin 3) ℂ) :
    M ∈ Submodule.span ℂ ({sl3H 0, sl3H 1, sl3E 0, sl3E 1, sl3F 0, sl3F 1, sl3E12, sl3F12} :
      Set (Matrix (Fin 3) (Fin 3) ℂ)) ↔ M.trace = 0 := by
  constructor
  · intro hM
    induction hM using Submodule.span_induction with
    | mem X hX =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
      rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [sl3H, sl3E, sl3F, sl3E12, sl3F12, Matrix.trace_fin_three]
    | zero => simp
    | add X Y _ _ hX hY => rw [Matrix.trace_add, hX, hY, add_zero]
    | smul c X _ hX => rw [Matrix.trace_smul, hX, smul_zero]
  · intro h
    rw [Matrix.trace_fin_three] at h
    have h11 : M 1 1 = -M 0 0 - M 2 2 := by linear_combination h
    have hM : M = M 0 0 • sl3H 0 + (-M 2 2) • sl3H 1 + M 0 1 • sl3E 0 + M 1 2 • sl3E 1 +
        M 1 0 • sl3F 0 + M 2 1 • sl3F 1 + M 0 2 • sl3E12 + (-M 2 0) • sl3F12 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [sl3H, sl3E, sl3F, sl3E12, sl3F12, h11]
      ring
    rw [hM]
    have hs : ∀ X ∈ ({sl3H 0, sl3H 1, sl3E 0, sl3E 1, sl3F 0, sl3F 1, sl3E12, sl3F12} :
        Set (Matrix (Fin 3) (Fin 3) ℂ)), ∀ c : ℂ, c • X ∈ Submodule.span ℂ
          ({sl3H 0, sl3H 1, sl3E 0, sl3E 1, sl3F 0, sl3F 1, sl3E12, sl3F12} :
            Set (Matrix (Fin 3) (Fin 3) ℂ)) :=
      fun X hX c => Submodule.smul_mem _ c (Submodule.subset_span hX)
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
    all_goals exact hs _ (by simp) _

/-- The complex span of the Lie algebra of `SU(n)` is the space of matrices of trace zero. -/
theorem mem_span_lieAlgebra_specialUnitaryGroup_iff {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) :
    M ∈ Submodule.span ℂ (lieAlgebra (specialUnitaryGroup n ℂ)) ↔ M.trace = 0 := by
  constructor
  · intro hM
    induction hM using Submodule.span_induction with
    | mem X hX => exact ((mem_lieAlgebra_specialUnitaryGroup_iff X).mp hX).2
    | zero => simp
    | add X Y _ _ hX hY => rw [Matrix.trace_add, hX, hY, add_zero]
    | smul c X _ hX => rw [Matrix.trace_smul, hX, smul_zero]
  · intro hM
    have h1 : M - Mᴴ ∈ lieAlgebra (specialUnitaryGroup n ℂ) := by
      rw [mem_lieAlgebra_specialUnitaryGroup_iff]
      refine ⟨?_, ?_⟩
      · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, neg_sub]
      · rw [Matrix.trace_sub, Matrix.trace_conjTranspose, hM, star_zero, sub_zero]
    have h2 : Complex.I • (M + Mᴴ) ∈ lieAlgebra (specialUnitaryGroup n ℂ) := by
      rw [mem_lieAlgebra_specialUnitaryGroup_iff]
      refine ⟨?_, ?_⟩
      · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
          Matrix.conjTranspose_conjTranspose]
        simp
      · rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_conjTranspose, hM, star_zero,
          add_zero, smul_zero]
    have hM' : M = (1 / 2 : ℂ) • (M - Mᴴ) + (-Complex.I / 2) • (Complex.I • (M + Mᴴ)) := by
      rw [smul_smul, show -Complex.I / 2 * Complex.I = (1 / 2 : ℂ) by
        linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I, ← smul_add]
      rw [sub_add_add_cancel, ← two_smul ℂ M, smul_smul]
      norm_num
    rw [hM']
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span h1))
      (Submodule.smul_mem _ _ (Submodule.subset_span h2))

/-- The Lie algebra with Cartan matrix of type `A₂` is isomorphic to the complexified Lie algebra
of `SU(3)`: there is an injective complex-linear map from it to the `3 × 3` matrices that takes
brackets to commutators and whose image is the complex span of the Lie algebra of `SU(3)`. -/
theorem exists_serre_iso_sl3 :
    ∃ φ : Matrix.ToLieAlgebra ℂ (CartanMatrix.A 2) →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ,
      (∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) ∧ Function.Injective φ ∧
        (LinearMap.range φ : Set (Matrix (Fin 3) (Fin 3) ℂ)) =
          Submodule.span ℂ (lieAlgebra (specialUnitaryGroup (Fin 3) ℂ)) := by
  obtain ⟨φ, hφ, hH, hE, hF⟩ := exists_serre_lift_sl3
  refine ⟨φ, hφ, injective_of_serre_lift_sl3 φ hφ hH hE hF, ?_⟩
  have hrange : LinearMap.range φ = Submodule.span ℂ
      ({sl3H 0, sl3H 1, sl3E 0, sl3E 1, sl3F 0, sl3F 1, sl3E12, sl3F12} :
        Set (Matrix (Fin 3) (Fin 3) ℂ)) := by
    rw [← Submodule.map_top, ← serreA2_span_eq_top, Submodule.map_span]
    congr 1
    simp [Set.image_insert_eq, hφ, hH, hE, hF, sl3E_mul_sub, sl3F_mul_sub]
  ext M
  rw [hrange, SetLike.mem_coe, SetLike.mem_coe, span_sl3_eq,
    mem_span_lieAlgebra_specialUnitaryGroup_iff]

/-- The complexified Lie algebra of `SU(n)` has dimension `n² - 1`. -/
theorem finrank_span_lieAlgebra_specialUnitaryGroup (n : Type*) [Fintype n] [DecidableEq n]
    [Nonempty n] :
    Module.finrank ℂ (Submodule.span ℂ (lieAlgebra (specialUnitaryGroup n ℂ))) + 1 =
      Fintype.card n * Fintype.card n := by
  have hker : Submodule.span ℂ (lieAlgebra (specialUnitaryGroup n ℂ)) =
      LinearMap.ker (Matrix.traceLinearMap n ℂ ℂ) := by
    ext M
    rw [mem_span_lieAlgebra_specialUnitaryGroup_iff, LinearMap.mem_ker,
      Matrix.traceLinearMap_apply]
  have hsurj : LinearMap.range (Matrix.traceLinearMap n ℂ ℂ) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    obtain ⟨i⟩ := ‹Nonempty n›
    exact ⟨Matrix.single i i c, by simp⟩
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap n ℂ ℂ)
  rw [hsurj, finrank_top, Module.finrank_self, ← hker, Module.finrank_matrix,
    Module.finrank_self, mul_one] at h
  omega

end Gauge
