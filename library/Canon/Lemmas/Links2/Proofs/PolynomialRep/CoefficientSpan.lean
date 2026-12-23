import Canon.Lemmas.Hopf.FRT.VectorSymmetry
import Canon.Lemmas.Hopf.TensorPowerCoefficient
import Canon.Lemmas.PolynomialRep.CompleteReducibility
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# The coefficients of the tensor powers of a representation of a monoid

`PolynomialRep.coefficientSpan ι` consists of functions on a monoid `G`, for a homomorphism `ι` of
`G` to matrices; `Bialgebra.tensorPowerCoefficientSpan π` consists of functionals on a bialgebra,
for a representation `π` of it by matrices.  The first is the case of the monoid algebra `k[G]` of
the second: a function on `G` extends uniquely to a functional on `k[G]`.

## Main results

* `Published2.Links.PolynomialRep.mem_tensorPowerCoefficientSpan_iff`
-/

open Bialgebra Bialgebra.FRT Coalgebra PolynomialRep
open scoped MonoidAlgebra TensorProduct

universe u v

namespace Published2.Links.PolynomialRep

variable {k : Type u} [Field k] {G : Type v} [Monoid G] {n : Type} [Fintype n] [DecidableEq n]

/-- The entries of the tensor powers of a representation at an element whose comultiplication is
`g ⊗ g`. -/
theorem wordRep_groupLike {U : Type*} [Ring U] [Bialgebra k U] (ρ : U →ₐ[k] Matrix n n k) {g : U}
    (hg : comul (R := k) g = g ⊗ₜ g) (hgε : counit (R := k) g = 1) (a : ℕ) (I J : Fin a → n) :
    wordRep ρ a g I J = ∏ p, ρ g (I p) (J p) := by
  let ev : WithConv (U →ₗ[k] k) →* k :=
    { toFun := fun φ => φ.ofConv g
      map_one' := by simp [hgε]
      map_mul' := fun φ φ' => by simp [LinearMap.convMul_def, hg] }
  rw [wordRep_apply]
  change ev (wordMatrix (coordFun ρ) a I J) = _
  simp only [wordMatrix_apply, map_list_prod, List.map_ofFn, List.prod_ofFn, Function.comp_apply]
  rfl

variable (ι : G →* Matrix n n k)

/-- The entries of the tensor powers of the representation of `k[G]` given by `ι`, on `G`. -/
theorem wordRep_of (a : ℕ) (I J : Fin a → n) (g : G) :
    wordRep (MonoidAlgebra.lift k (Matrix n n k) G ι) a (MonoidAlgebra.of k G g) I J =
      ∏ p, ι g (I p) (J p) := by
  rw [wordRep_groupLike _ (by simp) (by simp)]
  simp

/-- The coefficients of the tensor powers are closed under multiplication by a matrix entry. -/
theorem exists_mul_entry {f : Module.Dual k k[G]}
    (hf : f ∈ tensorPowerCoefficientSpan (MonoidAlgebra.lift k (Matrix n n k) G ι)) (a b : n) :
    ∃ f' ∈ tensorPowerCoefficientSpan (MonoidAlgebra.lift k (Matrix n n k) G ι),
      ∀ g, f' (MonoidAlgebra.of k G g) = f (MonoidAlgebra.of k G g) * ι g a b := by
  rw [tensorPowerCoefficientSpan_eq_span_entries] at hf ⊢
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨m, I, J, rfl⟩ := hf
    refine ⟨_, Submodule.subset_span ⟨m + 1, Fin.snoc I a, Fin.snoc J b, rfl⟩, fun g => ?_⟩
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Matrix.entryLinearMap_apply,
      wordRep_of, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', hx', h1⟩ := hx
    obtain ⟨y', hy', h2⟩ := hy
    exact ⟨x' + y', add_mem hx' hy', fun g => by
      rw [LinearMap.add_apply, h1, h2, LinearMap.add_apply, add_mul]⟩
  | smul c x _ hx =>
    obtain ⟨x', hx', h1⟩ := hx
    exact ⟨c • x', Submodule.smul_mem _ c hx', fun g => by
      rw [LinearMap.smul_apply, h1, LinearMap.smul_apply, smul_mul_assoc]⟩

/-- Every coefficient of a tensor power of the representation of `G` by matrices is the restriction
of a functional on `k[G]` in the span of the coefficients there. -/
theorem exists_functional (i : ℕ) (φ : Module.Dual k (vectorPow ι i)) (v : vectorPow ι i) :
    ∃ f ∈ tensorPowerCoefficientSpan (MonoidAlgebra.lift k (Matrix n n k) G ι),
      ∀ g, f (MonoidAlgebra.of k G g) = φ ((vectorPow ι i).ρ g v) := by
  induction i with
  | zero =>
    refine ⟨φ v • Matrix.entryLinearMap k k (Fin.elim0 : Fin 0 → n) Fin.elim0 ∘ₗ
      (wordRep (MonoidAlgebra.lift k (Matrix n n k) G ι) 0).toLinearMap,
      Submodule.smul_mem _ _ ?_, fun g => ?_⟩
    · rw [tensorPowerCoefficientSpan_eq_span_entries]
      exact Submodule.subset_span ⟨0, _, _, rfl⟩
    · rw [LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Matrix.entryLinearMap_apply, wordRep_of, Fin.prod_univ_zero, smul_eq_mul, mul_one]
      rfl
  | succ i ih =>
    suffices H : ∀ (ψ : Module.Dual k (vectorPow ι i ⊗[k] (n → k)))
        (t : vectorPow ι i ⊗[k] (n → k)),
        ∃ f ∈ tensorPowerCoefficientSpan (MonoidAlgebra.lift k (Matrix n n k) G ι),
          ∀ g, f (MonoidAlgebra.of k G g) =
            ψ (TensorProduct.map ((vectorPow ι i).ρ g) (Matrix.toLin' (ι g)) t) from H φ v
    intro ψ t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, zero_mem _, fun g => by rw [map_zero, map_zero, LinearMap.zero_apply]⟩
    | tmul v w =>
      choose f hf h using fun a => ih (ψ ∘ₗ (TensorProduct.mk k _ (n → k)).flip (Pi.single a 1)) v
      choose f' hf' h' using fun a b => exists_mul_entry ι (hf a) a b
      refine ⟨∑ a, ∑ b, w b • f' a b, sum_mem fun a _ => sum_mem fun b _ =>
        Submodule.smul_mem _ _ (hf' a b), fun g => ?_⟩
      have hw : Matrix.toLin' (ι g) w = ∑ a, (∑ b, ι g a b * w b) • (Pi.single a 1 : n → k) := by
        rw [Matrix.toLin'_apply]
        exact pi_eq_sum_univ' _
      rw [TensorProduct.map_tmul, hw, TensorProduct.tmul_sum, map_sum]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, h', h, TensorProduct.tmul_smul,
        map_smul, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      change w b * (ψ ((vectorPow ι i).ρ g v ⊗ₜ[k] Pi.single a 1) * ι g a b) = _
      ring
    | add v w hv hw =>
      obtain ⟨f, hf, h1⟩ := hv
      obtain ⟨f', hf', h2⟩ := hw
      exact ⟨f + f', add_mem hf hf', fun g => by
        rw [LinearMap.add_apply, h1, h2, map_add, map_add]⟩

/-- The restriction to `G` of a functional in the span of the coefficients is a polynomial in the
entries of the matrices. -/
theorem exists_polynomial {f : Module.Dual k k[G]}
    (hf : f ∈ tensorPowerCoefficientSpan (MonoidAlgebra.lift k (Matrix n n k) G ι)) :
    ∃ p : MvPolynomial (n × n) k,
      ∀ g, f (MonoidAlgebra.of k G g) = MvPolynomial.eval (Function.uncurry (ι g)) p := by
  rw [tensorPowerCoefficientSpan_eq_span_entries] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨m, I, J, rfl⟩ := hf
    refine ⟨∏ p, MvPolynomial.X (I p, J p), fun g => ?_⟩
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Matrix.entryLinearMap_apply,
      wordRep_of, map_prod, MvPolynomial.eval_X]
    rfl
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p + q, fun g => by rw [LinearMap.add_apply, hp, hq, map_add]⟩
  | smul c x _ hx =>
    obtain ⟨p, hp⟩ := hx
    exact ⟨c • p, fun g => by rw [LinearMap.smul_apply, hp, MvPolynomial.smul_eval, smul_eq_mul]⟩

/-- **The span of the coefficients of a monoid is that of its monoid algebra.**  For a monoid `G`
with a homomorphism `ι` to matrices, a functional on `k[G]` lies in the official span of the
coefficients of the tensor powers, for the representation of `k[G]` that extends `ι`, exactly when
its restriction to `G` lies in the span of the coefficients as functions on `G`. -/
theorem mem_tensorPowerCoefficientSpan_iff (f : Module.Dual k k[G]) :
    f ∈ tensorPowerCoefficientSpan (MonoidAlgebra.lift k (Matrix n n k) G ι) ↔
      (Representation.funRightTranslation (k := k) (G := G)).asModuleEquiv.symm
        (fun g => f (MonoidAlgebra.of k G g)) ∈ coefficientSpan ι := by
  set e := (Representation.funRightTranslation (k := k) (G := G)).asModuleEquiv with he
  constructor
  · intro hf
    obtain ⟨p, hp⟩ := exists_polynomial ι hf
    rw [funext hp]
    exact eval_mem_coefficientSpan ι p
  · suffices H : ∀ x ∈ coefficientSpan ι, ∃ f ∈ tensorPowerCoefficientSpan
        (MonoidAlgebra.lift k (Matrix n n k) G ι), ∀ g, f (MonoidAlgebra.of k G g) = e x g by
      intro h
      obtain ⟨f', hf', h'⟩ := H _ h
      have hff' : f' = f := MonoidAlgebra.lhom_ext' fun g => LinearMap.ext_ring (by
        simpa using h' g)
      exact hff' ▸ hf'
    intro x hx
    unfold coefficientSpan at hx
    induction hx using Submodule.iSup_induction' with
    | mem p x hx =>
      obtain ⟨v, rfl⟩ := hx
      exact exists_functional ι p.1 p.2 ((Representation.asModuleEquiv (vectorPow ι p.1).ρ) v)
    | zero => exact ⟨0, zero_mem _, fun g => by rw [map_zero]; rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨f, hf, h1⟩ := hx
      obtain ⟨f', hf', h2⟩ := hy
      exact ⟨f + f', add_mem hf hf', fun g => by
        rw [LinearMap.add_apply, h1, h2, map_add, Pi.add_apply]⟩

end Published2.Links.PolynomialRep
