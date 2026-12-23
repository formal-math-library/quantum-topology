/-
The determinant scalars of Hecke data over two fields.
-/
import Canon.Lemmas.Hecke.Seminormal.BaseChange
import Canon.Lemmas.Hecke.Seminormal.SignIdem
import Canon.Lemmas.Hecke.ShiftOne
import Canon.Lemmas.KazhdanWenzl.HeckePlace
import Canon.Lemmas.KazhdanWenzl.ThetaPower

/-!
# The determinant scalars over two fields

Let `f : R → R'` be a homomorphism of rings and `t` a unit of `R`. The Hecke algebras with the
parameter `t` over `R` map to those with the parameter `f t` over `R'`, and these maps are
compatible with the inclusions, with the shift by one strand, with the braid elements and with the
sign idempotents.

* `KazhdanWenzl.theta_pow_map_eq`: if a tower of algebras over a field acts on the tensor powers of
  an object of a linear monoidal category, and another one over a larger field on those of an object
  of a second category, with compatible kernels, then the determinant scalars have the same `n`-th
  power.
-/

universe w v u w' v' u' uH uH'

namespace HeckeAlgebraB.ContentRep

variable {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (t : Rˣ)

/-- Base change is compatible with the inclusions of the Hecke algebras. -/
theorem mapUnit_incl {m n : ℕ} (h : m ≤ n) (x : HeckeAlgebraB R ((t : R) - 1) t m) :
    mapUnit f t n (incl ((t : R) - 1) (t : R) h x) = incl _ _ h (mapUnit f t m x) := by
  induction x using HeckeAlgebraB.induction_on with
  | scalar r => rw [AlgHom.commutes, mapUnit_algebraMap, mapUnit_algebraMap, AlgHom.commutes]
  | gen i => rw [incl_T, mapUnit_T, mapUnit_T, incl_T]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, map_mul, hx, hy]

/-- Base change is compatible with the shift by one strand. -/
theorem mapUnit_shiftOne (m : ℕ) (x : HeckeAlgebraB R ((t : R) - 1) t m) :
    mapUnit f t (m + 1) (shiftOne ((t : R) - 1) (t : R) m x) =
      shiftOne _ _ m (mapUnit f t m x) := by
  induction x using HeckeAlgebraB.induction_on with
  | scalar r => rw [AlgHom.commutes, mapUnit_algebraMap, mapUnit_algebraMap, AlgHom.commutes]
  | gen i => rw [shiftOne_T, mapUnit_T, mapUnit_T, shiftOne_T]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, map_mul, hx, hy]

/-- Base change sends the braid element to the braid element. -/
theorem mapUnit_braidElt : ∀ n : ℕ,
    mapUnit f t (n + 1) (braidElt ((t : R) - 1) (t : R) n) = braidElt _ _ n
  | 0 => map_one _
  | n + 1 => by
    rw [braidElt_succ, braidElt_succ, map_mul, mapUnit_T, mapUnit_incl, mapUnit_braidElt n]

/-- Base change sends the sign idempotent to the sign idempotent. -/
theorem mapUnit_signIdem {t : Rˣ} (ht : Admissible t) (n : ℕ) :
    mapUnit f t n (signIdem ht n) = signIdem (ht.map f) n := by
  classical
  refine seminormalRep_injective (ht.map f) n ?_
  rw [seminormalRep_mapUnit f ht, seminormalRep_signIdem, seminormalRep_signIdem, Matrix.map_single,
    map_one]

end HeckeAlgebraB.ContentRep

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory

section Elements

variable {H : ℕ → Type uH} [∀ m, Ring (H m)] {H' : ℕ → Type uH'} [∀ m, Ring (H' m)]
  {incl sh : ∀ m, H m → H (m + 1)} {incl' sh' : ∀ m, H' m → H' (m + 1)} {g : ∀ m, H m →+* H' m}
  {n : ℕ}

/-- Homomorphisms that are compatible with two maps of two towers of rings are compatible with the
elements that move strands across `n` strands. -/
theorem map_thetaElt_of_comm (hi : ∀ m x, g (m + 1) (incl m x) = incl' m (g m x))
    (hs : ∀ m x, g (m + 1) (sh m x) = sh' m (g m x)) (β : H (n + 1)) (j : ℕ) :
    g (n + j) (thetaElt incl sh n β j) = thetaElt incl' sh' n (g (n + 1) β) j := by
  have h : ∀ j, g (n + j + 1) (braidPow incl n β j) = braidPow incl' n (g (n + 1) β) j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => exact (hi _ _).trans (congrArg _ ih)
  induction j with
  | zero => exact map_one _
  | succ j ih => exact (map_mul _ _ _).trans (congrArg₂ _ (h j) ((hs _ _).trans (congrArg _ ih)))

/-- Homomorphisms that are compatible with two maps of two towers of rings are compatible with the
element `a` placed on the first and on the last `n` strands. -/
theorem map_detElt_of_comm (hi : ∀ m x, g (m + 1) (incl m x) = incl' m (g m x))
    (hs : ∀ m x, g (m + 1) (sh m x) = sh' m (g m x)) (a : H n) :
    g (n + n) (detElt incl sh n a) = detElt incl' sh' n (g n a) := by
  have h1 : ∀ j, g (n + j) (inclPow incl n j a) = inclPow incl' n j (g n a) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => exact (hi _ _).trans (congrArg _ ih)
  have h2 : ∀ j, g (n + j) (shPow sh n j a) = shPow sh' n j (g n a) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => exact (hs _ _).trans (congrArg _ ih)
  exact (map_mul _ _ _).trans (congrArg₂ _ (h2 n) (h1 n))

end Elements

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {k' : Type w'} [Field k']
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear k' C'] [MonoidalCategory C']
  [MonoidalPreadditive C'] [MonoidalLinear k' C'] {X : C} {X' : C'} {n : ℕ}
  {H : ℕ → Type uH} [∀ m, Ring (H m)] [∀ m, Algebra k (H m)]
  {H' : ℕ → Type uH'} [∀ m, Ring (H' m)] [∀ m, Algebra k' (H' m)]

/-- **The `n`-th powers of the determinant scalars over two fields.** -/
theorem theta_pow_map_eq (f : k →+* k') {incl sh : ∀ m, H m → H (m + 1)}
    {incl' sh' : ∀ m, H' m → H' (m + 1)} {g : ∀ m, H m →+* H' m}
    (hg : ∀ m (r : k) x, g m (r • x) = f r • g m x)
    (hi : ∀ m x, g (m + 1) (incl m x) = incl' m (g m x))
    (hs : ∀ m x, g (m + 1) (sh m x) = sh' m (g m x))
    (π : ∀ m, H m →ₐ[k] End (lpow X m)) (π' : ∀ m, H' m →ₐ[k'] End (lpow X' m))
    (hker : ∀ x : H (n + n), π (n + n) x = 0 → π' (n + n) (g (n + n) x) = 0)
    (hincl : ∀ m (x : H m), π (m + 1) (incl m x) = π m x ▷ X)
    (hsh : ∀ m (x : H m), π (m + 1) (sh m x) = shiftL (π m x))
    (hincl' : ∀ m (x : H' m), π' (m + 1) (incl' m x) = π' m x ▷ X')
    (hsh' : ∀ m (x : H' m), π' (m + 1) (sh' m x) = shiftL (π' m x))
    {ν : 𝟙_ C ⟶ lpow X n} {ν' : lpow X n ⟶ 𝟙_ C} {μ : 𝟙_ C' ⟶ lpow X' n}
    {μ' : lpow X' n ⟶ 𝟙_ C'} (hμ : μ ≫ μ' = 𝟙 (𝟙_ C')) (h1 : 𝟙 (𝟙_ C') ≠ 0) {a : H n}
    (ha : ν' ≫ ν = π n a) (ha' : μ' ≫ μ = π' n (g n a)) {β : H (n + 1)} {θ : k} {θ' : k'}
    (hθ : shiftL (b := 0) (b' := n) ν ≫ π (n + 1) β = θ • ν ▷ X)
    (hθ' : shiftL (b := 0) (b' := n) μ ≫ π' (n + 1) (g (n + 1) β) = θ' • μ ▷ X') :
    f θ ^ n = θ' ^ n := by
  have e := map_thetaElt_mul_detElt hincl hsh ha hθ
  have e' := map_thetaElt_mul_detElt hincl' hsh' ha' hθ'
  have h0 : π (n + n) (thetaElt incl sh n β n * detElt incl sh n a -
      θ ^ n • detElt incl sh n a) = 0 := by
    rw [map_sub, map_smul, e, sub_self]
  have h0' := hker _ h0
  rw [map_sub, hg, map_mul, map_thetaElt_of_comm hi hs, map_detElt_of_comm hi hs, map_sub, map_smul,
    e', map_pow, ← sub_smul] at h0'
  by_contra hne
  have hc : θ' ^ n - f θ ^ n ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  exact map_detElt_ne_zero hincl' hsh' hμ ha' h1 ((smul_eq_zero.1 h0').resolve_left hc)

end KazhdanWenzl
