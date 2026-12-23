import Canon.Lemmas.LanglandsSpectral.HK.SquareRootHom
import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# A finite algebra with a square root of a line

Let `s i` be elements of an invertible module with forms `l i` such that `∑ l i (s i) = 1`.  The
values `b r i j = l r (δ i * δ j)` of chosen square roots `δ i` of the `s i` satisfy equations
that define a finite algebra, over which they give a square root, and which has a point over
every algebraically closed field.

## Main results

* `LanglandsSpectral.exists_finite_squareRootPoint`
-/

universe u

open CategoryTheory TensorProduct DerivedGeometry LanglandsStatement MvPolynomial

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} (L : StackLine X)

/-- A table of scalars with the properties of the products of square roots of generators gives a
square root of a line. -/
theorem exists_squareRootPoint_of_table {w : X.obj} {n : ℕ} (S : Fin n → L.module w)
    (Λ : Fin n → Module.Dual (X.p.obj w) (L.module w)) (h₁ : ∑ i, Λ i (S i) = 1)
    (b : Fin n → Fin n → Fin n → X.p.obj w)
    (hb₁ : ∀ r i j, b r i j = ∑ s, Λ r (S s) * b s i j) (hb₂ : ∀ r i j, b r i j = b r j i)
    (hb₃ : ∀ r i, b r i i = Λ r (S i))
    (hb₄ : ∀ r t i j p q, b r i j * b t p q = b r i p * b t j q) :
    ∃ Q : SquareRootPoint L, Q.point = w := by
  let a : Fin n → Fin n → L.module w := fun i j => ∑ r, b r i j • S r
  have hΛa : ∀ r i j, Λ r (a i j) = b r i j := fun r i j => by
    simp [a, hb₁ r i j, mul_comm]
  have hext : ∀ x y : L.module w, (∀ r, Λ r x = Λ r y) → x = y := fun x y h => by
    rw [← sum_apply_smul_eq h₁ x, ← sum_apply_smul_eq h₁ y]
    simp [h]
  have ha : ∀ i, a i i = S i := fun i => hext _ _ fun r => (hΛa r i i).trans (hb₃ r i)
  let e : Fin n → Fin n → L.module w := fun j i => a i j
  let P : Submodule (X.p.obj w) (Fin n → L.module w) := Submodule.span _ (Set.range e)
  let c : Fin n → Module.Dual (X.p.obj w) P := fun i =>
    Λ i ∘ₗ LinearMap.proj i ∘ₗ P.subtype
  let ε : Fin n → P := fun j => ⟨e j, Submodule.subset_span ⟨j, rfl⟩⟩
  have hspan : ∀ m : P, ∃ α : Fin n → X.p.obj w, ∑ j, α j • ε j = m := fun m => by
    obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 m.2
    exact ⟨α, Subtype.ext (by simpa [ε] using hα)⟩
  have hc : ∀ i j, c i (ε j) = b i i j := fun i j => hΛa i i j
  have hcoord : ∀ m : P, ∑ i, c i m • ε i = m := by
    have hgen : ∀ j, ∑ i, c i (ε j) • ε i = ε j := fun j => by
      refine Subtype.ext (funext fun p => hext _ _ fun r => ?_)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, map_sum,
        map_smul, smul_eq_mul, hc]
      change ∑ i, b i i j * Λ r (a p i) = Λ r (a p j)
      simp only [hΛa]
      have h : ∀ i, b i i j * b r p i = b i i i * b r p j := fun i => by
        rw [mul_comm, hb₂ i i j, hb₄, mul_comm]
      simp only [h, ← Finset.sum_mul, hb₃, h₁, one_mul]
    intro m
    obtain ⟨α, rfl⟩ := hspan m
    simp only [map_sum, map_smul, Finset.sum_smul, smul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, hgen]
  have hswap : ∀ i (m m' : P), c i m • m' = c i m' • m := by
    have hgen : ∀ i j l, c i (ε j) • ε l = c i (ε l) • ε j := fun i j l => by
      refine Subtype.ext (funext fun p => hext _ _ fun r => ?_)
      simp only [hc, Submodule.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul]
      change b i i j * Λ r (a p l) = b i i l * Λ r (a p j)
      rw [hΛa, hΛa, mul_comm, hb₂ i i j, hb₄, hb₂ i l i, mul_comm]
    intro i m m'
    obtain ⟨α, rfl⟩ := hspan m
    obtain ⟨β, rfl⟩ := hspan m'
    simp only [map_sum, map_smul, Finset.smul_sum, Finset.sum_smul, smul_eq_mul, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [smul_comm (c i (ε j)) (β l), hgen, smul_comm (α j) (β l), smul_comm (α j) (c i (ε l))]
  let sq : P →ₗ[X.p.obj w] P →ₗ[X.p.obj w] L.module w :=
    ∑ i, (c i).smulRight (LinearMap.proj i ∘ₗ P.subtype)
  have hsq : ∀ j l, sq (ε j) (ε l) = a l j := fun j l => hext _ _ fun r => by
    simp only [sq, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
      LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul, hc]
    change ∑ i, b i i j * Λ r (a i l) = Λ r (a l j)
    simp only [hΛa]
    have h : ∀ i, b i i j * b r i l = b i i i * b r l j := fun i => by
      rw [mul_comm, hb₂ r i l, hb₂ i i j, hb₄, mul_comm]
    simp only [h, ← Finset.sum_mul, hb₃, h₁, one_mul]
  have hinv : Module.Invertible (X.p.obj w) P := invertible_of_coordinates ε c
    (by simp only [hc, hb₃, h₁]) hcoord hswap
  refine ⟨⟨w, ModuleCat.of _ P, hinv, sq, fun y => ?_⟩, rfl⟩
  refine ⟨∑ i, Λ i y • (ε i ⊗ₜ ε i), ?_⟩
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (sum_apply_smul_eq h₁ y)
  rw [map_smul, lift.tmul, hsq, ha]

/-- **A finite algebra with a square root.**  Every point has a square root of the line over a
finite algebra to which every map to an algebraically closed field extends. -/
theorem exists_finite_squareRootPoint (v : X.obj) :
    ∃ (Q : SquareRootPoint L) (m : v ⟶ Q.point), (X.p.map m).hom.toRingHom.Finite ∧
      ∀ (K : CommAlgCat.{u} k), IsField K → (∀ x : K, ∃ y, y * y = x) → ∀ φ : X.p.obj v ⟶ K,
        ∃ r : X.p.obj Q.point ⟶ K, X.p.map m ≫ r = φ := by
  classical
  obtain ⟨n, s, l, hl⟩ :=
    exists_invertible_coordinates (R := X.p.obj v) (M := L.module v)
  let A := MvPolynomial (Fin n × Fin n × Fin n) (X.p.obj v)
  let x : Fin n → Fin n → Fin n → A := fun r i j => MvPolynomial.X (r, i, j)
  let T : Set A :=
    Set.range (fun q : Fin n × Fin n × Fin n =>
      x q.1 q.2.1 q.2.2 - ∑ t, C (l q.1 (s t)) * x t q.2.1 q.2.2) ∪
    Set.range (fun q : Fin n × Fin n × Fin n => x q.1 q.2.1 q.2.2 - x q.1 q.2.2 q.2.1) ∪
    Set.range (fun q : Fin n × Fin n => x q.1 q.2 q.2 - C (l q.1 (s q.2))) ∪
    Set.range (fun q : (Fin n × Fin n) × Fin n × Fin n × Fin n × Fin n =>
      x q.1.1 q.2.1 q.2.2.1 * x q.1.2 q.2.2.2.1 q.2.2.2.2 -
        x q.1.1 q.2.1 q.2.2.2.1 * x q.1.2 q.2.2.1 q.2.2.2.2)
  let B := A ⧸ Ideal.span T
  let β : Fin n → Fin n → Fin n → B := fun r i j => Ideal.Quotient.mk _ (x r i j)
  have hT : ∀ p ∈ T, Ideal.Quotient.mk (Ideal.span T) p = 0 := fun p hp =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hp)
  have e₁ : ∀ r i j, β r i j = ∑ t, algebraMap (X.p.obj v) B (l r (s t)) * β t i j :=
    fun r i j => by
    have h := hT _ (Or.inl (Or.inl (Or.inl ⟨(r, i, j), rfl⟩)))
    rw [map_sub, sub_eq_zero, map_sum] at h
    simp only [map_mul] at h
    exact h
  have e₂ : ∀ r i j, β r i j = β r j i := fun r i j => by
    have h := hT _ (Or.inl (Or.inl (Or.inr ⟨(r, i, j), rfl⟩)))
    rw [map_sub, sub_eq_zero] at h
    exact h
  have e₃ : ∀ r i, β r i i = algebraMap (X.p.obj v) B (l r (s i)) := fun r i => by
    have h := hT _ (Or.inl (Or.inr ⟨(r, i), rfl⟩))
    rw [map_sub, sub_eq_zero] at h
    exact h
  have e₄ : ∀ r t i j p q, β r i j * β t p q = β r i p * β t j q := fun r t i j p q => by
    have h := hT _ (Or.inr ⟨((r, t), i, j, p, q), rfl⟩)
    rw [map_sub, sub_eq_zero, map_mul, map_mul] at h
    exact h
  have : Module.Finite (X.p.obj v) B := by
    refine ⟨?_⟩
    have hgen : Algebra.adjoin (X.p.obj v) (Set.range fun q : Fin n × Fin n × Fin n =>
        β q.1 q.2.1 q.2.2) = ⊤ := by
      refine top_unique fun y _ => ?_
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      induction p using MvPolynomial.induction_on with
      | C a => exact Subalgebra.algebraMap_mem _ a
      | add p q hp hq => rw [map_add]; exact add_mem (hp trivial) (hq trivial)
      | mul_X p q hp =>
        rw [map_mul]
        exact mul_mem (hp trivial) (Algebra.subset_adjoin ⟨q, rfl⟩)
    rw [← Algebra.top_toSubmodule, ← hgen]
    refine fg_adjoin_of_finite (Set.finite_range _) ?_
    rintro _ ⟨⟨r, i, j⟩, rfl⟩
    refine IsIntegral.of_pow (two_pos) ?_
    rw [pow_two, e₄, e₃, e₃, ← map_mul]
    exact isIntegral_algebraMap
  obtain ⟨w, m, e, hm⟩ := X.exists_lift_iso v
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj v) B) :
      X.p.obj v ⟶ CommAlgCat.of k B)
  have hσ : ∀ a, (X.p.map m).hom a = e.hom.hom (algebraMap (X.p.obj v) B a) := fun a => by
    rw [hm]; rfl
  obtain ⟨Λ, hΛ, h1, -⟩ := exists_coordinates_extension (σ := (X.p.map m).hom.toRingHom)
    (L.map m) (L.map_smul m) (L.span_range_map m) hl
  obtain ⟨Q, hQ⟩ := exists_squareRootPoint_of_table L (fun i => L.map m (s i)) Λ h1
    (fun r i j => e.hom.hom (β r i j))
    (fun r i j => by
      conv_lhs => rw [e₁, map_sum]
      exact Finset.sum_congr rfl fun t _ => (map_mul _ _ _).trans
        (congrArg (· * _) ((hσ _).symm.trans (hΛ r (s t)).symm)))
    (fun r i j => congrArg _ (e₂ r i j))
    (fun r i => (congrArg _ (e₃ r i)).trans ((hσ _).symm.trans (hΛ r (s i)).symm))
    (fun r t i j p q => (map_mul _ _ _).symm.trans
      ((congrArg _ (e₄ r t i j p q)).trans (map_mul _ _ _)))
  subst hQ
  refine ⟨Q, m, ?_, fun K hK hsqrt φ => ?_⟩
  · rw [hm]
    exact RingHom.Finite.comp (RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso e.hom).2) (RingHom.finite_algebraMap.2 ‹_›)
  let := hK.toField
  have hone : ∑ i, φ.hom (l i (s i)) = 1 := by rw [← map_sum, hl, map_one]
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hone ▸ one_ne_zero)
  let g : Fin n → K := fun r => φ.hom (l r (s i₀))
  choose d hd using fun i => hsqrt (φ.hom (l i₀ (s i)) / φ.hom (l i₀ (s i₀)))
  have hfac : ∀ r i, φ.hom (l r (s i)) = d i * d i * g r := fun r i => by
    rw [hd, div_mul_eq_mul_div, eq_div_iff hi₀, ← map_mul, ← map_mul]
    congr 1
    have h := congrArg (l r) (Module.Invertible.apply_smul_eq_swap (l i₀) (s i₀) (s i))
    rwa [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm] at h
  let _ : Algebra (X.p.obj v) K := φ.hom.toRingHom.toAlgebra
  let val : Fin n × Fin n × Fin n → K := fun q => d q.2.1 * d q.2.2 * g q.1
  have hX : ∀ r i j, eval₂Hom φ.hom.toRingHom val (x r i j) = d i * d j * g r :=
    fun r i j => eval₂_X _ _ _
  have hC : ∀ a, eval₂Hom φ.hom.toRingHom val (C a) = φ.hom a := fun a => eval₂_C _ _ a
  have hker : Ideal.span T ≤ RingHom.ker (eval₂Hom φ.hom.toRingHom val) := by
    rw [Ideal.span_le]
    rintro p (((⟨⟨r, i, j⟩, rfl⟩ | ⟨⟨r, i, j⟩, rfl⟩) | ⟨⟨r, i⟩, rfl⟩) |
      ⟨⟨⟨r, t⟩, i, j, a, b⟩, rfl⟩) <;>
      simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_sum, map_mul, hX, hC,
        sub_eq_zero]
    · have hg : ∑ t, φ.hom (l r (s t)) * g t = g r := by
        simp only [g, ← map_mul, ← map_sum]
        congr 1
        conv_rhs => rw [← sum_apply_smul_eq hl (s i₀), map_sum]
        exact Finset.sum_congr rfl fun t _ => by rw [map_smul, smul_eq_mul, mul_comm]
      conv_lhs => rw [← hg, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by
        change d i * d j * (φ.hom (l r (s t)) * g t) = φ.hom (l r (s t)) * (d i * d j * g t)
        ring
    · ring
    · exact (hfac r i).symm
    · ring
  let π : B →ₐ[X.p.obj v] K :=
    { Ideal.Quotient.lift _ (eval₂Hom φ.hom.toRingHom val) fun p hp => hker hp with
      commutes' := fun a => eval₂_C _ _ a }
  have : IsScalarTower k (X.p.obj v) K := .of_algebraMap_eq fun c => (φ.hom.commutes c).symm
  refine ⟨e.inv ≫ CommAlgCat.ofHom (π.restrictScalars k), ?_⟩
  rw [hm, Category.assoc, Iso.hom_inv_id_assoc]
  ext a
  exact π.commutes a

end LanglandsSpectral
