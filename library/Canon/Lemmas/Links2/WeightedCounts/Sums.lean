/-
Weighted counts of holomorphic disks and triangles as sums over the disks and triangles.
-/
import Canon.Published2.WeightedCounts

/-!
# Weighted counts as sums

The weight of a class is computed from its multiplicities.  When there are finitely many rigid
triangles, their weighted count is the sum of their weights; when finitely many classes contribute
to the differential over a polynomial ring, its coefficients are the weighted counts of disks for
the variables.

## Main results

* `Published2.WeightedCounts.discWeight_eq`, `Published2.WeightedCounts.triangleWeight_eq`: the
  weight of a class with known multiplicities.
* `Published2.WeightedCounts.triangleCount_eq_finsum`: the count as a sum over triangles.
* `Published2.WeightedCounts.map_triangleCount`: numbers of triangles read from the count.
* `Published2.WeightedCounts.minusDifferential_single_apply`: the coefficients of the differential.
-/

open scoped Manifold ContDiff
open HeegaardFloer FloerAnalysis

noncomputable section

namespace Published2.WeightedCounts

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d k : ℕ} {R : Type*}
  [CommSemiring R] {a b c : Fin d → Set S} {w : Fin k → S} {U : Fin k → R}
  {x y v : SymmetricProductSpace S d}

/-- The weight of a class of disks with the multiplicities `n`. -/
theorem discWeight_eq {φ : WhitneyClass (torus a) (torus b) x y} {n : Fin k → ℕ}
    (h : ∀ i m, IsClassMultiplicity a b (w i) φ m ↔ m = n i) :
    discWeight a b w U φ = ∏ i, U i ^ n i := by
  have hex : ∃ n : Fin k → ℕ, ∀ i m, IsClassMultiplicity a b (w i) φ m ↔ m = n i := ⟨n, h⟩
  rw [discWeight, dif_pos hex]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.cast_inj.1 ((h i _).1 ((hex.choose_spec i _).2 rfl))]

section Weights

variable {Tα Tβ Tγ : Set (SymmetricProductSpace S d)} {ψ : TriangleClass Tα Tβ Tγ x y v}

/-- A class of triangles has at most one exponent. -/
theorem isTriangleExponent_unique {n n' : Fin k →₀ ℕ} (h : IsTriangleExponent w ψ n)
    (h' : IsTriangleExponent w ψ n') : n = n' :=
  Finsupp.ext fun i => Nat.cast_inj.1 ((h' i _).1 ((h i _).2 rfl))

/-- The weight of a class of triangles with the exponent `n`. -/
theorem triangleWeight_eq {n : Fin k →₀ ℕ} (h : IsTriangleExponent w ψ n) :
    triangleWeight w U ψ = ∏ i, U i ^ n i := by
  have hex : ∃ n, IsTriangleExponent w ψ n := ⟨n, h⟩
  rw [triangleWeight, dif_pos hex, isTriangleExponent_unique hex.choose_spec h]

end Weights

section Triangles

variable [RiemannSurface S] [Nonempty S] [Algebra (ZMod 2) R]
  {J : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

variable (a b c x y v J) in
/-- The rigid triangles connecting `x`, `y`, `v`, each with its class. -/
abbrev RigidTriangle : Type _ :=
  {p : TriangleClass (torus a) (torus b) (torus c) x y v ×
      C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d) //
    (∀ μ, IsTriangleIndex a b c p.1 μ ↔ μ = 0) ∧ p.2 ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) J p.1}

omit [Algebra (ZMod 2) R] in
/-- A rigid triangle determines its class. -/
theorem rigidTriangle_injective :
    Function.Injective fun p : RigidTriangle a b c x y v J => p.1.2 := by
  rintro ⟨⟨ψ, u⟩, hψ, hu, e, h⟩ ⟨⟨ψ', u'⟩, hψ', hu', e', h'⟩ (rfl : u = u')
  exact Subtype.ext (Prod.ext (e.symm.trans e') rfl)

/-- There are finitely many rigid triangles with their classes when there are finitely many. -/
theorem finite_rigidTriangle
    (hfin : (rigidTriangles a b c (Fin.elim0 : Fin 0 → S) J x y v).Finite) :
    Finite (RigidTriangle a b c x y v J) :=
  hfin.to_subtype.of_injective
    (fun p => (⟨p.1.2, p.1.1, fun i => i.elim0, p.2.1, p.2.2⟩ :
      rigidTriangles a b c (Fin.elim0 : Fin 0 → S) J x y v)) fun _ _ h =>
        rigidTriangle_injective (congrArg Subtype.val h)

/-- When there are finitely many rigid triangles connecting `x`, `y`, `v`, their weighted count is
the sum of the weights of their classes. -/
theorem triangleCount_eq_finsum
    (hfin : (rigidTriangles a b c (Fin.elim0 : Fin 0 → S) J x y v).Finite) :
    triangleCount a b c w U J x y v =
      ∑ᶠ p : RigidTriangle a b c x y v J, triangleWeight w U p.1.1 := by
  classical
  have := finite_rigidTriangle hfin
  have := Fintype.ofFinite (RigidTriangle a b c x y v J)
  have hcard : ∀ ψ : TriangleClass (torus a) (torus b) (torus c) x y v,
      (∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0) →
      (triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ).ncard =
        (Finset.univ.filter fun p : RigidTriangle a b c x y v J => p.1.1 = ψ).card := by
    intro ψ hψ
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ rigidTriangle_injective]
    congr 1
    ext u
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun hu => ⟨⟨⟨ψ, u⟩, hψ, hu⟩, rfl, rfl⟩, fun ⟨p, hp, hu⟩ => hu ▸ hp ▸ p.2.2⟩
  rw [finsum_eq_sum_of_fintype, triangleCount, finsum_eq_sum_of_support_subset (s :=
    Finset.univ.image fun p : RigidTriangle a b c x y v J => p.1.1)]
  · rw [← Finset.sum_fiberwise_of_maps_to fun p _ => Finset.mem_image_of_mem
      (fun p : RigidTriangle a b c x y v J => p.1.1) (Finset.mem_univ p)]
    refine Finset.sum_congr rfl fun ψ hψ => ?_
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hψ
    rw [finsum_eq_if, if_pos p.2.1, hcard _ p.2.1, Finset.sum_congr rfl fun q hq => by
      rw [(Finset.mem_filter.1 hq).2], Finset.sum_const, Nat.cast_smul_eq_nsmul]
  · intro ψ hψ
    rw [Function.mem_support, finsum_eq_if] at hψ
    by_cases h : ∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0
    · rw [if_pos h, hcard ψ h] at hψ
      have hne : (Finset.univ.filter fun p : RigidTriangle a b c x y v J => p.1.1 = ψ).Nonempty := by
        rw [← Finset.card_pos]
        refine Nat.pos_of_ne_zero fun h0 => hψ ?_
        rw [h0, Nat.cast_zero, zero_smul]
      obtain ⟨p, hp⟩ := hne
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨p, Finset.mem_univ p, (Finset.mem_filter.1 hp).2⟩)
    · exact absurd (if_neg h) hψ

/-- When an additive map takes the weights to zero and one, it takes the weighted count to the
number modulo two of the rigid triangles in the classes whose weight goes to one. -/
theorem map_triangleCount
    (hfin : (rigidTriangles a b c (Fin.elim0 : Fin 0 → S) J x y v).Finite) (g : R →+ ZMod 2)
    {Q : TriangleClass (torus a) (torus b) (torus c) x y v → Prop} [DecidablePred Q]
    (hg : ∀ ψ, g (triangleWeight w U ψ) = if Q ψ then 1 else 0) :
    g (triangleCount a b c w U J x y v) =
      {u | ∃ ψ, Q ψ ∧ (∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0) ∧
        u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ}.ncard := by
  have := finite_rigidTriangle hfin
  have := Fintype.ofFinite (RigidTriangle a b c x y v J)
  rw [triangleCount_eq_finsum hfin, finsum_eq_sum_of_fintype, map_sum]
  simp only [hg]
  rw [Finset.sum_boole, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _
    rigidTriangle_injective]
  congr 2
  ext u
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨p, hp, hu⟩ => ⟨p.1.1, hp, p.2.1, hu ▸ p.2.2⟩,
    fun ⟨ψ, hQ, hψ, hu⟩ => ⟨⟨⟨ψ, u⟩, hψ, hu⟩, hQ, rfl⟩⟩

end Triangles

/-- A sum of monomials, sorted by exponents, as a sum over the terms. -/
theorem finsum_monomial_finsum {Φ : Type*} {I : Φ → Prop} {E : Φ → (Fin k →₀ ℕ) → Prop}
    [∀ φ n, Decidable (I φ ∧ E φ n)] {m : Φ → ZMod 2}
    {W : Φ → MvPolynomial (Fin k) (ZMod 2)} (hfin : {φ | I φ ∧ m φ ≠ 0}.Finite)
    (hW : ∀ φ n, E φ n → W φ = MvPolynomial.monomial n 1) (hW' : ∀ φ, (∀ n, ¬ E φ n) → W φ = 0) :
    ∑ᶠ n, MvPolynomial.monomial n (∑ᶠ φ, if I φ ∧ E φ n then m φ else 0) =
      ∑ᶠ (φ) (_ : I φ), m φ • W φ := by
  classical
  have hE : ∀ φ n n', E φ n → E φ n' → n = n' := fun φ n n' h h' =>
    MvPolynomial.monomial_left_injective (one_ne_zero (α := ZMod 2))
      ((hW φ n h).symm.trans (hW φ n' h'))
  have hsum : ∀ n, ∑ᶠ φ, (if I φ ∧ E φ n then m φ else 0) =
      ∑ φ ∈ hfin.toFinset, if I φ ∧ E φ n then m φ else 0 := by
    refine fun n => finsum_eq_sum_of_support_subset _ fun φ hφ => ?_
    rw [Function.mem_support] at hφ
    rw [Set.Finite.coe_toFinset]
    by_cases h : I φ ∧ E φ n
    · exact ⟨h.1, by rwa [if_pos h] at hφ⟩
    · exact absurd (if_neg h) hφ
  simp only [hsum, map_sum]
  rw [finsum_sum_comm, finsum_eq_sum_of_support_subset (s := hfin.toFinset)]
  · refine Finset.sum_congr rfl fun φ hφ => ?_
    have hI := (hfin.mem_toFinset.1 hφ).1
    rw [finsum_eq_if, if_pos hI]
    by_cases hex : ∃ n, E φ n
    · obtain ⟨n, hn⟩ := hex
      rw [hW φ n hn, finsum_eq_single _ n fun n' hn' => ?_, if_pos ⟨hI, hn⟩,
        MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [if_neg fun h => hn' (hE φ n' n h.2 hn), map_zero]
    · rw [hW' φ fun n h => hex ⟨n, h⟩, smul_zero]
      exact finsum_eq_zero_of_forall_eq_zero fun n => by
        rw [if_neg fun h => hex ⟨n, h.2⟩, map_zero]
  · intro φ hφ
    rw [Function.mem_support, finsum_eq_if] at hφ
    rw [Set.Finite.coe_toFinset]
    by_cases h : I φ
    · exact ⟨h, fun h0 => hφ (by rw [if_pos h, h0, zero_smul])⟩
    · exact absurd (if_neg h) hφ
  · refine fun φ _ => Set.Subsingleton.finite fun n hn n' hn' => ?_
    have key : ∀ n, n ∈ (Function.support fun n => MvPolynomial.monomial n
        (if I φ ∧ E φ n then m φ else 0)) → E φ n := fun n hn => by
      by_contra h
      exact hn ((congrArg _ (if_neg fun h' => h h'.2)).trans (map_zero _))
    exact hE φ n n' (key n hn) (key n' hn')

section Model

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (q : (Fin d → S) → X)
  (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

open Classical in
/-- The coefficients of the differential in a model of the symmetric product, as a sum over the
classes of disks, when finitely many of them contribute. -/
theorem minusDifferential_model_single_apply [Finite ↥(torus.model q a ∩ torus.model q b)]
    (x y : ↥(torus.model q a ∩ torus.model q b))
    (hfin : {φ : WhitneyClass (torus.model q a) (torus.model q b) x.1 y.1 |
      (∀ μ, HasClassMaslovIndex q a b φ μ ↔ μ = 1) ∧ ((unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J
        (torus.model q a) (torus.model q b) x.1 y.1 φ).ncard : ZMod 2) ≠ 0}.Finite) :
    minusDifferential.model q a b w J (Finsupp.single x 1) y =
      ∑ᶠ (φ : WhitneyClass (torus.model q a) (torus.model q b) x.1 y.1)
        (_ : ∀ μ, HasClassMaslovIndex q a b φ μ ↔ μ = 1),
        ((unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b) x.1 y.1
          φ).ncard : ZMod 2) •
          if h : ∃ n : Fin k → ℕ, ∀ i m, HasClassMultiplicity q a b (w i) φ m ↔ m = n i then
            ∏ i, (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2)) ^ h.choose i
          else 0 := by
  have := Fintype.ofFinite ↥(torus.model q a ∩ torus.model q b)
  rw [minusDifferential.model, Finsupp.linearCombination_single, one_smul,
    finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply,
    Finset.sum_eq_single y (fun y' _ h => Finsupp.single_eq_of_ne' h)
      (fun h => absurd (Finset.mem_univ y) h), Finsupp.single_eq_same]
  refine (finsum_congr fun n => congrArg _ ?_).trans (finsum_monomial_finsum
    (E := fun φ n => ∀ i m, HasClassMultiplicity q a b (w i) φ m ↔ m = n i) hfin ?_ ?_)
  · refine finsum_congr fun φ => ?_
    congr 1
    exact propext ⟨fun h => ⟨fun μ => ⟨h.2.1 μ, fun e => e ▸ h.1⟩, h.2.2⟩,
      fun h => ⟨(h.1 1).2 rfl, fun μ => (h.1 μ).1, h.2⟩⟩
  · intro φ n hn
    have hex : ∃ n : Fin k → ℕ, ∀ i m, HasClassMultiplicity q a b (w i) φ m ↔ m = n i := ⟨n, hn⟩
    rw [dif_pos hex, MvPolynomial.monomial_eq, map_one, one_mul,
      Finsupp.prod_fintype _ _ fun i => pow_zero _]
    exact Finset.prod_congr rfl fun i _ => by
      rw [Nat.cast_inj.1 ((hn i _).1 ((hex.choose_spec i _).2 rfl))]
  · exact fun φ h => dif_neg fun ⟨n, hn⟩ => h (Finsupp.equivFunOnFinite.symm n) hn

end Model

/-- The coefficients of the differential over the polynomial ring are the weighted counts of disks
for the variables, when finitely many classes contribute. -/
theorem minusDifferential_single_apply [RiemannSurface S] [Nonempty S]
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    [Finite ↥(torus a ∩ torus b)] (x y : ↥(torus a ∩ torus b))
    (hfin : {φ : WhitneyClass (torus a) (torus b) x.1 y.1 |
      (∀ μ, IsMaslovIndex a b φ μ ↔ μ = 1) ∧ ((unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus a)
        (torus b) x.1 y.1 φ).ncard : ZMod 2) ≠ 0}.Finite) :
    minusDifferential a b w J (Finsupp.single x 1) y =
      discCount a b w (MvPolynomial.X : Fin k → MvPolynomial (Fin k) (ZMod 2)) J x y :=
  have : Finite ↥(torus.model SymmetricProductSpace.mk a ∩ torus.model SymmetricProductSpace.mk b) :=
    inferInstanceAs (Finite ↥(torus a ∩ torus b))
  minusDifferential_model_single_apply SymmetricProductSpace.mk J x y hfin

end Published2.WeightedCounts
