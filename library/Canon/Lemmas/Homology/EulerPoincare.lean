import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Ring.NegOnePow

/-!
# The Euler–Poincaré principle for subquotient homology

Let `d` be an endomorphism of a module `C` over a Noetherian ring with the rank–nullity property,
such as a division ring or a Noetherian commutative domain, and let `P i` (`i : ℤ`) be finitely
generated submodules with `d (P i) ≤ P (i + 1)` and `d ∘ d = 0` on every `P i`.  The homology in
degree `i` is the subquotient

`H i = (ker d ⊓ P i) ⧸ (d (P (i - 1)) ∩ (ker d ⊓ P i))`.

This file proves `rank H i = rank P i - rank d (P i) - rank d (P (i - 1))` and deduces that the
alternating sum of the `rank H i` equals the alternating sum of the `rank P i` as soon as only
finitely many `P i` are nonzero.

## Main results

* `EulerPoincare.finrank_subquotient`: the rank of one subquotient.
* `EulerPoincare.finsum_negOnePow_finrank_subquotient`: the Euler–Poincaré principle, for pieces
  with a second index `j` that `d` preserves and arbitrary weights `c j`.
* `EulerPoincare.finsum_negOnePow_finrank_subquotient_of_generators` and
  `EulerPoincare.finsum_negOnePow_finrank_subquotient_shift`: the case of functions on a finite
  set of bigraded generators, where the alternating sum becomes a signed count of generators.
* `EulerPoincare.subsingleton_subquotient_of_generators`, `EulerPoincare.finite_subquotient`:
  vanishing and finiteness of the subquotients in that case.
-/

namespace EulerPoincare

open Module

universe u v

variable {F : Type u} [Ring F] {C : Type v} [AddCommGroup C] [Module F C]

/-- The cycles of `P`: the vectors of `P` killed by `d`. -/
abbrev cycles (d : C →ₗ[F] C) (P : Submodule F C) : Submodule F C :=
  LinearMap.ker d ⊓ P

/-- The boundaries coming from `P'`, as a submodule of the cycles of `P`. -/
abbrev boundaries (d : C →ₗ[F] C) (P P' : Submodule F C) : Submodule F (cycles d P) :=
  (Submodule.map d P').comap (cycles d P).subtype

section RankNullity

variable [HasRankNullity.{v} F] [StrongRankCondition F]

/-- Rank–nullity for the restriction of `d` to a finitely generated submodule `P`. -/
theorem finrank_cycles_add_finrank_map (d : C →ₗ[F] C) (P : Submodule F C)
    [Module.Finite F P] :
    finrank F (cycles d P) + finrank F (Submodule.map d P) = finrank F P := by
  have h := Submodule.finrank_quotient_add_finrank (LinearMap.ker (d.domRestrict P))
  rw [(d.domRestrict P).quotKerEquivRange.finrank_eq] at h
  have hr : LinearMap.range (d.domRestrict P) = Submodule.map d P := by
    ext y
    simp [LinearMap.domRestrict, Submodule.mem_map]
  have hk : finrank F (LinearMap.ker (d.domRestrict P)) = finrank F (cycles d P) := by
    have e : (LinearMap.ker (d.domRestrict P)) ≃ₗ[F] (cycles d P) :=
      { toFun := fun x => ⟨(x.1 : C), ⟨by simpa [LinearMap.domRestrict] using x.2, x.1.2⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨⟨y.1, y.2.2⟩, by
          have := y.2.1
          simpa [LinearMap.domRestrict] using this⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  rw [hr, hk] at h
  omega

variable [IsNoetherianRing F]

/-- The rank of the subquotient `(ker d ⊓ P) ⧸ d P'`, when `d ∘ d` vanishes on `P'` and
`d` maps `P'` into `P`: it is `rank P - rank d P - rank d P'`. -/
theorem finrank_subquotient (d : C →ₗ[F] C) (P P' : Submodule F C) [Module.Finite F P]
    (hdd : ∀ x ∈ P', d (d x) = 0) (hP : ∀ x ∈ P', d x ∈ P) :
    (finrank F (cycles d P ⧸ boundaries d P P') : ℤ) =
      finrank F P - finrank F (Submodule.map d P) - finrank F (Submodule.map d P') := by
  have hle : Submodule.map d P' ≤ cycles d P := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hdd x hx, hP x hx⟩
  have hN : IsNoetherian F P := isNoetherian_of_isNoetherianRing_of_finite F P
  have : IsNoetherian F (cycles d P) := isNoetherian_of_le (inf_le_right : cycles d P ≤ P)
  have h1 := Submodule.finrank_quotient_add_finrank (boundaries d P P')
  have h2 : finrank F (boundaries d P P') = finrank F (Submodule.map d P') :=
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have h3 := finrank_cycles_add_finrank_map d P
  omega

omit [IsNoetherianRing F] in
/-- The image of a finitely generated submodule has at most its rank. -/
theorem finrank_map_le (d : C →ₗ[F] C) (P : Submodule F C) [Module.Finite F P] :
    finrank F (Submodule.map d P) ≤ finrank F P := by
  have := finrank_cycles_add_finrank_map d P
  omega

/-- **Euler–Poincaré principle**, weighted form.  Let `P i j` (`i : ℤ`, `j : ι`) be
finitely generated submodules of `C`, almost all zero, with `d (P i j) ≤ P (i + 1) j` and
`d ∘ d = 0` on each of them.  Then for any weights `c j` in an abelian group, the sum of
`(-1) ^ i • dim H i j • c j` over all `(i, j)`, where `H i j` is the subquotient
`(ker d ⊓ P i j) ⧸ d (P (i - 1) j)`, equals the sum of `(-1) ^ i • dim P i j • c j`. -/
theorem finsum_negOnePow_finrank_subquotient {ι A : Type*} [AddCommGroup A] (d : C →ₗ[F] C)
    (P : ℤ → ι → Submodule F C) [∀ i j, Module.Finite F (P i j)]
    (hdd : ∀ i j, ∀ x ∈ P i j, d (d x) = 0) (hP : ∀ i j, ∀ x ∈ P i j, d x ∈ P (i + 1) j)
    (hfin : (Function.support fun p : ℤ × ι => finrank F (P p.1 p.2)).Finite) (c : ι → A) :
    ∑ᶠ p : ℤ × ι, ((p.1.negOnePow : ℤ) *
        (finrank F (cycles d (P p.1 p.2) ⧸ boundaries d (P p.1 p.2) (P (p.1 - 1) p.2)) : ℤ)) •
          c p.2 =
      ∑ᶠ p : ℤ × ι, ((p.1.negOnePow : ℤ) * (finrank F (P p.1 p.2) : ℤ)) • c p.2 := by
  let sh : ℤ × ι ≃ ℤ × ι :=
    { toFun := fun p => (p.1 - 1, p.2)
      invFun := fun p => (p.1 + 1, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  set g : ℤ × ι → A := fun p => ((p.1.negOnePow : ℤ) * (finrank F (P p.1 p.2) : ℤ)) • c p.2
    with hg
  set u : ℤ × ι → A :=
    fun p => ((p.1.negOnePow : ℤ) * (finrank F (Submodule.map d (P p.1 p.2)) : ℤ)) • c p.2
    with hu
  have hgfin : (Function.support g).Finite := by
    refine hfin.subset fun p hp => ?_
    simp only [Function.mem_support, ne_eq] at hp ⊢
    intro h0
    exact hp (by simp [hg, h0])
  have hufin : (Function.support u).Finite := by
    refine hfin.subset fun p hp => ?_
    simp only [Function.mem_support, ne_eq] at hp ⊢
    intro h0
    have hle := finrank_map_le d (P p.1 p.2)
    have : finrank F (Submodule.map d (P p.1 p.2)) = 0 := by omega
    exact hp (by simp [hu, this])
  have hushfin : (Function.support (u ∘ sh)).Finite := by
    have : Function.support (u ∘ sh) = sh ⁻¹' Function.support u := rfl
    rw [this]
    exact hufin.preimage sh.injective.injOn
  have key : ∀ p : ℤ × ι,
      ((p.1.negOnePow : ℤ) *
        (finrank F (cycles d (P p.1 p.2) ⧸ boundaries d (P p.1 p.2) (P (p.1 - 1) p.2)) : ℤ)) •
          c p.2 = g p - u p + (u ∘ sh) p := by
    rintro ⟨i, j⟩
    have h := finrank_subquotient d (P i j) (P (i - 1) j) (hdd (i - 1) j)
      (fun x hx => by simpa using hP (i - 1) j x hx)
    have hs : (u ∘ sh) (i, j) =
        (((i - 1).negOnePow : ℤ) * (finrank F (Submodule.map d (P (i - 1) j)) : ℤ)) • c j := rfl
    rw [hs]
    simp only [hg, hu]
    rw [h, Int.negOnePow_sub, Int.negOnePow_one, ← sub_smul, ← add_smul]
    congr 1
    simp only [Units.val_neg, mul_neg, mul_one, neg_mul]
    ring
  have hgufin : (Function.support fun p => g p - u p).Finite :=
    (hgfin.union hufin).subset (Function.support_sub g u)
  rw [finsum_congr key, finsum_add_distrib hgufin hushfin, finsum_sub_distrib hgfin hufin]
  have hcomp : ∑ᶠ p, (u ∘ sh) p = ∑ᶠ p, u p := finsum_comp_equiv sh
  rw [hcomp]
  abel

end RankNullity

/-! ### Free modules on graded generators -/

section Free

variable {K : Type*} [Field K] {X : Type*}

/-- A submodule of `X → K` consisting of the functions that vanish outside a set of generators
has dimension the number of these generators. -/
theorem finrank_of_mem_iff_supported [Finite X] (S : Submodule K (X → K)) (p : X → Prop)
    (hS : ∀ f : X → K, f ∈ S ↔ ∀ x, f x ≠ 0 → p x) :
    finrank K S = Nat.card {x // p x} := by
  classical
  have := Fintype.ofFinite X
  let e : S ≃ₗ[K] ({x // p x} → K) :=
    { toFun := fun f x => (f : X → K) x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g => ⟨fun x => if h : p x then g ⟨x, h⟩ else 0, by
        rw [hS]
        intro x hx
        by_contra hpx
        simp [hpx] at hx⟩
      left_inv := fun f => by
        ext x
        by_cases hpx : p x
        · simp [hpx]
        · have : (f : X → K) x = 0 := by
            by_contra h0
            exact hpx ((hS f).1 f.2 x h0)
          simp [hpx, this]
      right_inv := fun g => by
        ext x
        simp [x.2] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

/-- A submodule of `X → K`, for `X` finite, is finite-dimensional. -/
theorem finiteDimensional_submodule_fun [Finite X] (S : Submodule K (X → K)) :
    FiniteDimensional K S := by
  have := Fintype.ofFinite X
  infer_instance

/-- Counting generators by degree: the sum over all degrees `b` of the number of generators of
degree `b` times a weight `w b` is the sum of the weights of the degrees of all generators. -/
theorem finsum_card_fiber_smul {B A : Type*} [AddCommMonoid A] [Fintype X] (deg : X → B)
    (w : B → A) :
    ∑ᶠ b : B, Nat.card {x // deg x = b} • w b = ∑ x : X, w (deg x) := by
  classical
  have hsupp : (Function.support fun b : B => Nat.card {x // deg x = b} • w b) ⊆
      ((Finset.univ.image deg : Finset B) : Set B) := by
    intro b hb
    simp only [Function.mem_support, ne_eq] at hb
    by_contra hne
    apply hb
    have hempty : IsEmpty {x // deg x = b} :=
      ⟨fun x => hne (by simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_range]; exact ⟨x.1, x.2⟩)⟩
    simp
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_comp w deg]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **Euler–Poincaré principle for graded generators.**  Let `d` be an endomorphism of the space
of functions on a finite set `X` of generators, each generator having a bidegree
`deg x = (i, j)`, and let `P i j` be the functions supported on generators of bidegree `(i, j)`.
If `d` raises the first degree by one, keeps the second, and squares to zero, then the sum over
all bidegrees of `(-1) ^ i • dim H i j • c j` equals the sum over all generators `x` of
`(-1) ^ i • c j`, `(i, j)` being the bidegree of `x`. -/
theorem finsum_negOnePow_finrank_subquotient_of_generators {ι A : Type*} [AddCommGroup A]
    [Fintype X] (d : (X → K) →ₗ[K] (X → K)) (deg : X → ℤ × ι)
    (P : ℤ → ι → Submodule K (X → K))
    (hmem : ∀ i j, ∀ f : X → K, f ∈ P i j ↔ ∀ x, f x ≠ 0 → deg x = (i, j))
    (hdd : ∀ f, d (d f) = 0) (hP : ∀ i j, ∀ f ∈ P i j, d f ∈ P (i + 1) j) (c : ι → A) :
    ∑ᶠ p : ℤ × ι, ((p.1.negOnePow : ℤ) *
        (finrank K (cycles d (P p.1 p.2) ⧸ boundaries d (P p.1 p.2) (P (p.1 - 1) p.2)) : ℤ)) •
          c p.2 =
      ∑ x : X, ((deg x).1.negOnePow : ℤ) • c (deg x).2 := by
  have hfd : ∀ i j, FiniteDimensional K (P i j) := fun i j => finiteDimensional_submodule_fun _
  have hrank : ∀ p : ℤ × ι, finrank K (P p.1 p.2) = Nat.card {x // deg x = p} := fun p =>
    finrank_of_mem_iff_supported (P p.1 p.2) (fun x => deg x = p) (hmem p.1 p.2)
  have hfin : (Function.support fun p : ℤ × ι => finrank K (P p.1 p.2)).Finite := by
    classical
    refine (Finset.univ.image deg).finite_toSet.subset fun p hp => ?_
    simp only [Function.mem_support, ne_eq, hrank] at hp
    by_contra hne
    apply hp
    have hempty : IsEmpty {x // deg x = p} :=
      ⟨fun x => hne (by simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_range]; exact ⟨x.1, x.2⟩)⟩
    simp
  rw [finsum_negOnePow_finrank_subquotient d P (fun i j f hf => hdd f) hP hfin c]
  rw [← finsum_card_fiber_smul deg fun p : ℤ × ι => ((p.1.negOnePow : ℤ)) • c p.2]
  refine finsum_congr fun p => ?_
  rw [hrank, mul_smul, Nat.cast_smul_eq_nsmul, smul_comm]

/-- If no generator has bidegree `(i, j)`, the subquotient homology in that bidegree is zero. -/
theorem subsingleton_subquotient_of_generators {ι : Type*} [Finite X]
    (d : (X → K) →ₗ[K] (X → K)) (deg : X → ℤ × ι) (P P' : Submodule K (X → K)) (i : ℤ) (j : ι)
    (hmem : ∀ f : X → K, f ∈ P ↔ ∀ x, f x ≠ 0 → deg x = (i, j)) (hdeg : ∀ x, deg x ≠ (i, j)) :
    Subsingleton (cycles d P ⧸ boundaries d P P') := by
  have hbot : cycles d P = ⊥ := by
    rw [eq_bot_iff]
    rintro f ⟨-, hf⟩
    rw [Submodule.mem_bot]
    funext x
    by_contra hx
    exact hdeg x ((hmem f).1 hf x hx)
  have : Subsingleton (cycles d P) := by
    rw [hbot]
    infer_instance
  infer_instance

/-- The subquotient homology of functions on a finite set of generators is finite-dimensional. -/
theorem finite_subquotient [Finite X] (d : (X → K) →ₗ[K] (X → K)) (P P' : Submodule K (X → K)) :
    Module.Finite K (cycles d P ⧸ boundaries d P P') := by
  have := Fintype.ofFinite X
  infer_instance

/-- **Euler–Poincaré principle for graded generators, with shifts.**  In the situation of
`finsum_negOnePow_finrank_subquotient_of_generators`, let the homology be renumbered by shifts
`a` of the first and `b` of the second degree: the group placed in bidegree `(i, j)` is the
subquotient of bidegree `(i + a, j + b)`.  Then the sum over all `(i, j)` of
`(-1) ^ i • dim • c j` is the sum over the generators `x`, of bidegree `(h, k)`, of
`(-1) ^ (h - a) • c (k - b)`. -/
theorem finsum_negOnePow_finrank_subquotient_shift {A : Type*} [AddCommGroup A] [Fintype X]
    (d : (X → K) →ₗ[K] (X → K)) (deg : X → ℤ × ℤ) (P : ℤ → ℤ → Submodule K (X → K))
    (hmem : ∀ i j, ∀ f : X → K, f ∈ P i j ↔ ∀ x, f x ≠ 0 → deg x = (i, j))
    (hdd : ∀ f, d (d f) = 0) (hP : ∀ i j, ∀ f ∈ P i j, d f ∈ P (i + 1) j) (a b : ℤ)
    (c : ℤ → A) :
    ∑ᶠ p : ℤ × ℤ, ((p.1.negOnePow : ℤ) *
        (finrank K (cycles d (P (p.1 + a) (p.2 + b)) ⧸
          boundaries d (P (p.1 + a) (p.2 + b)) (P (p.1 + a - 1) (p.2 + b))) : ℤ)) • c p.2 =
      ∑ x : X, (((deg x).1 - a).negOnePow : ℤ) • c ((deg x).2 - b) := by
  have h := finsum_negOnePow_finrank_subquotient_of_generators d
    (fun x => ((deg x).1 - a, (deg x).2 - b)) (fun i j => P (i + a) (j + b))
    (fun i j f => by
      rw [hmem]
      refine forall₂_congr fun x _ => ?_
      rw [Prod.ext_iff, Prod.ext_iff]
      simp only
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega⟩)
    hdd
    (fun i j f hf => by
      have := hP (i + a) (j + b) f hf
      rwa [show i + a + 1 = i + 1 + a from add_right_comm _ _ _] at this)
    c
  rw [← h]
  refine finsum_congr fun p => ?_
  rw [show p.1 - 1 + a = p.1 + a - 1 from sub_add_eq_add_sub _ _ _]

/-- With shifts as in `finsum_negOnePow_finrank_subquotient_shift`, only finitely many of the
renumbered homology groups are nonzero. -/
theorem finite_setOf_nontrivial_subquotient_shift [Finite X] (d : (X → K) →ₗ[K] (X → K))
    (deg : X → ℤ × ℤ) (P : ℤ → ℤ → Submodule K (X → K))
    (hmem : ∀ i j, ∀ f : X → K, f ∈ P i j ↔ ∀ x, f x ≠ 0 → deg x = (i, j)) (a b : ℤ) :
    {p : ℤ × ℤ | Nontrivial (cycles d (P (p.1 + a) (p.2 + b)) ⧸
      boundaries d (P (p.1 + a) (p.2 + b)) (P (p.1 + a - 1) (p.2 + b)))}.Finite := by
  refine (Set.finite_range fun x => ((deg x).1 - a, (deg x).2 - b)).subset ?_
  intro p hp
  by_contra hx
  have hdeg : ∀ x, deg x ≠ (p.1 + a, p.2 + b) := by
    intro x hxe
    apply hx
    refine ⟨x, ?_⟩
    simp only [hxe]
    ext <;> simp
  have hsub := subsingleton_subquotient_of_generators d deg (P (p.1 + a) (p.2 + b))
    (P (p.1 + a - 1) (p.2 + b)) (p.1 + a) (p.2 + b) (hmem _ _) hdeg
  have hnon : Nontrivial (cycles d (P (p.1 + a) (p.2 + b)) ⧸
      boundaries d (P (p.1 + a) (p.2 + b)) (P (p.1 + a - 1) (p.2 + b))) := hp
  exact not_subsingleton _ hsub

/-- If `d` vanishes on `P` and on `P'`, the subquotient homology at `P` has the dimension of `P`:
the number of generators on which the functions of `P` are supported. -/
theorem finrank_subquotient_of_map_eq_zero [Finite X] (d : (X → K) →ₗ[K] (X → K))
    (P P' : Submodule K (X → K)) (p : X → Prop) (hS : ∀ f : X → K, f ∈ P ↔ ∀ x, f x ≠ 0 → p x)
    (h1 : ∀ f ∈ P, d f = 0) (h2 : ∀ f ∈ P', d f = 0) :
    finrank K (cycles d P ⧸ boundaries d P P') = Nat.card {x // p x} := by
  have := finiteDimensional_submodule_fun P
  have h := finrank_subquotient d P P' (fun x hx => by rw [h2 x hx, map_zero])
    (fun x hx => by rw [h2 x hx]; exact P.zero_mem)
  have e1 : Submodule.map d P = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨x, hx, rfl⟩
    rw [h1 x hx]
    exact Submodule.zero_mem _
  have e2 : Submodule.map d P' = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨x, hx, rfl⟩
    rw [h2 x hx]
    exact Submodule.zero_mem _
  rw [e1, e2, finrank_bot, finrank_of_mem_iff_supported P p hS] at h
  simpa using h

end Free

end EulerPoincare
