/-
The operator on the cohomology whose eigenvalues are the types of the complex forms.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hodge.Operators

/-!
# The operator of the types

On the complex forms of type `(a, b)` of a compact Kähler manifold let `T` be multiplication by
`e^(2 i a)`.  It commutes with the differential on the kernel of `∂`, so it acts on the cohomology
of a double complex of such forms.  It keeps the classes that vanish in the first columns, and on
those that vanish in the columns below `p`, modulo those that vanish in one more column, it is
related to its conjugate as on the forms of degree `n - p`.

## Main definitions

* `FurtherNotions.WeightFiltration.HodgeOperators.typeMap O n`: the operator on the cohomology.

## Main results

* `FurtherNotions.WeightFiltration.HodgeOperators.aeval_typeMap`: its eigenvalues are among the numbers
  `e^(2 i a)`, `0 ≤ a ≤ n`, and it is semisimple.
* `FurtherNotions.WeightFiltration.HodgeOperators.typeMap_mem_vanishing`
* `FurtherNotions.WeightFiltration.HodgeOperators.typeMap_conjMap_sub_mem`: the relation with the
  conjugation.
-/

open Polynomial
open FilteredCohomology (coboundaries)

noncomputable section

namespace FurtherNotions.WeightFiltration

universe u v v'

/-- A linear map that intertwines two endomorphisms intertwines their polynomials. -/
theorem map_aeval_apply {k : Type u} [CommRing k] {M : Type v} {N : Type v'} [AddCommGroup M]
    [Module k M] [AddCommGroup N] [Module k N] {f : M →ₗ[k] N} {g : Module.End k M}
    {h : Module.End k N} (H : ∀ x, f (g x) = h (f x)) (P : k[X]) (x : M) :
    f (aeval g P x) = aeval h P (f x) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp [hP, hQ]
  | monomial n c =>
    have (n : ℕ) : f ((g ^ n) x) = (h ^ n) (f x) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, H, ih, Module.End.mul_apply]
    simp [aeval_monomial, this]

/-- The conjugate of `e^i` is its inverse. -/
theorem conj_rotationNumber : starRingEnd ℂ rotationNumber = rotationNumber⁻¹ := by
  rw [rotationNumber, ← Complex.exp_conj, Complex.conj_I, Complex.exp_neg]

namespace HodgeOperators

variable {K : DoubleComplex.{0, v} ℂ} (O : HodgeOperators K)

/-- The rotation and the conjugate of `∂`. -/
theorem rot_sub (p q : ℕ) (x : K.X p q) : O.rot p (q + 1) (K.d p q x - O.del.c p q x) =
    rotationNumber⁻¹ • (K.d p q (O.rot p q x) - O.del.c p q (O.rot p q x)) := by
  have h := O.conj_del p q (O.conj p q x)
  rw [O.conj_conj] at h
  rw [← h, O.rot_conj, O.rot_del, map_smulₛₗ, conj_rotationNumber, O.conj_del, ← O.rot_conj,
    O.conj_conj]

/-- The rotation keeps the kernel of `∂`. -/
theorem del_rot_eq_zero {p q : ℕ} {x : K.X p q} (hx : O.del.c p q x = 0) :
    O.del.c p q (O.rot p q x) = 0 := by
  have := O.rot_del p q x
  rw [hx, map_zero] at this
  exact (smul_eq_zero.1 this.symm).resolve_left rotationNumber_ne_zero

/-- On the kernel of `∂` the differential changes the rotation by the number `e^i`. -/
theorem d_rot {p q : ℕ} {x : K.X p q} (hx : O.del.c p q x = 0) :
    K.d p q (O.rot p q x) = rotationNumber • O.rot p (q + 1) (K.d p q x) := by
  have := O.rot_sub p q x
  rw [hx, O.del_rot_eq_zero hx, sub_zero, sub_zero] at this
  rw [this, smul_inv_smul₀ rotationNumber_ne_zero]

/-- The operator of the types on the kernel of `∂`. -/
def typeHom : DoubleComplex.Hom O.del.ker O.del.ker where
  f p q := (rotationNumber ^ q • O.rot p q).restrict fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [LinearMap.smul_apply, map_smul, O.del_rot_eq_zero hx, smul_zero]
  f_d p q x := Subtype.ext <| by
    change rotationNumber ^ (q + 1) • O.rot p (q + 1) (K.d p q x.1) =
      K.d p q (rotationNumber ^ q • O.rot p q x.1)
    rw [map_smul, O.d_rot x.2, smul_smul, pow_succ]
  f_δ p q x := Subtype.ext <| by
    change rotationNumber ^ q • O.rot (p + 1) q (K.δ p q x.1) =
      K.δ p q (rotationNumber ^ q • O.rot p q x.1)
    rw [map_smul, O.rot_δ]

/-- The cohomology of the kernel of `∂` is that of all forms. -/
def cohomologyEquiv (n : ℕ) : O.del.ker.Cohomology n ≃ₗ[ℂ] K.Cohomology n :=
  LinearEquiv.ofBijective (O.del.incl.map n) (O.del.isQuasiIso_incl.map_bijective n)

/-- **The operator of the types** on the cohomology. -/
def typeMap (n : ℕ) : Module.End ℂ (K.Cohomology n) :=
  O.cohomologyEquiv n ∘ₗ O.typeHom.map n ∘ₗ (O.cohomologyEquiv n).symm

/-- On a class that is represented in the kernel of `∂` the operator of the types is that of the
kernel. -/
theorem typeMap_apply {n : ℕ} (x : O.del.ker.Cohomology n) :
    O.typeMap n (O.del.incl.map n x) = O.del.incl.map n (O.typeHom.map n x) :=
  congrArg (fun y => O.cohomologyEquiv n (O.typeHom.map n y))
    ((O.cohomologyEquiv n).symm_apply_apply x)

/-- On the forms of degree `q ≤ n` the operator of the types is a zero of the polynomial with the
roots `e^(2 i a)`, `0 ≤ a ≤ n`. -/
theorem aeval_smul_rot {n p q : ℕ} (h : q ≤ n) : aeval (rotationNumber ^ q • O.rot p q)
    (∏ a ∈ Finset.range (n + 1), (X - C ((rotationNumber ^ 2) ^ a))) = 0 := by
  set c := rotationNumber ^ q
  have hc : c ≠ 0 := pow_ne_zero q rotationNumber_ne_zero
  obtain ⟨P, hP⟩ := Finset.prod_dvd_prod_of_subset (Finset.range (q + 1)) (Finset.range (n + 1))
    (fun a => X - C ((rotationNumber ^ 2) ^ a)) (Finset.range_mono (Nat.succ_le_succ h))
  have h1 : (∏ a ∈ Finset.range (q + 1), (X - C ((rotationNumber ^ 2) ^ a))).comp (C c * X) =
      (∏ _a ∈ Finset.range (q + 1), C c) *
        ∏ a ∈ Finset.range (q + 1), (X - C (rotationNumber ^ (2 * a) * c⁻¹)) := by
    rw [Polynomial.prod_comp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [sub_comp, X_comp, C_comp, mul_sub, ← C_mul, mul_comm c, inv_mul_cancel_right₀ hc, pow_mul]
  have h2 : c • O.rot p q = aeval (O.rot p q) (C c * X) := by
    rw [map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [hP, map_mul, h2, ← aeval_comp, h1, map_mul, O.aeval_rot, mul_zero, zero_mul]

/-- **The eigenvalues** of the operator of the types are among the numbers `e^(2 i a)` with
`0 ≤ a ≤ n`, and it is semisimple. -/
theorem aeval_typeMap (n : ℕ) : aeval (O.typeMap n)
    (∏ a ∈ Finset.range (n + 1), (X - C ((rotationNumber ^ 2) ^ a))) = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨x, rfl⟩ := (O.cohomologyEquiv n).surjective x
  refine (map_aeval_apply (f := O.del.incl.map n) (g := O.typeHom.map n)
    (fun y => (O.typeMap_apply y).symm) _ x).symm.trans ?_
  induction x using Submodule.Quotient.induction_on with | _ x
  let g : Module.End ℂ (O.del.ker.cocycles n) :=
    O.typeHom.total.restrict fun _ hx => O.typeHom.total_mem_cocycles hx
  have h := map_aeval_apply (f := Submodule.mkQ _) (g := g) (h := O.typeHom.map n)
    (fun _ => rfl) (∏ a ∈ Finset.range (n + 1), (X - C ((rotationNumber ^ 2) ^ a))) x
  have h0 : aeval g (∏ a ∈ Finset.range (n + 1), (X - C ((rotationNumber ^ 2) ^ a))) x = 0 := by
    refine Subtype.ext (funext fun p => funext fun q => Subtype.ext ?_)
    let f : O.del.ker.cocycles n →ₗ[ℂ] K.X p q :=
      { toFun y := (y.1 p q).1
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    refine (map_aeval_apply (f := f) (g := g) (h := rotationNumber ^ q • O.rot p q)
      (fun _ => rfl) _ x).trans ?_
    by_cases hn : p + q = n
    · rw [O.aeval_smul_rot (by omega)]
      rfl
    · rw [show f x = 0 from congrArg Subtype.val (x.2.1 p q hn), map_zero]
      rfl
  rw [h0, map_zero] at h
  exact (congrArg (O.del.incl.map n) h.symm).trans (map_zero _)

/-- The operator of the types keeps the classes that vanish in the first columns. -/
theorem typeMap_mem_vanishing {n r : ℕ} {x : K.Cohomology n} (hx : x ∈ K.vanishing n r) :
    O.typeMap n x ∈ K.vanishing n r := by
  obtain ⟨x, rfl⟩ := (O.cohomologyEquiv n).surjective x
  have hx' : x ∈ O.del.ker.vanishing n r := O.del.isQuasiIso_incl.map_mem_vanishing_iff.1 hx
  exact (O.typeMap_apply x).symm ▸
    O.del.incl.map_mem_vanishing (O.typeHom.map_mem_vanishing hx')

/-- The conjugation keeps the classes that vanish in the first columns. -/
theorem conjMap_mem_vanishing {n r : ℕ} {x : K.Cohomology n} (hx : x ∈ K.vanishing n r) :
    O.conjMap n x ∈ K.vanishing n r := by
  obtain ⟨x, hx, rfl⟩ := hx
  exact ⟨⟨O.conjTotal x, O.conjTotal_mem_cocycles x.2⟩, ⟨O.conjTotal_mem_cocycles x.2, fun p hp =>
    (congrArg (fun y q => O.conj p q (y q)) (hx.2 p hp)).trans (funext fun _ => map_zero _)⟩, rfl⟩

/-- A class that vanishes in the columns below `r` is represented by a cocycle that does so and lies
in the kernel of `∂`. -/
theorem exists_ker_of_mem_vanishing {n r : ℕ} {x : K.Cohomology n} (hx : x ∈ K.vanishing n r) :
    ∃ ξ : O.del.ker.cocycles n, ξ.1 ∈ O.del.ker.lateCocycles n r ∧
      O.del.incl.map n (Submodule.Quotient.mk ξ) = x := by
  obtain ⟨x, rfl⟩ := (O.cohomologyEquiv n).surjective x
  obtain ⟨ξ, hξ, rfl⟩ : x ∈ O.del.ker.vanishing n r :=
    O.del.isQuasiIso_incl.map_mem_vanishing_iff.1 hx
  exact ⟨ξ, hξ, rfl⟩

/-- The rotation keeps the coboundaries in the kernel of `∂`. -/
theorem rot_mem_coboundaries {p q : ℕ} {x : K.X p q} (hx : x ∈ coboundaries (K.d p) q)
    (hx' : O.del.c p q x = 0) : O.rot p q x ∈ coboundaries (K.d p) q := by
  rcases q with _ | q
  · rw [mem_coboundaries_zero.1 hx, map_zero]
    exact zero_mem _
  · obtain ⟨y, rfl⟩ := hx
    obtain ⟨w, hw, hwy⟩ := (O.del.isDdc p).exists_eq_d q y (by
      rw [(O.del.isDdc p).d_c, hx', neg_zero])
    rw [← hwy]
    refine ⟨rotationNumber⁻¹ • O.rot p q w, ?_⟩
    rw [map_smul, O.d_rot ((O.del.isDdc p).coboundaries_le_ker q hw),
      inv_smul_smul₀ rotationNumber_ne_zero]

/-- The rotation keeps the elements of the kernel of `∂` that represent zero on the second page. -/
theorem rot_mem_secondBoundaries {p q : ℕ} {x : K.X p q} (hx : x ∈ K.secondBoundaries p q)
    (hx' : O.del.c p q x = 0) : O.rot p q x ∈ K.secondBoundaries p q := by
  rcases p with _ | p
  · exact O.rot_mem_coboundaries hx hx'
  · obtain ⟨b, hb, _, ⟨w, hw, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨w', hw', hww'⟩ := (O.del.isQuasiIso_incl p).exists_lift q w hw
    replace hw' : K.d p q w'.1 = 0 := congrArg Subtype.val hw'
    have hb' := add_mem hb (map_mem_coboundaries (f := K.δ p) (K.δ_d p) hww')
    have h : b + K.δ p q w = b + K.δ p q (w - w'.1) + K.δ p q w'.1 := by
      rw [map_sub, add_assoc, sub_add_cancel]
    have h' : O.del.c (p + 1) q (K.δ p q w'.1) = 0 := by
      rw [O.del.c_δ, w'.2, map_zero]
    rw [h, map_add, h', add_zero] at hx'
    rw [h, map_add, O.rot_δ]
    refine Submodule.add_mem_sup (O.rot_mem_coboundaries hb' hx') ⟨_, ?_, rfl⟩
    exact (O.d_rot w'.2).trans (by rw [hw', map_zero, smul_zero])

/-- **The relation with the conjugation**, on the classes that vanish in the columns below `p`,
modulo those that vanish in one more column. -/
theorem typeMap_conjMap_sub_mem {n p q : ℕ} (h : p + q = n) {x : K.Cohomology n}
    (hx : x ∈ K.vanishing n p) :
    O.typeMap n (O.conjMap n x) - (rotationNumber ^ 2) ^ q • O.conjMap n (O.typeMap n x) ∈
      K.vanishing n (p + 1) := by
  obtain ⟨ζ, hζ, hζx⟩ := O.exists_ker_of_mem_vanishing (O.conjMap_mem_vanishing hx)
  obtain ⟨ξ, hξ, rfl⟩ := O.exists_ker_of_mem_vanishing hx
  have late {φ : DoubleComplex.Hom O.del.ker K} {y : O.del.ker.Total}
      (hy : y ∈ O.del.ker.lateCocycles n p) : φ.total y ∈ K.lateCocycles n p :=
    ⟨φ.total_mem_cocycles hy.1, fun p' hp' =>
      (congrArg (φ.column p') (hy.2 p' hp')).trans (map_zero _)⟩
  have late' {y : K.Total} (hy : y ∈ K.lateCocycles n p) : O.conjTotal y ∈ K.lateCocycles n p :=
    ⟨O.conjTotal_mem_cocycles hy.1, fun p' hp' => funext fun q' =>
      (congrArg (O.conj p' q') (congrFun (hy.2 p' hp') q')).trans (map_zero _)⟩
  -- two representatives of the conjugate class
  let η : K.Total := O.del.incl.total ζ.1 - O.conjTotal (O.del.incl.total ξ.1)
  have hη : η ∈ K.lateCocycles n p := sub_mem (late hζ) (late' (late hξ))
  have hη₁ : η p q ∈ K.secondBoundaries p q := by
    obtain ⟨y, -, hy⟩ := (Submodule.Quotient.eq ((K.coboundaries n).submoduleOf _)
      (x := ⟨O.del.incl.total ζ.1, (late hζ).1⟩)
      (y := ⟨O.conjTotal (O.del.incl.total ξ.1), (late' (late hξ)).1⟩)).1 hζx
    exact (O.del.degenerates.vanishesBelow_succ_iff h hη).1 ⟨y, fun p' _ => congrFun hy p'⟩
  have hη₂ : O.del.c p q (η p q) = 0 := by
    have h1 : K.d p q (ξ.1 p q).1 = 0 :=
      congrArg Subtype.val (DoubleComplex.apply_mem_secondCocycles hξ q).1
    have h2 := O.conj_del p q (ξ.1 p q).1
    rw [(ξ.1 p q).2, map_zero, ← O.conj_d, h1, map_zero, zero_sub, zero_eq_neg] at h2
    change O.del.c p q ((ζ.1 p q).1 - O.conj p q (ξ.1 p q).1) = 0
    rw [map_sub, (ζ.1 p q).2, h2, sub_zero]
  rw [← hζx, typeMap_apply, typeMap_apply]
  let θ : K.Total := (O.del.incl.comp O.typeHom).total ζ.1 -
    (rotationNumber ^ 2) ^ q • O.conjTotal ((O.del.incl.comp O.typeHom).total ξ.1)
  have hθ : θ ∈ K.lateCocycles n p := sub_mem (late hζ) (Submodule.smul_mem _ _ (late' (late hξ)))
  refine (DoubleComplex.mk_mem_vanishing ⟨θ, hθ.1⟩).2
    ((O.del.degenerates.vanishesBelow_succ_iff h hθ).2 ?_)
  have h3 : θ p q = rotationNumber ^ q • O.rot p q (η p q) := by
    change rotationNumber ^ q • O.rot p q (ζ.1 p q).1 - (rotationNumber ^ 2) ^ q •
      O.conj p q (rotationNumber ^ q • O.rot p q (ξ.1 p q).1) =
        rotationNumber ^ q • O.rot p q ((ζ.1 p q).1 - O.conj p q (ξ.1 p q).1)
    have h4 : (rotationNumber ^ 2) ^ q * rotationNumber⁻¹ ^ q = rotationNumber ^ q := by
      rw [← mul_pow, pow_two, mul_inv_cancel_right₀ rotationNumber_ne_zero]
    rw [map_smulₛₗ, map_pow, conj_rotationNumber, smul_smul, h4, ← O.rot_conj, map_sub, smul_sub]
  exact h3 ▸ Submodule.smul_mem _ _ (O.rot_mem_secondBoundaries hη₁ hη₂)

end HodgeOperators

end FurtherNotions.WeightFiltration
