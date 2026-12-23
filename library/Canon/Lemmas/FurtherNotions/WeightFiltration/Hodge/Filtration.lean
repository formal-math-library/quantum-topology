/-
The Hodge filtration by the types of the complex forms.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hodge.TypeOperator
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# The Hodge filtration

The Hodge filtration of the cohomology of a double complex of complex forms consists of the classes
of the cocycles whose components have types `(b, c)` with `b ≥ a`.  By the lemma of `d` and `∂` this
is the sum of the eigenspaces of the operator of the types for the numbers `e^(2 i b)` with `b ≥ a`.

## Main definitions

* `FurtherNotions.WeightFiltration.HodgeOperators.typeFiltration O a p q`: the forms of these types.
* `FurtherNotions.WeightFiltration.HodgeOperators.hodgeFiltration O n a`: the Hodge filtration.

## Main results

* `FurtherNotions.WeightFiltration.HodgeOperators.iSup_eigenspace_typeMap`
* `FurtherNotions.WeightFiltration.HodgeOperators.hodgeFiltration_zero` and
  `FurtherNotions.WeightFiltration.HodgeOperators.hodgeFiltration_of_lt`: the filtration of the
  cohomology of degree `n` goes from `0` to `n`.
-/

open Polynomial
open FilteredCohomology (coboundaries)

noncomputable section

namespace FurtherNotions.WeightFiltration

universe v

/-- The number `e^(2 i)` is not a root of unity. -/
theorem injective_rotationNumber_zpow :
    Function.Injective fun a : ℤ => (rotationNumber ^ 2) ^ a := by
  intro a b h
  simp only [rotationNumber, ← Complex.exp_nat_mul, ← Complex.exp_int_mul] at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : ((a - b : ℤ) : ℝ) = n * Real.pi := by
    have h2 : (2 * Complex.I) * ((a - b : ℤ) : ℂ) = (2 * Complex.I) * (n * Real.pi) := by
      push_cast at hn ⊢
      linear_combination hn
    exact_mod_cast mul_left_cancel₀ (by simp) h2
  rcases eq_or_ne n 0 with rfl | hn0
  · exact sub_eq_zero.1 (Int.cast_eq_zero.1 (by rwa [Int.cast_zero, zero_mul] at h1))
  · exact absurd ⟨(a - b : ℤ) / n, by push_cast at h1 ⊢; field_simp; linarith⟩ irrational_pi

section Eigenspaces

variable {K A ι : Type*} [Field K] [AddCommGroup A] [Module K A] {T : Module.End K A} {e : ι → K}

/-- A polynomial of an endomorphism on an eigenvector. -/
theorem aeval_apply_of_mem_eigenspace {P : K[X]} {ν : K} {x : A} (hx : x ∈ T.eigenspace ν) :
    aeval T P x = P.eval ν • x := by
  rcases eq_or_ne x 0 with rfl | h
  · rw [map_zero, smul_zero]
  · exact Module.End.aeval_apply_of_hasEigenvector ⟨hx, h⟩

/-- The elements killed by a product of distinct linear factors are the sums of eigenvectors. -/
theorem ker_aeval_prod (he : Function.Injective e) (s : Finset ι) :
    LinearMap.ker (aeval T (∏ a ∈ s, (X - C (e a)))) = ⨆ a ∈ s, T.eigenspace (e a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, map_one, Module.End.one_eq_id, LinearMap.ker_id]
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← sup_ker_aeval_eq_ker_aeval_mul_of_coprime T, ih,
      Finset.iSup_insert]
    · congr 1
      ext x
      simp [sub_eq_zero, Module.algebraMap_end_apply]
    · exact IsCoprime.prod_right fun b hb => pairwise_coprime_X_sub_C he fun h => ha (h ▸ hb)

/-- The sum of some eigenspaces, for an endomorphism that is a zero of a polynomial with simple
roots. -/
theorem biSup_eigenspace_eq_ker (he : Function.Injective e) {s : Finset ι}
    (h : aeval T (∏ a ∈ s, (X - C (e a))) = 0) (J : Set ι) [DecidablePred (· ∈ J)] :
    ⨆ a ∈ J, T.eigenspace (e a) =
      LinearMap.ker (aeval T (∏ a ∈ s with a ∈ J, (X - C (e a)))) := by
  rw [ker_aeval_prod he]
  refine le_antisymm (iSup₂_le fun a ha => ?_) (iSup₂_le fun a ha =>
    le_iSup₂_of_le a (Finset.mem_filter.1 ha).2 le_rfl)
  by_cases has : a ∈ s
  · exact le_iSup₂_of_le a (Finset.mem_filter.2 ⟨has, ha⟩) le_rfl
  · intro x hx
    have h1 := aeval_apply_of_mem_eigenspace (P := ∏ a ∈ s, (X - C (e a))) hx
    rw [h, LinearMap.zero_apply, eval_prod, eq_comm, smul_eq_zero, Finset.prod_eq_zero_iff] at h1
    rcases h1 with ⟨b, hb, h1⟩ | rfl
    · rw [eval_sub, eval_X, eval_C, sub_eq_zero] at h1
      exact absurd (he h1 ▸ hb) has
    · exact zero_mem _

/-- Products of different linear factors are coprime. -/
theorem isCoprime_prod_filter (he : Function.Injective e) (s : Finset ι) (J : Set ι)
    [DecidablePred (· ∈ J)] : IsCoprime (∏ a ∈ s with a ∈ J, (X - C (e a)))
      (∏ a ∈ s with a ∉ J, (X - C (e a))) :=
  IsCoprime.prod_left fun _ hb => IsCoprime.prod_right fun _ hc =>
    pairwise_coprime_X_sub_C he fun h => (Finset.mem_filter.1 hc).2 (h ▸ (Finset.mem_filter.1 hb).2)

/-- A linear map that commutes with semisimple endomorphisms is strict for the sums of their
eigenspaces. -/
theorem exists_mem_biSup_eigenspace {B : Type*} [AddCommGroup B] [Module K B] {T' : Module.End K B}
    {g : A →ₗ[K] B} (hg : ∀ x, g (T x) = T' (g x)) (he : Function.Injective e) {s : Finset ι}
    (h : aeval T (∏ a ∈ s, (X - C (e a))) = 0) (h' : aeval T' (∏ a ∈ s, (X - C (e a))) = 0)
    (J : Set ι) {x : A} (hx : g x ∈ ⨆ a ∈ J, T'.eigenspace (e a)) :
    ∃ y ∈ ⨆ a ∈ J, T.eigenspace (e a), g y = g x := by
  classical
  rw [biSup_eigenspace_eq_ker he h', LinearMap.mem_ker] at hx
  rw [biSup_eigenspace_eq_ker he h]
  obtain ⟨U, V, hUV⟩ := isCoprime_prod_filter he s J
  refine ⟨aeval T (V * ∏ a ∈ s with a ∉ J, (X - C (e a))) x, ?_, ?_⟩
  · rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← map_mul, mul_left_comm,
      Finset.prod_filter_mul_prod_filter_not, map_mul, h, mul_zero, LinearMap.zero_apply]
  · rw [map_aeval_apply hg, eq_sub_of_add_eq' hUV, map_sub, map_one, LinearMap.sub_apply, map_mul,
      Module.End.mul_apply, hx, map_zero, sub_zero, Module.End.one_apply]

end Eigenspaces

namespace HodgeOperators

variable {K : DoubleComplex.{0, v} ℂ} (O : HodgeOperators K)

/-- The multiplication of the forms of type `(b, c)` by `e^(2 i b)`. -/
def typeRot (p q : ℕ) : Module.End ℂ (K.X p q) := rotationNumber ^ q • O.rot p q

/-- The sums of forms of types `(b, c)` with `b ≥ a`. -/
def typeFiltration (a : ℤ) (p q : ℕ) : Submodule ℂ (K.X p q) :=
  ⨆ b ∈ Set.Ici a, (O.typeRot p q).eigenspace ((rotationNumber ^ 2) ^ b)

/-- The **Hodge filtration** of the cohomology: the classes of the cocycles whose components have
types `(b, c)` with `b ≥ a`. -/
def hodgeFiltration (n : ℕ) (a : ℤ) : Submodule ℂ (K.Cohomology n) :=
  ((Submodule.pi Set.univ fun p => Submodule.pi Set.univ (O.typeFiltration a p)).submoduleOf
    (K.cocycles n)).map (Submodule.mkQ _)

/-- The operator of the types on the families. -/
def typeTotal : Module.End ℂ K.Total where
  toFun x p q := O.typeRot p q (x p q)
  map_add' _ _ := funext fun _ => funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => funext fun _ => map_smul _ _ _

/-- The operator of the types acts on each component of a family. -/
theorem typeTotal_apply (x : K.Total) (p q : ℕ) : O.typeTotal x p q = O.typeRot p q (x p q) := rfl

/-- The families of `∂`-exact forms. -/
def delTotal : Submodule ℂ K.Total :=
  Submodule.pi Set.univ fun p => Submodule.pi Set.univ (coboundaries (O.del.c p))

/-- The families of `∂`-exact forms are those with `∂`-exact components. -/
theorem mem_delTotal {x : K.Total} :
    x ∈ O.delTotal ↔ ∀ p q, x p q ∈ coboundaries (O.del.c p) q := by
  simp [delTotal, Submodule.mem_pi]

/-- The operator of the types keeps the `∂`-exact forms. -/
theorem typeTotal_mem_delTotal {x : K.Total} (hx : x ∈ O.delTotal) :
    O.typeTotal x ∈ O.delTotal := by
  rw [mem_delTotal] at hx ⊢
  intro p q
  change rotationNumber ^ q • O.rot p q (x p q) ∈ _
  refine Submodule.smul_mem _ _ ?_
  rcases q with _ | q
  · rw [mem_coboundaries_zero.1 (hx p 0), map_zero]
    exact zero_mem _
  · obtain ⟨y, hy⟩ := hx p (q + 1)
    rw [← hy, O.rot_del]
    exact Submodule.smul_mem _ _ ⟨_, rfl⟩

/-- The operator of the types commutes with the horizontal differential. -/
theorem typeRot_δ (p q : ℕ) (x : K.X p q) :
    O.typeRot (p + 1) q (K.δ p q x) = K.δ p q (O.typeRot p q x) := by
  change rotationNumber ^ q • O.rot (p + 1) q (K.δ p q x) =
    K.δ p q (rotationNumber ^ q • O.rot p q x)
  rw [O.rot_δ, map_smul]

/-- The operator of the types commutes with the vertical differential up to `∂`-exact forms. -/
theorem typeRot_d_sub_mem (p q : ℕ) (x : K.X p q) :
    O.typeRot p (q + 1) (K.d p q x) - K.d p q (O.typeRot p q x) ∈
      coboundaries (O.del.c p) (q + 1) := by
  have h := O.rot_sub p q x
  rw [map_sub, O.rot_del, sub_eq_iff_eq_add] at h
  refine ⟨(rotationNumber ^ (q + 2) - rotationNumber ^ q) • O.rot p q x, ?_⟩
  change _ = rotationNumber ^ (q + 1) • O.rot p (q + 1) (K.d p q x) -
    K.d p q (rotationNumber ^ q • O.rot p q x)
  have hρ : rotationNumber ^ (q + 1) * rotationNumber⁻¹ = rotationNumber ^ q := by
    rw [pow_succ, mul_inv_cancel_right₀ rotationNumber_ne_zero]
  rw [h, map_smul, map_smul, smul_add, smul_sub, smul_sub, smul_smul, smul_smul, hρ]
  module

/-- The operator of the types commutes with the total differential up to `∂`-exact forms. -/
theorem typeTotal_totalD_sub_mem (x : K.Total) :
    O.typeTotal (K.totalD x) - K.totalD (O.typeTotal x) ∈ O.delTotal := by
  rw [mem_delTotal]
  intro p q
  rw [Pi.sub_apply, Pi.sub_apply, typeTotal_apply]
  rcases p with _ | p <;> rcases q with _ | q
  · simp
  · rw [DoubleComplex.totalD_zero_succ, DoubleComplex.totalD_zero_succ]
    exact O.typeRot_d_sub_mem 0 q (x 0 q)
  · rw [DoubleComplex.totalD_succ_zero, DoubleComplex.totalD_succ_zero, typeRot_δ, typeTotal_apply,
      sub_self]
    exact zero_mem _
  · have h := Submodule.smul_mem _ ((-1 : ℂ) ^ (p + 1))
      (O.typeRot_d_sub_mem (p + 1) q (x (p + 1) q))
    rw [DoubleComplex.totalD_succ_succ, DoubleComplex.totalD_succ_succ, map_add, map_smul,
      typeRot_δ, typeTotal_apply, typeTotal_apply, add_sub_add_right_eq_sub, ← smul_sub]
    exact h

/-- Polynomials in the operator of the types commute with the differential up to `∂`-exact forms. -/
theorem aeval_typeTotal_totalD_sub_mem (P : ℂ[X]) (x : K.Total) :
    aeval O.typeTotal P (K.totalD x) - K.totalD (aeval O.typeTotal P x) ∈ O.delTotal := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, add_sub_add_comm]
    exact add_mem hP hQ
  | monomial n c =>
    have h : (O.typeTotal ^ n) (K.totalD x) - K.totalD ((O.typeTotal ^ n) x) ∈ O.delTotal := by
      induction n with
      | zero =>
        rw [pow_zero, Module.End.one_apply, Module.End.one_apply, sub_self]
        exact zero_mem _
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply,
          ← sub_add_sub_cancel _ (O.typeTotal (K.totalD ((O.typeTotal ^ n) x))), ← map_sub]
        exact add_mem (O.typeTotal_mem_delTotal ih) (O.typeTotal_totalD_sub_mem _)
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_smul,
      ← smul_sub]
    exact Submodule.smul_mem _ c h

/-- A cocycle of `∂`-exact forms is a coboundary. -/
theorem mk_eq_zero_of_mem_delTotal {n : ℕ} (x : K.cocycles n) (hx : x.1 ∈ O.delTotal) :
    (Submodule.Quotient.mk x : K.Cohomology n) = 0 := by
  rw [mem_delTotal] at hx
  let y : O.del.ker.Total := fun p q => ⟨x.1 p q, (O.del.isDdc p).coboundaries_le_ker q (hx p q)⟩
  have hy : y ∈ O.del.ker.cocycles n :=
    ⟨fun p q h => Subtype.ext (x.2.1 p q h), funext fun p => funext fun q => Subtype.ext <|
      (congrFun (congrFun (O.del.incl.total_totalD y) p) q).trans (congrFun (congrFun x.2.2 p) q)⟩
  have h : (Submodule.Quotient.mk ⟨y, hy⟩ : O.del.ker.Cohomology n) = 0 := by
    refine (O.del.isQuasiIso_proj.map_bijective n).1 ?_
    rw [map_zero, DoubleComplex.Hom.map_mk]
    refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun p => funext fun q => ?_))
    exact (Submodule.Quotient.mk_eq_zero _).2 (hx p q)
  exact (congrArg (O.del.incl.map n) h).trans (map_zero _)

/-- A polynomial in the operator of the types, on a class that is represented in the kernel of
`∂`. -/
theorem exists_aeval_typeMap {n : ℕ} (P : ℂ[X]) (y : O.del.ker.cocycles n) :
    ∃ z : K.cocycles n, z.1 = aeval O.typeTotal P (O.del.incl.total y.1) ∧
      Submodule.Quotient.mk z =
        aeval (O.typeMap n) P (O.del.incl.map n (Submodule.Quotient.mk y)) := by
  let g : Module.End ℂ (O.del.ker.cocycles n) :=
    O.typeHom.total.restrict fun _ hx => O.typeHom.total_mem_cocycles hx
  refine ⟨⟨_, O.del.incl.total_mem_cocycles (aeval g P y).2⟩, ?_, ?_⟩
  · exact map_aeval_apply (f := O.del.incl.total ∘ₗ Submodule.subtype _) (g := g)
      (h := O.typeTotal) (fun _ => rfl) P y
  · have h := map_aeval_apply (f := Submodule.mkQ _) (g := g) (h := O.typeHom.map n)
      (fun _ => rfl) P y
    exact (congrArg (O.del.incl.map n) h).trans (map_aeval_apply (f := O.del.incl.map n)
      (g := O.typeHom.map n) (fun y => (O.typeMap_apply y).symm) P _)

/-- Polynomials in the operator of the types act on each component. -/
theorem aeval_typeTotal_apply (P : ℂ[X]) (x : K.Total) (p q : ℕ) :
    aeval O.typeTotal P x p q = aeval (O.typeRot p q) P (x p q) :=
  map_aeval_apply (f := LinearMap.proj q ∘ₗ LinearMap.proj (φ := fun p => ∀ q, K.X p q) p)
    (g := O.typeTotal) (h := O.typeRot p q) (fun _ => rfl) P x

/-- **The Hodge filtration** is given by the eigenvalues of the operator of the types. -/
theorem iSup_eigenspace_typeMap (n : ℕ) (a : ℤ) :
    ⨆ b ∈ Set.Ici a, (O.typeMap n).eigenspace ((rotationNumber ^ 2) ^ b) =
      O.hodgeFiltration n a := by
  classical
  have hinj := injective_rotationNumber_zpow
  let s : Finset ℤ := (Finset.range (n + 1)).map Nat.castEmbedding
  let e : ℤ → ℂ := fun b => (rotationNumber ^ 2) ^ b
  let Q : ℂ[X] := ∏ b ∈ s with b ∈ Set.Ici a, (X - C (e b))
  let R : ℂ[X] := ∏ b ∈ s with b ∉ Set.Ici a, (X - C (e b))
  have hχ : ∏ b ∈ s, (X - C (e b)) =
      ∏ b ∈ Finset.range (n + 1), (X - C ((rotationNumber ^ 2) ^ b)) := by
    simp [s, e, Finset.prod_map]
  have hQR : Q * R = ∏ b ∈ s, (X - C (e b)) := Finset.prod_filter_mul_prod_filter_not _ _ _
  have hco : IsCoprime Q R := isCoprime_prod_filter hinj s (Set.Ici a)
  -- both sides are given by the polynomial `Q`
  have hrot {p q : ℕ} (h : q ≤ n) :
      O.typeFiltration a p q = LinearMap.ker (aeval (O.typeRot p q) Q) :=
    biSup_eigenspace_eq_ker hinj (by rw [hχ]; exact O.aeval_smul_rot h) _
  rw [biSup_eigenspace_eq_ker hinj (s := s) (by rw [hχ]; exact O.aeval_typeMap n)]
  refine le_antisymm (fun c hc => ?_) ?_
  · obtain ⟨y, rfl⟩ := (O.cohomologyEquiv n).surjective c
    induction y using Submodule.Quotient.induction_on with | _ y
    obtain ⟨U, V, hUV⟩ := hco
    obtain ⟨z, hz, hzy⟩ := O.exists_aeval_typeMap (V * R) y
    refine ⟨z, ?_, hzy.trans ?_⟩
    · refine Submodule.mem_pi.2 fun p _ => Submodule.mem_pi.2 fun q _ => ?_
      by_cases h : p + q = n
      · rw [hrot (by omega), LinearMap.mem_ker]
        change aeval (O.typeRot p q) Q (z.1 p q) = 0
        rw [hz, aeval_typeTotal_apply, ← Module.End.mul_apply, ← map_mul, mul_left_comm, hQR, hχ,
          map_mul, Module.End.mul_apply, show aeval (O.typeRot p q) _ = 0 from
            O.aeval_smul_rot (by omega), LinearMap.zero_apply, map_zero]
      · change z.1 p q ∈ _
        rw [z.2.1 p q h]
        exact zero_mem _
    · have h := congrArg (fun P => aeval (O.typeMap n) P (O.cohomologyEquiv n
        (Submodule.Quotient.mk y))) hUV
      simp only [map_add, LinearMap.add_apply, map_one, Module.End.one_apply] at h
      rw [map_mul _ U, Module.End.mul_apply, LinearMap.mem_ker.1 hc, map_zero, zero_add] at h
      exact h
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy⟩ := (O.cohomologyEquiv n).surjective (Submodule.Quotient.mk x)
    induction y using Submodule.Quotient.induction_on with | _ y
    obtain ⟨w, hw, hwx⟩ := (Submodule.Quotient.eq _).1 hy
    obtain ⟨z, hz, hzy⟩ := O.exists_aeval_typeMap Q y
    have hx' : aeval O.typeTotal Q x.1 = 0 := funext fun p => funext fun q => by
      rw [aeval_typeTotal_apply]
      by_cases h : p + q = n
      · have h1 : x.1 p q ∈ O.typeFiltration a p q :=
          Submodule.mem_pi.1 (Submodule.mem_pi.1 hx p trivial) q trivial
        rw [hrot (by omega)] at h1
        exact h1
      · rw [x.2.1 p q h, map_zero]
        rfl
    have hw' : K.totalD (aeval O.typeTotal Q w) ∈ K.coboundaries n :=
      ⟨_, fun p q h => by rw [aeval_typeTotal_apply, hw p q h, map_zero], rfl⟩
    have hz' : z.1 - K.totalD (aeval O.typeTotal Q w) ∈ O.delTotal := by
      have h : O.del.incl.total y.1 = x.1 + K.totalD w := by
        rw [hwx]
        exact (add_sub_cancel _ _).symm
      rw [hz, h, map_add, hx', zero_add]
      exact O.aeval_typeTotal_totalD_sub_mem Q w
    rw [LinearMap.mem_ker, ← show _ = Submodule.mkQ _ x from hy]
    refine hzy.symm.trans (Eq.trans ?_ (O.mk_eq_zero_of_mem_delTotal
      ⟨_, sub_mem z.2 (DoubleComplex.coboundaries_le_cocycles n hw')⟩ hz'))
    refine (Submodule.Quotient.eq _).2 ?_
    change z.1 - (z.1 - _) ∈ K.coboundaries n
    rwa [sub_sub_cancel]

/-- The Hodge filtration as the kernel of a polynomial in the operator of the types. -/
theorem hodgeFiltration_eq_ker (n : ℕ) (a : ℤ) [DecidablePred (· ∈ Set.Ici a)] :
    O.hodgeFiltration n a = LinearMap.ker (aeval (O.typeMap n)
      (∏ b ∈ (Finset.range (n + 1)).map Nat.castEmbedding with b ∈ Set.Ici a,
        (X - C ((rotationNumber ^ 2) ^ b)))) := by
  rw [← iSup_eigenspace_typeMap]
  refine biSup_eigenspace_eq_ker injective_rotationNumber_zpow ?_ _
  simpa [Finset.prod_map] using O.aeval_typeMap n

/-- There are no types `(b, c)` with `b < 0`. -/
theorem hodgeFiltration_zero (n : ℕ) : O.hodgeFiltration n 0 = ⊤ := by
  classical
  rw [hodgeFiltration_eq_ker, Finset.filter_true_of_mem (by simp)]
  refine LinearMap.ker_eq_top.2 ?_
  simpa [Finset.prod_map] using O.aeval_typeMap n

/-- There are no types `(b, c)` of degree `n` with `b > n`. -/
theorem hodgeFiltration_of_lt {n : ℕ} {a : ℤ} (h : n < a) : O.hodgeFiltration n a = ⊥ := by
  classical
  rw [hodgeFiltration_eq_ker, Finset.filter_false_of_mem, Finset.prod_empty, map_one]
  · exact LinearMap.ker_id
  · simp only [Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply, Set.mem_Ici, not_le]
    rintro _ ⟨b, hb, rfl⟩
    omega

end HodgeOperators

end FurtherNotions.WeightFiltration
