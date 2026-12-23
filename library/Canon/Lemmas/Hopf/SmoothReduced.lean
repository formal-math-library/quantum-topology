/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Hopf.UnipotentPoints
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Smooth algebras over an algebraically closed field are reduced

Let `S` be a formally smooth algebra over a field `K` and `m` the kernel of a `K`-point of `S`.
A derivation at the point integrates to an algebra map from `S` to `K[X] / (X ^ n)`, a curve
through the point.  If a nilpotent element `t` lies in `m ^ j`, its class modulo `m ^ (j + 1)`
is a homogeneous polynomial of degree `j` in a basis of `m / m ^ 2`; along the curve with
tangent vector `a` the element `t` has the leading term `P a * X ^ j`, which must vanish since
`t` is nilpotent.  Over an infinite field this gives `P = 0`, so that `t` lies in every power
of `m`, and Krull's intersection theorem finishes the proof.

* `HopfPoint.mem_pow_ker_of_isNilpotent`: a nilpotent element lies in every power of the kernel
  of a `K`-point.
* `HopfPoint.isReduced_of_formallySmooth`: a formally smooth algebra of finite type over an
  algebraically closed field is reduced.
* `HopfPoint.eq_zero_of_forall_algHom_eq_zero_of_smooth`: in a smooth algebra over an
  algebraically closed field, an element that vanishes at all points is zero.
-/

namespace HopfPoint

section SmoothReduced

variable {K : Type*} [Field K] {S : Type*} [CommRing S] [Algebra K S]

/-- A linear form on an algebra `S` over a field `K` that vanishes at `1` and on the square of
the kernel of a `K`-point `ε` is a derivation at `ε`. -/
theorem leibniz_of_forall_mem_sq (ε : S →ₐ[K] K) (l : S →ₗ[K] K) (h1 : l 1 = 0)
    (h2 : ∀ z ∈ RingHom.ker ε ^ 2, l z = 0) (a b : S) :
    l (a * b) = ε a * l b + ε b * l a := by
  have h2' : l ((a - ε a • 1) * (b - ε b • 1)) = 0 :=
    h2 _ (by
      rw [pow_two]
      exact Ideal.mul_mem_mul (by simp [RingHom.mem_ker]) (by simp [RingHom.mem_ker]))
  have h3 : a * b = (a - ε a • 1) * (b - ε b • 1) + ε a • b + ε b • a - (ε a * ε b) • 1 := by
    simp only [Algebra.smul_def, mul_one, map_mul]
    ring
  rw [h3, map_sub, map_add, map_add, h2', map_smul, map_smul, map_smul, h1]
  simp

/-- The value of a homogeneous polynomial of degree `j` at elements of an ideal lies in the
`j`-th power of the ideal. -/
theorem aeval_mem_pow_of_isHomogeneous {d : ℕ} {P : MvPolynomial (Fin d) K} {j : ℕ}
    (hP : P.IsHomogeneous j) (I : Ideal S) {x : Fin d → S} (hx : ∀ i, x i ∈ I) :
    MvPolynomial.aeval x P ∈ I ^ j := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Ideal.sum_mem _ fun s hs => Ideal.mul_mem_left _ _ ?_
  have hj : j = ∑ i, s i := by
    rw [hP.degree_eq_sum_deg_support hs]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simpa using hi
  rw [hj, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (hx i) _

/-- A homogeneous polynomial of degree `j` scales by the `j`-th power: its value at the
multiples `X * c i` is `X ^ j` times its value at the `c i`. -/
theorem aeval_mul_of_isHomogeneous {d : ℕ} {P : MvPolynomial (Fin d) K} {j : ℕ}
    (hP : P.IsHomogeneous j) (X : S) (c : Fin d → S) :
    MvPolynomial.aeval (fun i => X * c i) P = X ^ j * MvPolynomial.aeval c P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.aeval_def,
    MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hj : j = ∑ i, s i := by
    rw [hP.degree_eq_sum_deg_support hs]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simpa using hi
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hj]
  ring

/-- Modulo the next power of the kernel `m` of a `K`-point, an element of `m ^ j` is the value
of a homogeneous polynomial of degree `j` at elements of `m` that span `m` modulo `m ^ 2`. -/
theorem exists_isHomogeneous_sub_mem (ε : S →ₐ[K] K) {d : ℕ} (x : Fin d → S)
    (hx : ∀ i, x i ∈ RingHom.ker ε)
    (hspan : ∀ y ∈ RingHom.ker ε, ∃ c : Fin d → K, y - ∑ i, c i • x i ∈ RingHom.ker ε ^ 2)
    (j : ℕ) {t : S} (ht : t ∈ RingHom.ker ε ^ j) :
    ∃ P : MvPolynomial (Fin d) K, P.IsHomogeneous j ∧
      t - MvPolynomial.aeval x P ∈ RingHom.ker ε ^ (j + 1) := by
  induction j generalizing t with
  | zero =>
    refine ⟨MvPolynomial.C (ε t), MvPolynomial.isHomogeneous_C _ _, ?_⟩
    rw [MvPolynomial.aeval_C, zero_add, pow_one, RingHom.mem_ker, map_sub, AlgHom.commutes]
    exact sub_self _
  | succ j ih =>
    rw [pow_succ] at ht
    refine Submodule.mul_induction_on ht (fun u hu y hy => ?_) (fun u v hu hv => ?_)
    · obtain ⟨P, hP, hPu⟩ := ih hu
      obtain ⟨c, hc⟩ := hspan y hy
      refine ⟨P * ∑ i, MvPolynomial.C (c i) * MvPolynomial.X i,
        hP.mul (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ =>
          MvPolynomial.isHomogeneous_C_mul_X _ _), ?_⟩
      have h1 : MvPolynomial.aeval x (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i) =
          ∑ i, c i • x i := by
        simp [Algebra.smul_def]
      have h2 : u * y - MvPolynomial.aeval x (P * ∑ i, MvPolynomial.C (c i) * MvPolynomial.X i) =
          (u - MvPolynomial.aeval x P) * y +
            MvPolynomial.aeval x P * (y - ∑ i, c i • x i) := by
        rw [map_mul, h1]
        ring
      rw [h2]
      refine Ideal.add_mem _ ?_ ?_
      · rw [pow_succ (RingHom.ker ε) (j + 1)]
        exact Ideal.mul_mem_mul hPu hy
      · rw [show j + 1 + 1 = j + 2 from rfl, pow_add]
        exact Ideal.mul_mem_mul (aeval_mem_pow_of_isHomogeneous hP _ hx) hc
    · obtain ⟨P, hP, hPu⟩ := hu
      obtain ⟨P', hP', hPv⟩ := hv
      refine ⟨P + P', hP.add hP', ?_⟩
      rw [map_add, add_sub_add_comm]
      exact Ideal.add_mem _ hPu hPv

/-- The image of an element of `m ^ j`, for `m` the kernel of a `K`-point `ε`, under an algebra
map `ψ` that sends each `z` in `m` to `X * (l z + q * X)`: if the element is, modulo
`m ^ (j + 1)`, the value of a homogeneous polynomial `P` of degree `j` at elements `x i` of `m`,
then its image is `X ^ j * (P (l x) + r * X)` for some `r`. -/
theorem exists_map_eq_pow_mul (ε : S →ₐ[K] K) {d : ℕ} (x : Fin d → S)
    (hx : ∀ i, x i ∈ RingHom.ker ε) (l : S →ₗ[K] K) {Q : Type*} [CommRing Q] [Algebra K Q]
    (Xb : Q) (ψ : S →ₐ[K] Q)
    (hψ : ∀ z, ε z = 0 → ∃ q, ψ z = Xb * (algebraMap K Q (l z) + q * Xb))
    {P : MvPolynomial (Fin d) K} {j : ℕ} (hP : P.IsHomogeneous j) {t : S}
    (hPt : t - MvPolynomial.aeval x P ∈ RingHom.ker ε ^ (j + 1)) :
    ∃ r, ψ t = Xb ^ j * (algebraMap K Q (MvPolynomial.eval (fun i => l (x i)) P) + r * Xb) := by
  choose q hq using fun i => hψ (x i) (hx i)
  -- the image of the homogeneous part
  have h1 : ψ (MvPolynomial.aeval x P) =
      Xb ^ j * MvPolynomial.aeval (fun i => algebraMap K Q (l (x i)) + q i * Xb) P := by
    rw [MvPolynomial.comp_aeval_apply, ← aeval_mul_of_isHomogeneous hP,
      show (fun i => ψ (x i)) = fun i => Xb * (algebraMap K Q (l (x i)) + q i * Xb) from
        funext hq]
  -- the image of the remainder
  obtain ⟨r1, hr1⟩ : ∃ r, ψ (t - MvPolynomial.aeval x P) = r * Xb ^ (j + 1) := by
    have hle : Ideal.map ψ (RingHom.ker ε ^ (j + 1)) ≤ Ideal.span {Xb ^ (j + 1)} := by
      rw [Ideal.map_pow, ← Ideal.span_singleton_pow Xb (j + 1)]
      refine Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun z hz => ?_) _
      obtain ⟨q', hq'⟩ := hψ z hz
      rw [Ideal.mem_comap, hq']
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (hle (Ideal.mem_map_of_mem ψ hPt))
    exact ⟨r, hr.symm⟩
  -- the value modulo `X`
  obtain ⟨r2, hr2⟩ : ∃ r, MvPolynomial.aeval (fun i => algebraMap K Q (l (x i)) + q i * Xb) P =
      algebraMap K Q (MvPolynomial.eval (fun i => l (x i)) P) + r * Xb := by
    have key : (Ideal.Quotient.mkₐ K (Ideal.span {Xb})).comp
        (MvPolynomial.aeval (fun i => algebraMap K Q (l (x i)) + q i * Xb)) =
        ((Ideal.Quotient.mkₐ K (Ideal.span {Xb})).comp (Algebra.ofId K Q)).comp
          (MvPolynomial.aeval (fun i => l (x i))) := by
      refine MvPolynomial.algHom_ext fun i => ?_
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_mul,
        Ideal.Quotient.mkₐ_eq_mk, Algebra.ofId_apply]
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self Xb), mul_zero,
        add_zero]
    have h := congrArg (fun f => f P) key
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Algebra.ofId_apply] at h
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at h
    obtain ⟨r, hr⟩ := h
    have h' : MvPolynomial.eval (fun i => l (x i)) P =
        MvPolynomial.aeval (fun i => l (x i)) P := rfl
    exact ⟨r, by rw [h']; linear_combination -hr⟩
  refine ⟨r2 + r1, ?_⟩
  have h : ψ t = ψ (MvPolynomial.aeval x P) + ψ (t - MvPolynomial.aeval x P) := by
    rw [← map_add, add_sub_cancel]
  rw [h, h1, hr1, hr2]
  ring

open Polynomial in
/-- In a formally smooth algebra over an infinite field, a nilpotent element lies in every power
of the kernel `m` of a `K`-point, provided `m / m ^ 2` has a finite basis `x` with dual
derivations `l`. -/
theorem mem_pow_ker_of_isNilpotent_aux [Infinite K] [Algebra.FormallySmooth K S] (ε : S →ₐ[K] K)
    {d : ℕ} (x : Fin d → S) (hx : ∀ i, x i ∈ RingHom.ker ε)
    (l : Fin d → S →ₗ[K] K) (hl1 : ∀ i, l i 1 = 0)
    (hl2 : ∀ i, ∀ z ∈ RingHom.ker ε ^ 2, l i z = 0)
    (hlx : ∀ i i', l i (x i') = if i = i' then 1 else 0)
    (hspan : ∀ y ∈ RingHom.ker ε, ∃ c : Fin d → K, y - ∑ i, c i • x i ∈ RingHom.ker ε ^ 2)
    {t : S} (ht : IsNilpotent t) (j : ℕ) : t ∈ RingHom.ker ε ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨P, hP, hPt⟩ := exists_isHomogeneous_sub_mem ε x hx hspan j ih
    obtain ⟨N, hN⟩ := ht
    suffices hP0 : P = 0 by simpa [hP0] using hPt
    refine MvPolynomial.funext fun a => ?_
    rw [map_zero]
    -- the derivation with the values `a` at `x`
    have hla1 : (∑ i, a i • l i) 1 = 0 := by simp [hl1]
    have hla2 : ∀ z ∈ RingHom.ker ε ^ 2, (∑ i, a i • l i) z = 0 := fun z hz => by
      simp [hl2 _ z hz]
    have hlax : (fun i' => (∑ i, a i • l i) (x i')) = a := by
      funext i'
      simp [hlx]
    have hXnil : IsNilpotent
        (Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ (j * N + 1)}) X) :=
      ⟨j * N + 1, by
        rw [← map_pow]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)⟩
    obtain ⟨ψ, hψ⟩ := exists_lift_of_derivation ε (∑ i, a i • l i)
      (leibniz_of_forall_mem_sq ε _ hla1 hla2) hXnil
    obtain ⟨r, hr⟩ := exists_map_eq_pow_mul ε x hx (∑ i, a i • l i) _ ψ hψ hP hPt
    rw [hlax] at hr
    obtain ⟨q0, rfl⟩ := Ideal.Quotient.mk_surjective r
    have h5 : Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ (j * N + 1)})
        ((X ^ j * (C (MvPolynomial.eval a P) + q0 * X)) ^ N) = 0 := by
      have h : ψ t = Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ (j * N + 1)})
          (X ^ j * (C (MvPolynomial.eval a P) + q0 * X)) := by
        rw [hr]
        simp only [map_mul, map_add, map_pow]
        rfl
      rw [map_pow, ← h, ← map_pow, hN, map_zero]
    have h6 : (X : K[X]) ^ (j * N + 1) ∣ (X ^ j * (C (MvPolynomial.eval a P) + q0 * X)) ^ N :=
      Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h5)
    rw [mul_pow, ← pow_mul, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero), X_dvd_iff,
      coeff_zero_eq_eval_zero] at h6
    simp only [eval_pow, eval_add, eval_C, eval_mul, eval_X, mul_zero, add_zero] at h6
    exact IsNilpotent.eq_zero ⟨N, h6⟩

/-- In a formally smooth algebra over an infinite field `K`, a nilpotent element lies in every
power of the kernel of a `K`-point, if this kernel is finitely generated. -/
theorem mem_pow_ker_of_isNilpotent [Infinite K] [Algebra.FormallySmooth K S] (ε : S →ₐ[K] K)
    (hfg : (RingHom.ker ε).FG) {t : S} (ht : IsNilpotent t) (j : ℕ) : t ∈ RingHom.ker ε ^ j := by
  classical
  set W : Submodule K S := (K ∙ (1 : S)) ⊔ (RingHom.ker ε ^ 2).restrictScalars K with hW
  have h1W : (1 : S) ∈ W := Submodule.mem_sup_left (Submodule.mem_span_singleton_self 1)
  have h2W : ∀ z ∈ RingHom.ker ε ^ 2, z ∈ W := fun z hz => Submodule.mem_sup_right hz
  have hπ1 : W.mkQ 1 = 0 := (Submodule.Quotient.mk_eq_zero W).2 h1W
  have hπ2 : ∀ z ∈ RingHom.ker ε ^ 2, W.mkQ z = 0 := fun z hz =>
    (Submodule.Quotient.mk_eq_zero W).2 (h2W z hz)
  -- the quotient is finite-dimensional
  obtain ⟨s, hs⟩ := hfg
  have hker : ∀ y ∈ RingHom.ker ε, W.mkQ y ∈ Submodule.span K (W.mkQ '' (s : Set S)) := by
    intro y hy
    rw [← hs] at hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul r y hy hy' =>
      have hy0 : y ∈ RingHom.ker ε := hs ▸ hy
      have h : r • y = ε r • y + (r - ε r • 1) * y := by
        rw [smul_eq_mul, Algebra.smul_def (ε r) y, Algebra.smul_def (ε r) (1 : S)]
        ring
      have hmem : (r - ε r • 1) * y ∈ RingHom.ker ε ^ 2 := by
        rw [pow_two]
        exact Ideal.mul_mem_mul (by simp [RingHom.mem_ker]) hy0
      rw [h, map_add, map_smul, hπ2 ((r - ε r • 1) * y) hmem, add_zero]
      exact Submodule.smul_mem _ _ hy'
  have hfin : Module.Finite K (S ⧸ W) := by
    refine ⟨⟨s.image W.mkQ, ?_⟩⟩
    rw [Finset.coe_image, eq_top_iff]
    rintro v -
    obtain ⟨a, rfl⟩ := W.mkQ_surjective v
    have h : a = ε a • 1 + (a - ε a • 1) := by ring
    rw [h, map_add, map_smul, hπ1, smul_zero, zero_add]
    exact hker _ (by simp [RingHom.mem_ker])
  -- a basis of the quotient, lifted to the kernel, and the dual derivations
  let b := Module.finBasis K (S ⧸ W)
  choose y hy using fun i => W.mkQ_surjective (b i)
  have hx : ∀ i, y i - ε (y i) • 1 ∈ RingHom.ker ε := fun i => by simp [RingHom.mem_ker]
  have hπx : ∀ i, W.mkQ (y i - ε (y i) • 1) = b i := fun i => by
    rw [map_sub, map_smul, hπ1, smul_zero, sub_zero, hy]
  refine mem_pow_ker_of_isNilpotent_aux ε (fun i => y i - ε (y i) • 1) hx
    (fun i => (b.coord i).comp W.mkQ) (fun i => ?_) (fun i z hz => ?_) (fun i i' => ?_)
    (fun z hz => ?_) ht j
  · rw [LinearMap.comp_apply, hπ1, map_zero]
  · rw [LinearMap.comp_apply, hπ2 z hz, map_zero]
  · rw [LinearMap.comp_apply, hπx, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    simp only [eq_comm]
  · refine ⟨fun i => b.repr (W.mkQ z) i, ?_⟩
    have h0 : W.mkQ (z - ∑ i, b.repr (W.mkQ z) i • (y i - ε (y i) • 1)) = 0 := by
      rw [map_sub, map_sum]
      simp only [map_smul, hπx]
      rw [b.sum_repr, sub_self]
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 ((Submodule.Quotient.mk_eq_zero W).1 h0)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    have hεv : ε v = 0 := RingHom.mem_ker.1 (Ideal.pow_le_self two_ne_zero hv)
    have hc : c = 0 := by
      have h' := congrArg ε huv
      rw [map_add, map_smul, map_one, hεv, add_zero, smul_eq_mul, mul_one, map_sub,
        RingHom.mem_ker.1 hz, map_sum, zero_sub] at h'
      rw [h', neg_eq_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, RingHom.mem_ker.1 (hx i), smul_zero]
    rw [hc, zero_smul, zero_add] at huv
    exact huv ▸ hv

/-- A smooth algebra over an algebraically closed field is reduced. -/
theorem isReduced_of_formallySmooth [IsAlgClosed K] [Algebra.FiniteType K S]
    [Algebra.FormallySmooth K S] : IsReduced S := by
  have hN : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing K S
  have hJ : IsJacobsonRing S := isJacobsonRing_of_finiteType (A := K)
  refine ⟨fun t ht => ?_⟩
  by_contra ht0
  have hI : (Submodule.span S {t}).annihilator ≠ ⊤ := by
    intro h
    have h1 : (1 : S) ∈ (Submodule.span S {t}).annihilator := h ▸ Submodule.mem_top
    rw [Submodule.mem_annihilator_span_singleton, one_smul] at h1
    exact ht0 h1
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal _ hI
  let _ : Field (S ⧸ m) := Ideal.Quotient.field m
  have h1 : Algebra.FiniteType K (S ⧸ m) :=
    .of_surjective (Ideal.Quotient.mkₐ K m) (Ideal.Quotient.mkₐ_surjective K m)
  have h2 : Module.Finite K (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing K _
  have hbij : Function.Bijective (algebraMap K (S ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e : K ≃ₐ[K] (S ⧸ m) := AlgEquiv.ofBijective (Algebra.ofId K _) hbij
  let ε : S →ₐ[K] K := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K m)
  have hε : RingHom.ker ε = m := by
    ext z
    rw [RingHom.mem_ker]
    change e.symm (Ideal.Quotient.mk m z) = 0 ↔ _
    rw [EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hmem : t ∈ (⨅ i : ℕ, m ^ i • ⊤ : Submodule S S) := by
    rw [Submodule.mem_iInf]
    intro i
    rw [smul_eq_mul, Ideal.mul_top, ← hε]
    exact mem_pow_ker_of_isNilpotent ε (hε ▸ IsNoetherian.noetherian m) ht i
  obtain ⟨r, hr⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff m t).1 hmem
  have h3 : (1 - (r : S)) ∈ (Submodule.span S {t}).annihilator := by
    rw [Submodule.mem_annihilator_span_singleton, sub_smul, one_smul, hr, sub_self]
  have h4 : (1 : S) ∈ m := by
    have := m.add_mem (hIm h3) r.2
    rwa [sub_add_cancel] at this
  exact hm.ne_top ((Ideal.eq_top_iff_one m).2 h4)

/-- A form of the Nullstellensatz: in a smooth algebra over an algebraically closed field `K`,
an element that vanishes at every `K`-point is zero. -/
theorem eq_zero_of_forall_algHom_eq_zero_of_smooth [IsAlgClosed K] [Algebra.Smooth K S] {c : S}
    (hc : ∀ φ : S →ₐ[K] K, φ c = 0) : c = 0 := by
  have h3 : IsReduced S := isReduced_of_formallySmooth (K := K)
  exact (isNilpotent_of_forall_algHom_eq_zero K hc).eq_zero

end SmoothReduced

end HopfPoint
