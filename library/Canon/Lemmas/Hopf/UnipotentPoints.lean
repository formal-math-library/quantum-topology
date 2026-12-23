/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Hopf.AdditiveGroupCoordinate
import Canon.Lemmas.Hopf.CentralPoints
import Mathlib.GroupTheory.Solvable
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.Smooth.Pi
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Unipotent points, smooth subgroups and connected subgroups of affine group schemes

Facts used to test notions on the unipotent radical of an affine algebraic group `Spec A` over
a field `k`, given by a commutative Hopf algebra `A`, and of its base change `K ⊗[k] A` to an
extension `K` of `k`.

* `HopfPoint.ker_eq_bot_of_forall_isNilpotent`: a formally smooth algebra over a field with a
  rational point whose ideal is finitely generated and nil is the field itself.
* `HopfPoint.ker_counit_le_of_forall_eq_counit`: over an algebraically closed field, a smooth
  subgroup whose only point is the unit is the trivial subgroup.
* `HopfPoint.translate`: right translation by a point on the coordinate ring, and
  `HopfPoint.exists_pow_sub_one_eq_zero_of_adjoin`: it is locally unipotent as soon as it is so
  on generators.
* `HopfPoint.ga_exists_pow_sub_one_eq_zero`: every point of the additive group is unipotent;
  `HopfPoint.gm_eq_counit_of_forall_exists_pow`: the only unipotent point of the multiplicative
  group is the unit.
* `HopfPoint.Constant.ker_counit_le_of_connectedSpace`: a connected subgroup of a finite
  constant group is trivial.
-/

open scoped TensorProduct LaurentPolynomial

open WithConv

namespace HopfPoint

section Smooth

variable {K : Type*} [Field K] {S : Type*} [CommRing S] [Algebra K S]

/-- A derivation `l` of a formally smooth algebra `S` over a field `K` at a `K`-point `ε`, a
linear form with `l (a * b) = ε a * l b + ε b * l a`, integrates along every nilpotent element
`x` of a `K`-algebra `Q`: there is an algebra map `S → Q` that sends each `t` in the kernel of
`ε` to `x * (l t + q * x)` for some `q`. -/
theorem exists_lift_of_derivation [Algebra.FormallySmooth K S] (ε : S →ₐ[K] K)
    (l : S →ₗ[K] K) (hl : ∀ a b, l (a * b) = ε a * l b + ε b * l a)
    {Q : Type*} [CommRing Q] [Algebra K Q] {x : Q} (hx : IsNilpotent x) :
    ∃ ψ : S →ₐ[K] Q, ∀ t, ε t = 0 → ∃ q, ψ t = x * (algebraMap K Q (l t) + q * x) := by
  obtain ⟨n, hn⟩ := hx
  have hI : IsNilpotent (Ideal.span {x} ^ 2 : Ideal Q) := by
    refine ⟨n, ?_⟩
    rw [← pow_mul, Ideal.span_singleton_pow, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot,
      mul_comm, pow_mul, hn, zero_pow two_ne_zero]
  have hl1 : l 1 = 0 := by
    have h := hl 1 1
    simp only [mul_one, map_one, one_mul] at h
    exact left_eq_add.1 h
  let L : S →ₗ[K] Q :=
    (Algebra.linearMap K Q).comp ε.toLinearMap + (LinearMap.toSpanSingleton K Q x).comp l
  have hL : ∀ c, L c = algebraMap K Q (ε c) + algebraMap K Q (l c) * x := fun c => by
    simp [L, Algebra.smul_def]
  let g : S →ₐ[K] Q ⧸ (Ideal.span {x} ^ 2 : Ideal Q) :=
    AlgHom.ofLinearMap ((Ideal.Quotient.mkₐ K (Ideal.span {x} ^ 2 : Ideal Q)).toLinearMap.comp L)
      (by
        change Ideal.Quotient.mk _ (L 1) = 1
        rw [hL, hl1, map_one]
        simp)
      (fun a b => by
        change Ideal.Quotient.mk _ (L (a * b)) =
          Ideal.Quotient.mk _ (L a) * Ideal.Quotient.mk _ (L b)
        rw [← map_mul, Ideal.Quotient.eq]
        have h : L (a * b) - L a * L b =
            -(algebraMap K Q (l a) * algebraMap K Q (l b)) * x ^ 2 := by
          simp only [hL, hl, map_mul, map_add]
          ring
        rw [h]
        exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self x) 2))
  have hg : ∀ c, g c = Ideal.Quotient.mk _ (L c) := fun _ => rfl
  obtain ⟨ψ, hψ'⟩ : ∃ ψ : S →ₐ[K] Q, ∀ c, Ideal.Quotient.mk (Ideal.span {x} ^ 2) (ψ c) = g c :=
    ⟨Algebra.FormallySmooth.lift _ hI g, Algebra.FormallySmooth.mk_lift _ hI g⟩
  refine ⟨ψ, fun t ht => ?_⟩
  have hψ := hψ' t
  rw [hg, hL, ht, map_zero, zero_add, Ideal.Quotient.eq, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton'] at hψ
  obtain ⟨q, hq⟩ := hψ
  exact ⟨q, by linear_combination -hq⟩

open Polynomial in
/-- On a formally smooth algebra `S` over a field `K`, a derivation at a `K`-point `ε`, a linear
form `l` with `l (a * b) = ε a * l b + ε b * l a`, vanishes at every nilpotent element. -/
theorem derivation_eq_zero_of_isNilpotent [Algebra.FormallySmooth K S] (ε : S →ₐ[K] K)
    (l : S →ₗ[K] K) (hl : ∀ a b, l (a * b) = ε a * l b + ε b * l a) {t : S}
    (ht : IsNilpotent t) : l t = 0 := by
  have hεt : ε t = 0 := (ht.map ε).eq_zero
  obtain ⟨N, hN⟩ := ht
  have hx : IsNilpotent (Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ (N + 1)}) X) :=
    ⟨N + 1, by
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)⟩
  obtain ⟨ψ, hψ⟩ := exists_lift_of_derivation ε l hl hx
  obtain ⟨q', hq'⟩ := hψ t hεt
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q'
  have h0 : Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ (N + 1)})
      ((X * (C (l t) + q * X)) ^ N) = 0 := by
    have h : ψ t = Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ (N + 1)})
        (X * (C (l t) + q * X)) := by
      rw [hq']
      simp only [map_mul, map_add]
      rfl
    rw [map_pow, ← h, ← map_pow, hN, map_zero]
  have h1 : (X : K[X]) ^ (N + 1) ∣ (X * (C (l t) + q * X)) ^ N :=
    Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  rw [mul_pow, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero N X_ne_zero), X_dvd_iff,
    coeff_zero_eq_eval_zero] at h1
  simp only [eval_pow, eval_add, eval_C, eval_mul, eval_X, mul_zero, add_zero] at h1
  exact IsNilpotent.eq_zero ⟨N, h1⟩

/-- In a formally smooth algebra `S` over a field `K` with a `K`-point `ε`, every nilpotent
element lies in the square of the kernel of `ε`. -/
theorem mem_sq_ker_of_isNilpotent [Algebra.FormallySmooth K S] (ε : S →ₐ[K] K) {t : S}
    (ht : IsNilpotent t) : t ∈ RingHom.ker ε ^ 2 := by
  by_contra hmem
  have hεt : ε t = 0 := (ht.map ε).eq_zero
  let W : Submodule K S := (K ∙ (1 : S)) ⊔ (RingHom.ker ε ^ 2).restrictScalars K
  have htW : t ∉ W := by
    intro h
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 h
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have hεz : ε z = 0 := RingHom.mem_ker.1 (Ideal.pow_le_self two_ne_zero hz)
    have hc : c = 0 := by
      have h' := congrArg ε hyz
      rw [map_add, map_smul, map_one, hεz, hεt, add_zero, smul_eq_mul, mul_one] at h'
      exact h'
    rw [hc, zero_smul, zero_add] at hyz
    exact hmem (hyz ▸ hz)
  obtain ⟨l, hlt, hlW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem htW inferInstance
  have hl0 : ∀ w ∈ W, l w = 0 := fun w hw => by
    have h : l w ∈ W.map l := Submodule.mem_map_of_mem hw
    rwa [hlW, Submodule.mem_bot] at h
  have h1 : l 1 = 0 := hl0 1 (Submodule.mem_sup_left (Submodule.mem_span_singleton_self 1))
  refine hlt (derivation_eq_zero_of_isNilpotent ε l (fun a b => ?_) ht)
  have h2 : l ((a - ε a • 1) * (b - ε b • 1)) = 0 :=
    hl0 _ (Submodule.mem_sup_right (by
      change _ ∈ RingHom.ker ε ^ 2
      rw [pow_two]
      exact Ideal.mul_mem_mul (by simp [RingHom.mem_ker]) (by simp [RingHom.mem_ker])))
  have h3 : a * b = (a - ε a • 1) * (b - ε b • 1) + ε a • b + ε b • a - (ε a * ε b) • 1 := by
    simp only [Algebra.smul_def, mul_one, map_mul]
    ring
  rw [h3, map_sub, map_add, map_add, h2, map_smul, map_smul, map_smul, h1]
  simp

/-- A formally smooth algebra `S` over a field `K` with a `K`-point `ε` whose kernel is finitely
generated and consists of nilpotent elements is `K`: the kernel of `ε` is zero. -/
theorem ker_eq_bot_of_forall_isNilpotent [Algebra.FormallySmooth K S] (ε : S →ₐ[K] K)
    (hfg : (RingHom.ker ε).FG) (hnil : ∀ c ∈ RingHom.ker ε, IsNilpotent c) :
    RingHom.ker ε = ⊥ := by
  refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (RingHom.ker ε) (RingHom.ker ε) hfg
    (fun c hc => ?_) (fun c hc => ?_)
  · rw [smul_eq_mul, ← pow_two]
    exact mem_sq_ker_of_isNilpotent ε (hnil c hc)
  · exact Ideal.radical_le_jacobson (mem_nilradical.2 (hnil c hc))

/-- A form of the Nullstellensatz: in an algebra of finite type over a field `k`, an element
that vanishes at every point with values in an algebraically closed extension `K` of `k` is
nilpotent. -/
theorem isNilpotent_of_forall_algHom_eq_zero {k : Type*} [Field k] {S : Type*} [CommRing S]
    [Algebra k S] [Algebra.FiniteType k S] (K : Type*) [Field K] [Algebra k K] [IsAlgClosed K]
    {c : S} (hc : ∀ φ : S →ₐ[k] K, φ c = 0) : IsNilpotent c := by
  have hJ : IsJacobsonRing S := isJacobsonRing_of_finiteType (A := k)
  have hmem : c ∈ (⊥ : Ideal S).jacobson := by
    rw [Ideal.jacobson, Ideal.mem_sInf]
    rintro m ⟨-, hm⟩
    let _ : Field (S ⧸ m) := Ideal.Quotient.field m
    have h1 : Algebra.FiniteType k (S ⧸ m) :=
      .of_surjective (Ideal.Quotient.mkₐ k m) (Ideal.Quotient.mkₐ_surjective k m)
    have h2 : Module.Finite k (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
    let ψ : S ⧸ m →ₐ[k] K := IsAlgClosed.lift
    have h3 : ψ (Ideal.Quotient.mk m c) = 0 := hc (ψ.comp (Ideal.Quotient.mkₐ k m))
    rw [map_eq_zero_iff ψ ψ.toRingHom.injective] at h3
    exact Ideal.Quotient.eq_zero_iff_mem.1 h3
  rw [← Ideal.radical_eq_jacobson] at hmem
  exact mem_nilradical.1 hmem

end Smooth

section Connected

/-- In a ring with connected prime spectrum, the only idempotents are `0` and `1`. -/
theorem eq_zero_or_eq_one_of_connectedSpace {R : Type*} [CommRing R]
    [ConnectedSpace (PrimeSpectrum R)] {e : R} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have key : ∀ f : R, IsIdempotentElem f →
      (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) = ∅ → f = 0 := fun f hf h => by
    have h' : PrimeSpectrum.basicOpen f = ⊥ := TopologicalSpace.Opens.ext h
    obtain ⟨n, hn⟩ := (PrimeSpectrum.basicOpen_eq_bot_iff f).1 h'
    rw [← hf.pow_succ_eq n, pow_succ, hn, zero_mul]
  have hclopen : IsClopen (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum R)) :=
    PrimeSpectrum.isClopen_iff.2 ⟨e, he, rfl⟩
  rcases isClopen_iff.1 hclopen with h | h
  · exact Or.inl (key e he h)
  · right
    have h2 : (PrimeSpectrum.basicOpen ((1 - e) * e) : Set (PrimeSpectrum R)) =
        (PrimeSpectrum.basicOpen (1 - e) : Set (PrimeSpectrum R)) ∩
          (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum R)) := by
      rw [PrimeSpectrum.basicOpen_mul]
      rfl
    have h3 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
    rw [h3, h, Set.inter_univ] at h2
    have h4 : (PrimeSpectrum.basicOpen (0 : R) : Set (PrimeSpectrum R)) = ∅ := by
      simp
    exact (sub_eq_zero.1 (key _ he.one_sub (h2.symm.trans h4))).symm

/-- If the quotient of a ring by an ideal `J` has connected prime spectrum and `e` is idempotent
modulo `J`, then `e` or `1 - e` lies in `J`. -/
theorem mem_or_one_sub_mem_of_connectedSpace {R : Type*} [CommRing R] (J : Ideal R)
    [ConnectedSpace (PrimeSpectrum (R ⧸ J))] {e : R} (he : e * e - e ∈ J) :
    e ∈ J ∨ 1 - e ∈ J := by
  have hq : IsIdempotentElem (Ideal.Quotient.mk J e) := by
    change Ideal.Quotient.mk J e * Ideal.Quotient.mk J e = Ideal.Quotient.mk J e
    rw [← map_mul, Ideal.Quotient.eq]
    exact he
  rcases eq_zero_or_eq_one_of_connectedSpace hq with h | h
  · exact Or.inl (Ideal.Quotient.eq_zero_iff_mem.1 h)
  · exact Or.inr (by rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, h, sub_self])

end Connected

section Trivial

/-- A smooth subgroup of an affine algebraic group over a field `k` whose only point in an
algebraically closed extension `K` of `k` is the unit is the trivial subgroup: its ideal
contains the augmentation ideal. -/
theorem ker_counit_le_of_forall_algHom_eq {k : Type*} [Field k] {A : Type*} [CommRing A]
    [HopfAlgebra k A] [Algebra.FiniteType k A] (K : Type*) [Field K] [Algebra k K]
    [IsAlgClosed K] {I : Ideal A} (hI : I.IsHopfIdeal k) [Algebra.FormallySmooth k (A ⧸ I)]
    (h1 : ∀ φ : A →ₐ[k] K, (∀ a ∈ I, φ a = 0) →
      ∀ a, φ a = algebraMap k K (Bialgebra.counitAlgHom k A a)) :
    RingHom.ker (Bialgebra.counitAlgHom k A) ≤ I := by
  have hle : ∀ a ∈ I, Bialgebra.counitAlgHom k A a = 0 := fun a ha => hI.counit_eq_zero ha
  have hft : Algebra.FiniteType k (A ⧸ I) :=
    .of_surjective (Ideal.Quotient.mkₐ k I) (Ideal.Quotient.mkₐ_surjective k I)
  have hnoeth : IsNoetherianRing (A ⧸ I) := Algebra.FiniteType.isNoetherianRing k _
  have hker : RingHom.ker (Ideal.Quotient.liftₐ I (Bialgebra.counitAlgHom k A) hle) = ⊥ := by
    refine ker_eq_bot_of_forall_isNilpotent _ (IsNoetherian.noetherian _) (fun c hc => ?_)
    refine isNilpotent_of_forall_algHom_eq_zero (k := k) K (fun φ => ?_)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    have hφ := h1 (φ.comp (Ideal.Quotient.mkₐ k I)) (fun b hb => by
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 hb,
        map_zero]) a
    have hc' : Bialgebra.counitAlgHom k A a = 0 := hc
    rw [hc', map_zero] at hφ
    exact hφ
  intro x hx
  have h2 : Ideal.Quotient.mk I x ∈
      RingHom.ker (Ideal.Quotient.liftₐ I (Bialgebra.counitAlgHom k A) hle) := hx
  rwa [hker, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at h2

/-- Over an algebraically closed field `K`, a smooth subgroup of an affine algebraic group
whose only point in `K` is the unit is the trivial subgroup: its ideal contains the
augmentation ideal. -/
theorem ker_counit_le_of_forall_eq_counit {K : Type*} [Field K] {B : Type*} [CommRing B]
    [HopfAlgebra K B] [IsAlgClosed K] [Algebra.FiniteType K B] {J : Ideal B}
    (hJ : J.IsHopfIdeal K) [Algebra.FormallySmooth K (B ⧸ J)]
    (h1 : ∀ h : B →ₐ[K] K, (∀ b ∈ J, h b = 0) → h = Bialgebra.counitAlgHom K B) :
    RingHom.ker (Bialgebra.counitAlgHom K B) ≤ J :=
  ker_counit_le_of_forall_algHom_eq (k := K) K hJ fun φ hφ a => by rw [h1 φ hφ]; rfl

end Trivial

section LocallyUnipotent

variable {K : Type*} [CommRing K] {B : Type*} [CommRing B] [Algebra K B] (ρ : B →ₐ[K] B)

/-- The difference of an algebra endomorphism and the identity, on an element. -/
theorem sub_one_apply (b : B) : (ρ.toLinearMap - 1) b = ρ b - b :=
  rfl

/-- If a power of `ρ - 1` kills an element, so does every higher power. -/
theorem pow_sub_one_eq_zero_of_le {b : B} {n n' : ℕ}
    (hn : ((ρ.toLinearMap - 1) ^ n) b = 0) (h : n ≤ n') : ((ρ.toLinearMap - 1) ^ n') b = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, pow_add, Module.End.mul_apply, hn, map_zero]

/-- For an algebra endomorphism `ρ`, if `(ρ - 1) ^ i` kills `a` and `(ρ - 1) ^ j` kills `b`,
then `(ρ - 1) ^ (i + j)` kills `a * b`. -/
theorem pow_sub_one_mul_eq_zero (m : ℕ) : ∀ (a b : B) (i j : ℕ), i + j ≤ m →
    ((ρ.toLinearMap - 1) ^ i) a = 0 → ((ρ.toLinearMap - 1) ^ j) b = 0 →
    ((ρ.toLinearMap - 1) ^ m) (a * b) = 0 := by
  induction m with
  | zero =>
    intro a b i j hij ha hb
    obtain rfl : i = 0 := by omega
    rw [pow_zero, Module.End.one_apply] at ha
    rw [ha, zero_mul, map_zero]
  | succ m ih =>
    intro a b i j hij ha hb
    rcases i with _ | i
    · rw [pow_zero, Module.End.one_apply] at ha
      rw [ha, zero_mul, map_zero]
    rcases j with _ | j
    · rw [pow_zero, Module.End.one_apply] at hb
      rw [hb, mul_zero, map_zero]
    have hD : (ρ.toLinearMap - 1) (a * b) = (ρ.toLinearMap - 1) a * (ρ.toLinearMap - 1) b +
        (ρ.toLinearMap - 1) a * b + a * (ρ.toLinearMap - 1) b := by
      simp only [sub_one_apply, map_mul]
      ring
    have ha' := ha
    have hb' := hb
    rw [pow_succ, Module.End.mul_apply] at ha' hb'
    rw [pow_succ, Module.End.mul_apply, hD, map_add, map_add,
      ih _ _ i j (by omega) ha' hb', ih _ _ i (j + 1) (by omega) ha' hb,
      ih _ _ (i + 1) j (by omega) ha hb', add_zero, add_zero]

/-- An algebra endomorphism `ρ` such that a power of `ρ - 1` kills each element of a generating
set is locally unipotent: a power of `ρ - 1` kills each element. -/
theorem exists_pow_sub_one_eq_zero_of_adjoin {s : Set B} (hs : Algebra.adjoin K s = ⊤)
    (h : ∀ x ∈ s, ∃ n : ℕ, ((ρ.toLinearMap - 1) ^ n) x = 0) (b : B) :
    ∃ n : ℕ, ((ρ.toLinearMap - 1) ^ n) b = 0 := by
  have hb : b ∈ Algebra.adjoin K s := hs ▸ Algebra.mem_top
  induction hb using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap c => exact ⟨1, by rw [pow_one, sub_one_apply, AlgHom.commutes, sub_self]⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    exact ⟨max n m, by
      rw [map_add, pow_sub_one_eq_zero_of_le ρ hn (le_max_left _ _),
        pow_sub_one_eq_zero_of_le ρ hm (le_max_right _ _), add_zero]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    exact ⟨n + m, pow_sub_one_mul_eq_zero ρ _ x y n m le_rfl hn hm⟩

end LocallyUnipotent

section Translation

variable {K : Type*} [Field K] {B : Type*} [CommRing B] [HopfAlgebra K B]

/-- Right translation by a point `h` of the affine group scheme `Spec B` with values in the
base field, on the coordinate ring: `b` goes to the sum of the `h b₂ • b₁`. -/
noncomputable def translate (h : B →ₐ[K] K) : B →ₐ[K] B :=
  (Algebra.TensorProduct.rid K K B).toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id K B) h).comp (Bialgebra.comulAlgHom K B))

/-- Right translation by the unit, the counit, is the identity. -/
theorem translate_counit : translate (Bialgebra.counitAlgHom K B) = AlgHom.id K B := by
  refine AlgHom.ext fun b => ?_
  have h : Algebra.TensorProduct.map (AlgHom.id K B) (Bialgebra.counitAlgHom K B)
      (Coalgebra.comul (R := K) b) = b ⊗ₜ[K] 1 :=
    Coalgebra.lTensor_counit_comul (R := K) b
  change Algebra.TensorProduct.rid K K B (Algebra.TensorProduct.map _ _ (Coalgebra.comul b)) = b
  rw [h, Algebra.TensorProduct.rid_tmul, one_smul]

end Translation

section BaseChange

variable {k : Type*} [Field k] {A : Type*} [CommRing A] [HopfAlgebra k A]
  {K : Type*} [Field K] [Algebra k K]

/-- Two `K`-algebra maps out of the base change `K ⊗[k] A` that agree on the elements `1 ⊗ a`
are equal. -/
theorem baseChange_algHom_ext {R : Type*} [CommRing R] [Algebra K R] {f g : K ⊗[k] A →ₐ[K] R}
    (h : ∀ a, f (1 ⊗ₜ a) = g (1 ⊗ₜ a)) : f = g := by
  refine AlgHom.ext fun t => ?_
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul c a =>
    have h1 : c ⊗ₜ[k] a = c • ((1 : K) ⊗ₜ[k] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h1, map_smul, map_smul, h]
  | add s t hs ht => rw [map_add, map_add, hs, ht]

/-- The counit of the base change on an element `1 ⊗ a`. -/
theorem counit_one_tmul (a : A) :
    Bialgebra.counitAlgHom K (K ⊗[k] A) (1 ⊗ₜ a) = algebraMap k K (Coalgebra.counit a) := by
  change Coalgebra.counit (R := K) ((1 : K) ⊗ₜ[k] a) = _
  rw [TensorProduct.counit_tmul]
  simp [Algebra.algebraMap_eq_smul_one]

/-- The only point of the base change of the trivial subgroup is the counit: a point of
`K ⊗[k] A` that vanishes on the elements `1 ⊗ a` with `a` in the augmentation ideal of `A` is
the counit. -/
theorem eq_counitAlgHom_of_forall_one_tmul {h : K ⊗[k] A →ₐ[K] K}
    (hh : ∀ a ∈ RingHom.ker (Bialgebra.counitAlgHom k A), h (1 ⊗ₜ[k] a) = 0) :
    h = Bialgebra.counitAlgHom K (K ⊗[k] A) := by
  refine baseChange_algHom_ext fun a => ?_
  have ha : a - algebraMap k A (Coalgebra.counit a) ∈
      RingHom.ker (Bialgebra.counitAlgHom k A) := by
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes]
    exact sub_self _
  have h1 := hh _ ha
  have h2 : (1 : K) ⊗ₜ[k] algebraMap k A (Coalgebra.counit a) =
      algebraMap K (K ⊗[k] A) (algebraMap k K (Coalgebra.counit a)) := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']
  rw [TensorProduct.tmul_sub, map_sub, h2, AlgHom.commutes, sub_eq_zero] at h1
  rw [counit_one_tmul, h1]
  rfl

/-- Right translation by a point of the base change `K ⊗[k] A`, on an element `1 ⊗ a`, in terms
of the coproduct of `a`: a term `a₁ ⊗ a₂` contributes `h (1 ⊗ a₂) ⊗ a₁`. -/
theorem translate_one_tmul (h : K ⊗[k] A →ₐ[K] K) (a : A) :
    translate h (1 ⊗ₜ[k] a) = TensorProduct.comm k A K
      (LinearMap.lTensor A
        ((h.restrictScalars k).comp Algebra.TensorProduct.includeRight).toLinearMap
        (Coalgebra.comul (R := k) a)) := by
  have key : ∀ t : A ⊗[k] A,
      Algebra.TensorProduct.rid K K (K ⊗[k] A)
        (Algebra.TensorProduct.map (AlgHom.id K (K ⊗[k] A)) h
          (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm k K k K K K A A
            (((1 : K) ⊗ₜ[K] (1 : K)) ⊗ₜ[k] t))) =
      TensorProduct.comm k A K (LinearMap.lTensor A
        ((h.restrictScalars k).comp Algebra.TensorProduct.includeRight).toLinearMap t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [TensorProduct.smul_tmul']
    | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]
  have h1 : Coalgebra.comul (R := K) ((1 : K) ⊗ₜ[k] a) =
      TensorProduct.AlgebraTensorModule.tensorTensorTensorComm k K k K K K A A
        (((1 : K) ⊗ₜ[K] (1 : K)) ⊗ₜ[k] Coalgebra.comul (R := k) a) := by
    rw [TensorProduct.comul_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  change Algebra.TensorProduct.rid K K (K ⊗[k] A) (Algebra.TensorProduct.map _ h
    (Coalgebra.comul (R := K) ((1 : K) ⊗ₜ[k] a))) = _
  rw [h1, key]

end BaseChange

section Cocomm

/-- In a commutative affine group scheme, one whose Hopf algebra is cocommutative, conjugation
is trivial on points. -/
theorem conj_eq_of_isCocomm {K : Type*} [CommRing K] {B : Type*} [CommRing B] [HopfAlgebra K B]
    [Coalgebra.IsCocomm K B] {R : Type*} [CommRing R] [Algebra K R]
    (g h : (WithConv (B →ₐ[K] R))ˣ) : g * h * g⁻¹ = h :=
  mul_inv_cancel_comm g h

/-- In a commutative affine group scheme, every subgroup of the group of points is
solvable. -/
theorem isSolvable_closure_of_isCocomm {K : Type*} [CommRing K] {B : Type*} [CommRing B]
    [HopfAlgebra K B] [Coalgebra.IsCocomm K B] {R : Type*} [CommRing R] [Algebra K R]
    (s : Set (WithConv (B →ₐ[K] R))ˣ) : Group.IsSolvable (Subgroup.closure s) :=
  Group.isSolvable_of_comm fun a b => mul_comm a b

/-- The subgroup generated by a set that contains at most the unit is solvable. -/
theorem isSolvable_closure_of_forall_eq_one {G : Type*} [Group G] {s : Set G}
    (h : ∀ x ∈ s, x = 1) : Group.IsSolvable (Subgroup.closure s) := by
  have h1 : ∀ a : Subgroup.closure s, a = 1 := fun a =>
    Subtype.ext ((Subgroup.mem_bot).1
      ((Subgroup.closure_le ⊥).2 (fun x hx => (Subgroup.mem_bot).2 (h x hx)) a.2))
  exact Group.isSolvable_of_comm fun a b => by rw [h1 a, h1 b]

end Cocomm

section TrivialSubgroup

variable (K : Type*) [Field K] (B : Type*) [CommRing B] [HopfAlgebra K B]

/-- The counit is surjective. -/
theorem counitAlgHom_surjective : Function.Surjective (Bialgebra.counitAlgHom K B) :=
  fun c => ⟨algebraMap K B c, AlgHom.commutes _ c⟩

/-- The trivial subgroup is smooth: the quotient by the augmentation ideal is the base
field. -/
theorem smooth_quotient_ker_counit :
    Algebra.Smooth K (B ⧸ RingHom.ker (Bialgebra.counitAlgHom K B)) :=
  have : Algebra.Smooth K K := ⟨inferInstance, inferInstance⟩
  Algebra.Smooth.of_equiv
    (Ideal.quotientKerAlgEquivOfSurjective (counitAlgHom_surjective K B)).symm

/-- The trivial subgroup is connected. -/
theorem connectedSpace_quotient_ker_counit :
    ConnectedSpace (PrimeSpectrum (B ⧸ RingHom.ker (Bialgebra.counitAlgHom K B))) := by
  have : (RingHom.ker (Bialgebra.counitAlgHom K B)).IsPrime := RingHom.ker_isPrime _
  infer_instance

variable {K B} in
/-- The only point of the trivial subgroup with values in the base field is the counit. -/
theorem eq_counitAlgHom_of_forall_mem_ker {h : B →ₐ[K] K}
    (hh : ∀ b ∈ RingHom.ker (Bialgebra.counitAlgHom K B), h b = 0) :
    h = Bialgebra.counitAlgHom K B := by
  refine AlgHom.ext fun b => ?_
  have hb : b - algebraMap K B (Bialgebra.counitAlgHom K B b) ∈
      RingHom.ker (Bialgebra.counitAlgHom K B) := by
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes]
    exact sub_self _
  have h1 := hh _ hb
  rw [map_sub, AlgHom.commutes, sub_eq_zero] at h1
  exact h1

/-- The quotient of a smooth algebra by the zero ideal is smooth. -/
theorem smooth_quotient_bot (S : Type*) [CommRing S] [Algebra K S] [Algebra.Smooth K S] :
    Algebra.Smooth K (S ⧸ (⊥ : Ideal S)) :=
  Algebra.Smooth.of_equiv (AlgEquiv.quotientBot K S).symm

/-- The quotient of a domain by the zero ideal has connected prime spectrum. -/
theorem connectedSpace_quotient_bot (S : Type*) [CommRing S] [IsDomain S] :
    ConnectedSpace (PrimeSpectrum (S ⧸ (⊥ : Ideal S))) := by
  have : (⊥ : Ideal S).IsPrime := Ideal.isPrime_bot
  infer_instance

end TrivialSubgroup

section Ga

open AdditiveGroup Polynomial

attribute [local instance] AdditiveGroup.bialgebra AdditiveGroup.hopfAlgebra

variable (k : Type) [Field k] (K : Type*) [Field K] [Algebra k K]

/-- The additive group is smooth. -/
instance ga_smooth : Algebra.Smooth k k[X] :=
  ⟨inferInstance, inferInstance⟩

/-- The base change of the coordinate ring of the additive group is a domain. -/
instance ga_isDomain : IsDomain (K ⊗[k] k[X]) :=
  (polyEquivTensor k K).symm.toMulEquiv.isDomain K[X]

/-- In the base change of the additive group, `1 ⊗ X` is not zero. -/
theorem ga_one_tmul_X_ne_zero : (1 : K) ⊗ₜ[k] (X : k[X]) ≠ 0 := fun h =>
  X_ne_zero (Algebra.TensorProduct.includeRight_injective (algebraMap k K).injective
    (h.trans (map_zero (Algebra.TensorProduct.includeRight : k[X] →ₐ[k] K ⊗[k] k[X])).symm))

/-- In the base change of the additive group, `1 ⊗ X` lies in the augmentation ideal. -/
theorem ga_counit_one_tmul_X :
    Bialgebra.counitAlgHom K (K ⊗[k] k[X]) ((1 : K) ⊗ₜ[k] (X : k[X])) = 0 := by
  rw [counit_one_tmul, counit_X, map_zero]

variable {k K} in
/-- Right translation by a point of the additive group adds the value of the point at `X` to
the coordinate `X`. -/
theorem ga_translate_one_tmul_X (h : K ⊗[k] k[X] →ₐ[K] K) :
    translate h ((1 : K) ⊗ₜ[k] (X : k[X])) =
      (1 : K) ⊗ₜ[k] (X : k[X]) + algebraMap K (K ⊗[k] k[X]) (h ((1 : K) ⊗ₜ[k] (X : k[X]))) := by
  have h1 : h ((1 : K) ⊗ₜ[k] (1 : k[X])) = 1 := map_one h
  rw [translate_one_tmul, comul_X]
  simp [Algebra.TensorProduct.algebraMap_apply, h1]

variable {k K} in
/-- Every point of the additive group is unipotent: right translation by it is locally
unipotent. -/
theorem ga_exists_pow_sub_one_eq_zero (h : K ⊗[k] k[X] →ₐ[K] K) (b : K ⊗[k] k[X]) :
    ∃ n : ℕ, (((translate h).toLinearMap - 1) ^ n) b = 0 := by
  refine exists_pow_sub_one_eq_zero_of_adjoin (translate h)
    (Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := K) {(X : k[X])} Polynomial.adjoin_X)
    ?_ b
  rintro x ⟨y, rfl : y = X, rfl⟩
  refine ⟨2, ?_⟩
  have h1 : ((translate h).toLinearMap - 1) ((1 : K) ⊗ₜ[k] (X : k[X])) =
      algebraMap K (K ⊗[k] k[X]) (h ((1 : K) ⊗ₜ[k] (X : k[X]))) := by
    rw [sub_one_apply, ga_translate_one_tmul_X, add_sub_cancel_left]
  change (((translate h).toLinearMap - 1) ^ (2 : ℕ)) ((1 : K) ⊗ₜ[k] (X : k[X])) = 0
  rw [pow_two, Module.End.mul_apply, h1, sub_one_apply, AlgHom.commutes, sub_self]

end Ga

section Gm

variable (k : Type*) [Field k] (K : Type*) [Field K] [Algebra k K]

/-- The multiplicative group is smooth: its coordinate ring is a localization of a polynomial
ring. -/
instance gm_smooth : Algebra.Smooth k k[T;T⁻¹] := by
  have h1 : IsScalarTower k (Polynomial k) k[T;T⁻¹] := IsScalarTower.of_algebraMap_eq fun c => by
    rw [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, Polynomial.toLaurent_C,
      LaurentPolynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  have h2 : Algebra.Smooth (Polynomial k) k[T;T⁻¹] :=
    Algebra.Smooth.of_isLocalization_Away (Polynomial.X : Polynomial k)
  have h3 : Algebra.Smooth k (Polynomial k) := ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.comp k (Polynomial k) k[T;T⁻¹]

/-- The base change of the coordinate ring of the multiplicative group is a domain. -/
instance gm_isDomain : IsDomain (K ⊗[k] k[T;T⁻¹]) :=
  (AddMonoidAlgebra.scalarTensorEquiv k (M := ℤ) K).toMulEquiv.isDomain K[T;T⁻¹]

variable {k K} in
/-- Right translation by a point of the multiplicative group multiplies the coordinate `T` by
the value of the point at `T`. -/
theorem gm_translate_one_tmul_T (h : K ⊗[k] k[T;T⁻¹] →ₐ[K] K) :
    translate h ((1 : K) ⊗ₜ[k] (LaurentPolynomial.T 1 : k[T;T⁻¹])) =
      h ((1 : K) ⊗ₜ[k] (LaurentPolynomial.T 1 : k[T;T⁻¹])) •
        ((1 : K) ⊗ₜ[k] (LaurentPolynomial.T 1 : k[T;T⁻¹])) := by
  rw [translate_one_tmul, LaurentPolynomial.comul_T]
  simp [TensorProduct.smul_tmul']

variable {k K} in
/-- A point of the multiplicative group with value `1` at the coordinate `T` is the unit. -/
theorem gm_eq_counit_of_apply_T (h : K ⊗[k] k[T;T⁻¹] →ₐ[K] K)
    (hT : h ((1 : K) ⊗ₜ[k] (LaurentPolynomial.T 1 : k[T;T⁻¹])) = 1) :
    h = Bialgebra.counitAlgHom K (K ⊗[k] k[T;T⁻¹]) := by
  have hεx : Bialgebra.counitAlgHom K (K ⊗[k] k[T;T⁻¹])
      ((1 : K) ⊗ₜ[k] (LaurentPolynomial.T 1 : k[T;T⁻¹])) = 1 := by
    rw [counit_one_tmul, LaurentPolynomial.counit_T, map_one]
  refine baseChange_algHom_ext fun a => ?_
  have h3 : ofAlgHom ((h.restrictScalars k).comp Algebra.TensorProduct.includeRight) =
      ofAlgHom (((Bialgebra.counitAlgHom K (K ⊗[k] k[T;T⁻¹])).restrictScalars k).comp
        Algebra.TensorProduct.includeRight) :=
    gm_ext (hT.trans hεx.symm)
  exact congrArg (fun u : (WithConv (k[T;T⁻¹] →ₐ[k] K))ˣ => u.val.ofConv a) h3

variable {k K} in
/-- The only unipotent point of the multiplicative group is the unit: a point by which right
translation is locally unipotent is the counit. -/
theorem gm_eq_counit_of_forall_exists_pow (h : K ⊗[k] k[T;T⁻¹] →ₐ[K] K)
    (hu : ∀ b : K ⊗[k] k[T;T⁻¹], ∃ n : ℕ, (((translate h).toLinearMap - 1) ^ n) b = 0) :
    h = Bialgebra.counitAlgHom K (K ⊗[k] k[T;T⁻¹]) := by
  set x : K ⊗[k] k[T;T⁻¹] := (1 : K) ⊗ₜ[k] (LaurentPolynomial.T 1 : k[T;T⁻¹]) with hx
  have hεx : Bialgebra.counitAlgHom K (K ⊗[k] k[T;T⁻¹]) x = 1 := by
    rw [hx, counit_one_tmul, LaurentPolynomial.counit_T, map_one]
  have hpow : ∀ n : ℕ, (((translate h).toLinearMap - 1) ^ n) x = (h x - 1) ^ n • x := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, one_smul, Module.End.one_apply]
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, sub_one_apply, gm_translate_one_tmul_T,
        ← hx, pow_succ, mul_smul, sub_smul, one_smul]
  obtain ⟨n, hn⟩ := hu x
  rw [hpow] at hn
  have h1 : (h x - 1) ^ n = 0 := by
    have h2 := congrArg (Bialgebra.counitAlgHom K (K ⊗[k] k[T;T⁻¹])) hn
    rwa [map_smul, hεx, map_zero, smul_eq_mul, mul_one] at h2
  exact gm_eq_counit_of_apply_T h (sub_eq_zero.1 (IsNilpotent.eq_zero ⟨n, h1⟩))

/-- In the base change of the multiplicative group, `1 ⊗ (T - 1)` lies in the augmentation
ideal. -/
theorem gm_counit_one_tmul_T_sub_one :
    Bialgebra.counitAlgHom K (K ⊗[k] k[T;T⁻¹])
      ((1 : K) ⊗ₜ[k] ((LaurentPolynomial.T 1 : k[T;T⁻¹]) - 1)) = 0 := by
  rw [counit_one_tmul, map_sub, LaurentPolynomial.counit_T, Bialgebra.counit_one, sub_self,
    map_zero]

/-- In the base change of the multiplicative group, `1 ⊗ (T - 1)` is not zero. -/
theorem gm_one_tmul_T_sub_one_ne_zero :
    (1 : K) ⊗ₜ[k] ((LaurentPolynomial.T 1 : k[T;T⁻¹]) - 1) ≠ 0 := fun h => by
  have h1 : (LaurentPolynomial.T 1 : k[T;T⁻¹]) - 1 = 0 :=
    Algebra.TensorProduct.includeRight_injective (algebraMap k K).injective
      (h.trans (map_zero (Algebra.TensorProduct.includeRight : k[T;T⁻¹] →ₐ[k] K ⊗[k] k[T;T⁻¹])).symm)
  exact T_sub_one_ne_zero k h1

/-- A point of the base change of an affine group scheme over `k` with values in the extension
`K`, given by a `k`-algebra map `A → K`. -/
noncomputable def baseChangePoint {A : Type*} [CommRing A] [Algebra k A] (φ : A →ₐ[k] K) :
    K ⊗[k] A →ₐ[K] K :=
  Algebra.TensorProduct.lift (Algebra.ofId K K) φ (fun _ _ => Commute.all _ _)

/-- The point given by an algebra map `φ`, on an element `1 ⊗ a`. -/
theorem baseChangePoint_one_tmul {A : Type*} [CommRing A] [Algebra k A] (φ : A →ₐ[k] K)
    (a : A) : baseChangePoint k K φ (1 ⊗ₜ[k] a) = φ a := by
  rw [baseChangePoint, Algebra.TensorProduct.lift_tmul, map_one, one_mul]

end Gm

namespace Constant

variable (k : Type*) [Field k] (K : Type*) [Field K] [Algebra k K]
  {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]

attribute [local instance] Hadic.FunctionMonoid.hopfAlgebra

/-- A connected closed subscheme of the base change of a finite constant group that contains
the unit is the trivial subgroup: an ideal `J` on which the counit vanishes and whose quotient
has connected prime spectrum contains the augmentation ideal. -/
theorem ker_counit_le_of_connectedSpace {J : Ideal (K ⊗[k] (Γ → k))}
    (hJ : ∀ b ∈ J, Bialgebra.counitAlgHom K (K ⊗[k] (Γ → k)) b = 0)
    [ConnectedSpace (PrimeSpectrum ((K ⊗[k] (Γ → k)) ⧸ J))] :
    RingHom.ker (Bialgebra.counitAlgHom K (K ⊗[k] (Γ → k))) ≤ J := by
  set e : K ⊗[k] (Γ → k) := (1 : K) ⊗ₜ[k] (Pi.single 1 1 : Γ → k) with he
  have hεe : Bialgebra.counitAlgHom K (K ⊗[k] (Γ → k)) e = 1 := by
    rw [he, counit_one_tmul]
    change algebraMap k K ((Pi.single 1 1 : Γ → k) 1) = 1
    rw [Pi.single_eq_same, map_one]
  have hidem : IsIdempotentElem e := by
    change e * e = e
    rw [he, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← Pi.single_mul, one_mul]
  have hmul : ∀ x : K ⊗[k] (Γ → k),
      x * e = Bialgebra.counitAlgHom K (K ⊗[k] (Γ → k)) x • e := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rw [zero_mul, map_zero, zero_smul]
    | tmul c f =>
      have h1 : f * (Pi.single 1 1 : Γ → k) = f 1 • (Pi.single 1 1 : Γ → k) := by
        funext y
        by_cases hy : y = 1
        · subst hy
          simp
        · simp [Pi.single_eq_of_ne hy]
      have h2 : Bialgebra.counitAlgHom K (K ⊗[k] (Γ → k)) (c ⊗ₜ[k] f) = f 1 • c := rfl
      rw [he, Algebra.TensorProduct.tmul_mul_tmul, mul_one, h1, h2, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, mul_one,
        ← TensorProduct.smul_tmul']
    | add x y hx hy => rw [add_mul, hx, hy, map_add, add_smul]
  rcases mem_or_one_sub_mem_of_connectedSpace J (e := e)
    (by rw [hidem.eq, sub_self]; exact zero_mem J) with h0 | h2
  · have h2 := hJ e h0
    rw [hεe] at h2
    exact absurd h2 one_ne_zero
  · intro x hx
    have h3 : x = x * (1 - e) := by
      rw [mul_sub, mul_one, hmul, RingHom.mem_ker.1 hx, zero_smul, sub_zero]
    rw [h3]
    exact Ideal.mul_mem_left _ _ h2

/-- In the base change of a finite constant group, the indicator of an element other than the
unit lies in the augmentation ideal. -/
theorem counit_one_tmul_single {g : Γ} (hg : g ≠ 1) :
    Bialgebra.counitAlgHom K (K ⊗[k] (Γ → k)) ((1 : K) ⊗ₜ[k] (Pi.single g 1 : Γ → k)) = 0 := by
  rw [counit_one_tmul]
  change algebraMap k K ((Pi.single g 1 : Γ → k) 1) = 0
  rw [Pi.single_eq_of_ne (Ne.symm hg), map_zero]

omit [Group Γ] [Fintype Γ] in
/-- In the base change of the functions on a finite type, the indicator of an element is not
zero. -/
theorem one_tmul_single_ne_zero (g : Γ) : (1 : K) ⊗ₜ[k] (Pi.single g 1 : Γ → k) ≠ 0 := fun h => by
  have h1 : (Pi.single g 1 : Γ → k) = 0 :=
    Algebra.TensorProduct.includeRight_injective (algebraMap k K).injective
      (h.trans (map_zero (Algebra.TensorProduct.includeRight : (Γ → k) →ₐ[k] K ⊗[k] (Γ → k))).symm)
  have h2 := congrFun h1 g
  rw [Pi.single_eq_same, Pi.zero_apply] at h2
  exact one_ne_zero h2

/-- The constant group scheme of a finite commutative group is commutative: its Hopf algebra is
cocommutative.  The coalgebra structure is named, since the functions on a finite type also
carry the coalgebra structure of a product. -/
theorem isCocomm (Γ' : Type*) [CommGroup Γ'] [Fintype Γ'] [DecidableEq Γ'] :
    @Coalgebra.IsCocomm k (Γ' → k) _ _ _
      (Hadic.FunctionMonoid.hopfAlgebra k Γ').toBialgebra.toCoalgebra :=
  @Coalgebra.IsCocomm.mk k (Γ' → k) _ _ _
    (Hadic.FunctionMonoid.hopfAlgebra k Γ').toBialgebra.toCoalgebra (by
      refine LinearMap.ext fun f => ?_
      change TensorProduct.comm k (Γ' → k) (Γ' → k) (Hadic.FunctionMonoid.comul k Γ' f) =
        Hadic.FunctionMonoid.comul k Γ' f
      rw [Hadic.FunctionMonoid.comul_apply, map_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_smul, TensorProduct.comm_tmul, mul_comm])

omit [Group Γ] [DecidableEq Γ] in
/-- The algebra of functions on a finite type is smooth. -/
instance smooth : Algebra.Smooth k (Γ → k) :=
  ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.1 inferInstance⟩

end Constant

section Irreducible

/-- Over an algebraically closed field `K`, a closed subscheme of an affine algebraic group
that contains the unit and has no other point in `K` is connected: the prime spectrum of the
quotient is irreducible. -/
theorem connectedSpace_quotient_of_forall_eq_counit {K : Type*} [Field K] [IsAlgClosed K]
    {B : Type*} [CommRing B] [HopfAlgebra K B] [Algebra.FiniteType K B] {J : Ideal B}
    (hJ : ∀ b ∈ J, Bialgebra.counitAlgHom K B b = 0)
    (h1 : ∀ h : B →ₐ[K] K, (∀ b ∈ J, h b = 0) → h = Bialgebra.counitAlgHom K B) :
    ConnectedSpace (PrimeSpectrum (B ⧸ J)) := by
  have hft : Algebra.FiniteType K (B ⧸ J) :=
    .of_surjective (Ideal.Quotient.mkₐ K J) (Ideal.Quotient.mkₐ_surjective K J)
  have hnil : nilradical (B ⧸ J) =
      RingHom.ker (Ideal.Quotient.liftₐ J (Bialgebra.counitAlgHom K B) hJ) := by
    ext c
    constructor
    · intro hc
      exact RingHom.mem_ker.2 ((mem_nilradical.1 hc).map _).eq_zero
    · intro hc
      refine mem_nilradical.2 (isNilpotent_of_forall_algHom_eq_zero (k := K) K fun φ => ?_)
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
      have hφ := h1 (φ.comp (Ideal.Quotient.mkₐ K J)) (fun b hb => by
        rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 hb,
          map_zero])
      exact (AlgHom.congr_fun hφ b).trans hc
  have hprime : (nilradical (B ⧸ J)).IsPrime := hnil ▸ RingHom.ker_isPrime _
  have : IrreducibleSpace (PrimeSpectrum (B ⧸ J)) :=
    PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.2 hprime
  infer_instance

end Irreducible

section MuTwo

variable (K : Type*) [Field K] [Algebra (ZMod 2) K]

/-- The ideal of the subgroup `μ₂` of the multiplicative group in characteristic `2`, after base
change to an extension `K` of the field with two elements: it is generated by `T ^ 2 - 1`. -/
noncomputable def muTwoIdeal : Ideal (K ⊗[ZMod 2] (ZMod 2)[T;T⁻¹]) :=
  Ideal.span {(1 : K) ⊗ₜ[ZMod 2] ((LaurentPolynomial.T 2 : (ZMod 2)[T;T⁻¹]) - 1)}

/-- A field that is an algebra over the field with two elements has characteristic `2`. -/
theorem charP_two_of_algebra : CharP K 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2

/-- The subgroup `μ₂` is a subgroup: its ideal is a Hopf ideal. -/
theorem isHopfIdeal_muTwoIdeal : (muTwoIdeal K).IsHopfIdeal K := by
  have hmk : Ideal.Quotient.mkₐ K (muTwoIdeal K)
      ((1 : K) ⊗ₜ[ZMod 2] (LaurentPolynomial.T 2 : (ZMod 2)[T;T⁻¹])) = 1 := by
    rw [← map_one (Ideal.Quotient.mkₐ K (muTwoIdeal K)), Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq, Algebra.TensorProduct.one_def, ← TensorProduct.tmul_sub]
    exact Ideal.subset_span rfl
  refine isHopfIdeal_span_singleton K _ ?_ ?_ ?_
  · rw [TensorProduct.counit_tmul, map_sub, LaurentPolynomial.counit_T, Bialgebra.counit_one,
      sub_self, zero_smul]
  · have h1 : Coalgebra.comul (R := K)
        ((1 : K) ⊗ₜ[ZMod 2] ((LaurentPolynomial.T 2 : (ZMod 2)[T;T⁻¹]) - 1)) =
        ((1 : K) ⊗ₜ[ZMod 2] (LaurentPolynomial.T 2 : (ZMod 2)[T;T⁻¹])) ⊗ₜ[K]
          ((1 : K) ⊗ₜ[ZMod 2] (LaurentPolynomial.T 2 : (ZMod 2)[T;T⁻¹])) - 1 := by
      rw [TensorProduct.comul_tmul, Bialgebra.comul_one, map_sub, LaurentPolynomial.comul_T,
        Bialgebra.comul_one]
      simp [Algebra.TensorProduct.one_def, TensorProduct.tmul_sub]
    change Algebra.TensorProduct.map (Ideal.Quotient.mkₐ K (muTwoIdeal K))
      (Ideal.Quotient.mkₐ K (muTwoIdeal K)) _ = 0
    rw [h1, map_sub, Algebra.TensorProduct.map_tmul, hmk, map_one]
    exact sub_self _
  · have h1 : HopfAlgebra.antipode K
        ((1 : K) ⊗ₜ[ZMod 2] ((LaurentPolynomial.T 2 : (ZMod 2)[T;T⁻¹]) - 1)) =
        ((1 : K) ⊗ₜ[ZMod 2] (-(LaurentPolynomial.T (-2) : (ZMod 2)[T;T⁻¹]))) *
          ((1 : K) ⊗ₜ[ZMod 2] ((LaurentPolynomial.T 2 : (ZMod 2)[T;T⁻¹]) - 1)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      change (HopfAlgebra.antipode K (1 : K)) ⊗ₜ[ZMod 2]
        (HopfAlgebra.antipode (ZMod 2) ((LaurentPolynomial.T 2 : (ZMod 2)[T;T⁻¹]) - 1)) = _
      rw [HopfAlgebra.antipode_one, map_sub, LaurentPolynomial.antipode_T,
        HopfAlgebra.antipode_one]
      congr 1
      rw [neg_mul, mul_sub, mul_one, ← LaurentPolynomial.T_add]
      simp
    rw [h1]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

variable {K} in
/-- The only point of `μ₂` in characteristic `2` is the unit. -/
theorem eq_counit_of_forall_mem_muTwoIdeal {h : K ⊗[ZMod 2] (ZMod 2)[T;T⁻¹] →ₐ[K] K}
    (hh : ∀ b ∈ muTwoIdeal K, h b = 0) :
    h = Bialgebra.counitAlgHom K (K ⊗[ZMod 2] (ZMod 2)[T;T⁻¹]) := by
  have := charP_two_of_algebra K
  refine gm_eq_counit_of_apply_T h ?_
  have h1 := hh _ (Ideal.subset_span rfl)
  rw [TensorProduct.tmul_sub, map_sub, ← Algebra.TensorProduct.one_def, map_one, sub_eq_zero,
    show (2 : ℤ) = 1 + 1 from rfl, LaurentPolynomial.T_add, ← mul_one (1 : K),
    ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, mul_one, ← pow_two] at h1
  exact CharTwo.sq_inj.1 (h1.trans (one_pow 2).symm)

/-- In characteristic `2` the subgroup `μ₂` is not trivial as a scheme: `T - 1` does not lie in
its ideal. -/
theorem one_tmul_T_sub_one_notMem_muTwoIdeal :
    (1 : K) ⊗ₜ[ZMod 2] ((LaurentPolynomial.T 1 : (ZMod 2)[T;T⁻¹]) - 1) ∉ muTwoIdeal K := by
  intro hmem
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
  set y : K ⊗[ZMod 2] (ZMod 2)[T;T⁻¹] :=
    (1 : K) ⊗ₜ[ZMod 2] ((LaurentPolynomial.T 1 : (ZMod 2)[T;T⁻¹]) - 1) with hy
  have hsq : (1 : K) ⊗ₜ[ZMod 2] ((LaurentPolynomial.T 2 : (ZMod 2)[T;T⁻¹]) - 1) = y * y := by
    rw [hy, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    congr 1
    have h2 : (2 : (ZMod 2)[T;T⁻¹]) = 0 := by
      have h3 : (2 : ZMod 2) = 0 := by decide
      rw [show (2 : (ZMod 2)[T;T⁻¹]) = algebraMap (ZMod 2) _ 2 from (map_ofNat _ 2).symm, h3,
        map_zero]
    rw [show (2 : ℤ) = 1 + 1 from rfl, LaurentPolynomial.T_add]
    linear_combination (LaurentPolynomial.T 1 - 1 : (ZMod 2)[T;T⁻¹]) * h2
  rw [hsq] at hz
  have h4 : y * (z * y - 1) = 0 := by linear_combination hz
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact gm_one_tmul_T_sub_one_ne_zero (ZMod 2) K h5
  · have h6 := congrArg (Bialgebra.counitAlgHom K (K ⊗[ZMod 2] (ZMod 2)[T;T⁻¹])) h5
    rw [map_sub, map_mul, hy, gm_counit_one_tmul_T_sub_one, mul_zero, map_one, map_zero,
      zero_sub, neg_eq_zero] at h6
    exact one_ne_zero h6

end MuTwo

section MuTwoAlgebra

/-- In the group algebra of the group of order two over the field with two elements, the
coordinate ring of the group scheme `μ₂` in characteristic `2`, the square of an element is
the square of its counit. -/
theorem muTwo_mul_self (x : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))) :
    x * x = algebraMap (ZMod 2) _ (Coalgebra.counit x * Coalgebra.counit x) := by
  have hchar : CharP (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))) 2 :=
    charP_of_injective_algebraMap
      (algebraMap (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))).injective 2
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [CharTwo.add_mul_self, hx, hy, map_add, CharTwo.add_mul_self, map_add]
  | single g a =>
    have hg : g * g = 1 := by revert g; decide
    rw [MonoidAlgebra.single_mul_single, hg, MonoidAlgebra.counit_single]
    rfl

/-- The group scheme `μ₂` over the field with two elements is not smooth. -/
theorem muTwo_not_formallySmooth :
    ¬ Algebra.FormallySmooth (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))) := by
  intro hsm
  have hN : IsNoetherianRing (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))) :=
    Algebra.FiniteType.isNoetherianRing (ZMod 2) _
  have hker := ker_eq_bot_of_forall_isNilpotent
    (Bialgebra.counitAlgHom (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))))
    (IsNoetherian.noetherian _) (fun c hc => ⟨2, by
      have hc' : Coalgebra.counit (R := ZMod 2) c = 0 := hc
      rw [pow_two, muTwo_mul_self, hc', mul_zero, map_zero]⟩)
  have hmem : MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ZMod 2) - 1 ∈
      RingHom.ker
        (Bialgebra.counitAlgHom (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))) := by
    change Coalgebra.counit (R := ZMod 2)
      (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ZMod 2) - 1) = 0
    rw [map_sub, MonoidAlgebra.counit_single, MonoidAlgebra.one_def,
      MonoidAlgebra.counit_single]
    exact sub_self (1 : ZMod 2)
  rw [hker, Ideal.mem_bot] at hmem
  have h2 := sub_eq_zero.1 hmem
  rw [MonoidAlgebra.one_def, MonoidAlgebra.single_left_inj one_ne_zero] at h2
  revert h2
  decide

/-- Every point of the base change of `μ₂` in characteristic `2` is the unit. -/
theorem muTwo_eq_counit (K : Type*) [Field K] [Algebra (ZMod 2) K]
    (h : K ⊗[ZMod 2] MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)) →ₐ[K] K) :
    h = Bialgebra.counitAlgHom K (K ⊗[ZMod 2] MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))) := by
  have := charP_two_of_algebra K
  refine baseChange_algHom_ext fun a => ?_
  have h1 : (h.restrictScalars (ZMod 2)).comp Algebra.TensorProduct.includeRight =
      ((Bialgebra.counitAlgHom K
        (K ⊗[ZMod 2] MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))).restrictScalars
          (ZMod 2)).comp Algebra.TensorProduct.includeRight := by
    refine MonoidAlgebra.algHom_ext (fun g => ?_) (Subsingleton.elim _ _)
    have hg : g * g = 1 := by revert g; decide
    change h ((1 : K) ⊗ₜ[ZMod 2] MonoidAlgebra.single g (1 : ZMod 2)) =
      Bialgebra.counitAlgHom K _ ((1 : K) ⊗ₜ[ZMod 2] MonoidAlgebra.single g (1 : ZMod 2))
    rw [counit_one_tmul, MonoidAlgebra.counit_single]
    have h2 : h ((1 : K) ⊗ₜ[ZMod 2] MonoidAlgebra.single g (1 : ZMod 2)) ^ 2 = 1 := by
      rw [pow_two, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        MonoidAlgebra.single_mul_single, hg, one_mul, ← MonoidAlgebra.one_def,
        ← Algebra.TensorProduct.one_def, map_one]
    rw [CharTwo.sq_inj.1 (h2.trans (one_pow 2).symm)]
    exact (map_one _).symm
  exact AlgHom.congr_fun h1 a

end MuTwoAlgebra

end HopfPoint
