/-
The image at `q = 1` of a quantum symmetric pair coideal subalgebra.
-/
import Canon.Lemmas.FurtherTheory.ClassicalLimit.ClassicalForm
import Canon.Lemmas.QuantumGroup.SymmetricPair.CartanVec
import Canon.Lemmas.QuantumGroup.SymmetricPair.Filtration

/-!
# The image of `B_{c,s} ∩ U_A` at `q = 1`

The image of `B_{c,s} ∩ U_A` under the specialisation is the enveloping algebra of the fixed
points of the involution (`Uq.image_wordSubalgebra`), given

* a spanning of `B_{c,s}` by the `a B_J` with `a` in `P_Θ` and `J` in a set `W` of words;
* that the coefficients on the `F_J`, `J ∈ W`, of an element of `U_A` lie in `U_A`;
* the image of `P_Θ ∩ U_A`;
* generators of the fixed algebra.

An element of `B ∩ U_A` is written as `∑ a_J B_J`; the coefficients of greatest length then lie
in `U_A`, and one subtracts them and repeats.
-/

namespace FurtherTheory.ClassicalLimit.Uq

open QuantumGroup QuantumGroup.Uq

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

variable {X : Set I} {τ : Equiv.Perm I} {w : List I} {c s : {i // i ∉ X} → RatFunc ℂ}
  {σ : I → ℂ} {sp : classicalForm C →+* C.Enveloping}
  {θ : Matrix.ToLieAlgebra ℂ C.cartan ≃ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan}

section fixed

theorem ι_cartanVec (β : I →₀ ℤ) :
    ((UniversalEnvelopingAlgebra.ι ℂ (L := Matrix.ToLieAlgebra ℂ C.cartan)) (C.cartanVec β) :
        C.Enveloping) =
      ∑ i, ((β i * C.d i : ℤ) : ℂ) • CartanDatum.Enveloping.h C i := by
  rw [CartanDatum.cartanVec]
  erw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [map_smul]
  push_cast
  rfl

variable (hθ : IsWordInvolution C X τ w σ sp θ)
include hθ

/-- `θ` acts on the `∑ β_i d_i h_i` by `Θ`. -/
theorem map_cartanVec (β : I →₀ ℤ) :
    θ (C.cartanVec β) = C.cartanVec (C.thetaWord τ w β) := by
  obtain ⟨-, -, hH, -⟩ := hθ
  have h1 : θ (C.cartanVec β) = ∑ i, (β i : ℂ) •
      ∑ j, ((C.thetaWord τ w (Finsupp.single i 1) j : ℂ) * (C.d j : ℂ)) •
        C.serreGenerator (.H j) := by
    rw [CartanDatum.cartanVec]
    erw [map_sum θ.toLinearEquiv]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hH i, smul_smul]
    erw [map_smul θ.toLinearEquiv]
    congr 1
  rw [h1]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have hβ : β = ∑ i, β i • Finsupp.single i (1 : ℤ) := by
    ext l
    simp
  conv_rhs => rw [hβ, map_sum]
  simp only [map_zsmul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem ι_serreGenerator_mem {j : I} (hj : j ∈ X) :
    CartanDatum.Enveloping.e C j ∈ (Algebra.adjoin ℂ {z : C.Enveloping | ∃ x, θ x = x ∧ z =
        (UniversalEnvelopingAlgebra.ι ℂ x : C.Enveloping)}) ∧ CartanDatum.Enveloping.f C j ∈
        (Algebra.adjoin ℂ {z : C.Enveloping | ∃ x, θ x = x ∧ z = (UniversalEnvelopingAlgebra.ι ℂ x
        : C.Enveloping)}) :=
  ⟨Algebra.subset_adjoin ⟨_, (hθ.2.1 j hj).1, rfl⟩, Algebra.subset_adjoin ⟨_, (hθ.2.1 j hj).2, rfl⟩⟩

end fixed

/-- **The image of `B_{c,s} ∩ U_A` at `q = 1` is `U(𝔨)`**, given the spanning of `B_{c,s}`, the
integrality of coefficients, the image of `P_Θ ∩ U_A` and generators of `𝔨`. -/
theorem image_wordSubalgebra (hsp : IsQuotientSpecialisation C sp)
    (hθ : IsWordInvolution C X τ w σ sp θ)
    (hX : ∀ j ∈ X, C.thetaWord τ w (Finsupp.single j 1) = Finsupp.single j 1)
    (hinv : ∀ v, C.thetaWord τ w (C.thetaWord τ w v) = v)
    (hT : ∀ i ∉ X, braidImageE (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) C
        w (τ i) ∈ borelPart (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) C)
    (hKmem : ∀ β, K (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) β ∈ classicalForm C)
    (hKsp : ∀ β, sp ⟨_, hKmem β⟩ = 1)
    (hHmem : ∀ β, ((RatFunc.X : (RatFunc ℂ)) - 1)⁻¹ • (K (RatFunc ℂ) (Units.mk0 (RatFunc.X :
        RatFunc ℂ) RatFunc.X_ne_zero) (RootDatum.rootLattice C) β - 1) ∈ classicalForm C)
    (hHsp : ∀ β, sp ⟨_, hHmem β⟩ = ∑ i, ((β i * C.d i : ℤ) : ℂ) • CartanDatum.Enveloping.h C i)
    (W : Set (List I))
    (hWspan : ∀ J, (negWord (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) C) J
        ∈ Submodule.span (RatFunc ℂ) ((negWord (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ)
        RatFunc.X_ne_zero) C) '' {J' ∈ W | J'.Perm J}))
    (hWint : ∀ a : List I →₀ (Uq (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C)), (a.support : Set (List I)) ⊆ W →
      (∀ J, a J ∈ borelPart (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) C) →
          (a.sum fun J x => x * (negWord (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ)
          RatFunc.X_ne_zero) C) J) ∈ classicalForm C →
      ∀ J, a J ∈ classicalForm C)
    (hBspan : Subalgebra.toSubmodule (wordSubalgebra (RatFunc ℂ) (Units.mk0 (RatFunc.X :
        RatFunc ℂ) RatFunc.X_ne_zero) C X τ w (-c) s) ≤
      Submodule.span (RatFunc ℂ) {x | ∃ a ∈ (thetaPositive (RatFunc ℂ) (Units.mk0 (RatFunc.X :
          RatFunc ℂ) RatFunc.X_ne_zero) C X τ w), ∃ J ∈ W, x = a * (coidealWord (RatFunc ℂ)
          (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) C X τ w (-c) s) J})
    (hPsp : ∀ x : classicalForm C, (x : (Uq (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ)
        RatFunc.X_ne_zero) (RootDatum.rootLattice C))) ∈ (thetaPositive (RatFunc ℂ) (Units.mk0
        (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) C X τ w) → sp x ∈ Algebra.adjoin ℂ
      ({z | ∃ j ∈ X, z = CartanDatum.Enveloping.e C j} ∪
        {z | ∃ β : I →₀ ℤ, C.thetaWord τ w β = β ∧
          z = ∑ i, ((β i * C.d i : ℤ) : ℂ) • CartanDatum.Enveloping.h C i}))
    (hfix : ∀ x, θ x = x ↔ x ∈ LieSubalgebra.lieSpan ℂ (Matrix.ToLieAlgebra ℂ C.cartan)
      ({y | ∃ j ∈ X, y = C.serreGenerator (.E j) ∨ y = C.serreGenerator (.F j)} ∪
        {y | y ∈ Submodule.span ℂ (Set.range fun i => C.serreGenerator (.H i)) ∧ θ y = y} ∪
        {y | ∃ i ∉ X, y = C.serreGenerator (.F i) + θ (C.serreGenerator (.F i))}))
    (hc : ∀ i, ∃ a : classicalRing, (a : (RatFunc ℂ)) = c i ∧ classicalEval a = σ (τ i))
    (hs : ∀ i, ∃ a : classicalRing, (a : (RatFunc ℂ)) = s i ∧ classicalEval a = 0) :
    sp '' {x | (x : (Uq (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C))) ∈ (wordSubalgebra (RatFunc ℂ) (Units.mk0 (RatFunc.X :
        RatFunc ℂ) RatFunc.X_ne_zero) C X τ w (-c) s)} = ((Algebra.adjoin ℂ {z : C.Enveloping | ∃
        x, θ x = x ∧ z = (UniversalEnvelopingAlgebra.ι ℂ x : C.Enveloping)}) : Set C.Enveloping) :=
        by
  classical
  have hB := wordSubalgebra_eq_adjoin (k := (RatFunc ℂ)) (q := (Units.mk0 (RatFunc.X :
      RatFunc ℂ) RatFunc.X_ne_zero)) (c := -c) (s := s) hX
  have hscal := hsp.2.1
  -- the values of the generators `B_i`
  have hgen : ∀ i, ∃ h : coidealGen (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ)
      RatFunc.X_ne_zero) C X τ w (-c) s i ∈ classicalForm C,
      sp ⟨_, h⟩ ∈ (Algebra.adjoin ℂ {z : C.Enveloping | ∃ x, θ x = x ∧ z =
          (UniversalEnvelopingAlgebra.ι ℂ x : C.Enveloping)}) ∧ ((i ∈ X ∧ sp ⟨_, h⟩ =
          CartanDatum.Enveloping.f C i) ∨
        (i ∉ X ∧ sp ⟨_, h⟩ = ((UniversalEnvelopingAlgebra.ι ℂ (L := Matrix.ToLieAlgebra ℂ
            C.cartan)) (C.serreGenerator (.F i) + θ (C.serreGenerator (.F i))) :
          C.Enveloping))) := by
    intro i
    have hF : F (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) i ∈ classicalForm C :=
      Algebra.subset_adjoin ⟨i, Or.inr (Or.inl rfl)⟩
    have hspF : sp ⟨_, hF⟩ = CartanDatum.Enveloping.f C i := (hsp.2.2.1 i ⟨_, hF⟩).2.1 rfl
    by_cases hi : i ∈ X
    · have e : coidealGen (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) C X τ w
        (-c) s i = F (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) i := coidealGen_of_mem hi
      refine ⟨e ▸ hF, ?_, Or.inl ⟨hi, ?_⟩⟩
      · simp only [e]
        rw [hspF]
        exact (ι_serreGenerator_mem hθ hi).2
      · simp only [e]
        exact hspF
    obtain ⟨hTE, hval⟩ := hθ.2.2.2 i hi
    obtain ⟨a, hac, hav⟩ := hc ⟨i, hi⟩
    obtain ⟨b, hbs, hbv⟩ := hs ⟨i, hi⟩
    have hK := hKmem (Finsupp.single i (-1))
    have e : coidealGen (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) C X τ w
        (-c) s i =
        ((⟨_, hF⟩ : classicalForm C) + algebraMap classicalRing (classicalForm C) (-a) *
          (⟨_, hTE⟩ * ⟨_, hK⟩) + algebraMap classicalRing (classicalForm C) b * ⟨_, hK⟩ :
              classicalForm C) := by
      rw [coidealGen_of_notMem hi]
      rw [Subalgebra.coe_add, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul,
        Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap,
        IsScalarTower.algebraMap_apply classicalRing (RatFunc ℂ) (Uq (RatFunc ℂ) (Units.mk0
            (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)),
            IsScalarTower.algebraMap_apply classicalRing (RatFunc ℂ) (Uq (RatFunc ℂ)
            (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)),
        ← Algebra.smul_def, ← Algebra.smul_def, Pi.neg_apply, ← hac, ← hbs]
      rfl
    refine ⟨e ▸ SetLike.coe_mem _, ?_⟩
    have hval' : sp ⟨_, e ▸ SetLike.coe_mem _⟩ =
        ((UniversalEnvelopingAlgebra.ι ℂ (L := Matrix.ToLieAlgebra ℂ C.cartan)) (C.serreGenerator
            (.F i) + θ (C.serreGenerator (.F i))) : C.Enveloping) := by
      simp only [e, Subtype.coe_eta]
      rw [map_add, map_add, map_mul, map_mul, map_mul, hscal, hscal, hspF, hKsp, map_neg, hav,
        hbv, map_zero, zero_mul, add_zero, mul_one, ← Algebra.smul_def]
      erw [map_add]
      rw [hval]
      rfl
    refine ⟨?_, Or.inr ⟨hi, hval'⟩⟩
    rw [hval']
    refine Algebra.subset_adjoin ⟨_, ?_, rfl⟩
    rw [map_add, hθ.1, add_comm]
  have hgenmem : ∀ i, coidealGen (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
      C X τ w (-c) s i ∈ (wordSubalgebra (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ)
      RatFunc.X_ne_zero) C X τ w (-c) s) := fun i => by
    rw [hB]
    exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  have hword : ∀ J, ∃ h : (coidealWord (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ)
      RatFunc.X_ne_zero) C X τ w (-c) s) J ∈ classicalForm C, sp ⟨_, h⟩ ∈ (Algebra.adjoin ℂ {z :
      C.Enveloping | ∃ x, θ x = x ∧ z = (UniversalEnvelopingAlgebra.ι ℂ x : C.Enveloping)}) := by
    intro J
    induction J with
    | nil =>
      refine ⟨by simp, ?_⟩
      have e : (⟨_, show (coidealWord (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ)
          RatFunc.X_ne_zero) C X τ w (-c) s) [] ∈ classicalForm C by simp⟩ : classicalForm C) = 1 :=
        Subtype.ext rfl
      rw [e, map_one]
      exact one_mem _
    | cons i J ih =>
      obtain ⟨hi, hi', -⟩ := hgen i
      obtain ⟨hJ, hJ'⟩ := ih
      refine ⟨by rw [coidealWord_cons]; exact mul_mem hi hJ, ?_⟩
      have e : (⟨(coidealWord (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) C X
          τ w (-c) s) (i :: J), by rw [coidealWord_cons]; exact mul_mem hi hJ⟩ : classicalForm C) =
          ⟨_, hi⟩ * ⟨_, hJ⟩ := Subtype.ext (coidealWord_cons i J)
      rw [e, map_mul]
      exact mul_mem hi' hJ'
  have hPS : ∀ x : classicalForm C, (x : (Uq (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ)
      RatFunc.X_ne_zero) (RootDatum.rootLattice C))) ∈ (thetaPositive (RatFunc ℂ) (Units.mk0
      (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) C X τ w) → sp x ∈ (Algebra.adjoin ℂ {z :
      C.Enveloping | ∃ x, θ x = x ∧ z = (UniversalEnvelopingAlgebra.ι ℂ x : C.Enveloping)}) := by
    intro x hx
    refine Algebra.adjoin_le ?_ (hPsp x hx)
    rintro z (⟨j, hj, rfl⟩ | ⟨β, hβ, rfl⟩)
    · exact (ι_serreGenerator_mem hθ hj).1
    · exact Algebra.subset_adjoin ⟨C.cartanVec β, by rw [map_cartanVec hθ, hβ],
        (ι_cartanVec β).symm⟩
  apply Set.Subset.antisymm
  · -- the image is in `U(𝔨)`: induction on the greatest length of a word
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, haW, haP, hax⟩ : ∃ a : List I →₀ (Uq (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ)
        RatFunc.X_ne_zero) (RootDatum.rootLattice C)), (a.support : Set (List I)) ⊆ W ∧
        (∀ J, a J ∈ (thetaPositive (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ)
            RatFunc.X_ne_zero) C X τ w)) ∧ (a.sum fun J y => y * (coidealWord (RatFunc ℂ)
            (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) C X τ w (-c) s) J) = (x : (Uq
            (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C))) := by
      have h := hBspan hx
      generalize (x : (Uq (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C))) = y at h
      induction h using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨p, hp, J, hJ, rfl⟩ := hy
        refine ⟨Finsupp.single J p, fun J' hJ' => ?_, fun J' => ?_, Finsupp.sum_single_index
          (zero_mul _)⟩
        · rwa [Finset.mem_singleton.mp (Finsupp.support_single_subset hJ')]
        · by_cases hJJ : J = J'
          · subst hJJ; simpa using hp
          · simp [Finsupp.single_eq_of_ne (Ne.symm hJJ)]
      | zero => exact ⟨0, by simp, fun J => by simp, by simp⟩
      | add u v _ _ hu hv =>
        obtain ⟨a, ha, ha', rfl⟩ := hu
        obtain ⟨b, hb, hb', rfl⟩ := hv
        refine ⟨a + b, fun J hJ => ?_, fun J => add_mem (ha' J) (hb' J),
          Finsupp.sum_add_index' (fun J => zero_mul _) fun J u v => add_mul u v _⟩
        rcases Finset.mem_union.mp (Finsupp.support_add hJ) with h | h
        exacts [ha h, hb h]
      | smul r u _ hu =>
        obtain ⟨a, ha, ha', rfl⟩ := hu
        refine ⟨r • a, fun J hJ => ha (Finsupp.support_smul hJ),
          fun J => Subalgebra.smul_mem _ (ha' J) r, ?_⟩
        rw [Finsupp.sum_smul_index' fun J => zero_mul _, Finsupp.smul_sum]
        exact Finsupp.sum_congr fun J _ => smul_mul_assoc r _ _
    suffices key : ∀ n, ∀ a : List I →₀ (Uq (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ)
        RatFunc.X_ne_zero) (RootDatum.rootLattice C)), (a.support : Set (List I)) ⊆ W → (∀ J, a J ∈
        (thetaPositive (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) C X τ w)) →
        (∀ J ∈ a.support, J.length < n) →
        ∀ h : (a.sum fun J y => y * (coidealWord (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ)
            RatFunc.X_ne_zero) C X τ w (-c) s) J) ∈ classicalForm C, sp ⟨_, h⟩ ∈ (Algebra.adjoin ℂ
            {z : C.Enveloping | ∃ x, θ x = x ∧ z = (UniversalEnvelopingAlgebra.ι ℂ x :
            C.Enveloping)}) by
      have h := key ((a.support.sup List.length) + 1) a haW haP
        (fun J hJ => Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hJ)) (hax ▸ x.2)
      simp only [hax, Subtype.coe_eta] at h
      exact h
    intro n
    induction n with
    | zero =>
      intro a _ _ hlen h
      have ha : a = 0 := Finsupp.support_eq_empty.mp
        (Finset.eq_empty_of_forall_notMem fun J hJ => Nat.not_lt_zero _ (hlen J hJ))
      have e : (⟨_, h⟩ : classicalForm C) = 0 := Subtype.ext (by simp [ha])
      rw [e, map_zero]
      exact zero_mem _
    | succ n ih =>
      intro a haW haP hlen h
      set top := a.filter fun J => J.length = n with htop
      set low := a.filter fun J => ¬J.length = n with hlow
      have hsplit : top + low = a := Finsupp.filter_add_filter_not a _
      have hsum : (a.sum fun J y => y * (coidealWord (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ)
          RatFunc.X_ne_zero) C X τ w (-c) s) J) =
          (top.sum fun J y => y * (coidealWord (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ)
              RatFunc.X_ne_zero) C X τ w (-c) s) J) + low.sum fun J y => y * (coidealWord (RatFunc
              ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) C X τ w (-c) s) J := by
        conv_lhs => rw [← hsplit]
        exact Finsupp.sum_add_index' (fun J => zero_mul _) fun J u v => add_mul u v _
      -- the sum minus the leading terms has lower length
      have hrest : (a.sum fun J y => y * (coidealWord (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc
          ℂ) RatFunc.X_ne_zero) C X τ w (-c) s) J) - (top.sum fun J y => y * (negWord (RatFunc ℂ)
          (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) C) J) ∈
          negFiltration (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) C n := by
        rw [hsum, add_sub_right_comm, ← Finsupp.sum_sub]
        rw [Finsupp.sum, Finsupp.sum]
        refine add_mem (Submodule.sum_mem _ fun J hJ => ?_) (Submodule.sum_mem _ fun J hJ => ?_)
        · have hJn : J.length = n := by
            rw [htop, Finsupp.support_filter] at hJ
            exact (Finset.mem_filter.mp hJ).2
          rw [← mul_sub, ← hJn]
          refine mul_mem_negFiltration ?_ (coidealWord_sub_negWord_mem hT J)
          rw [htop, Finsupp.filter_apply_pos (fun J : List I => J.length = n) a hJn]
          exact thetaPositive_le_borelPart (haP J)
        · have hmem : J ∈ a.support ∧ ¬J.length = n := by
            rw [hlow, Finsupp.support_filter] at hJ
            exact Finset.mem_filter.mp hJ
          have hlt : J.length < n :=
            lt_of_le_of_ne (Nat.lt_succ_iff.mp (hlen J hmem.1)) hmem.2
          have hle := negFiltration_mono (k := (RatFunc ℂ)) (q := (Units.mk0 (RatFunc.X : RatFunc
              ℂ) RatFunc.X_ne_zero)) (C := C) (Nat.le_of_lt hlt)
            (coidealWord_sub_negWord_mem (c := -c) (s := s) hT J)
          have hP' : low J ∈ borelPart (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ)
              RatFunc.X_ne_zero) C := by
            rw [hlow, Finsupp.filter_apply_pos (fun J : List I => ¬J.length = n) a hmem.2]
            exact thetaPositive_le_borelPart (haP J)
          have hBJ := add_mem (mul_mem_negFiltration hP' hle)
            (mul_negWord_mem_negFiltration hP' hlt)
          rwa [← mul_add, sub_add_cancel] at hBJ
      obtain ⟨e, heW, heP, helen, he⟩ : ∃ e : List I →₀ (Uq (RatFunc ℂ) (Units.mk0 (RatFunc.X :
          RatFunc ℂ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)), (e.support : Set (List I)) ⊆ W ∧
          (∀ J, e J ∈ borelPart (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
              C) ∧ (∀ J, n ≤ J.length → e J = 0) ∧
          (e.sum fun J y => y * (negWord (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ)
              RatFunc.X_ne_zero) C) J) =
            (a.sum fun J y => y * (coidealWord (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ)
                RatFunc.X_ne_zero) C X τ w (-c) s) J) - (top.sum fun J y => y * (negWord (RatFunc
                ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) C) J) := by
        generalize (a.sum fun J y => y * (coidealWord (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc
            ℂ) RatFunc.X_ne_zero) C X τ w (-c) s) J) - (top.sum fun J y => y * (negWord (RatFunc ℂ)
            (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) C) J) = y at hrest
        induction hrest using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨p, hp, J, hJ, rfl⟩ := hy
          have h := hWspan J
          generalize (negWord (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) C)
              J = z at h
          induction h using Submodule.span_induction with
          | mem z hz =>
            obtain ⟨J', ⟨hJ'W, hperm⟩, rfl⟩ := hz
            refine ⟨Finsupp.single J' p, fun L hL => ?_, fun L => ?_, fun L hL => ?_,
              Finsupp.sum_single_index (zero_mul _)⟩
            · rwa [Finset.mem_singleton.mp (Finsupp.support_single_subset hL)]
            · by_cases hLL : J' = L
              · subst hLL; simpa using hp
              · simp [Finsupp.single_eq_of_ne (Ne.symm hLL)]
            · refine Finsupp.single_eq_of_ne fun hLL => ?_
              subst hLL
              rw [hperm.length_eq] at hL
              omega
          | zero => exact ⟨0, by simp, fun L => by simp, fun L _ => by simp, by simp⟩
          | add u v _ _ hu hv =>
            obtain ⟨e₁, h1, h2, h3, h4⟩ := hu
            obtain ⟨e₂, g1, g2, g3, g4⟩ := hv
            refine ⟨e₁ + e₂, fun L hL => ?_, fun L => add_mem (h2 L) (g2 L),
              fun L hL => by simp [h3 L hL, g3 L hL], ?_⟩
            · rcases Finset.mem_union.mp (Finsupp.support_add hL) with h | h
              exacts [h1 h, g1 h]
            · rw [Finsupp.sum_add_index' (fun J => zero_mul _) fun J u v => add_mul u v _, h4, g4,
                mul_add]
          | smul r u _ hu =>
            obtain ⟨e₁, h1, h2, h3, h4⟩ := hu
            refine ⟨r • e₁, fun L hL => h1 (Finsupp.support_smul hL),
              fun L => Subalgebra.smul_mem _ (h2 L) r, fun L hL => by simp [h3 L hL], ?_⟩
            rw [Finsupp.sum_smul_index' fun J => zero_mul _, mul_smul_comm, ← h4, Finsupp.smul_sum]
            exact Finsupp.sum_congr fun J _ => smul_mul_assoc r _ _
        | zero => exact ⟨0, by simp, fun L => by simp, fun L _ => by simp, by simp⟩
        | add u v _ _ hu hv =>
          obtain ⟨e₁, h1, h2, h3, h4⟩ := hu
          obtain ⟨e₂, g1, g2, g3, g4⟩ := hv
          refine ⟨e₁ + e₂, fun L hL => ?_, fun L => add_mem (h2 L) (g2 L),
            fun L hL => by simp [h3 L hL, g3 L hL], ?_⟩
          · rcases Finset.mem_union.mp (Finsupp.support_add hL) with h | h
            exacts [h1 h, g1 h]
          · rw [Finsupp.sum_add_index' (fun J => zero_mul _) fun J u v => add_mul u v _, h4, g4]
        | smul r u _ hu =>
          obtain ⟨e₁, h1, h2, h3, h4⟩ := hu
          refine ⟨r • e₁, fun L hL => h1 (Finsupp.support_smul hL),
            fun L => Subalgebra.smul_mem _ (h2 L) r, fun L hL => by simp [h3 L hL], ?_⟩
          rw [Finsupp.sum_smul_index' fun J => zero_mul _, ← h4, Finsupp.smul_sum]
          exact Finsupp.sum_congr fun J _ => smul_mul_assoc r _ _
      -- integrality of the leading coefficients
      have htopW : (top.support : Set (List I)) ⊆ W := fun J hJ => by
        rw [htop, Finsupp.support_filter] at hJ
        exact haW (Finset.mem_filter.mp hJ).1
      have hlowsupp : ∀ J ∈ low.support, J ∈ a.support ∧ ¬J.length = n := fun J hJ => by
        rw [hlow, Finsupp.support_filter] at hJ
        exact Finset.mem_filter.mp hJ
      have htopP : ∀ J, top J ∈ (thetaPositive (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ)
          RatFunc.X_ne_zero) C X τ w) := fun J => by
        rw [htop, Finsupp.filter_apply]
        split_ifs
        exacts [haP J, zero_mem _]
      have htopA : ∀ J, top J ∈ classicalForm C := by
        intro J
        have hint := hWint (top + e)
          (fun L hL => by
            rcases Finset.mem_union.mp (Finsupp.support_add hL) with h | h
            exacts [htopW h, heW h])
          (fun L => add_mem (thetaPositive_le_borelPart (htopP L)) (heP L))
          (by
            rw [Finsupp.sum_add_index' (fun J => zero_mul _) fun J u v => add_mul u v _, he,
              add_sub_cancel]
            exact h) J
        by_cases hJn : J.length = n
        · rwa [Finsupp.add_apply, helen J hJn.ge, add_zero] at hint
        · rw [htop, Finsupp.filter_apply_neg (fun J : List I => J.length = n) a hJn]
          exact zero_mem _
      set t : classicalForm C :=
        ∑ J ∈ top.support, (⟨_, htopA J⟩ : classicalForm C) * ⟨_, (hword J).1⟩ with ht
      have htcoe : (t : (Uq (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C))) = top.sum fun J y => y * (coidealWord (RatFunc ℂ) (Units.mk0
          (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) C X τ w (-c) s) J := by
        rw [ht, AddSubmonoidClass.coe_finsetSum]
        rfl
      have hlowA : (low.sum fun J y => y * (coidealWord (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc
          ℂ) RatFunc.X_ne_zero) C X τ w (-c) s) J) ∈ classicalForm C := by
        have h1 := sub_mem h t.2
        rwa [htcoe, hsum, add_sub_cancel_left] at h1
      have e1 : (⟨_, h⟩ : classicalForm C) = t + ⟨_, hlowA⟩ :=
        Subtype.ext (by rw [Subalgebra.coe_add, htcoe]; exact hsum)
      rw [e1, map_add]
      refine add_mem ?_ (ih low (fun J hJ => haW (hlowsupp J hJ).1)
        (fun J => ?_) (fun J hJ => ?_)
        hlowA)
      · rw [ht, map_sum]
        refine Subalgebra.sum_mem _ fun J _ => ?_
        rw [map_mul]
        exact mul_mem (hPS _ (htopP J)) (hword J).2
      · rw [hlow, Finsupp.filter_apply]
        split_ifs <;> first | exact zero_mem _ | exact haP J
      · have hmem := hlowsupp J hJ
        exact lt_of_le_of_ne (Nat.lt_succ_iff.mp (hlen J hmem.1)) hmem.2
  · -- the generators of `U(𝔨)` are in the image
    have hone : (1 : (Uq (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C))) ∈ (wordSubalgebra (RatFunc ℂ) (Units.mk0 (RatFunc.X :
        RatFunc ℂ) RatFunc.X_ne_zero) C X τ w (-c) s) := one_mem _
    let Im : Subalgebra ℂ C.Enveloping :=
      { carrier := sp '' {x | (x : (Uq (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ)
          RatFunc.X_ne_zero) (RootDatum.rootLattice C))) ∈ (wordSubalgebra (RatFunc ℂ)
          (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) C X τ w (-c) s)}
        mul_mem' := by
          rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
          exact ⟨x * y, mul_mem (s := (wordSubalgebra (RatFunc ℂ) (Units.mk0 (RatFunc.X :
              RatFunc ℂ) RatFunc.X_ne_zero) C X τ w (-c) s)) hx hy, map_mul sp x y⟩
        add_mem' := by
          rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
          exact ⟨x + y, add_mem (s := (wordSubalgebra (RatFunc ℂ) (Units.mk0 (RatFunc.X :
              RatFunc ℂ) RatFunc.X_ne_zero) C X τ w (-c) s)) hx hy, map_add sp x y⟩
        algebraMap_mem' := fun r => by
          refine ⟨algebraMap classicalRing (classicalForm C) (algebraMap ℂ classicalRing r), ?_, ?_⟩
          · change ((algebraMap classicalRing (classicalForm C) (algebraMap ℂ classicalRing r) :
              classicalForm C) : (Uq (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ)
              RatFunc.X_ne_zero) (RootDatum.rootLattice C))) ∈ (wordSubalgebra (RatFunc ℂ)
              (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) C X τ w (-c) s)
            rw [Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply classicalRing
                (RatFunc ℂ) (Uq (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
                (RootDatum.rootLattice C))]
            exact Subalgebra.algebraMap_mem _ _
          · rw [hscal, AlgHom.commutes]
            rfl }
    let T : LieSubalgebra ℂ (Matrix.ToLieAlgebra ℂ C.cartan) :=
      { carrier := {x | ((UniversalEnvelopingAlgebra.ι ℂ (L := Matrix.ToLieAlgebra ℂ C.cartan)) x :
          C.Enveloping) ∈ Im}
        add_mem' := fun {x y} hx hy => by
          change ((UniversalEnvelopingAlgebra.ι ℂ (L := Matrix.ToLieAlgebra ℂ C.cartan)) (x + y) :
              C.Enveloping) ∈ Im
          erw [map_add]
          exact add_mem hx hy
        zero_mem' := by
          change ((UniversalEnvelopingAlgebra.ι ℂ (L := Matrix.ToLieAlgebra ℂ C.cartan)) 0 :
              C.Enveloping) ∈ Im
          erw [map_zero]
          exact zero_mem Im
        smul_mem' := fun r x hx => by
          change ((UniversalEnvelopingAlgebra.ι ℂ (L := Matrix.ToLieAlgebra ℂ C.cartan)) (r • x) :
              C.Enveloping) ∈ Im
          erw [map_smul]
          exact Subalgebra.smul_mem _ hx r
        lie_mem' := fun {x y} hx hy => by
          have e : ((UniversalEnvelopingAlgebra.ι ℂ (L := Matrix.ToLieAlgebra ℂ C.cartan)) ⁅x, y⁆ :
              C.Enveloping) =
              ((UniversalEnvelopingAlgebra.ι ℂ (L := Matrix.ToLieAlgebra ℂ C.cartan)) x :
                  C.Enveloping) * (UniversalEnvelopingAlgebra.ι ℂ (L := Matrix.ToLieAlgebra ℂ
                  C.cartan)) y - ((UniversalEnvelopingAlgebra.ι ℂ (L := Matrix.ToLieAlgebra ℂ
                  C.cartan)) y : C.Enveloping) * (UniversalEnvelopingAlgebra.ι ℂ (L :=
                  Matrix.ToLieAlgebra ℂ C.cartan)) x :=
            (((UniversalEnvelopingAlgebra.ι ℂ (L := Matrix.ToLieAlgebra ℂ C.cartan))).map_lie x
                y).trans (Ring.lie_def _ _)
          change ((UniversalEnvelopingAlgebra.ι ℂ (L := Matrix.ToLieAlgebra ℂ C.cartan)) ⁅x, y⁆ :
              C.Enveloping) ∈ Im
          rw [e]
          exact sub_mem (mul_mem hx hy) (mul_mem hy hx) }
    suffices hle : ∀ x, θ x = x → x ∈ T by
      have h : (Algebra.adjoin ℂ {z : C.Enveloping | ∃ x, θ x = x ∧ z =
          (UniversalEnvelopingAlgebra.ι ℂ x : C.Enveloping)}) ≤ Im := Algebra.adjoin_le (by
        rintro z ⟨x, hx, rfl⟩
        exact hle x hx)
      exact fun z hz => h hz
    have hH : ∀ β, C.thetaWord τ w β = β → C.cartanVec β ∈ T := by
      intro β hβ
      refine ⟨⟨_, hHmem β⟩, ?_, ?_⟩
      · change ((RatFunc.X : (RatFunc ℂ)) - 1)⁻¹ • (K (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc
          ℂ) RatFunc.X_ne_zero) (RootDatum.rootLattice C) β - 1) ∈ (wordSubalgebra
          (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) C X τ w (-c) s)
        refine Subalgebra.smul_mem _ (sub_mem ?_ hone) _
        exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨β, hβ, rfl⟩))
      · rw [hHsp]
        exact (ι_cartanVec β).symm
    intro x hx
    refine (LieSubalgebra.lieSpan_le (K := T)).mpr ?_ ((hfix x).mp hx)
    rintro y ((⟨j, hj, rfl | rfl⟩ | ⟨hy, hθy⟩) | ⟨i, hi, rfl⟩)
    · have hE : E (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) j ∈ classicalForm C := Algebra.subset_adjoin ⟨j, Or.inl rfl⟩
      exact ⟨⟨_, hE⟩, Algebra.subset_adjoin (Or.inl (Or.inl ⟨j, hj, Or.inl rfl⟩)),
        (hsp.2.2.1 j ⟨_, hE⟩).1 rfl⟩
    · have hF : F (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) j ∈ classicalForm C := Algebra.subset_adjoin ⟨j, Or.inr (Or.inl
        rfl)⟩
      exact ⟨⟨_, hF⟩, Algebra.subset_adjoin (Or.inl (Or.inl ⟨j, hj, Or.inr (Or.inl rfl)⟩)),
        (hsp.2.2.1 j ⟨_, hF⟩).2.1 rfl⟩
    · have hsum2 : y + θ y ∈ T := by
        clear hθy
        induction hy using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨i, rfl⟩ := hz
          beta_reduce
          have hd : (C.d i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (C.d_pos i).ne'
          have e : C.serreGenerator (.H i) = (C.d i : ℂ)⁻¹ • C.cartanVec (Finsupp.single i 1) := by
            rw [CartanDatum.cartanVec, Finset.sum_eq_single i
              (fun l _ hl => by simp [Finsupp.single_eq_of_ne hl]) (by simp)]
            simp [smul_smul, inv_mul_cancel₀ hd]
            rfl
          rw [e]
          erw [map_smul θ.toLinearEquiv]
          change (C.d i : ℂ)⁻¹ • C.cartanVec (Finsupp.single i 1) +
            (C.d i : ℂ)⁻¹ • θ (C.cartanVec (Finsupp.single i 1)) ∈ T
          rw [map_cartanVec hθ, ← smul_add]
          refine T.smul_mem _ ?_
          have e2 : C.cartanVec (Finsupp.single i 1) +
              C.cartanVec (C.thetaWord τ w (Finsupp.single i 1)) =
            C.cartanVec (Finsupp.single i 1 + C.thetaWord τ w (Finsupp.single i 1)) := by
            rw [CartanDatum.cartanVec_add]
          rw [e2]
          exact hH _ (by rw [map_add, hinv, add_comm])
        | zero => simp
        | add u v _ _ hu hv =>
          rw [map_add, add_add_add_comm]
          exact T.add_mem hu hv
        | smul r u _ hu =>
          erw [map_smul θ.toLinearEquiv]
          change r • u + r • θ u ∈ T
          rw [← smul_add]
          exact T.smul_mem r hu
      rw [hθy, ← two_smul ℂ] at hsum2
      have := T.smul_mem (2⁻¹ : ℂ) hsum2
      rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at this
    · obtain ⟨hmem, -, h⟩ := hgen i
      rcases h with ⟨hiX, -⟩ | ⟨-, hv⟩
      · exact absurd hiX hi
      · exact ⟨⟨_, hmem⟩, hgenmem i, hv⟩

end FurtherTheory.ClassicalLimit.Uq
