import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Derivation.Killing
import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Maximal solvable subalgebras

Let `L` be a Lie algebra with nondegenerate Killing form over an algebraically closed field of
characteristic zero and let `b` be a maximal solvable subalgebra. Then `b` contains the replicas
of its elements, in particular their semisimple parts, and an element of `b` is orthogonal to `b`
exactly when its adjoint action is nilpotent.

## Main results

* `LieAlgebra.exists_replica`: every additive change of the eigenvalues of `ad x` is inner.
* `LieAlgebra.isNilpotent_ad_of_forall_replica`: the trace criterion for nilpotency.
* `LieAlgebra.isNilpotent_ad_iff_forall_killingForm_eq_zero`: nilpotency in a maximal solvable
  subalgebra.
-/

noncomputable section

open Module Module.End

namespace LieModule

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra.IsSolvable L]

/-- In a finite-dimensional module of a solvable Lie algebra brackets act nilpotently, and so does
the product of a nilpotent action with any other one. -/
theorem isNilpotent_toEnd_lie_and_mul {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M] (x y : L) :
    _root_.IsNilpotent (toEnd K L M ⁅x, y⁆) ∧
      (_root_.IsNilpotent (toEnd K L M x) →
        _root_.IsNilpotent (toEnd K L M x * toEnd K L M y)) := by
  induction hd : finrank K M using Nat.strong_induction_on generalizing M with
  | _ d ih =>
    subst hd
    rcases subsingleton_or_nontrivial M with hM | hM
    · exact ⟨⟨1, LinearMap.ext fun m ↦ Subsingleton.elim _ _⟩,
        fun _ ↦ ⟨1, LinearMap.ext fun m ↦ Subsingleton.elim _ _⟩⟩
    obtain ⟨χ, hχ⟩ := exists_nontrivial_weightSpace_of_isSolvable K L M
    obtain ⟨⟨v, hv⟩, hv0'⟩ := exists_ne (0 : weightSpace M χ)
    have hv0 : v ≠ 0 := fun h ↦ hv0' (Subtype.ext h)
    rw [mem_weightSpace] at hv
    let N : LieSubmodule K L M :=
      { toSubmodule := K ∙ v
        lie_mem := by
          intro z m hm
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hm
          exact Submodule.mem_span_singleton.mpr ⟨c * χ z, by rw [lie_smul, hv z, mul_smul]⟩ }
    have hlt : finrank K (M ⧸ N) < finrank K M := by
      have h1 := N.toSubmodule.finrank_quotient_add_finrank
      have h2 : finrank K N.toSubmodule = 1 := finrank_span_singleton hv0
      change finrank K (M ⧸ N.toSubmodule) < _
      omega
    obtain ⟨ih₁, ih₂⟩ := ih _ hlt rfl
    have hmk (z : L) (m : M) : toEnd K L (M ⧸ N) z (LieSubmodule.Quotient.mk' N m) =
        LieSubmodule.Quotient.mk' N (toEnd K L M z m) := by
      simp [LieModuleHom.map_lie]
    -- nilpotency on the quotient and vanishing on `v` give nilpotency
    have step : ∀ (T : Module.End K M) (T' : Module.End K (M ⧸ N)),
        (∀ m, T' (LieSubmodule.Quotient.mk' N m) = LieSubmodule.Quotient.mk' N (T m)) →
        _root_.IsNilpotent T' → T v = 0 → _root_.IsNilpotent T := by
      rintro T T' hTT' ⟨k, hk⟩ hTv
      refine ⟨k + 1, LinearMap.ext fun m ↦ ?_⟩
      have hpow : ∀ i : ℕ, (T' ^ i) (LieSubmodule.Quotient.mk' N m) =
          LieSubmodule.Quotient.mk' N ((T ^ i) m) := by
        intro i
        induction i with
        | zero => rfl
        | succ i hi => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hi,
            hTT']
      have h0 : (T ^ k) m ∈ N := by
        have := hpow k
        rw [hk, LinearMap.zero_apply] at this
        exact (LieSubmodule.Quotient.mk_eq_zero N).mp this.symm
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h0
      rw [pow_succ', Module.End.mul_apply, ← hc, map_smul, hTv, smul_zero, LinearMap.zero_apply]
    constructor
    · refine step _ _ (hmk _) ih₁ ?_
      rw [toEnd_apply_apply, lie_lie, hv x, hv y, lie_smul, lie_smul, hv x, hv y, smul_smul,
        smul_smul, mul_comm, sub_self]
    · intro hx
      have hχx : χ x = 0 := by
        obtain ⟨k, hk⟩ := hx
        have hpow : ∀ i : ℕ, (toEnd K L M x ^ i) v = χ x ^ i • v := by
          intro i
          induction i with
          | zero => simp
          | succ i hi => rw [pow_succ', Module.End.mul_apply, hi, map_smul, toEnd_apply_apply,
              hv x, smul_smul, pow_succ]
        have := hpow k
        rw [hk, LinearMap.zero_apply, eq_comm, smul_eq_zero] at this
        exact eq_zero_of_pow_eq_zero (this.resolve_right hv0)
      have hxq : _root_.IsNilpotent (toEnd K L (M ⧸ N) x) := by
        obtain ⟨k, hk⟩ := hx
        refine ⟨k, LinearMap.ext fun q ↦ ?_⟩
        obtain ⟨m, rfl⟩ := LieSubmodule.Quotient.surjective_mk' N q
        have hpow : ∀ i : ℕ, (toEnd K L (M ⧸ N) x ^ i) (LieSubmodule.Quotient.mk' N m) =
            LieSubmodule.Quotient.mk' N ((toEnd K L M x ^ i) m) := by
          intro i
          induction i with
          | zero => rfl
          | succ i hi => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hi,
              hmk]
        rw [hpow, hk, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
      refine step _ (toEnd K L (M ⧸ N) x * toEnd K L (M ⧸ N) y) ?_ (ih₂ hxq) ?_
      · intro m
        rw [Module.End.mul_apply, Module.End.mul_apply, hmk, hmk]
      · simp [hv, hχx]

end LieModule

namespace LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- A subalgebra spanned by a solvable ideal and a solvable subalgebra is solvable. -/
theorem isSolvable_of_ideal_sup_eq {P I M : LieSubalgebra K L}
    (hI : ∀ x ∈ P, ∀ y ∈ I, ⁅x, y⁆ ∈ I) (hMP : M ≤ P)
    (hsup : P.toSubmodule ≤ I.toSubmodule ⊔ M.toSubmodule) [IsSolvable I] [IsSolvable M] :
    IsSolvable P := by
  obtain ⟨i, hi⟩ := IsSolvable.solvable K I
  obtain ⟨j, hj⟩ := IsSolvable.solvable K M
  let J : LieIdeal K P :=
    { toSubmodule := I.toSubmodule.comap P.toSubmodule.subtype
      lie_mem := fun {x y} hy ↦ hI x x.2 y hy }
  have hJ : IsSolvable J := by
    let φ : J →ₗ⁅K⁆ I :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        map_lie' := fun {_ _} ↦ rfl }
    exact Function.Injective.lieAlgebra_isSolvable (f := φ)
      fun x y h ↦ Subtype.ext (Subtype.ext (Subtype.ext_iff.mp h :))
  have hq : ∀ k, ∀ x ∈ derivedSeries K P k,
      ∃ m : M, m ∈ derivedSeries K M k ∧ (x : L) - (m : L) ∈ I := by
    intro k
    induction k with
    | zero =>
      intro x _
      obtain ⟨a, ha, m, hm, hxm⟩ := Submodule.mem_sup.mp (hsup x.2)
      refine ⟨⟨m, hm⟩, LieSubmodule.mem_top _, ?_⟩
      rw [← hxm, add_sub_cancel_right]
      exact ha
    | succ k ih =>
      intro x hx
      rw [derivedSeries_def, derivedSeriesOfIdeal_succ, ← derivedSeries_def,
        ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
      induction hx using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨u, hu, v, hv, rfl⟩ := hz
        obtain ⟨m, hm, hum⟩ := ih u hu
        obtain ⟨m', hm', hvm⟩ := ih v hv
        refine ⟨⁅m, m'⁆, ?_, ?_⟩
        · rw [derivedSeries_def, derivedSeriesOfIdeal_succ, ← derivedSeries_def]
          exact LieSubmodule.lie_mem_lie hm hm'
        · have h1 := hI _ u.2 _ hvm
          have h2 := hI _ (hMP m'.2) _ hum
          have h3 : (⁅u, v⁆ : P).1 - (⁅m, m'⁆ : M).1 =
              ⁅(u : L), (v : L) - (m' : L)⁆ - ⁅(m' : L), (u : L) - (m : L)⁆ := by
            simp only [LieSubalgebra.coe_bracket, lie_sub]
            rw [← lie_skew (m' : L) (u : L), ← lie_skew (m' : L) (m : L)]
            abel
          rw [h3]
          exact sub_mem h1 h2
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | add a b _ _ ha hb =>
        obtain ⟨m, hm, h⟩ := ha
        obtain ⟨m', hm', h'⟩ := hb
        refine ⟨m + m', add_mem hm hm', ?_⟩
        have := add_mem h h'
        simpa [add_sub_add_comm] using this
      | smul c a _ ha =>
        obtain ⟨m, hm, h⟩ := ha
        refine ⟨c • m, Submodule.smul_mem _ c hm, ?_⟩
        have := I.smul_mem c h
        simpa [smul_sub] using this
  have hle : derivedSeries K P j ≤ J := by
    intro x hx
    obtain ⟨m, hm, h⟩ := hq j x hx
    rw [hj, LieSubmodule.mem_bot] at hm
    subst hm
    change (x : L) ∈ I
    simpa using h
  obtain ⟨l, hl⟩ := IsSolvable.solvable K J
  refine IsSolvable.mk (R := K) (k := l + j) ?_
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hl
  rw [derivedSeries_def, derivedSeriesOfIdeal_add, eq_bot_iff, ← hl, ← derivedSeries_def]
  exact derivedSeriesOfIdeal_mono hle l

variable [FiniteDimensional K L]

/-- A solvable subalgebra is contained in a maximal one. -/
theorem exists_maximal_isSolvable_ge {P : LieSubalgebra K L} (hP : IsSolvable P) :
    ∃ b : LieSubalgebra K L, P ≤ b ∧ Maximal (fun S : LieSubalgebra K L ↦ IsSolvable S) b := by
  classical
  obtain ⟨m, hm⟩ := Nat.sSup_mem
    (s := {k | ∃ S : LieSubalgebra K L, P ≤ S ∧ IsSolvable S ∧ finrank K S = k})
    ⟨_, P, le_rfl, hP, rfl⟩ ⟨finrank K L, by
      rintro _ ⟨S, -, -, rfl⟩
      exact S.toSubmodule.finrank_le⟩
  obtain ⟨hPS, hS, hmax⟩ := hm
  refine ⟨m, hPS, hS, fun T hT hle x hx ↦ ?_⟩
  have hTk : finrank K T ≤ finrank K m := by
    rw [hmax]
    exact le_csSup ⟨finrank K L, by
      rintro _ ⟨S, -, -, rfl⟩
      exact S.toSubmodule.finrank_le⟩ ⟨T, hPS.trans hle, hT, rfl⟩
  have : T.toSubmodule = m.toSubmodule :=
    (Submodule.eq_of_le_of_finrank_le (fun y hy ↦ hle hy) hTk).symm
  exact this.le hx

omit [FiniteDimensional K L] in
/-- An element normalising a maximal solvable subalgebra lies in it. -/
theorem mem_of_maximal_isSolvable {b : LieSubalgebra K L}
    (hb : Maximal (fun S : LieSubalgebra K L ↦ IsSolvable S) b) {z : L}
    (hz : ∀ y ∈ b, ⁅z, y⁆ ∈ b) : z ∈ b := by
  let S : LieSubalgebra K L :=
    { toSubmodule := b.toSubmodule ⊔ K ∙ z
      lie_mem' := by
        intro p q hp hq
        obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hp
        obtain ⟨u', hu', w', hw', rfl⟩ := Submodule.mem_sup.mp hq
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
        obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.mp hw'
        refine Submodule.mem_sup_left ?_
        simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, add_zero]
        refine add_mem (add_mem (b.lie_mem hu hu') (b.smul_mem c (hz u' hu'))) (b.smul_mem c' ?_)
        rw [← lie_skew]
        exact neg_mem (hz u hu) }
  have hbS : b ≤ S := fun x hx ↦ Submodule.mem_sup_left hx
  have hzS : z ∈ S := Submodule.mem_sup_right (Submodule.mem_span_singleton_self z)
  let Z : LieSubalgebra K L :=
    { toSubmodule := K ∙ z
      lie_mem' := by
        intro p q hp hq
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hp
        obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.mp hq
        simp }
  have : IsLieAbelian Z := ⟨by
    rintro ⟨p, hp⟩ ⟨q, hq⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hp
    obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.mp hq
    ext
    simp⟩
  have : IsSolvable b := hb.prop
  have hS : IsSolvable S := by
    refine isSolvable_of_ideal_sup_eq (I := b) (M := Z) ?_ ?_ le_rfl
    · intro x hx y hy
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [add_lie, smul_lie]
      exact add_mem (b.lie_mem hu hy) (b.smul_mem c (hz y hy))
    · exact fun x hx ↦ Submodule.mem_sup_right hx
  exact hb.le_of_ge hS hbS hzS

variable [IsAlgClosed K] [IsKilling K L]

/-- An additive change of the eigenvalues of `ad x` is given by an inner derivation. -/
theorem exists_replica (φ : K →+ K) (x : L) :
    ∃ z : L, ∀ (a : K), ∀ y ∈ (ad K L x).maxGenEigenspace a, ⁅z, y⁆ = φ a • y := by
  classical
  set V := (ad K L x).maxGenEigenspace
  have hint : DirectSum.IsInternal V :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (independent_maxGenEigenspace _)
      (iSup_maxGenEigenspace_eq_top _)
  let D : L →ₗ[K] L := (DirectSum.toModule K K L fun a ↦ φ a • (V a).subtype) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap V) hint).symm.toLinearMap
  have hD : ∀ (a : K), ∀ y ∈ V a, D y = φ a • y := by
    intro a y hy
    have h1 : (LinearEquiv.ofBijective (DirectSum.coeLinearMap V) hint).symm y =
        DirectSum.lof K K (fun a ↦ V a) a ⟨y, hy⟩ := by
      rw [LinearEquiv.symm_apply_eq]
      rw [DirectSum.lof_eq_of]
      exact (DirectSum.coeLinearMap_of V a ⟨y, hy⟩).symm
    simp [D, h1]
  have hder : ∀ y z : L, D ⁅y, z⁆ = ⁅y, D z⁆ - ⁅z, D y⁆ := by
    intro y z
    have htop : ⨆ a, V a = ⊤ := iSup_maxGenEigenspace_eq_top _
    have hy : y ∈ ⨆ a, V a := by rw [htop]; trivial
    have hz : z ∈ ⨆ a, V a := by rw [htop]; trivial
    induction hy using Submodule.iSup_induction' with
    | zero => simp
    | add u v _ _ hu hv => simp only [add_lie, map_add, lie_add, hu, hv]; abel
    | mem a u hu =>
      induction hz using Submodule.iSup_induction' with
      | zero => simp
      | add v w _ _ hv hw => simp only [add_lie, map_add, lie_add, hv, hw]; abel
      | mem b v hv =>
        have huv : ⁅u, v⁆ ∈ V (a + b) := LieModule.lie_mem_maxGenEigenspace_toEnd hu hv
        rw [hD _ _ huv, hD _ _ hu, hD _ _ hv, lie_smul, lie_smul, ← lie_skew v u, smul_neg,
          map_add, add_smul, sub_neg_eq_add, add_comm]
  obtain ⟨z, hz⟩ := LieDerivation.IsKilling.exists_eq_ad (⟨D, hder⟩ : LieDerivation K L L)
  refine ⟨z, fun a y hy ↦ ?_⟩
  have := DFunLike.congr_fun hz y
  rw [← LieDerivation.coeFn_coe, LieDerivation.coe_ad_apply_eq_ad_apply, ad_apply] at this
  exact this.trans (hD a y hy)

omit [IsKilling K L] in
/-- A subspace invariant under `ad x` is invariant under its replicas. -/
theorem lie_mem_of_replica {φ : K →+ K} {x z : L}
    (hz : ∀ (a : K), ∀ y ∈ (ad K L x).maxGenEigenspace a, ⁅z, y⁆ = φ a • y) (W : Submodule K L)
    (hW : ∀ w ∈ W, ⁅x, w⁆ ∈ W) : ∀ w ∈ W, ⁅z, w⁆ ∈ W := by
  intro w hw
  have h := Submodule.inf_iSup_genEigenspace (f := ad K L x) (p := W) hW ⊤
  rw [show (⨆ μ, (ad K L x).genEigenspace μ ⊤) = ⊤ from iSup_maxGenEigenspace_eq_top _,
    inf_top_eq] at h
  rw [h] at hw
  induction hw using Submodule.iSup_induction' with
  | zero => simp
  | add u v _ _ hu hv => rw [lie_add]; exact add_mem hu hv
  | mem a u hu =>
    rw [hz a u hu.2]
    exact W.smul_mem _ hu.1

omit [IsKilling K L] in
/-- The replicas of an element of a maximal solvable subalgebra lie in it. -/
theorem replica_mem {b : LieSubalgebra K L}
    (hb : Maximal (fun S : LieSubalgebra K L ↦ IsSolvable S) b) {φ : K →+ K} {x z : L}
    (hx : x ∈ b) (hz : ∀ (a : K), ∀ y ∈ (ad K L x).maxGenEigenspace a, ⁅z, y⁆ = φ a • y) :
    z ∈ b :=
  mem_of_maximal_isSolvable hb (lie_mem_of_replica hz b.toSubmodule fun _ hw ↦ b.lie_mem hx hw)

/-- The semisimple and nilpotent parts of an element, in every maximal solvable subalgebra that
contains it. -/
theorem exists_semisimple_part (x : L) :
    ∃ s : L, (∀ (a : K), ∀ y ∈ (ad K L x).maxGenEigenspace a, ⁅s, y⁆ = a • y) ∧
      _root_.IsNilpotent (ad K L (x - s)) ∧ ⁅s, x⁆ = 0 := by
  obtain ⟨s, hs⟩ := exists_replica (AddMonoidHom.id K) x
  refine ⟨s, hs, ?_, ?_⟩
  · refine Module.End.isNilpotent_iff_of_finite.mpr fun y ↦ ?_
    have hy : y ∈ ⨆ a, (ad K L x).maxGenEigenspace a := by
      rw [iSup_maxGenEigenspace_eq_top]; trivial
    induction hy using Submodule.iSup_induction' with
    | zero => exact ⟨0, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨i, hi⟩ := hu
      obtain ⟨j, hj⟩ := hv
      refine ⟨i + j, ?_⟩
      rw [map_add, Module.End.pow_map_zero_of_le (Nat.le_add_right i j) hi,
        Module.End.pow_map_zero_of_le (Nat.le_add_left j i) hj, add_zero]
    | mem a u hu =>
      obtain ⟨k, hk⟩ := (mem_maxGenEigenspace _ _ _).mp hu
      refine ⟨k, ?_⟩
      have hstep : ∀ i : ℕ, (ad K L (x - s) ^ i) u = ((ad K L x - a • 1) ^ i) u ∧
          ((ad K L x - a • 1) ^ i) u ∈ (ad K L x).maxGenEigenspace a := by
        intro i
        induction i with
        | zero => exact ⟨rfl, hu⟩
        | succ i hi =>
          obtain ⟨h1, h2⟩ := hi
          constructor
          · rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, h1]
            have := hs a _ h2
            simp only [AddMonoidHom.id_apply] at this
            simp [this]
          · rw [pow_succ', Module.End.mul_apply]
            exact mapsTo_maxGenEigenspace_of_comm
              ((Commute.refl _).sub_right ((Commute.one_right _).smul_right _)) a h2
      rw [(hstep k).1, hk]
  · have hx : x ∈ (ad K L x).maxGenEigenspace 0 :=
      eigenspace_le_maxGenEigenspace (by simp)
    simpa using hs 0 x hx

variable [CharZero K]

/-- An element that is orthogonal to all its replicas acts nilpotently. -/
theorem isNilpotent_ad_of_forall_replica {x : L}
    (h : ∀ (φ : K →+ K) (z : L),
      (∀ (a : K), ∀ y ∈ (ad K L x).maxGenEigenspace a, ⁅z, y⁆ = φ a • y) →
        killingForm K L z x = 0) :
    _root_.IsNilpotent (ad K L x) := by
  classical
  set V := (ad K L x).maxGenEigenspace
  have hint : DirectSum.IsInternal V :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (independent_maxGenEigenspace _)
      (iSup_maxGenEigenspace_eq_top _)
  have hfin : {a | V a ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep (independent_maxGenEigenspace _)
  suffices hzero : ∀ a ∈ hfin.toFinset, a = 0 by
    refine Module.End.isNilpotent_iff_of_finite.mpr fun y ↦ ?_
    have htop : V 0 = ⊤ := by
      refine eq_top_iff.mpr ((show (⊤ : Submodule K L) ≤ ⨆ a, V a from
        (iSup_maxGenEigenspace_eq_top _).ge).trans (iSup_le fun a ↦ ?_))
      by_cases ha : V a = ⊥
      · rw [ha]; exact bot_le
      · rw [hzero a (by simpa using ha)]
    obtain ⟨k, hk⟩ := (mem_maxGenEigenspace _ _ _).mp (show y ∈ V 0 by rw [htop]; trivial)
    exact ⟨k, by simpa using hk⟩
  -- the sum `∑ a * φ a * dim V a` vanishes for rational valued `φ`
  have hsum : ∀ φ : K →ₗ[ℚ] ℚ, ∑ a ∈ hfin.toFinset, (φ a * φ a) * finrank K (V a) = 0 := by
    intro φ
    let ψ : K →+ K := (Rat.castHom K).toAddMonoidHom.comp φ.toAddMonoidHom
    obtain ⟨z, hz⟩ := exists_replica ψ x
    have h0 : killingForm K L z x = 0 := h ψ z hz
    have hVx : ∀ a, Set.MapsTo (ad K L x) (V a) (V a) :=
      fun a ↦ mapsTo_maxGenEigenspace_of_comm (Commute.refl _) a
    have hmaps : ∀ a, Set.MapsTo (ad K L z * ad K L x) (V a) (V a) := by
      intro a y hy
      rw [SetLike.mem_coe, Module.End.mul_apply, ad_apply K L z, hz a _ (hVx a hy)]
      exact (V a).smul_mem _ (hVx a hy)
    rw [killingForm_apply_apply, ← Module.End.mul_eq_comp,
      LinearMap.trace_eq_sum_trace_restrict' hint hfin hmaps] at h0
    have hval : ∀ a, LinearMap.trace K (V a) ((ad K L z * ad K L x).restrict (hmaps a)) =
        ψ a * (a * finrank K (V a)) := by
      intro a
      have h1 : (ad K L z * ad K L x).restrict (hmaps a) = ψ a • (ad K L x).restrict (hVx a) := by
        ext y
        exact hz a _ (hVx a y.2)
      have h2 := isNilpotent_restrict_maxGenEigenspace_sub_algebraMap (ad K L x) a
      have h3 : (ad K L x).restrict (hVx a) = ((ad K L x) - algebraMap K _ a).restrict
          (mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes _ a) a) +
            a • (1 : Module.End K (V a)) := by
        ext y
        change ⁅x, (y : L)⁆ = (ad K L x - algebraMap K _ a) (y : L) + a • (y : L)
        simp
      rw [h1, map_smul, h3, map_add, (LinearMap.isNilpotent_trace_of_isNilpotent h2).eq_zero,
        map_smul, zero_add]
      simp [LinearMap.trace_one]
    simp only [hval] at h0
    -- apply `φ`
    have hφ := congrArg φ h0
    rw [map_sum, map_zero] at hφ
    refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans hφ
    have : ψ a * (a * (finrank K (V a) : K)) = (φ a * finrank K (V a)) • a := by
      rw [Rat.smul_def, Rat.cast_mul, Rat.cast_natCast]
      change ((φ a : ℚ) : K) * _ = _
      ring
    rw [this, map_smul, smul_eq_mul]
    ring
  intro a ha
  by_contra ha0
  obtain ⟨φ, hφ⟩ : ∃ φ : K →ₗ[ℚ] ℚ, φ a ≠ 0 := by
    by_contra! h0
    exact ha0 ((Module.forall_dual_apply_eq_zero_iff ℚ a).mp h0)
  have hnn : ∀ b ∈ hfin.toFinset, 0 ≤ φ b * φ b * (finrank K (V b) : ℚ) :=
    fun b _ ↦ mul_nonneg (mul_self_nonneg _) (Nat.cast_nonneg _)
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (hsum φ) a ha
  have hdim : finrank K (V a) ≠ 0 := fun h' ↦
    (hfin.mem_toFinset.mp ha) (Submodule.finrank_eq_zero.mp h')
  simp [hφ, hdim] at h0

/-- An element of a maximal solvable subalgebra is orthogonal to it exactly when it acts
nilpotently. -/
theorem isNilpotent_ad_iff_forall_killingForm_eq_zero {b : LieSubalgebra K L}
    (hb : Maximal (fun S : LieSubalgebra K L ↦ IsSolvable S) b) {x : L} (hx : x ∈ b) :
    _root_.IsNilpotent (ad K L x) ↔ ∀ y ∈ b, killingForm K L x y = 0 := by
  have : IsSolvable b := hb.prop
  refine ⟨fun h y hy ↦ ?_, fun h ↦ isNilpotent_ad_of_forall_replica fun φ z hz ↦ ?_⟩
  · have := (LieModule.isNilpotent_toEnd_lie_and_mul (K := K) (L := b) (M := L) ⟨x, hx⟩ ⟨y, hy⟩).2 h
    exact (LinearMap.isNilpotent_trace_of_isNilpotent this).eq_zero
  rw [LieModule.traceForm_comm]
  exact h z (replica_mem hb hx hz)

end LieAlgebra
