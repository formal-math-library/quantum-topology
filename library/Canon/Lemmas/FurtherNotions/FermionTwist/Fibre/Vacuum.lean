import Canon.Lemmas.FurtherNotions.FermionTwist.Fibre.Fock
import Canon.Lemmas.FurtherNotions.FermionTwist.Fibre.LowDegree
import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
import Mathlib.LinearAlgebra.Determinant

/-!
# Vacua

Let the spinors without boundary values have dimension `k`.  In the Fock space products of fewer
than `k` functionals vanish.  Products of `k` functionals are the vacua, which boundary values of
spinors annihilate.

## Main definitions

* `FurtherNotions.Fock.vacuum`: the vacuum of an alternating form on the spinors without boundary
  values.

## Main results

* `FurtherNotions.Fock.eq_top_of_vacuum_mem`: the vacua generate the Fock space.
-/

noncomputable section

namespace FurtherNotions

open CliffordAlgebra (contractLeft involute)
open ExteriorAlgebra (ιMulti)
open Module (Dual finrank Basis)

variable {K : Type*} [Field K]

/-- An alternating map that vanishes if one vector lies in a subspace is determined modulo the
subspace. -/
theorem alternating_congr {M X ι : Type*} [AddCommGroup M] [Module K M] [AddCommGroup X]
    [Module K X] [Finite ι] {F : M [⋀^ι]→ₗ[K] X} {W : Submodule K M}
    (hF : ∀ f i, f i ∈ W → F f = 0) {f f' : ι → M} (h : ∀ i, f i - f' i ∈ W) : F f = F f' := by
  classical
  have := Fintype.ofFinite ι
  have e : f = f' + (f - f') := (add_sub_cancel f' f).symm
  rw [e]
  refine (F.toMultilinearMap.map_add_univ f' (f - f')).trans ?_
  refine (Finset.sum_eq_single Finset.univ (fun s _ hs => ?_) fun h =>
    (h (Finset.mem_univ _)).elim).trans (by rw [Finset.piecewise_univ]; rfl)
  obtain ⟨i, hi⟩ := not_forall.1 (mt Finset.eq_univ_iff_forall.2 hs)
  exact hF _ i (by rw [Finset.piecewise_eq_of_notMem _ _ _ hi]; exact h i)

/-- An alternating map that vanishes if the first vector lies in a subspace vanishes if one of them
does. -/
theorem alternating_eq_zero {M X : Type*} [AddCommGroup M] [Module K M] [AddCommGroup X]
    [Module K X] {k : ℕ} {F : M [⋀^Fin (k + 1)]→ₗ[K] X} {W : Submodule K M}
    (hF : ∀ f, f 0 ∈ W → F f = 0) (f : Fin (k + 1) → M) (i) (hi : f i ∈ W) : F f = 0 := by
  by_cases h : i = 0
  · exact hF f (h ▸ hi)
  · rw [← neg_eq_zero, ← F.map_swap f h]
    exact hF _ (by rwa [Function.comp_apply, Equiv.swap_apply_right])

variable {V P N : Type*} [AddCommGroup V] [Module K V] [AddCommGroup P] [Module K P]
  [AddCommGroup N] [Module K N] {Q : QuadraticForm K V} {D : Filling Q P}

theorem ιMulti_mem_pow {k : ℕ} (f : Fin k → P) :
    ιMulti K k f ∈ LinearMap.range (ExteriorAlgebra.ι K : P →ₗ[K] _) ^ k :=
  ExteriorAlgebra.ιMulti_range K k ⟨f, rfl⟩

/-- A linear map that vanishes on products of `k` vectors. -/
theorem pow_le_of_ιMulti_mem {k : ℕ} {C : Submodule K (ExteriorAlgebra K P)}
    (h : ∀ f : Fin k → P, ιMulti K k f ∈ C) :
    LinearMap.range (ExteriorAlgebra.ι K : P →ₗ[K] _) ^ k ≤ C := by
  refine (ExteriorAlgebra.ιMulti_span_fixedDegree K k).symm.trans_le (Submodule.span_le.2 ?_)
  rintro _ ⟨f, rfl⟩
  exact h f

/-- The space `N` consists of the spinors without boundary values. -/
structure Filling.IsKernel (D : Filling Q P) (κ : N →ₗ[K] Dual K P) : Prop where
  injective : Function.Injective κ
  mem_range : ∀ d, (∀ v, d (D.pair v) = 0) → d ∈ LinearMap.range κ
  apply_pair : ∀ n v, κ n (D.pair v) = 0

namespace Fock

theorem contractLeft_ιMulti_eq_zero {k : ℕ} {d : Dual K P} (f : Fin k → P) (h : ∀ i, d (f i) = 0) :
    contractLeft d (ιMulti K k f) = 0 := by
  induction k with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_zero_apply]
    exact CliffordAlgebra.contractLeft_one (Q := (0 : QuadraticForm K P)) (d := d)
  | succ k ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    refine (CliffordAlgebra.contractLeft_ι_mul d (f 0) _).trans ?_
    rw [h, zero_smul, ih (Matrix.vecTail f) fun i => h i.succ, mul_zero, sub_zero]

theorem mk_ι_pair_mul (v : V) (y : ExteriorAlgebra K P) :
    mk D (ExteriorAlgebra.ι K (D.pair v) * y) =
      act D v (mk D y) - mk D (contractLeft (D.extend v) y) := by
  rw [act_mk, preAct_apply, map_add, add_sub_cancel_right]

variable [FiniteDimensional K N] {κ : N →ₗ[K] Dual K P} (hκ : D.IsKernel κ)

include hκ

/-- Products of few functionals vanish in the Fock space. -/
theorem mk_eq_zero_of_lowDegree {x : ExteriorAlgebra K P} (hx : x ∈ lowDegree K P (finrank K N)) :
    mk D x = 0 := by
  have h : lowDegree K P (finrank K N) ≤ LinearMap.ker (mk D) :=
    lowDegree_le fun j hj => pow_le_of_ιMulti_mem fun f => by
      let F : N →ₗ[K] Fin j → K := LinearMap.pi fun i => κ.flip (f i)
      obtain ⟨n, hn, hn0⟩ := (Submodule.ne_bot_iff _).1
        (F.ker_ne_bot_of_finrank_lt (by rwa [Module.finrank_fin_fun]))
      have hn' : κ n ≠ 0 := fun e => hn0 (hκ.injective (e.trans (map_zero κ).symm))
      obtain ⟨g, hg⟩ := DFunLike.ne_iff.1 hn'
      have e : ιMulti K j f =
          (κ n g)⁻¹ • contractLeft (κ n) (ExteriorAlgebra.ι K g * ιMulti K j f) := by
        have e := CliffordAlgebra.contractLeft_ι_mul (Q := (0 : QuadraticForm K P)) (κ n) g
          (ιMulti K j f)
        rw [contractLeft_ιMulti_eq_zero f fun i => congrFun hn i, mul_zero, sub_zero] at e
        exact (inv_smul_smul₀ hg _).symm.trans (congrArg _ e.symm)
      rw [LinearMap.mem_ker, e, map_smul, mk_contractLeft (hκ.apply_pair n), smul_zero]
  exact h hx

/-- Functionals of boundary values make products of `k` functionals vanish. -/
theorem mk_ιMulti_eq_zero {k : ℕ} (hk : finrank K N = k) (f : Fin k → P) (i)
    (hi : f i ∈ LinearMap.range D.pair) : mk D (ιMulti K k f) = 0 := by
  obtain _ | k := k
  · exact i.elim0
  refine alternating_eq_zero (F := (mk D).compAlternatingMap (ιMulti K (k + 1))) (fun f hf => ?_)
    f i hi
  obtain ⟨v, hv⟩ := hf
  have h := ιMulti_mem_pow (K := K) (Matrix.vecTail f)
  rw [LinearMap.compAlternatingMap_apply, ExteriorAlgebra.ιMulti_succ_apply, ← hv, mk_ι_pair_mul,
    mk_eq_zero_of_lowDegree hκ (mem_lowDegree (hk ▸ k.lt_succ_self) h), map_zero,
    mk_eq_zero_of_lowDegree hκ (lowDegree_mono (hk ▸ k.le_succ)
      (contractLeft_mem_lowDegree _ h)), sub_zero]

/-- Every functional on the spinors without boundary values extends. -/
theorem _root_.FurtherNotions.Filling.IsKernel.exists_section : ∃ s : Dual K N →ₗ[K] P,
    (∀ g n, κ n (s g) = g n) ∧ ∀ f, f - s (κ.flip f) ∈ LinearMap.range D.pair := by
  have hs : Function.Surjective κ.flip := LinearMap.flip_surjective_iff₁.2 hκ.injective
  obtain ⟨s, hs⟩ := κ.flip.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hs)
  have hs' (g) (n) : κ n (s g) = g n := LinearMap.congr_fun (LinearMap.congr_fun hs g) n
  refine ⟨s, hs', fun f => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1
    fun d hd => ?_⟩
  obtain ⟨n, rfl⟩ := hκ.mem_range d fun v => (Submodule.mem_dualAnnihilator d).1 hd _ ⟨v, rfl⟩
  rw [map_sub, hs', LinearMap.flip_apply, sub_self]

/-- Products of `k` functionals are multiples of one of them, by determinants. -/
theorem mk_ιMulti_eq {k : ℕ} (b : Basis (Fin k) K N) {s : Dual K N →ₗ[K] P}
    (hs : ∀ f, f - s (κ.flip f) ∈ LinearMap.range D.pair)
    (f : Fin k → P) : mk D (ιMulti K k f) =
      (Matrix.of fun i j => κ (b i) (f j)).det • mk D (ιMulti K k fun i => s (b.coord i)) := by
  have hk : finrank K N = k := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin k)
  let F := (mk D).compAlternatingMap (ιMulti K k)
  have h := alternating_congr (F := F) (mk_ιMulti_eq_zero hκ hk) (f := f)
    (f' := fun i => s (κ.flip (f i))) fun i => hs (f i)
  have h' : F.compLinearMap s = (LinearMap.toSpanSingleton K _
      (F fun i => s (b.coord i))).compAlternatingMap b.dualBasis.det := by
    refine b.dualBasis.ext_alternating fun v hv => ?_
    let σ : Equiv.Perm (Fin k) := Equiv.ofBijective v (Finite.injective_iff_bijective.1 hv)
    refine ((F.compLinearMap s).map_perm b.dualBasis σ).trans ?_
    have e : b.dualBasis.det (b.dualBasis ∘ σ) = Equiv.Perm.sign σ • (1 : K) := by
      rw [AlternatingMap.map_perm, b.dualBasis.det_self]
    refine Eq.trans ?_ (congrArg (· • F fun i => s (b.coord i)) e).symm
    rw [smul_assoc, one_smul, b.coe_dualBasis]
    rfl
  have e : b.dualBasis.toMatrix (fun i => κ.flip (f i)) = .of fun i j => κ (b i) (f j) :=
    Matrix.ext fun i j => b.dualBasis_repr (κ.flip (f j)) i
  exact h.trans ((DFunLike.congr_fun h' fun i => κ.flip (f i)).trans
    (congrArg (fun M : Matrix (Fin k) (Fin k) K => M.det • F fun i => s (b.coord i)) e))

variable {k : ℕ} (hk : finrank K N = k)

/-- The vacuum of an alternating form on the spinors without boundary values. -/
def vacuum : (N [⋀^Fin k]→ₗ[K] K) →ₗ[K] Fock D where
  toFun d := d (Module.finBasisOfFinrankEq K N hk) • mk D (ιMulti K k fun i =>
    hκ.exists_section.choose ((Module.finBasisOfFinrankEq K N hk).coord i))
  map_add' _ _ := add_smul _ _ _
  map_smul' _ _ := mul_smul _ _ _

/-- The vacuum of a determinant is a product. -/
theorem vacuum_eq {d : N [⋀^Fin k]→ₗ[K] K} {f : Fin k → P}
    (h : ∀ a, d a = (Matrix.of fun i j => κ (a i) (f j)).det) :
    vacuum hκ hk d = mk D (ιMulti K k f) := by
  rw [mk_ιMulti_eq hκ (Module.finBasisOfFinrankEq K N hk) hκ.exists_section.choose_spec.2, ← h]
  rfl

/-- The vacua are the multiples of a product of functionals dual to a basis. -/
theorem vacuum_eq_smul {b : Fin k → N} {c : Fin k → P}
    (h : ∀ i j, κ (b i) (c j) = (1 : Matrix (Fin k) (Fin k) K) i j) (d : N [⋀^Fin k]→ₗ[K] K) :
    vacuum hκ hk d = d b • mk D (ιMulti K k c) := by
  have hb : LinearIndependent K b := Fintype.linearIndependent_iff.2 fun g hg j => by
    have e := congrArg (κ.flip (c j)) hg
    simpa [h, Matrix.one_apply] using e
  let B := basisOfLinearIndependentOfCardEqFinrank' b hb ((Fintype.card_fin k).trans hk.symm)
  have hB : ⇑B = b := coe_basisOfLinearIndependentOfCardEqFinrank' ..
  have e (n : N) (i : Fin k) : κ n (c i) = B.repr n i := by
    conv_lhs => rw [← B.sum_repr n]
    simp [hB, h, Matrix.one_apply]
  have hd : vacuum hκ hk B.det = mk D (ιMulti K k c) := vacuum_eq hκ hk fun a => by
    rw [B.det_apply, ← Matrix.det_transpose]
    exact congrArg Matrix.det (Matrix.ext fun i j => (e (a i) j).symm)
  rw [← hd, ← map_smul, ← hB, ← AlternatingMap.eq_smul_basis_det]

/-- Boundary values of spinors annihilate the vacua. -/
theorem act_vacuum {v : V} (hv : D.pair v = 0) (d : N [⋀^Fin k]→ₗ[K] K) :
    act D v (vacuum hκ hk d) = 0 := by
  subst hk
  refine (map_smul (act D v) _ _).trans (smul_eq_zero_of_right _ ?_)
  rw [act_mk, preAct_apply, hv, map_zero, zero_mul, zero_add]
  exact mk_eq_zero_of_lowDegree hκ (contractLeft_mem_lowDegree _ (ιMulti_mem_pow _))

theorem parity_vacuum (d : N [⋀^Fin k]→ₗ[K] K) :
    parity D (vacuum hκ hk d) = (-1 : ℤ) ^ k • vacuum hκ hk d := by
  have h (f : Fin k → P) : involute (ιMulti K k f) = (-1 : ℤ) ^ k • ιMulti K k f := by
    have e := CliffordAlgebra.involute_prod_map_ι (Q := (0 : QuadraticForm K P)) (List.ofFn f)
    rw [List.length_ofFn, List.map_ofFn] at e
    refine e.trans ?_
    rw [← Int.cast_smul_eq_zsmul K, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rfl
  refine (map_smul (parity D) _ _).trans ?_
  rw [parity_mk, h, map_zsmul, smul_comm]
  rfl

/-- The vacua generate the Fock space. -/
theorem eq_top_of_vacuum_mem {U : Submodule K (Fock D)} (hU : ∀ v, ∀ x ∈ U, act D v x ∈ U)
    (h : ∀ d, vacuum hκ hk d ∈ U) : U = ⊤ := by
  have key (j : ℕ) : LinearMap.range (ExteriorAlgebra.ι K : P →ₗ[K] _) ^ j ≤ U.comap (mk D) := by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    refine pow_le_of_ιMulti_mem fun f => ?_
    rcases lt_trichotomy j k with hj | rfl | hj
    · rw [Submodule.mem_comap,
        mk_eq_zero_of_lowDegree hκ (mem_lowDegree (hk ▸ hj) (ιMulti_mem_pow f))]
      exact zero_mem _
    · let b := Module.finBasisOfFinrankEq K N hk
      have h1 : b.det b • mk D (ιMulti K j fun i => hκ.exists_section.choose (b.coord i)) ∈ U :=
        h b.det
      rw [b.det_self, one_smul] at h1
      rw [Submodule.mem_comap, mk_ιMulti_eq hκ b hκ.exists_section.choose_spec.2]
      exact Submodule.smul_mem _ _ h1
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hj)
      let F := (U.mkQ ∘ₗ mk D).compAlternatingMap (ιMulti K (n + 1))
      suffices h : F f = 0 from (Submodule.Quotient.mk_eq_zero U).1 h
      obtain ⟨s, -, hs⟩ := hκ.exists_section
      have hF (f : Fin (n + 1) → P) (i) (hi : f i ∈ LinearMap.range D.pair) : F f = 0 := by
        refine alternating_eq_zero (F := F) (fun f hf => ?_) f i hi
        obtain ⟨v, hv⟩ := hf
        refine (Submodule.Quotient.mk_eq_zero U).2 ?_
        change mk D (ιMulti K (n + 1) f) ∈ U
        have h' := ιMulti_mem_pow (K := K) (Matrix.vecTail f)
        rw [ExteriorAlgebra.ιMulti_succ_apply, ← hv, mk_ι_pair_mul]
        refine sub_mem (hU _ _ (ih n n.lt_succ_self h')) ?_
        exact (lowDegree_le fun j hj => ih j (hj.trans n.lt_succ_self) :
          lowDegree K P n ≤ U.comap (mk D)) (contractLeft_mem_lowDegree _ h')
      refine (alternating_congr hF (f' := fun i => s (κ.flip (f i))) fun i => hs (f i)).trans ?_
      refine (F.compLinearMap s).map_linearDependent (fun i => κ.flip (f i)) fun hf => ?_
      have := hf.fintype_card_le_finrank
      rw [Fintype.card_fin, Subspace.dual_finrank_eq, hk] at this
      exact absurd hj (not_lt.2 this)
  refine top_unique fun x _ => ?_
  obtain ⟨x, rfl⟩ := mk_surjective D x
  exact (iSup_le key : _ ≤ U.comap (mk D)) ((CliffordAlgebra.iSup_ι_range_eq_top _).ge trivial)

end Fock

end FurtherNotions

end
