import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Algebra.Lie.Derivation.Basic
import Mathlib.Algebra.Lie.Weights.Killing
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Conjugacy of Cartan subalgebras

Two Cartan subalgebras of a finite-dimensional complex Lie algebra with nondegenerate Killing form
are carried to each other by an automorphism.

The conjugates of the elements of a Cartan subalgebra at which no root vanishes contain a
neighbourhood of each such element, by the inverse function theorem applied to products of
exponentials of root vectors. The regular elements form a connected dense set, the complement of
the zeros of a polynomial, and each of them lies in one Cartan subalgebra only.

## Main results

* `LieAlgebra.exists_lieEquiv_map_cartan_eq`: conjugacy of Cartan subalgebras.
-/

noncomputable section

open Module Module.End Topology Filter Set
open scoped Polynomial

namespace LieAlgebra.CartanConjugacy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The exponential series up to degree `N`. -/
def truncExp (A : E →L[ℂ] E) (N : ℕ) (t : ℂ) : E →L[ℂ] E :=
  ∑ i ∈ Finset.range N, (t ^ i * (i.factorial : ℂ)⁻¹) • A ^ i

theorem truncExp_zero (A : E →L[ℂ] E) {N : ℕ} (hN : 0 < N) : truncExp A N 0 = 1 := by
  rw [truncExp, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [hi]
  · simp [hN]

theorem hasStrictFDerivAt_truncExp (A : E →L[ℂ] E) {N : ℕ} (hN : 1 < N) :
    HasStrictFDerivAt (truncExp A N)
      ((ContinuousLinearMap.id ℂ ℂ).smulRight A) (0 : ℂ) := by
  have h : ∀ i ∈ Finset.range N,
      HasStrictFDerivAt (fun t : ℂ ↦ (t ^ i * (i.factorial : ℂ)⁻¹) • A ^ i)
        (if i = 1 then (ContinuousLinearMap.id ℂ ℂ).smulRight A else 0) (0 : ℂ) := by
    intro i _
    have hd := ((hasStrictDerivAt_pow i (0 : ℂ)).mul_const ((i.factorial : ℂ)⁻¹)).smul_const (A ^ i)
    rcases eq_or_ne i 1 with rfl | hi
    · refine hd.hasStrictFDerivAt.congr_fderiv ?_
      ext
      simp
    · rw [if_neg hi]
      refine hd.hasStrictFDerivAt.congr_fderiv ?_
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · ext; simp
      · ext; simp [zero_pow (by omega : i - 1 ≠ 0)]
  refine (HasStrictFDerivAt.fun_sum h).congr_fderiv ?_
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr hN)]

/-- The product of the exponentials of a family of operators. -/
def prodExp (N : ℕ) : (k : ℕ) → (Fin k → E →L[ℂ] E) → (Fin k → ℂ) → (E →L[ℂ] E)
  | 0, _, _ => 1
  | k + 1, A, y => truncExp (A 0) N (y 0) * prodExp N k (Fin.tail A) (Fin.tail y)

theorem prodExp_zero {N : ℕ} (hN : 0 < N) :
    ∀ (k : ℕ) (A : Fin k → E →L[ℂ] E), prodExp N k A 0 = 1
  | 0, _ => rfl
  | k + 1, A => by
    have h : Fin.tail (0 : Fin (k + 1) → ℂ) = 0 := rfl
    rw [prodExp, Pi.zero_apply, truncExp_zero _ hN, h, prodExp_zero hN k, one_mul]

theorem hasStrictFDerivAt_prodExp [CompleteSpace E] {N : ℕ} (hN : 1 < N) :
    ∀ (k : ℕ) (A : Fin k → E →L[ℂ] E), HasStrictFDerivAt (prodExp N k A)
      (∑ i, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) i).smulRight (A i)) 0
  | 0, A => by
    refine (hasStrictFDerivAt_const (1 : E →L[ℂ] E) (0 : Fin 0 → ℂ)).congr_fderiv ?_
    simp
  | k + 1, A => by
    let L₀ : (Fin (k + 1) → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
    let L₁ : (Fin (k + 1) → ℂ) →L[ℂ] (Fin k → ℂ) :=
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj i.succ
    have h₀ : HasStrictFDerivAt (fun y ↦ truncExp (A 0) N (L₀ y))
        (((ContinuousLinearMap.id ℂ ℂ).smulRight (A 0)).comp L₀) 0 := by
      refine HasStrictFDerivAt.comp (0 : Fin (k + 1) → ℂ) ?_ L₀.hasStrictFDerivAt
      rw [map_zero]
      exact hasStrictFDerivAt_truncExp _ hN
    have h₁ : HasStrictFDerivAt (fun y ↦ prodExp N k (Fin.tail A) (L₁ y))
        ((∑ i, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) i).smulRight
          (Fin.tail A i)).comp L₁) 0 := by
      refine HasStrictFDerivAt.comp (0 : Fin (k + 1) → ℂ) ?_ L₁.hasStrictFDerivAt
      rw [map_zero]
      exact hasStrictFDerivAt_prodExp hN k (Fin.tail A)
    have heq : prodExp N (k + 1) A =
        fun y ↦ truncExp (A 0) N (L₀ y) * prodExp N k (Fin.tail A) (L₁ y) := by
      funext y
      rfl
    rw [heq]
    refine (h₀.mul' h₁).congr_fderiv ?_
    rw [map_zero, map_zero, truncExp_zero _ (by omega), prodExp_zero (by omega)]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change (1 : E →L[ℂ] E) *
        (∑ i, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) i).smulRight
          (Fin.tail A i)) (L₁ v) + (v 0 • A 0) * (1 : E →L[ℂ] E) = _
    rw [one_mul, mul_one, sum_apply, sum_apply, Fin.sum_univ_succ]
    exact add_comm _ _

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

/-- A product of exponentials of nilpotent inner derivations is an automorphism. -/
theorem exists_lieEquiv_prodExp [FiniteDimensional ℂ L] (c : L ≃ₗ[ℂ] E) {N : ℕ}
    (hN : finrank ℂ L ≤ N) :
    ∀ (k : ℕ) (a : Fin k → L) (A : Fin k → E →L[ℂ] E),
      (∀ i x, A i (c x) = c ⁅a i, x⁆) → (∀ i, _root_.IsNilpotent (ad ℂ L (a i))) →
      ∀ y : Fin k → ℂ, ∃ φ : L ≃ₗ⁅ℂ⁆ L, ∀ x, c (φ x) = prodExp N k A y (c x)
  | 0, _, _, _, _, _ => ⟨LieEquiv.refl, fun x ↦ by simp [prodExp]⟩
  | k + 1, a, A, hA, ha, y => by
    let : LieAlgebra ℚ L :=
      { Module.compHom L (algebraMap ℚ ℂ) with
        lie_smul := fun q x z ↦ lie_smul (algebraMap ℚ ℂ q) x z }
    obtain ⟨ψ, hψ⟩ := exists_lieEquiv_prodExp c hN k (Fin.tail a) (Fin.tail A)
      (fun i ↦ hA i.succ) (fun i ↦ ha i.succ) (Fin.tail y)
    let D : LieDerivation ℂ L L := LieDerivation.ad ℂ L (y 0 • a 0)
    have hDad : (D : L →ₗ[ℂ] L) = y 0 • ad ℂ L (a 0) := by
      ext z
      change D z = y 0 • ⁅a 0, z⁆
      rw [← LieDerivation.coeFn_coe, LieDerivation.coe_ad_apply_eq_ad_apply, ad_apply, smul_lie]
    have hpow : (D.toLinearMap : Module.End ℂ L) ^ N = 0 := by
      rw [hDad, smul_pow]
      have h := LinearMap.aeval_self_charpoly (ad ℂ L (a 0))
      rw [IsNilpotent.charpoly_eq_X_pow_finrank (ha 0), map_pow, Polynomial.aeval_X] at h
      rw [pow_eq_zero_of_le hN h, smul_zero]
    have hD : _root_.IsNilpotent D.toLinearMap := ⟨N, hpow⟩
    refine ⟨ψ.trans (LieDerivation.exp D hD), fun x ↦ ?_⟩
    rw [LieEquiv.trans_apply, LieDerivation.exp_map_apply, IsNilpotent.exp_eq_sum hpow,
      LinearMap.sum_apply, map_sum, prodExp, mul_apply_eq_comp, ← hψ, truncExp,
      sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiter : ∀ (j : ℕ) z, ((A 0) ^ j) (c z) = c ((ad ℂ L (a 0) ^ j) z) := by
      intro j z
      induction j with
      | zero => rfl
      | succ j hi =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, Module.End.mul_apply, hi, hA]
        rfl
    change c ((i.factorial : ℚ)⁻¹ • (D.toLinearMap ^ i) (ψ x)) =
      (y 0 ^ i * (i.factorial : ℂ)⁻¹) • (A 0 ^ i) (c (ψ x))
    rw [hiter, hDad, smul_pow, LinearMap.smul_apply, ← map_smul c]
    congr 1
    change algebraMap ℚ ℂ ((i.factorial : ℚ)⁻¹) • (y 0 ^ i • ((ad ℂ L (a 0) ^ i) (ψ x) : L)) = _
    rw [smul_smul, mul_comm]
    simp

/-- The set of conjugates of the elements of `H` at which no root vanishes, in coordinates. -/
def orbitSet (c : L ≃ₗ[ℂ] E) (H : LieSubalgebra ℂ L) [LieRing.IsNilpotent H] : Set E :=
  {v | ∃ (φ : L ≃ₗ⁅ℂ⁆ L) (h : H), φ (c.symm v) = h ∧
    ∀ α : LieModule.Weight ℂ H L, α.IsNonZero → α h ≠ 0}

variable [FiniteDimensional ℂ L] [IsKilling ℂ L]

theorem isOpen_orbitSet [CompleteSpace E] [FiniteDimensional ℂ E] (c : L ≃ₗ[ℂ] E)
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] : IsOpen (orbitSet c H) := by
  classical
  rw [isOpen_iff_mem_nhds]
  rintro v₀ ⟨φ₀, h₀, hφ₀, hreg⟩
  -- root vectors
  let I := {α : LieModule.Weight ℂ H L // α.IsNonZero}
  let k := Fintype.card I
  let ε : Fin k ≃ I := (Fintype.equivFin I).symm
  have hex : ∀ α : I, ∃ e ∈ LieAlgebra.rootSpace H α.1, e ≠ 0 := fun α ↦
    α.1.exists_ne_zero.imp fun _ h ↦ ⟨h.1, h.2⟩
  choose e he he0 using hex
  have hnil : ∀ i, _root_.IsNilpotent (ad ℂ L (e (ε i))) := fun i ↦
    isNilpotent_ad_of_mem_rootSpace H (fun h ↦ (ε i).2 h) (he _)
  let N := max 2 (finrank ℂ L)
  let A : Fin k → E →L[ℂ] E := fun i ↦
    LinearMap.toContinuousLinearMap (c.conj (ad ℂ L (e (ε i))))
  have hA : ∀ i x, A i (c x) = c ⁅e (ε i), x⁆ := fun i x ↦ by simp [A, LinearEquiv.conj_apply]
  let Hc : Submodule ℂ E := H.toSubmodule.map (c : L →ₗ[ℂ] E)
  -- the map
  let ev : (Fin k → ℂ) × Hc → E := fun p ↦ prodExp N k A p.1 (p.2 : E)
  let p₀ : (Fin k → ℂ) × Hc := (0, ⟨c h₀, Submodule.mem_map_of_mem h₀.2⟩)
  let D₁ : (Fin k → ℂ) →L[ℂ] E →L[ℂ] E :=
    ∑ i, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) i).smulRight (A i)
  have hΦ : HasStrictFDerivAt (fun p : (Fin k → ℂ) × Hc ↦ prodExp N k A p.1)
      (D₁.comp (ContinuousLinearMap.fst ℂ _ _)) p₀ :=
    HasStrictFDerivAt.comp p₀ (hasStrictFDerivAt_prodExp (by omega) k A)
      (ContinuousLinearMap.fst ℂ (Fin k → ℂ) Hc).hasStrictFDerivAt
  have hsnd : HasStrictFDerivAt (fun p : (Fin k → ℂ) × Hc ↦ (p.2 : E))
      (Hc.subtypeL.comp (ContinuousLinearMap.snd ℂ _ _)) p₀ :=
    (Hc.subtypeL.comp (ContinuousLinearMap.snd ℂ (Fin k → ℂ) Hc)).hasStrictFDerivAt
  have hd := hΦ.clm_apply hsnd
  -- the derivative is onto
  have hroot : ∀ i, ⁅e (ε i), (h₀ : L)⁆ = -((ε i).1 h₀) • e (ε i) := fun i ↦ by
    have h : ⁅(h₀ : L), e (ε i)⁆ = (ε i).1 h₀ • e (ε i) :=
      IsKilling.lie_eq_smul_of_mem_rootSpace (he (ε i)) h₀
    rw [← lie_skew, h, neg_smul]
  have hmap := hd.map_nhds_eq_of_surj <| by
    rw [eq_top_iff]
    intro w _
    have hsplit : c.symm w ∈ H.toSubmodule ⊔ Submodule.span ℂ (range fun i ↦ e (ε i)) := by
      have htop : (⊤ : LieSubmodule ℂ H L).toSubmodule ≤
          H.toSubmodule ⊔ Submodule.span ℂ (range fun i ↦ e (ε i)) := by
        rw [← LieModule.iSup_genWeightSpace_eq_top' ℂ H L, LieSubmodule.iSup_toSubmodule]
        refine iSup_le fun α ↦ ?_
        by_cases hα : α.IsZero
        · refine le_trans ?_ le_sup_left
          intro x hx
          rw [LieSubmodule.mem_toSubmodule, show (α : H → ℂ) = 0 from hα] at hx
          exact (rootSpace_zero_eq ℂ L H).le hx
        · refine le_trans ?_ le_sup_right
          intro x hx
          obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero'
            (⟨e ⟨α, hα⟩, he ⟨α, hα⟩⟩ : LieAlgebra.rootSpace H α)
            (fun h ↦ he0 ⟨α, hα⟩ (congrArg Subtype.val h))).mp
              (IsKilling.finrank_rootSpace_eq_one α hα) ⟨x, hx⟩
          have ht' : t • e ⟨α, hα⟩ = x := congrArg Subtype.val ht
          rw [← ht']
          refine Submodule.smul_mem _ t ?_
          exact Submodule.subset_span ⟨ε.symm ⟨α, hα⟩, by simp⟩
      exact htop (LieSubmodule.mem_top _)
    obtain ⟨u, hu, s, hs, hus⟩ := Submodule.mem_sup.mp hsplit
    obtain ⟨coef, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hs
    refine ⟨((fun i ↦ -(coef i) / (ε i).1 h₀), ⟨c u, Submodule.mem_map_of_mem hu⟩), ?_⟩
    have hmain : ∀ i, (-(coef i) / (ε i).1 h₀) • A i (c h₀) = c (coef i • e (ε i)) := by
      intro i
      rw [hA, hroot, ← map_smul, smul_smul]
      have := hreg (ε i).1 (ε i).2
      congr 2
      field_simp
    simp only [p₀, prodExp_zero (by omega : 0 < N), ContinuousLinearMap.coe_coe,
      add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', Submodule.subtypeL_apply, one_apply_eq_self,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_fst', D₁,
      sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, smul_apply, hmain, ← map_sum,
      ← map_add, hus, LinearEquiv.apply_symm_apply]
  -- regular elements form a neighbourhood
  let wt : LieModule.Weight ℂ H L → (Hc →L[ℂ] ℂ) := fun α ↦ LinearMap.toContinuousLinearMap
    ((α : Module.Dual ℂ H).comp ((c.submoduleMap H.toSubmodule).symm.toLinearMap))
  have hnear : ∀ᶠ p in 𝓝 p₀, ∀ α : I, wt α.1 p.2 ≠ 0 := by
    rw [eventually_all]
    intro α
    refine ((wt α.1).continuous.comp continuous_snd).continuousAt.eventually_ne ?_
    have : (c.submoduleMap H.toSubmodule).symm p₀.2 = h₀ := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simpa [wt, this] using hreg α.1 α.2
  have himage : ev '' {p | ∀ α : I, wt α.1 p.2 ≠ 0} ∈ 𝓝 (c h₀) := by
    have hval : ev p₀ = c h₀ := by simp [ev, p₀, prodExp_zero (by omega : 0 < N)]
    rw [← hval, ← hmap]
    exact image_mem_map hnear
  -- move it to `v₀`
  let ψ : E →L[ℂ] E := LinearMap.toContinuousLinearMap (c.conj φ₀.toLinearEquiv.toLinearMap)
  have hψ : ψ v₀ = c h₀ := by
    simp [ψ, LinearEquiv.conj_apply, ← hφ₀]
  refine mem_of_superset (ψ.continuous.continuousAt.preimage_mem_nhds (hψ ▸ himage)) ?_
  rintro v ⟨⟨y, u⟩, hp, hv⟩
  obtain ⟨φ, hφ⟩ := exists_lieEquiv_prodExp c (N := N) (le_max_right _ _) k
    (fun i ↦ e (ε i)) A hA hnil y
  set hu : H := (c.submoduleMap H.toSubmodule).symm u
  have hcu : c (hu : L) = (u : E) :=
    congrArg Subtype.val ((c.submoduleMap H.toSubmodule).apply_symm_apply u)
  refine ⟨φ₀.trans φ.symm, hu, ?_, fun α hα ↦ ?_⟩
  · rw [LieEquiv.trans_apply]
    have h : φ₀ (c.symm v) = φ (hu : L) := by
      refine c.injective ?_
      rw [hφ, hcu]
      simpa [ev, ψ, LinearEquiv.conj_apply] using hv.symm
    rw [h, LieEquiv.symm_apply_apply]
  · exact hp ⟨α, hα⟩

/-- For a conjugate of an element of `H` at which no root vanishes the Engel subalgebra is the
conjugate of `H`. -/
theorem map_engel_eq (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] {x : L}
    {φ : L ≃ₗ⁅ℂ⁆ L} {h : H} (hx : φ x = h)
    (hreg : ∀ α : LieModule.Weight ℂ H L, α.IsNonZero → α h ≠ 0) :
    (LieSubalgebra.engel ℂ x).map φ.toLieHom = H := by
  classical
  have key : LieSubalgebra.engel ℂ (h : L) = H := by
    refine le_antisymm (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    · -- split `y` into weight vectors
      have hy' : y ∈ ⨆ α : LieModule.Weight ℂ H L, (LieAlgebra.rootSpace H α).toSubmodule := by
        rw [← LieSubmodule.iSup_toSubmodule, LieModule.iSup_genWeightSpace_eq_top']; trivial
      obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hy'
      obtain ⟨n, hn⟩ := (LieSubalgebra.mem_engel_iff _ _ _).mp hy
      have hpow : ∀ (α : LieModule.Weight ℂ H L) (m : ℕ),
          (ad ℂ L (h : L) ^ m) (f α) = α h ^ m • f α := by
        intro α m
        have h1 : ⁅(h : L), f α⁆ = α h • f α := IsKilling.lie_eq_smul_of_mem_rootSpace (hf α) h
        induction m with
        | zero => simp
        | succ m hm => rw [pow_succ', Module.End.mul_apply, hm, map_smul, ad_apply, h1, smul_smul,
            pow_succ]
      rw [← hsum, Finsupp.sum, map_sum, Finset.sum_congr rfl (fun α _ ↦ hpow α n)] at hn
      have hind : iSupIndep fun α : LieModule.Weight ℂ H L ↦
          (LieAlgebra.rootSpace H α).toSubmodule :=
        LieSubmodule.iSupIndep_toSubmodule.mpr (LieModule.iSupIndep_genWeightSpace' ℂ H L)
      have hzero := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hind f.support _
        (fun α _ ↦ Submodule.smul_mem _ _ (hf α)) hn
      rw [← hsum]
      refine sum_mem fun α hα ↦ ?_
      by_cases hα0 : α.IsZero
      · have := hf α
        rw [LieSubmodule.mem_toSubmodule, show (α : H → ℂ) = 0 from hα0] at this
        exact (rootSpace_zero_eq ℂ L H).le this
      · have := (smul_eq_zero.mp (hzero α hα)).resolve_left (pow_ne_zero _ (hreg α hα0))
        rw [this]
        exact zero_mem _
    · have hy' : y ∈ LieAlgebra.rootSpace H (0 : H → ℂ) := (rootSpace_zero_eq ℂ L H).ge hy
      obtain ⟨n, hn⟩ := (LieModule.mem_genWeightSpace _ _ _).mp hy' h
      refine (LieSubalgebra.mem_engel_iff _ _ _).mpr ⟨n, ?_⟩
      rw [Pi.zero_apply, zero_smul, sub_zero] at hn
      exact hn
  have hiter : ∀ (n : ℕ) (z : L), φ ((ad ℂ L x ^ n) z) = (ad ℂ L (φ x) ^ n) (φ z) := by
    intro n z
    induction n with
    | zero => rfl
    | succ n hn => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← hn,
        ad_apply, ad_apply, LieEquiv.map_lie]
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨n, hn⟩ := (LieSubalgebra.mem_engel_iff _ _ _).mp hz
    refine key.le ((LieSubalgebra.mem_engel_iff _ _ _).mpr ⟨n, ?_⟩)
    rw [← hx]
    change (ad ℂ L (φ x) ^ n) (φ z) = 0
    rw [← hiter, hn, map_zero]
  · obtain ⟨n, hn⟩ := (LieSubalgebra.mem_engel_iff _ _ _).mp (key.ge hy)
    refine ⟨φ.symm y, (LieSubalgebra.mem_engel_iff _ _ _).mpr ⟨n, ?_⟩, φ.apply_symm_apply y⟩
    have : φ ((ad ℂ L x ^ n) (φ.symm y)) = φ 0 := by
      rw [hiter, map_zero, LieEquiv.apply_symm_apply, hx, hn]
    exact φ.toLinearEquiv.injective this

omit [IsKilling ℂ L] in
/-- The Engel subalgebra of a regular element is a Cartan subalgebra. -/
theorem isCartanSubalgebra_engel_of_isRegular {x : L} (hx : IsRegular ℂ x) :
    (LieSubalgebra.engel ℂ x).IsCartanSubalgebra := by
  refine ⟨?_, LieSubalgebra.normalizer_engel _ _⟩
  apply LieSubalgebra.isNilpotent_of_forall_le_engel
  intro y hy
  set U := LieSubalgebra.engel ℂ x
  set Ex : {LieSubalgebra.engel ℂ z | z ∈ U} := ⟨U, x, LieSubalgebra.self_mem_engel _ _, rfl⟩
  suffices IsBot Ex from @this ⟨LieSubalgebra.engel ℂ y, y, hy, rfl⟩
  refine engel_isBot_of_isMin (Cardinal.natCast_le_aleph0.trans
    (Cardinal.infinite_iff.mp inferInstance)) U Ex le_rfl ?_
  rintro ⟨_, z, hz, rfl⟩ hzx
  suffices finrank ℂ U ≤ finrank ℂ (LieSubalgebra.engel ℂ z) by
    suffices LieSubalgebra.engel ℂ z = U from this.ge
    exact LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_le hzx this)
  rw [(isRegular_iff_finrank_engel_eq_rank ℂ x).mp hx]
  exact rank_le_finrank_engel ℂ z

omit [IsKilling ℂ L] in
/-- On a line through a regular element all but finitely many elements are regular. -/
theorem finite_not_isRegular_line {x : L} (hx : IsRegular ℂ x) (d : L) :
    {t : ℂ | ¬ IsRegular ℂ (x + t • d)}.Finite := by
  classical
  let b := Module.finBasis ℂ L
  let P : Matrix (Fin (finrank ℂ L)) (Fin (finrank ℂ L)) ℂ[X] :=
    (LinearMap.toMatrix b b (ad ℂ L x)).map (Polynomial.C (R := ℂ)) +
      (Polynomial.X : ℂ[X]) • (LinearMap.toMatrix b b (ad ℂ L d)).map (Polynomial.C (R := ℂ))
  let p : ℂ[X] := P.charpoly.coeff (rank ℂ L)
  have hp : ∀ t : ℂ, p.eval t = (ad ℂ L (x + t • d)).charpoly.coeff (rank ℂ L) := by
    intro t
    have hmat : P.map (Polynomial.evalRingHom t) =
        LinearMap.toMatrix b b (ad ℂ L (x + t • d)) := by
      ext i j
      simp only [P, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, map_add, map_smul]
    rw [← LinearMap.charpoly_toMatrix (ad ℂ L (x + t • d)) b, ← hmat, Matrix.charpoly_map,
      Polynomial.coeff_map]
    rfl
  have hp0 : p ≠ 0 := fun h ↦ by
    have := hp 0
    rw [h, Polynomial.eval_zero, zero_smul, add_zero] at this
    exact (isRegular_def ℂ x).mp hx this.symm
  refine (Polynomial.finite_setOfPred_isRoot hp0).subset fun t ht ↦ ?_
  change p.eval t = 0
  rw [hp]
  simpa [isRegular_def] using ht

omit [IsKilling ℂ L] in
/-- A Cartan subalgebra contains an element at which no root vanishes. -/
theorem exists_forall_root_apply_ne_zero (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] :
    ∃ h : H, ∀ α : LieModule.Weight ℂ H L, α.IsNonZero → α h ≠ 0 := by
  obtain ⟨h, hh⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun α : {α : LieModule.Weight ℂ H L // α.IsNonZero} ↦ (α.1 : Module.Dual ℂ H).ker)
    (fun α htop ↦ α.2 (funext fun h ↦ by
      have : h ∈ (α.1 : Module.Dual ℂ H).ker := htop ▸ Submodule.mem_top
      exact this))
  exact ⟨h, fun α hα h0 ↦ hh ⟨α, hα⟩ h0⟩

end CartanConjugacy

open CartanConjugacy in
/-- **Conjugacy of Cartan subalgebras** over the complex numbers. -/
theorem exists_lieEquiv_map_cartan_eq {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [IsKilling ℂ L] (H H' : LieSubalgebra ℂ L) [hH : H.IsCartanSubalgebra]
    [hH' : H'.IsCartanSubalgebra] : ∃ φ : L ≃ₗ⁅ℂ⁆ L, H'.map φ.toLieHom = H := by
  classical
  let c : L ≃ₗ[ℂ] (Fin (finrank ℂ L) → ℂ) := (Module.finBasis ℂ L).equivFun
  let Reg : Set (Fin (finrank ℂ L) → ℂ) := {v | IsRegular ℂ (c.symm v)}
  obtain ⟨x₀, hx₀⟩ := exists_isRegular ℂ L
  have hdense : Dense Reg := by
    intro v
    refine mem_closure_of_tendsto (b := 𝓝[≠] (0 : ℂ))
      (f := fun s : ℂ ↦ v + s • (c x₀ - v)) ?_ ?_
    · have : Continuous fun s : ℂ ↦ v + s • (c x₀ - v) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · have hfin := finite_not_isRegular_line hx₀ (c.symm v - x₀)
      have hev : ∀ᶠ s : ℂ in 𝓝[≠] (0 : ℂ), IsRegular ℂ (x₀ + (1 - s) • (c.symm v - x₀)) := by
        have hfin' : {s : ℂ | ¬ IsRegular ℂ (x₀ + (1 - s) • (c.symm v - x₀))}.Finite :=
          hfin.preimage (fun a _ b _ h ↦ by simpa using h)
        have hnhds : ({s : ℂ | ¬ IsRegular ℂ (x₀ + (1 - s) • (c.symm v - x₀))} \ {0})ᶜ ∈
            𝓝 (0 : ℂ) :=
          (hfin'.subset sdiff_subset).isClosed.compl_mem_nhds (by simp)
        filter_upwards [mem_nhdsWithin_of_mem_nhds hnhds, self_mem_nhdsWithin] with s hs hs0
        by_contra hc
        exact hs ⟨hc, hs0⟩
      filter_upwards [hev] with s hs
      change IsRegular ℂ (c.symm _)
      convert hs using 1
      simp only [map_add, map_smul, map_sub, LinearEquiv.symm_apply_apply]
      module
  have hconn : IsPreconnected Reg := by
    refine isPreconnected_of_forall_pair fun v hv w hw ↦ ?_
    have hfin := finite_not_isRegular_line hv (c.symm w - c.symm v)
    refine ⟨(fun t : ℂ ↦ v + t • (w - v)) '' {t | ¬ IsRegular ℂ (c.symm v + t • (c.symm w -
      c.symm v))}ᶜ, ?_, ⟨0, by simpa [Reg] using hv, by simp⟩, ⟨1, by simpa [Reg] using hw, by simp⟩, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      change IsRegular ℂ (c.symm _)
      simpa [map_add, map_smul, map_sub] using ht
    · exact (hfin.countable.isConnected_compl_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected.image _ (by fun_prop)
  have hcart : ∀ v ∈ Reg, ∃ (K : LieSubalgebra ℂ L) (_ : K.IsCartanSubalgebra),
      v ∈ orbitSet c K := by
    intro v hv
    have := isCartanSubalgebra_engel_of_isRegular hv
    set K := LieSubalgebra.engel ℂ (c.symm v)
    refine ⟨K, this, LieEquiv.refl, ⟨c.symm v, LieSubalgebra.self_mem_engel _ _⟩, rfl,
      fun α hα h0 ↦ ?_⟩
    obtain ⟨e, he, he0⟩ := α.exists_ne_zero
    have hlie : ⁅c.symm v, e⁆ = (0 : ℂ) • e :=
      h0 ▸ IsKilling.lie_eq_smul_of_mem_rootSpace he ⟨c.symm v, LieSubalgebra.self_mem_engel _ _⟩
    have heK : e ∈ K := (LieSubalgebra.mem_engel_iff _ _ _).mpr ⟨1, by simpa using hlie⟩
    have he' : e ∈ LieAlgebra.rootSpace K (0 : K → ℂ) := (rootSpace_zero_eq ℂ L K).ge heK
    have hdisj := LieModule.disjoint_genWeightSpace ℂ K L (χ₁ := ⇑α) (χ₂ := 0) (fun h ↦ hα h)
    have hmem : e ∈ LieAlgebra.rootSpace K α ⊓ LieAlgebra.rootSpace K (0 : K → ℂ) := ⟨he, he'⟩
    rw [disjoint_iff.mp hdisj] at hmem
    exact he0 hmem
  -- a regular element in both orbit sets conjugates the Cartan subalgebras
  have hmeet : ∀ (K K' : LieSubalgebra ℂ L) [K.IsCartanSubalgebra] [K'.IsCartanSubalgebra] (v),
      v ∈ orbitSet c K → v ∈ orbitSet c K' → ∃ φ : L ≃ₗ⁅ℂ⁆ L, K'.map φ.toLieHom = K := by
    rintro K K' _ _ v ⟨φ, h, hφ, hr⟩ ⟨ψ, h', hψ, hr'⟩
    refine ⟨ψ.symm.trans φ, ?_⟩
    have e₁ := map_engel_eq K hφ hr
    have e₂ := map_engel_eq K' hψ hr'
    rw [← e₂, ← e₁]
    ext y
    simp
  let U := orbitSet c H
  let W := ⋃ (K : LieSubalgebra ℂ L) (hK : K.IsCartanSubalgebra)
    (_ : ¬ ∃ φ : L ≃ₗ⁅ℂ⁆ L, K.map φ.toLieHom = H), orbitSet c K
  have hU : IsOpen U := isOpen_orbitSet c H
  have hW : IsOpen W := isOpen_iUnion fun K ↦ isOpen_iUnion fun hK ↦ isOpen_iUnion fun _ ↦
    isOpen_orbitSet c K
  have hne : ∀ (K : LieSubalgebra ℂ L) [K.IsCartanSubalgebra],
      ∃ v ∈ Reg, v ∈ orbitSet c K := by
    intro K _
    have hne0 : (orbitSet c K).Nonempty := by
      obtain ⟨h, hh⟩ := exists_forall_root_apply_ne_zero K
      exact ⟨c h, LieEquiv.refl, h, by simp, hh⟩
    obtain ⟨v, hv, hvR⟩ := hdense.inter_open_nonempty _ (isOpen_orbitSet c K) hne0
    exact ⟨v, hvR, hv⟩
  by_contra hno
  obtain ⟨v, hvR, hv⟩ := hne H'
  obtain ⟨w, hwR, hw⟩ := hne H
  have hcover : Reg ⊆ U ∪ W := by
    intro u hu
    obtain ⟨K, hK, huK⟩ := hcart u hu
    by_cases hconj : ∃ φ : L ≃ₗ⁅ℂ⁆ L, K.map φ.toLieHom = H
    · obtain ⟨φ, hφ⟩ := hconj
      left
      obtain ⟨ψ, h, hψ, hr⟩ := huK
      have hmem : φ (h : L) ∈ H := by
        rw [← hφ]
        exact ⟨h, h.2, rfl⟩
      refine ⟨ψ.trans φ, ⟨φ h, hmem⟩, ?_, fun α hα h0 ↦ ?_⟩
      · rw [LieEquiv.trans_apply, hψ]
      · obtain ⟨e, he, he0⟩ := α.exists_ne_zero
        obtain ⟨g, hg, hge⟩ : e ∈ (LieSubalgebra.engel ℂ (c.symm u)).map (ψ.trans φ).toLieHom := by
          have hlie : ⁅φ h, e⁆ = (0 : ℂ) • e :=
            h0 ▸ IsKilling.lie_eq_smul_of_mem_rootSpace he ⟨φ h, hmem⟩
          refine ⟨(ψ.trans φ).symm e, (LieSubalgebra.mem_engel_iff _ _ _).mpr ⟨1, ?_⟩,
            (ψ.trans φ).apply_symm_apply e⟩
          refine (ψ.trans φ).toLinearEquiv.injective ?_
          change (ψ.trans φ) _ = (ψ.trans φ) 0
          rw [pow_one, ad_apply, LieEquiv.map_lie, LieEquiv.apply_symm_apply, LieEquiv.trans_apply,
            hψ, hlie, zero_smul, map_zero]
        have hgK : ψ g ∈ K := by
          rw [← map_engel_eq K hψ hr]
          exact ⟨g, hg, rfl⟩
        have heH : e ∈ H := by
          rw [← hφ]
          exact ⟨ψ g, hgK, hge⟩
        have hdisj := LieModule.disjoint_genWeightSpace ℂ H L (χ₁ := ⇑α) (χ₂ := 0) (fun h ↦ hα h)
        have hmem' : e ∈ LieAlgebra.rootSpace H α ⊓ LieAlgebra.rootSpace H (0 : H → ℂ) :=
          ⟨he, (rootSpace_zero_eq ℂ L H).ge heH⟩
        rw [disjoint_iff.mp hdisj] at hmem'
        exact he0 hmem'
    · exact Or.inr (mem_iUnion.mpr ⟨K, mem_iUnion.mpr ⟨hK, mem_iUnion.mpr ⟨hconj, huK⟩⟩⟩)
  have hvW : v ∈ W := mem_iUnion.mpr ⟨H', mem_iUnion.mpr ⟨hH', mem_iUnion.mpr ⟨hno, hv⟩⟩⟩
  obtain ⟨u, -, huU, huW⟩ := hconn U W hU hW hcover ⟨w, hwR, hw⟩ ⟨v, hvR, hvW⟩
  obtain ⟨K, huW⟩ := mem_iUnion.mp huW
  obtain ⟨hK, huW⟩ := mem_iUnion.mp huW
  obtain ⟨hnK, huW⟩ := mem_iUnion.mp huW
  exact hnK (hmeet H K u huU huW)

end LieAlgebra
