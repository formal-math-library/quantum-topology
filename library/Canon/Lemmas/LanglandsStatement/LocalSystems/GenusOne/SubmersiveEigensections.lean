import Canon.Lemmas.LanglandsStatement.LocalSystems.GenusOne.CentralLifts
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.Horizontal
import Canon.Lemmas.RingTheory.Derivation.Cyclic

/-!
# Eigensections of submersive torsors

Let a torsor on a curve with global vector fields be submersive over a field of parameters, with a
connection, and let its adjoint bundle have only central sections. Let a section of an associated
bundle be an eigenvector of the connection and of the centre. A lift of a derivation of the
parameters whose brackets with the connection are central acts on the section, and the first
relation between its powers is regular on the charts up to a function that the centre contributes.
So if the centre does not act by zero, every function on the overlap is a sum of functions on the
charts.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.Connection.exists_nsmul_eq`: the functions.
* `ClassicalLanglands.BunG.TwoChartTorsor.Connection.eq_top_of_eigensection`
-/

noncomputable section

open TensorProduct Module
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open SatakeTheory.CoarseFunctor (paramDerivation IsSubmersive)

universe u

attribute [local instance] AffineTorsor.rowsModule

/-- Simple derivations have no stable ideals after extension of scalars. -/
theorem Derivation.IsSimple.eq_top_of_baseDerivation {k A K : Type u} [Field k] [CommRing A]
    [Algebra k A] {D : Derivation k A A} (h : D.IsSimple) [Field K] [Algebra k K]
    {I : Ideal (K ⊗[k] A)} (hI : ∀ a ∈ I, baseDerivation K D a ∈ I) (h0 : I ≠ ⊥) : I = ⊤ := by
  have h₁ := LanglandsStatement.OrbitClosure.le_map_comap_of_stable h hI
  obtain h₂ | h₂ := eq_bot_or_eq_top (I.comap (algebraMap K (K ⊗[k] A)))
  · rw [h₂, Ideal.map_bot] at h₁
    exact (h0 (le_bot_iff.1 h₁)).elim
  · exact (Ideal.comap_eq_top_iff).1 h₂

/-- A function is a sum of functions on the charts if a multiple is so over more parameters. -/
theorem ClassicalLanglands.Picard.TwoChartCurve.mem_sup_of_nsmul_eq {k K : Type u} [Field k]
    [CharZero k] [Field K] [Algebra k K] {C : TwoChartCurve k} {a : C.A} {N : ℕ}
    {a₀ : K ⊗[k] C.A₀} {a₁ : K ⊗[k] C.A₁}
    (h : (N + 1) • (1 ⊗ₜ a : K ⊗[k] C.A) = C.res₀ K a₀ + C.res₁ K a₁) :
    a ∈ LinearMap.range C.i₀.toLinearMap ⊔ LinearMap.range C.i₁.toLinearMap := by
  obtain ⟨r, hr⟩ := (Algebra.linearMap k K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap k K).injective)
  have hr1 : r 1 = 1 := by simpa using LinearMap.congr_fun hr 1
  let L (A : Type u) [CommRing A] [Algebra k A] : K ⊗[k] A →ₗ[k] A :=
    (TensorProduct.lid k A).toLinearMap ∘ₗ r.rTensor A
  have hL {A : Type u} [CommRing A] [Algebra k A] (i : A →ₐ[k] C.A) (x : K ⊗[k] A) :
      L C.A (Algebra.TensorProduct.map (AlgHom.id K K) i x) = i (L A x) := by
    induction x with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r a => simp [L]
  have h₁ := congrArg (L C.A) h
  rw [map_add, map_nsmul, show L C.A (1 ⊗ₜ a) = a by simp [L, hr1]] at h₁
  have h₂ : (((N + 1 : ℕ) : k)⁻¹) • (N + 1) • a = a := by
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 N.succ_ne_zero),
      one_smul]
  rw [← h₂, h₁]
  exact Submodule.smul_mem _ _ (add_mem (Submodule.mem_sup_left ⟨_, (hL C.i₀ a₀).symm⟩)
    (Submodule.mem_sup_right ⟨_, (hL C.i₁ a₁).symm⟩))

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k M K : Type u} [Field k] [CommRing M] [HopfAlgebra k M] [Field K] [Algebra k K]
  {C : TwoChartCurve k} {F : C.CoordinateFields} {U : TwoChartTorsor M C K} {m n z : ℕ}
  {c : Fin n → Fin n → M}

/-- The derivatives of the value of a functional on a section span a finite module. -/
theorem exists_fg_submodule (hc : FDComod.IsComatrix (k := k) c) {w : Derivation k K K}
    {δ : Derivation k U.P.A U.P.A} (hδ : U.P.IsConnectionOver (paramDerivation w C.A) δ)
    (l : Fin n → k) (x : LinearMap.ker (U.cechBase c 0)) :
    ∃ N : Submodule (K ⊗[k] C.A) U.P.A, N.FG ∧ ∀ j, δ^[j] (U.sectionValue c l x) ∈ N := by
  have : Module.Finite (K ⊗[k] C.A) (U.P.rows c) := U.P.isTorsor.finite_equivariantRows hc
  let Λ : U.P.rows c →ₗ[K ⊗[k] C.A] U.P.A :=
    (∑ j, l j • LinearMap.proj j) ∘ₗ (U.P.rows c).subtype
  have hΛ (y) : Λ y = ∑ j, l j • (y : Fin n → U.P.A) j := by simp [Λ]
  refine ⟨LinearMap.range Λ, Module.Finite.iff_fg.1 (Module.Finite.range Λ), fun j ↦ ?_⟩
  induction j with
  | zero => exact ⟨U.ι₀.mapRows x.1.1, hΛ _⟩
  | succ j ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨⟨_, hδ.comp_mem_rows y⟩, (hΛ _).trans ?_⟩
    rw [Function.iterate_succ_apply', ← hy, hΛ, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (δ.map_smul _ _).symm

variable [Algebra.FiniteType k M] {d : Fin m → Fin m → M}
  {b : Basis (Fin m) k (PointDerivation k M)}
  (hb : ∀ j, adjointCoact k M (b j) = ∑ i, b i ⊗ₜ d i j) {v ζ : Fin z → Fin m → k}
  (hζ : ∀ p i, ∑ j, ζ p j • d i j = algebraMap k M (ζ p i))

/-- A lift with central brackets and the powers of an eigensection under it. -/
theorem Connection.isCyclic (D : U.Connection F) {w : Derivation k K K}
    {δ : Derivation k U.P.A U.P.A} (hδ : U.P.IsConnectionOver (paramDerivation w C.A) δ)
    {f : Fin z → K ⊗[k] C.A}
    (h : ∀ x, D.conn (δ x) = δ (D.conn x) - ∑ q, algebraMap (K ⊗[k] C.A) U.P.A (f q) *
        U.P.rowDerivation hb (U.P.constantRow (hζ q)) x)
    {x : U.P.A} {μ : K} (hμ : D.conn x = algebraMap (K ⊗[k] C.A) U.P.A (μ ⊗ₜ 1) * x)
    {χ : Fin z → k} (hχ : ∀ q, U.P.rowDerivation hb (U.P.constantRow (hζ q)) x = χ q • x) :
    Derivation.IsCyclic (baseDerivation K F.D) (paramDerivation w C.A)
      ((D.conn : U.P.A →+ U.P.A) - AddMonoidHom.mulLeft (algebraMap (K ⊗[k] C.A) U.P.A (μ ⊗ₜ 1)))
      (δ : U.P.A →+ U.P.A) (w μ ⊗ₜ 1 - ∑ q, χ q • f q) fun j ↦ δ^[j] x where
  apply_smul b v := by
    simp [Algebra.smul_def, D.isConnection.apply_algebraMap]
    ring
  apply_smul' b v := by
    simp [Algebra.smul_def, hδ.apply_algebraMap]
    ring
  apply_zero := by simp [hμ]
  apply_eq j := (Function.iterate_succ_apply' _ _ _).symm
  apply_succ j := by
    have hχ' (q) : U.P.rowDerivation hb (U.P.constantRow (hζ q)) (δ^[j] x) = χ q • δ^[j] x := by
      induction j with
      | zero => exact hχ q
      | succ j ih =>
        rw [Function.iterate_succ_apply', ← hδ.apply_constantRow hb (hζ q), ih, Derivation.map_smul]
    rw [Function.iterate_succ_apply']
    generalize δ^[j] x = y at hχ'
    have h₁ := h y
    have h₃ (q) : algebraMap (K ⊗[k] C.A) U.P.A (f q) * (χ q • y) =
        algebraMap (K ⊗[k] C.A) U.P.A (χ q • f q) * y := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply k]
      ring
    simp only [hχ', h₃, ← Finset.sum_mul, ← map_sum] at h₁
    have h₂ : paramDerivation w C.A (μ ⊗ₜ 1) = w μ ⊗ₜ 1 := rfl
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.coe_mulLeft, AddMonoidHom.coe_coe, h₁, map_sub,
      Derivation.leibniz, hδ.apply_algebraMap, h₂, Algebra.smul_def (A := U.P.A),
      Algebra.algebraMap_self, RingHom.id_apply]
    ring

/-- **The function of a lift with central brackets**: if the centre acts on an eigensection, a
multiple of it is a sum of functions on the charts. -/
theorem Connection.exists_nsmul_eq [IsAlgClosed k] (hc : FDComod.IsComatrix (k := k) c)
    (D : U.Connection F) (hF : F.g = 1) (h₀ : F.D₀.IsSimple) (h₁ : F.D₁.IsSimple)
    {w : Derivation k K K} {δ : Derivation k U.P.A U.P.A}
    (hδ : U.P.IsConnectionOver (paramDerivation w C.A) δ) {f₀ : Fin z → K ⊗[k] C.A₀}
    {f₁ : Fin z → K ⊗[k] C.A₁} {a : C.A} {p : Fin z}
    (h : ∀ x, D.conn (δ x) = δ (D.conn x) - ∑ q, algebraMap (K ⊗[k] C.A) U.P.A (C.res₀ K (f₀ q)) *
      U.P.rowDerivation hb (U.P.constantRow (hζ q)) x)
    (hf : ∀ q, C.res₀ K (f₀ q) - C.res₁ K (f₁ q) = if q = p then -(1 ⊗ₜ F.D a) else 0)
    {x : LinearMap.ker (U.cechBase c 0)} {l : Fin n → k} (hx : U.sectionValue c l x ≠ 0) {μ : K}
    (hμ : D.conn (U.sectionValue c l x) =
      algebraMap (K ⊗[k] C.A) U.P.A (μ ⊗ₜ 1) * U.sectionValue c l x) {χ : Fin z → k}
    (hχ : ∀ q, U.P.rowDerivation hb (U.P.constantRow (hζ q)) (U.sectionValue c l x) =
      χ q • U.sectionValue c l x) :
    ∃ (N : ℕ) (a₀ : K ⊗[k] C.A₀) (a₁ : K ⊗[k] C.A₁),
      (N + 1) • (1 ⊗ₜ (χ p • a) : K ⊗[k] C.A) = C.res₀ K a₀ + C.res₁ K a₁ := by
  have := C.isDomain (K := K)
  have := C.finiteType
  have : IsNoetherianRing (K ⊗[k] C.A) := Algebra.FiniteType.isNoetherianRing K _
  have := U.P.isTorsor.faithfullyFlat
  obtain ⟨N, hN, hN'⟩ := exists_fg_submodule hc hδ l x
  refine (D.isCyclic hb hζ hδ h hμ hχ).exists_add_eq_nsmul hx hN hN' (i₀ := (C.res₀ K).toRingHom)
    (i₁ := (C.res₁ K).toRingHom) (d₀ := baseDerivation K F.D₀) (d₁ := baseDerivation K F.D₁)
    (fun x ↦ ?_) (fun x ↦ ?_) (fun I ↦ h₀.eq_top_of_baseDerivation)
    (fun I ↦ h₁.eq_top_of_baseDerivation) (fun x ↦ ?_) (fun x ↦ ?_) ?_ ?_
  · refine (F.baseDerivation_res₀ K x).trans ?_
    rw [hF, Units.val_one, ← Algebra.TensorProduct.one_def, one_mul]
    rfl
  · exact (F.baseDerivation_res₁ K x).trans (one_mul _)
  · obtain ⟨n, y, hy⟩ := C.exists_pow_res₀ K x
    have hn : C.res₀ K ((1 ⊗ₜ C.t) ^ n) = (C.coord K : K ⊗[k] C.A) ^ n := by
      rw [map_pow, C.res₀_tmul_t]
    exact ⟨(1 ⊗ₜ C.t) ^ n, (hn.trans (Units.val_pow_eq_pow_val _ _).symm).trans_ne
      (Units.ne_zero _), y, hy.trans (congrArg (· * x) hn.symm)⟩
  · obtain ⟨n, y, hy⟩ := C.exists_pow_res₁ K x
    have hn : C.res₁ K ((1 ⊗ₜ C.s) ^ n) = (↑(C.coord K)⁻¹ : K ⊗[k] C.A) ^ n := by
      rw [map_pow, C.res₁_tmul_s]
    exact ⟨(1 ⊗ₜ C.s) ^ n, (hn.trans (Units.val_pow_eq_pow_val _ _).symm).trans_ne
      (Units.ne_zero _), y, hy.trans (congrArg (· * x) hn.symm)⟩
  · refine ⟨w μ ⊗ₜ 1 - ∑ q, χ q • f₀ q, ?_⟩
    change (C.res₀ K).restrictScalars k _ = _
    rw [map_sub, map_sum]
    refine congrArg₂ (· - ·) (by simp) (Finset.sum_congr rfl fun q _ ↦ map_smul _ _ _)
  · refine ⟨w μ ⊗ₜ 1 - ∑ q, χ q • f₁ q, ?_⟩
    change (C.res₁ K).restrictScalars k _ = _
    rw [map_sub, map_sum]
    have h₂ : ∑ q, χ q • C.res₀ K (f₀ q) - ∑ q, χ q • C.res₁ K (f₁ q) =
        -(1 ⊗ₜ (χ p • F.D a)) := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.sum_congr rfl fun q _ ↦ (smul_sub _ _ _).symm.trans
        (congrArg (χ q • ·) (hf q))).trans ?_
      simp
    have h₃ : baseDerivation K F.D (1 ⊗ₜ (χ p • a)) = 1 ⊗ₜ (χ p • F.D a) := by simp
    rw [h₃, eq_add_of_sub_eq h₂]
    have h₄ : (C.res₁ K).restrictScalars k (w μ ⊗ₜ 1) = w μ ⊗ₜ 1 := by simp
    rw [h₄, Finset.sum_congr rfl fun q _ ↦ map_smul ((C.res₁ K).restrictScalars k) _ _]
    change _ - ∑ q, χ q • C.res₁ K (f₁ q) = _
    abel

include hb hζ in
/-- **A submersive torsor has no eigensections on which the centre does not act by zero**, unless
all functions on the overlap are sums of functions on the charts. -/
theorem Connection.eq_top_of_eigensection [IsAlgClosed k] [CharZero k]
    (hv : ∀ p j, ∑ i, v p i • d i j = algebraMap k M (v p j))
    (hd : ∀ p q, ∑ i, v p i * ζ q i = if p = q then 1 else 0)
    (hc' : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i))
    (s : finrank K (LinearMap.ker (U.cechBase (fun i l ↦ antipode k (d l i)) 0)) ≤ z)
    (hc : FDComod.IsComatrix (k := k) c) (hF : F.g = 1)
    (h₀ : F.D₀.IsSimple) (h₁ : F.D₁.IsSimple) (hU : IsSubmersive U) (D : U.Connection F)
    {x : LinearMap.ker (U.cechBase c 0)} {l : Fin n → k} (hx : U.sectionValue c l x ≠ 0) {μ : K}
    (hμ : D.conn (U.sectionValue c l x) =
      algebraMap (K ⊗[k] C.A) U.P.A (μ ⊗ₜ 1) * U.sectionValue c l x) {χ : Fin z → k}
    (hχ : ∀ q, U.P.rowDerivation hb (U.P.constantRow (hζ q)) (U.sectionValue c l x) =
      χ q • U.sectionValue c l x) {p : Fin z} (hp : χ p ≠ 0) :
    LinearMap.range C.i₀.toLinearMap ⊔ LinearMap.range C.i₁.toLinearMap = ⊤ :=
  eq_top_iff.2 fun a _ ↦ by
    refine (D.exists_centralLift hv hζ hd hb hc' s hF hU ((χ p)⁻¹ • a) p).elim
      fun w ⟨δ, f₀, f₁, hδ, h, hf⟩ ↦ ?_
    refine (D.exists_nsmul_eq hb hζ hc hF h₀ h₁ hδ h hf hx hμ hχ).elim fun N ⟨a₀, a₁, e⟩ ↦ ?_
    rw [smul_smul, mul_inv_cancel₀ hp, one_smul] at e
    exact TwoChartCurve.mem_sup_of_nsmul_eq e

end ClassicalLanglands.BunG.TwoChartTorsor
