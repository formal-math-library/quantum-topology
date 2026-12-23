import Canon.Lemmas.LanglandsStatement.LocalSystems.GenusOne.SectionOperators
import Canon.Lemmas.SatakeTheory.VacuumChart.Submersive

/-!
# Central fields on submersive families

Let a family of torsors on a curve be submersive, with a connection over global vector fields. A
central element of the Lie algebra times a function on the overlap is the difference of two chart
lifts of a derivation of the parameters. If the adjoint bundle has only central sections, the
brackets of the lifts with the connection are central, too.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.eq_zero_of_centralPart_eq_zero`: sections without central
  part.
* `ClassicalLanglands.BunG.TwoChartTorsor.Connection.exists_centralLift`: the lift.
-/

noncomputable section

open TensorProduct Module
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open ClassicalLanglands.Picard (TwoChartCurve)
open SatakeTheory.CoarseFunctor (IsTorsorDerivation ExtendChartLifts paramDerivation IsSubmersive
  adjointDerivation)

universe u

attribute [local instance] AffineTorsor.rowsModule

/-- An equivariant derivation of a torsor over a derivation of the base is a connection. -/
theorem SatakeTheory.CoarseFunctor.IsTorsorDerivation.exists_isConnectionOver {k H B : Type u}
    [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B] {P : AffineTorsor k H B}
    {φ : B →ₐ[k] B} {g : AffineTorsor.Hom φ P P} (hg : ∀ a, g.toAlgHom a = a)
    {d : Derivation k B B} {δ : Module.End k P} (h : IsTorsorDerivation g d.toLinearMap δ) :
    ∃ δ' : Derivation k P.A P.A, (∀ a, δ' a = δ a) ∧ P.IsConnectionOver d δ' :=
  ⟨.mk' δ fun a b ↦ by rw [h.leibniz, hg, hg]; rfl, fun _ ↦ rfl, h.isEquivariant,
    h.apply_algebraMap⟩

/-- An invariant functional on a central element. -/
theorem HopfAlgebra.AffineTorsor.centralPart_constantRow {k M B : Type u} [Field k] [CommRing M]
    [HopfAlgebra k M] [CommRing B] [Algebra k B] {m : ℕ} {d : Fin m → Fin m → M} {v ξ : Fin m → k}
    {T : AffineTorsor k M B} (hv : ∀ j, ∑ i, v i • d i j = algebraMap k M (v j))
    (hξ : ∀ i, ∑ j, ξ j • d i j = algebraMap k M (ξ i)) :
    T.centralPart hv (T.constantRow hξ) = algebraMap k B (∑ i, v i * ξ i) :=
  centralPart_eq (by
    rw [← IsScalarTower.algebraMap_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul]; exact Algebra.smul_def _ _)

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k M K : Type u} [Field k] [CommRing M] [HopfAlgebra k M] [Field K] [Algebra k K]
  {C : TwoChartCurve k} {F : C.CoordinateFields} {U : TwoChartTorsor M C K} {m z : ℕ}
  {d : Fin m → Fin m → M} {v ζ : Fin z → Fin m → k}
  (hv : ∀ p j, ∑ i, v p i • d i j = algebraMap k M (v p j))
  (hζ : ∀ p i, ∑ j, ζ p j • d i j = algebraMap k M (ζ p i))
  (hd : ∀ p q, ∑ i, v p i * ζ q i = if p = q then 1 else 0)

include hζ hd in
/-- If the adjoint bundle has no other sections than central ones, a section on which the invariant
functionals vanish is zero. -/
theorem eq_zero_of_centralPart_eq_zero
    (hc : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i))
    (s : finrank K (LinearMap.ker (U.cechBase (fun i l ↦ antipode k (d l i)) 0)) ≤ z)
    {x : LinearMap.ker (U.cechBase (fun i l ↦ antipode k (d l i)) 0)}
    (h : ∀ p, U.P₀.centralPart (hv p) x.1.1 = 0) : x = 0 := by
  have := U.finite_ker_cechBase hc 0
  let e (q) : LinearMap.ker (U.cechBase (fun i l ↦ antipode k (d l i)) 0) :=
    ⟨(U.P₀.constantRow (hζ q), U.P₁.constantRow (hζ q)), mem_ker_cechBase_zero.2 fun j ↦
      (U.ι₀.toAlgHom.commutes _).trans (U.ι₁.toAlgHom.commutes _).symm⟩
  have := U.P₀.isScalarTower_rows (c := fun i l ↦ antipode k (d l i))
  let φ := Fintype.linearCombination K e
  let L (p) : LinearMap.ker (U.cechBase (fun i l ↦ antipode k (d l i)) 0) →ₗ[K] K ⊗[k] C.A₀ :=
    (U.P₀.centralPart (hv p)).restrictScalars K ∘ₗ LinearMap.fst K _ _ ∘ₗ Submodule.subtype _
  have he (p q) : L p (e q) = if p = q then 1 else 0 :=
    (AffineTorsor.centralPart_constantRow (hv p) (hζ q)).trans (by
      rw [hd]
      split_ifs
      exacts [map_one _, map_zero _])
  have hφ (w : Fin z → K) (p) : L p (φ w) = algebraMap K (K ⊗[k] C.A₀) (w p) := by
    simp [φ, Fintype.linearCombination_apply, he, Algebra.algebraMap_eq_smul_one]
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun w hw ↦ funext fun p ↦ by
    have h₁ := hφ w p
    rw [hw, map_zero] at h₁
    exact (algebraMap K (K ⊗[k] C.A₀)).injective (h₁.symm.trans (map_zero _).symm)
  obtain ⟨w, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((finrank_fin_fun K).trans (le_antisymm ((finrank_fin_fun K).symm.trans_le
      (LinearMap.finrank_le_finrank_of_injective hinj)) s))).1 hinj x
  have hw : w = 0 := funext fun p ↦ (algebraMap K (K ⊗[k] C.A₀)).injective
    ((hφ w p).symm.trans ((h p).trans (map_zero _).symm))
  rw [hw, map_zero]

include hv hd in
/-- Rows on the charts that differ by a central row are combinations of central rows if the adjoint
bundle has no other sections than central ones. -/
theorem exists_eq_sum_constantRow (hc : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i))
    (s : finrank K (LinearMap.ker (U.cechBase (fun i l ↦ antipode k (d l i)) 0)) ≤ z)
    {x₀ : U.P₀.rows fun i l ↦ antipode k (d l i)} {x₁ : U.P₁.rows fun i l ↦ antipode k (d l i)}
    {g : K ⊗[k] C.A} {p : Fin z}
    (h : U.ι₀.mapRows x₀ - U.ι₁.mapRows x₁ = g • U.P.constantRow (hζ p)) :
    ∃ (f₀ : Fin z → K ⊗[k] C.A₀) (f₁ : Fin z → K ⊗[k] C.A₁),
      x₀ = ∑ q, f₀ q • U.P₀.constantRow (hζ q) ∧
      ∀ q, C.res₀ K (f₀ q) - C.res₁ K (f₁ q) = if q = p then g else 0 := by
  let f₀ (q) := U.P₀.centralPart (hv q) x₀
  let f₁ (q) := U.P₁.centralPart (hv q) x₁
  have hf (q) : C.res₀ K (f₀ q) - C.res₁ K (f₁ q) = if q = p then g else 0 := by
    have h₁ := congrArg (U.P.centralPart (hv q)) h
    rw [map_sub, AffineTorsor.Hom.centralPart_mapRows, AffineTorsor.Hom.centralPart_mapRows,
      map_smul, AffineTorsor.centralPart_constantRow, hd] at h₁
    refine h₁.trans ?_
    split_ifs
    · rw [map_one, smul_eq_mul, mul_one]
    · rw [map_zero, smul_zero]
  refine ⟨f₀, f₁, ?_, hf⟩
  let y₀ := x₀ - ∑ q, f₀ q • U.P₀.constantRow (hζ q)
  let y₁ := x₁ - ∑ q, f₁ q • U.P₁.constantRow (hζ q)
  have hy : U.ι₀.mapRows y₀ = U.ι₁.mapRows y₁ := by
    have h₁ : ∑ q, C.res₀ K (f₀ q) • U.P.constantRow (hζ q) -
        ∑ q, C.res₁ K (f₁ q) • U.P.constantRow (hζ q) = g • U.P.constantRow (hζ p) := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.sum_congr rfl fun q _ ↦ (sub_smul _ _ _).symm.trans
        (congrArg (· • _) (hf q))).trans ?_
      simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [y₀, y₁, map_sub, map_sum, AffineTorsor.Hom.mapRows_smul,
      AffineTorsor.Hom.mapRows_constantRow]
    exact sub_eq_sub_iff_sub_eq_sub.2 (h.trans h₁.symm)
  have h0 := eq_zero_of_centralPart_eq_zero hv hζ hd hc s (x := ⟨(y₀, y₁), mem_ker_cechBase_zero.2
    fun j ↦ congrFun (congrArg Subtype.val hy) j⟩) fun q ↦ by
      simp only [y₀, map_sub, map_sum, map_smul, AffineTorsor.centralPart_constantRow, hd]
      simp [f₀, Finset.sum_ite_eq]
  exact sub_eq_zero.1 (congrArg (fun x ↦ x.1.1) h0)

variable [Algebra.FiniteType k M] {b : Basis (Fin m) k (PointDerivation k M)}
  (hb : ∀ j, adjointCoact k M (b j) = ∑ i, b i ⊗ₜ d i j)

/-- The brackets of a connection with chart lifts of a derivation of the parameters are rows of the
charts. -/
theorem Connection.exists_lie_eq (hF : F.g = 1) (D : U.Connection F) {w : Derivation k K K}
    {e₀ e₁ : Module.End k U.P} (he : ExtendChartLifts U w e₀ e₁) :
    ∃ (δ₀ δ₁ : Derivation k U.P.A U.P.A) (x₀ : U.P₀.rows fun i l ↦ antipode k (d l i))
      (x₁ : U.P₁.rows fun i l ↦ antipode k (d l i)), (∀ a, δ₀ a = e₀ a) ∧ (∀ a, δ₁ a = e₁ a) ∧
      U.P.IsConnectionOver (paramDerivation w C.A) δ₀ ∧
      ⁅δ₀, D.conn⁆ = U.P.rowDerivation hb (U.ι₀.mapRows x₀) ∧
      ⁅δ₁, D.conn⁆ = U.P.rowDerivation hb (U.ι₁.mapRows x₁) := by
  refine (he.isDerivation₀.exists_isConnectionOver (d := paramDerivation w C.A) fun _ ↦ rfl).elim
    fun δ₀ h₀ ↦ ?_
  refine (he.isDerivation₁.exists_isConnectionOver (d := paramDerivation w C.A) fun _ ↦ rfl).elim
    fun δ₁ h₁ ↦ ?_
  obtain ⟨e₀', he₀, hr₀⟩ := he.exists₀
  obtain ⟨e₁', he₁, hr₁⟩ := he.exists₁
  refine (he₀.exists_isConnectionOver (d := paramDerivation w C.A₀) fun _ ↦ rfl).elim
    fun δ₀' h₀' ↦ ?_
  refine (he₁.exists_isConnectionOver (d := paramDerivation w C.A₁) fun _ ↦ rfl).elim
    fun δ₁' h₁' ↦ ?_
  refine (TwoChartTorsor.exists_lie_eq (hb := hb) U.ι₀ h₀'.2 D.isConnection₀ h₀.2 D.isConnection
    (fun a ↦ ?_) D.isRestriction₀).elim fun x₀ hx₀ ↦ ?_
  · rw [h₀.1, hr₀, h₀'.1, map_one, one_mul]
  refine (TwoChartTorsor.exists_lie_eq (hb := hb) (e := 1) U.ι₁ h₁'.2 D.isConnection₁ h₁.2
    D.isConnection (fun a ↦ ?_) D.isRestriction₁).elim fun x₁ hx₁ ↦ ?_
  · rw [h₁.1, hr₁, h₁'.1, map_one, one_mul]
  rw [hF, Units.val_one, ← Algebra.TensorProduct.one_def, one_smul] at hx₀
  rw [← Algebra.TensorProduct.one_def, one_smul] at hx₁
  exact ⟨δ₀, δ₁, x₀, x₁, h₀.1, h₁.1, h₀.2, hx₀, hx₁⟩

include hv hd in
/-- **Central fields on a submersive family**: a central element of the Lie algebra times a function
on the overlap is the difference of two chart lifts of a derivation of the parameters, and their
brackets with a connection are central if the adjoint bundle has no other sections. -/
theorem Connection.exists_centralLift
    (hc : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i))
    (s : finrank K (LinearMap.ker (U.cechBase (fun i l ↦ antipode k (d l i)) 0)) ≤ z)
    (hF : F.g = 1) (D : U.Connection F) (hU : IsSubmersive U) (a : C.A) (p : Fin z) :
    ∃ (w : Derivation k K K) (δ : Derivation k U.P.A U.P.A) (f₀ : Fin z → K ⊗[k] C.A₀)
      (f₁ : Fin z → K ⊗[k] C.A₁), U.P.IsConnectionOver (paramDerivation w C.A) δ ∧
      (∀ x, D.conn (δ x) = δ (D.conn x) - ∑ q, algebraMap (K ⊗[k] C.A) U.P.A (C.res₀ K (f₀ q)) *
        U.P.rowDerivation hb (U.P.constantRow (hζ q)) x) ∧
      ∀ q, C.res₀ K (f₀ q) - C.res₁ K (f₁ q) = if q = p then -(1 ⊗ₜ F.D a) else 0 := by
  let y : U.P.rows fun i l ↦ antipode k (d l i) := (1 ⊗ₜ[k] a : K ⊗[k] C.A) • U.P.constantRow (hζ p)
  obtain ⟨w, e₀, e₁, he, h⟩ := hU _ (adjointDerivation U.P hb y).2
  refine (D.exists_lie_eq hb hF he).elim fun δ₀ ⟨δ₁, x₀, x₁, h₀, h₁, hδ, r₀, r₁⟩ ↦ ?_
  have hy : δ₀ - δ₁ = U.P.rowDerivation hb y := Derivation.ext fun x ↦ by
    rw [Derivation.sub_apply, h₀, h₁]
    exact LinearMap.congr_fun h x
  have key : U.ι₀.mapRows x₀ - U.ι₁.mapRows x₁ =
      (-(1 ⊗ₜ F.D a) : K ⊗[k] C.A) • U.P.constantRow (hζ p) := by
    refine rowDerivation_injective _ hb (Derivation.ext fun x ↦ ?_)
    rw [map_sub, ← r₀, ← r₁, ← sub_lie, hy, Derivation.commutator_apply,
      AffineTorsor.rowDerivation_smul, AffineTorsor.rowDerivation_smul,
      AffineTorsor.rowDerivation_smul, Derivation.leibniz, D.isConnection.apply_algebraMap,
      D.isConnection.apply_constantRow hb (hζ p)]
    simp [mul_comm]
  refine (exists_eq_sum_constantRow hv hζ hd hc s key).elim fun f₀ ⟨f₁, hx₀, hf⟩ ↦
    ⟨w, δ₀, f₀, f₁, hδ, fun x ↦ ?_, hf⟩
  have h₂ := DFunLike.congr_fun r₀ x
  rw [Derivation.commutator_apply, hx₀, map_sum, map_sum] at h₂
  rw [sub_eq_iff_eq_add'.1 h₂, eq_sub_iff_add_eq]
  refine congrArg _ (Eq.trans ?_ (map_sum ((Pi.evalAddMonoidHom (fun _ ↦ U.P.A) x).comp
    (Derivation.coeFnAddMonoidHom (R := k) (A := U.P.A) (M := U.P.A))) _ _).symm)
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [AffineTorsor.Hom.mapRows_smul, AffineTorsor.Hom.mapRows_constantRow]
    exact (AffineTorsor.rowDerivation_smul hb _ _ _).symm

end ClassicalLanglands.BunG.TwoChartTorsor
