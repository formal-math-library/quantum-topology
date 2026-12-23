import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.Connection

/-!
# Differences of connections on a family of torsors

Two connections on a family of torsors on two charts of a curve differ by a section of the adjoint
bundle with values in the differentials.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.Connection.exists_eq_add`,
  `ClassicalLanglands.BunG.TwoChartTorsor.Connection.exists_add`: the difference.
* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.exists_mapPair_eq`: sections over a quotient lift.
-/

noncomputable section

universe u

open Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)

attribute [local instance] AffineTorsor.rowsModule

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {n : ℕ} {d : Fin n → Fin n → H} {C : TwoChartCurve k}
  {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'} {f : R →ₐ[k] R'} {E : C.CoordinateFields}

section Rows

variable {c : Fin n → Fin n → H} {g : C.Aˣ} {m : ℕ} {ψ : (Fin m → R) →ₗ[R] T.P.rows c}

/-- Sections of the bundle with differentials over a quotient of the parameters lift. -/
theorem Hom.exists_mapPair_eq (hf : Function.Surjective f) (h : Hom f T T')
    (hc : FDComod.IsComatrix (k := k) c) (hs : Function.Surjective ((T.scaledCech c g).coprod ψ))
    (h₀ : ∀ x w, T.scaledCech c g x + ψ w = 0 → w = 0)
    {v : T'.P₀.rows c × T'.P₁.rows c} (hv : T'.scaledCech c g v = 0) :
    ∃ x, T.scaledCech c g x = 0 ∧ h.mapPair x = v := by
  let _ : Algebra R R' := f.toRingHom.toAlgebra
  have : IsScalarTower k R R' := .of_algHom f
  let h' : Hom (IsScalarTower.toAlgHom k R R') T T' := h
  obtain ⟨e, he⟩ := h'.exists_scaledKerEquiv hc hs
  have hv' : (v, 0) ∈ LinearMap.ker ((T'.scaledCech c g).coprod (h'.mapFree ψ)) := by
    rw [LinearMap.mem_ker, LinearMap.coprod_apply, map_zero, add_zero, hv]
  have key (z : R' ⊗[R] LinearMap.ker ((T.scaledCech c g).coprod ψ)) : ∃ x, z = 1 ⊗ₜ x := by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, (tmul_zero _ _).symm⟩
    | add x y hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨x + y, (tmul_add _ _ _).symm⟩
    | tmul s x =>
      obtain ⟨r, rfl⟩ := hf s
      exact ⟨r • x, by
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
        rfl⟩
  obtain ⟨x, hx⟩ := key (e.symm ⟨(v, 0), hv'⟩)
  refine ⟨x.1.1, ?_, ?_⟩
  · have := LinearMap.mem_ker.1 x.2
    rw [LinearMap.coprod_apply] at this
    rwa [h₀ _ _ this, map_zero, add_zero] at this
  · have := congrArg (fun z ↦ (e z).1.1) hx
    simp only [LinearEquiv.apply_symm_apply, he] at this
    rw [this]
    simp [baseSMul, ← Algebra.TensorProduct.one_def]
    rfl

end Rows

variable [Algebra.FiniteType k H] {b : Basis (Fin n) k (PointDerivation k H)}
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

namespace Connection

/-- The difference of two connections is a section of the adjoint bundle with differentials. -/
theorem exists_eq_add (D D' : T.Connection E) :
    ∃ v : T.P₀.rows (fun i l ↦ antipode k (d l i)) × T.P₁.rows (fun i l ↦ antipode k (d l i)),
      T.scaledCech (fun i l ↦ antipode k (d l i)) E.g v = 0 ∧
        D'.conn₀ = D.conn₀ + T.P₀.rowDerivation hb v.1 ∧
        D'.conn₁ = D.conn₁ + T.P₁.rowDerivation hb v.2 := by
  obtain ⟨v₀, h₀, -⟩ := D.isConnection₀.existsUnique_row hb D'.isConnection₀
  obtain ⟨v₁, h₁, -⟩ := D.isConnection₁.existsUnique_row hb D'.isConnection₁
  obtain ⟨v, hv, u⟩ := D.isConnection.existsUnique_row hb D'.isConnection
  refine ⟨(v₀, v₁), ?_, h₀, h₁⟩
  have e₀ := T.ι₀.derivation_ext (fun x ↦ (D'.isRestriction₀ x).trans
    ((h₀ ▸ isRestriction_add₀ hb D.isRestriction₀ v₀ :
      T.ι₀.IsRestriction _ D'.conn₀ _) x).symm) fun y ↦
    (D'.isConnection.apply_algebraMap y).trans
      ((D.isConnection.add_row hb _).apply_algebraMap y).symm
  have e₁ := T.ι₁.derivation_ext (fun x ↦ (D'.isRestriction₁ x).trans
    ((h₁ ▸ isRestriction_add₁ hb D.isRestriction₁ v₁ :
      T.ι₁.IsRestriction _ D'.conn₁ _) x).symm) fun y ↦
    (D'.isConnection.apply_algebraMap y).trans
      ((D.isConnection.add_row hb _).apply_algebraMap y).symm
  rw [scaledCech_apply, val_overlapUnit, sub_eq_zero]
  exact (u _ e₀).trans (u _ e₁).symm

/-- A connection changed by a section of the adjoint bundle with differentials. -/
theorem exists_add (D : T.Connection E)
    {v : T.P₀.rows (fun i l ↦ antipode k (d l i)) × T.P₁.rows (fun i l ↦ antipode k (d l i))}
    (hv : T.scaledCech (fun i l ↦ antipode k (d l i)) E.g v = 0) :
    ∃ D' : T.Connection E, D'.conn₀ = D.conn₀ + T.P₀.rowDerivation hb v.1 ∧
      D'.conn₁ = D.conn₁ + T.P₁.rowDerivation hb v.2 := by
  rw [scaledCech_apply, val_overlapUnit, sub_eq_zero] at hv
  exact ⟨⟨_, _, _, D.isConnection₀.add_row hb v.1, D.isConnection₁.add_row hb v.2,
    D.isConnection.add_row hb (T.ι₁.mapRows v.2), hv ▸ isRestriction_add₀ hb D.isRestriction₀ v.1,
    isRestriction_add₁ hb D.isRestriction₁ v.2⟩, rfl, rfl⟩

end Connection

end ClassicalLanglands.BunG.TwoChartTorsor
