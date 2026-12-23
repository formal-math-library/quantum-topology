import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Integral
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.CechModel.Model
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.CentralFrame
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.CentralPart
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.Connection
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.ConstantSections
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.KodairaSpencer
import Canon.Lemmas.SatakeCategory.SmoothDifferentiallySimple

/-!
# The centre only sees degrees

The obstruction to a connection on a family of torsors on a curve is the difference on the overlap
of connections on two charts. An invariant functional on the Lie algebra sends it to a function
whose residue is constant in the family, so it vanishes if one member has a connection.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.AdjustedConnections.lTensor_residue_eq_zero`: the residue
  is zero.
* `ClassicalLanglands.BunG.TwoChartTorsor.AdjustedConnections.exists_residues`: so the equations of
  a connection have as many independent relations as the dimension of the centre.
-/

noncomputable section

open TensorProduct Module
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact adjointComodule antipode)
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open SatakeTheory.CoarseFunctor (paramDerivation paramDerivation_map)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R]
  [Algebra k R] {C : TwoChartCurve k} {T : TwoChartTorsor H C R} {n : ℕ}
  {d : Fin n → Fin n → H} {E : C.CoordinateFields} {ρ : C.A →ₗ[k] k}

/-- A residue kills the derivatives of functions on the overlap. -/
theorem _root_.ClassicalLanglands.Picard.TwoChartCurve.CoordinateFields.IsResidue.lTensor_eq_zero
    (hρ : E.IsResidue ρ) (y : R ⊗[k] C.A) : ρ.lTensor R (baseDerivation R E.D y) = 0 := by
  induction y with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | tmul r a => simp [hρ.apply_D]

/-- A residue kills the central part of the scaled Čech map. -/
theorem lTensor_centralPart_scaledCech (hρ : E.IsResidue ρ) {v : Fin n → k}
    (hv : ∀ j, ∑ i, v i • d i j = algebraMap k H (v j))
    (x : T.P₀.rows (fun i l ↦ antipode k (d l i)) × T.P₁.rows fun i l ↦ antipode k (d l i)) :
    ρ.lTensor R (T.P.centralPart hv (T.scaledCech _ E.g x)) = 0 := by
  have h₀ : ∀ y : R ⊗[k] C.A₀, ρ.lTensor R (((1 : R) ⊗ₜ[k] (E.g : C.A)) *
      (C.res₀ R).restrictScalars k y) = 0 := fun y ↦ by
    induction y with
    | zero => simp
    | add x y hx hy => rw [map_add, mul_add, map_add, hx, hy, add_zero]
    | tmul r a => simp [hρ.apply_i₀]
  have h₁ : ∀ y : R ⊗[k] C.A₁, ρ.lTensor R ((C.res₁ R).restrictScalars k y) = 0 := fun y ↦ by
    induction y with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | tmul r a => simp [hρ.apply_i₁]
  rw [scaledCech_apply, val_overlapUnit, map_sub, map_smul, AffineTorsor.Hom.centralPart_mapRows,
    AffineTorsor.Hom.centralPart_mapRows, map_sub, h₁, sub_zero, smul_eq_mul, h₀]

/-- Derivations of the parameters commute with the fields of the curve. -/
theorem lie_paramDerivation {A : Type u} [CommRing A] [Algebra k A] (w : Derivation k R R)
    (D : Derivation k A A) : ⁅paramDerivation w A, baseDerivation R D⁆ = 0 :=
  Derivation.ext fun x ↦ by
    rw [Derivation.commutator_apply]
    induction x with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add] at *
      rw [add_sub_add_comm, hx, hy]
    | tmul r a => simp

variable [Algebra.FiniteType k H] {b : Basis (Fin n) k (PointDerivation k H)}
  {hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j} {a : ℕ}
  {ψ : (Fin a → R) →ₗ[R] T.P.rows (fun i l ↦ antipode k (d l i))}

/-- The bracket of the restriction of a connection on a chart with a lift of a derivation of the
parameters is a row of the chart. -/
theorem exists_lie_eq {A₀ : Type u} [CommRing A₀] [Algebra k A₀] {P₀ : AffineTorsor k H (R ⊗[k] A₀)}
    {i : A₀ →ₐ[k] C.A}
    (ι : AffineTorsor.Hom ((Algebra.TensorProduct.map (AlgHom.id R R) i).restrictScalars k) P₀ T.P)
    {D₀ : Derivation k A₀ A₀} {D : Derivation k C.A C.A} {e : C.A} {w : Derivation k R R}
    {δ₀ η₀ : Derivation k P₀.A P₀.A} {δ η : Derivation k T.P.A T.P.A}
    (hδ₀ : P₀.IsConnectionOver (paramDerivation w A₀) δ₀)
    (h₀ : P₀.IsConnectionOver (baseDerivation R D₀) η₀)
    (hδ : T.P.IsConnectionOver (paramDerivation w C.A) δ)
    (h : T.P.IsConnectionOver (baseDerivation R D) η) (r : ι.IsRestriction 1 δ₀ δ)
    (r' : ι.IsRestriction ((1 : R) ⊗ₜ[k] e) η₀ η) :
    ∃ x : P₀.rows (fun i l ↦ antipode k (d l i)),
      ⁅δ, η⁆ = T.P.rowDerivation hb (((1 : R) ⊗ₜ[k] e) • ι.mapRows x) := by
  obtain ⟨x, hx⟩ := AffineTorsor.IsConnectionOver.exists_row (hb := hb)
    (lie_paramDerivation w D₀ ▸ hδ₀.lie h₀)
  refine ⟨x, ι.derivation_ext (fun a ↦ ?_) fun y ↦ ?_⟩
  · rw [AffineTorsor.rowDerivation_smul, ← AffineTorsor.Hom.apply_rowDerivation, ← hx,
      Derivation.commutator_apply, Derivation.commutator_apply, r', r, δ.leibniz, r,
      hδ.apply_algebraMap, map_one, one_mul, one_mul, r', map_sub, mul_sub]
    simp
  · rw [(hδ.lie h).apply_algebraMap, lie_paramDerivation]
    exact (map_zero _).trans (AffineTorsor.formDerivation_algebraMap _ y).symm

namespace AdjustedConnections

variable (A : AdjustedConnections E T hb ψ) {v : Fin n → k}

/-- The residue of the central part of the difference is killed by all derivations of the
parameters. -/
theorem lTensor_paramDerivation [Algebra.Smooth k H] {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) (hρ : E.IsResidue ρ)
    (hv : ∀ j, ∑ i, v i • d i j = algebraMap k H (v j)) (w : Derivation k R R) :
    ρ.lTensor R (paramDerivation w C.A (T.P.centralPart hv (ψ A.shift))) = 0 := by
  obtain ⟨δ₀, h₀, hd₀⟩ := T.P₀.exists_equivariant_derivation hμ (paramDerivation w C.A₀)
  obtain ⟨δ₁, h₁, hd₁⟩ := T.P₁.exists_equivariant_derivation hμ (paramDerivation w C.A₁)
  obtain ⟨ε₀, e₀, ed₀, r₀⟩ := T.ι₀.exists_derivation δ₀ h₀ hd₀ (paramDerivation w C.A) (e := 1)
    fun b ↦ by rw [one_mul]; exact paramDerivation_map w C.i₀ b
  obtain ⟨ε₁, e₁, ed₁, r₁⟩ := T.ι₁.exists_derivation δ₁ h₁ hd₁ (paramDerivation w C.A) (e := 1)
    fun b ↦ by rw [one_mul]; exact paramDerivation_map w C.i₁ b
  obtain ⟨x₀, hx₀⟩ := exists_lie_eq (hb := hb) T.ι₀ ⟨h₀, hd₀⟩ A.isConnection₀ ⟨e₀, ed₀⟩
    A.isConnection_res₀ r₀ A.isRestriction₀
  obtain ⟨x₁, hx₁⟩ := exists_lie_eq (hb := hb) T.ι₁ ⟨h₁, hd₁⟩ A.isConnection₁ ⟨e₁, ed₁⟩
    A.isConnection_res₁ r₁ A.isRestriction₁
  obtain ⟨τ, hτ, -⟩ := (AffineTorsor.IsConnectionOver.mk e₁ ed₁).existsUnique_row hb
    (AffineTorsor.IsConnectionOver.mk e₀ ed₀)
  obtain ⟨y, hy, hy'⟩ := (AffineTorsor.IsConnectionOver.mk e₀ ed₀).exists_bracket (hv := hv)
    (hb := hb) (ψ A.shift)
  obtain ⟨z, hz, hz'⟩ := A.isConnection_res₁.exists_bracket (hv := hv) (hb := hb) τ
  have key : y = T.scaledCech _ E.g (x₀, x₁) + z := by
    refine rowDerivation_injective _ hb ?_
    have e : ⁅ε₀, A.res₀⁆ = ⁅ε₁, A.res₁⁆ - T.P.rowDerivation hb z + T.P.rowDerivation hb y := by
      rw [A.res₀_eq, lie_add, hy', hτ, add_lie, ← hz', ← lie_skew A.res₁]
      abel
    rw [hx₀, hx₁, ← Algebra.TensorProduct.one_def, one_smul] at e
    rw [scaledCech_apply, val_overlapUnit, map_add, map_sub, e]
    abel
  rw [← hy, key, map_add, map_add, hz, hρ.lTensor_eq_zero, lTensor_centralPart_scaledCech hρ,
    add_zero]

variable {F : Type u} [Field F] [Algebra k F] {Q : TwoChartTorsor H C F} [CharZero k] [IsDomain R]
  [Algebra.Smooth k R]

/-- **The centre only sees degrees**: over a smooth domain of parameters the residue of the central
part of the difference is zero if one member of the family has a connection. -/
theorem lTensor_residue_eq_zero [Algebra.Smooth k H] {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) (hρ : E.IsResidue ρ) {φ : R →ₐ[k] F}
    (h : Hom φ T Q) (B : Q.Connection E) (hv : ∀ j, ∑ i, v i • d i j = algebraMap k H (v j))
    {f : R ⊗[k] C.A} (hf : ∑ i, v i • (ψ A.shift).1 i = algebraMap (R ⊗[k] C.A) T.P.A f) :
    ρ.lTensor R f = 0 := by
  let _ : Algebra R F := φ.toAlgebra
  have : IsScalarTower k R F := .of_algebraMap_eq' φ.comp_algebraMap.symm
  let h' : Hom (IsScalarTower.toAlgHom k R F) T Q := h
  replace hf : T.P.centralPart hv (ψ A.shift) = f := AffineTorsor.centralPart_eq hf
  let r := TensorProduct.rid k R (ρ.lTensor R f)
  suffices hr : r = 0 from (TensorProduct.rid k R).injective (hr.trans (map_zero _).symm)
  -- The value at the member with a connection.
  have h0 : φ r = 0 := by
    obtain ⟨A', hs, -⟩ := A.exists_baseChange h'
    obtain ⟨x, ⟨-, hx⟩, -⟩ := A'.existsUnique_eq_add B.isConnection₀ B.isConnection₁ B.isConnection
      B.isRestriction₀ B.isRestriction₁
    rw [hs, h'.mapFree_comp] at hx
    have e := congrArg (fun y ↦ ρ.lTensor F (Q.P.centralPart hv y)) hx
    simp only [map_add, map_zero, lTensor_centralPart_scaledCech hρ, zero_add,
      AffineTorsor.Hom.centralPart_mapRows, hf] at e
    have hz : ∀ z, φ (TensorProduct.rid k R (ρ.lTensor R z)) = TensorProduct.rid k F
        (ρ.lTensor F (Algebra.TensorProduct.map φ (AlgHom.id k C.A) z)) := fun z ↦ by
      induction z with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul s a => simp
    exact (hz f).trans ((congrArg _ e).trans (map_zero _))
  by_contra hr
  have htop := SatakeCategory.eq_top_of_derivation_mem (k := k) (Ideal.span {r})
    (mt Ideal.span_singleton_eq_bot.1 hr) fun w x hx ↦ by
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      have hz : ∀ z, w (TensorProduct.rid k R (ρ.lTensor R z)) =
          TensorProduct.rid k R (ρ.lTensor R (paramDerivation w C.A z)) := fun z ↦ by
        induction z with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul s a => simp
      have hw : w r = 0 := (hz f).trans
        ((congrArg _ (hf ▸ A.lTensor_paramDerivation hμ hρ hv w)).trans (map_zero _))
      exact Ideal.mem_span_singleton'.2 ⟨w y, by simp [hw, mul_comm]⟩
  have := (Ideal.span_singleton_eq_top.1 htop).map φ
  rw [h0] at this
  exact not_isUnit_zero this

/-- **The relations of the equations of a connection**: the residues of the central parts. -/
theorem exists_residues [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) (hρ : E.IsResidue ρ)
    (hψ : Function.Surjective ((T.scaledCech (fun i l ↦ antipode k (d l i)) E.g).coprod ψ))
    {φ : R →ₐ[k] F} (h : Hom φ T Q) (B : Q.Connection E) :
    ∃ π : (Fin a → R) →ₗ[R] Fin (finrank k (LieAlgebra.center k (PointDerivation k H))) → R,
      Function.Surjective π ∧
        (∀ x, (T.scaledCech (fun i l ↦ antipode k (d l i)) E.g).coprod ψ x = 0 → π x.2 = 0) ∧
        π A.shift = 0 := by
  obtain ⟨v, z, hv, hz, hvz⟩ := hH.exists_centralFrame hb
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  have : Algebra.Smooth k H := hH.1
  have := T.P.isScalarTower_rows (c := fun i l ↦ antipode k (d l i))
  let r : R ⊗[k] C.A →ₗ[R] R :=
    (AlgebraTensorModule.rid k R R).toLinearMap ∘ₗ AlgebraTensorModule.lTensor R R ρ
  have hr : ∀ f, ρ.lTensor R f = 0 → r f = 0 := fun f hf ↦ by
    show AlgebraTensorModule.rid k R R (ρ.lTensor R f) = 0
    rw [hf, map_zero]
  let c : ∀ l, T.P.rows (fun i l ↦ antipode k (d l i)) →ₗ[R] R := fun l ↦
    r ∘ₗ (T.P.centralPart (hv l)).restrictScalars R
  have hc : ∀ l x, c l (T.scaledCech _ E.g x) = 0 := fun l x ↦
    hr _ (lTensor_centralPart_scaledCech hρ (hv l) x)
  refine ⟨LinearMap.pi fun l ↦ c l ∘ₗ ψ, fun t ↦ ?_, fun x hx ↦ funext fun l ↦ ?_, funext fun l ↦
    hr _ (A.lTensor_residue_eq_zero hμ hρ h B (hv l) (AffineTorsor.algebraMap_centralPart _).symm)⟩
  · obtain ⟨g, hg⟩ : ∃ g, ρ g = 1 := by
      obtain ⟨g, hg⟩ := DFunLike.ne_iff.1 hρ.ne_zero
      exact ⟨(ρ g)⁻¹ • g, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hg]⟩
    have hz' m j : ∑ i, z m i • antipode k (d j i) = algebraMap k H (z m j) := by
      simpa [Algebra.algebraMap_eq_smul_one] using congrArg (antipode k) (hz m j)
    let y m : T.P.rows (fun i l ↦ antipode k (d l i)) := ⟨_, T.P.algebraMap_mem_rows (hz' m)⟩
    have hy l m : T.P.centralPart (hv l) (y m) = if l = m then 1 else 0 :=
      AffineTorsor.centralPart_eq (by
        have h1 := congrArg (algebraMap k T.P.A) (hvz l m)
        rw [map_sum] at h1
        refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (h1.trans ?_)
        · rw [map_mul]
          exact Algebra.smul_def _ _
        · split_ifs <;> simp)
    obtain ⟨⟨x, w⟩, hw⟩ := hψ (∑ m, (t m ⊗ₜ[k] g) • y m)
    refine ⟨w, funext fun l ↦ ?_⟩
    have h1 := congrArg (c l) hw
    rw [LinearMap.coprod_apply, map_add, hc, zero_add, map_sum] at h1
    refine h1.trans ?_
    have h2 : ∀ m, c l ((t m ⊗ₜ[k] g) • y m) = if l = m then t m else 0 := fun m ↦ by
      show r (T.P.centralPart (hv l) ((t m ⊗ₜ[k] g) • y m)) = _
      rw [map_smul, hy]
      split_ifs <;> simp [r, hg]
    simp [h2]
  · have h1 := congrArg (c l) hx
    rwa [LinearMap.coprod_apply, map_add, hc, zero_add, map_zero] at h1

end AdjustedConnections

end ClassicalLanglands.BunG.TwoChartTorsor
