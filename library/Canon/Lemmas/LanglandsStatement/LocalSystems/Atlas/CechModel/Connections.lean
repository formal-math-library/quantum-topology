/-
Connections on the two charts with adjusted difference.
-/
import Canon.Lemmas.AffineGroup.Torsor.EquivariantDerivation
import Canon.Lemmas.AffineGroup.Torsor.HomDerivation
import Canon.Lemmas.AffineGroup.TorsorLifting.AdjointRows
import Canon.Lemmas.AffineGroup.TorsorLifting.FormDerivation
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.CechModel.Rows
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ClassicalComparison.Basic

/-!
# Connections on two charts with adjusted difference

Let `C` be a two-chart curve whose charts carry vector fields `D₀`, `D₁` with `D₀` restricting to
`g` times and `D₁` to the field `D` on the overlap. For a family of torsors with smooth group the
connections on the charts, as equivariant derivations over the fields, exist, and if `ψ` completes
the scaled Čech map of the adjoint rows to a surjection they can be changed so that their
difference on the overlap is `ψ w`. Such connections are carried along every map of families.

## Main definitions

* `ClassicalLanglands.Picard.TwoChartCurve.CoordinateFields`: the fields and their ratio.
* `HopfAlgebra.AffineTorsor.rowDerivation`: the vertical derivation of an adjoint row.
* `ClassicalLanglands.BunG.TwoChartTorsor.AdjustedConnections`: the connections.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.nonempty_adjustedConnections`.
* `ClassicalLanglands.BunG.TwoChartTorsor.isRestriction_add₀`, `isRestriction_add₁` and
  `AdjustedConnections.add_eq_add`: changing the connections by rows.
* `ClassicalLanglands.BunG.TwoChartTorsor.AdjustedConnections.exists_baseChange`.
-/

noncomputable section

open TensorProduct RightComodule RightComodule.IsAlgebraCoaction
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsStatement.ProjectiveLine (baseDerivation baseDerivation_tmul)

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k]

/-- Vector fields on the charts and the overlap: the second restricts to the field of the overlap
and the first to it divided by `g`. -/
structure CoordinateFields (C : TwoChartCurve k) where
  /-- The field of the first chart. -/
  D₀ : Derivation k C.A₀ C.A₀
  /-- The field of the second chart. -/
  D₁ : Derivation k C.A₁ C.A₁
  /-- The field of the overlap. -/
  D : Derivation k C.A C.A
  /-- The ratio. -/
  g : C.Aˣ
  map₀ : ∀ a, D (C.i₀ a) = g * C.i₀ (D₀ a)
  map₁ : ∀ a, D (C.i₁ a) = C.i₁ (D₁ a)

variable {C : TwoChartCurve k} (F : C.CoordinateFields) (R : Type u) [CommRing R] [Algebra k R]

/-- The field of the overlap on a function from the first chart over the parameters. -/
theorem CoordinateFields.baseDerivation_res₀ (x : R ⊗[k] C.A₀) :
    baseDerivation R F.D ((C.res₀ R).restrictScalars k x) =
      ((1 : R) ⊗ₜ[k] (F.g : C.A)) * (C.res₀ R).restrictScalars k (baseDerivation R F.D₀ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | tmul r a => simp [F.map₀]

/-- The field of the overlap on a function from the second chart over the parameters. -/
theorem CoordinateFields.baseDerivation_res₁ (x : R ⊗[k] C.A₁) :
    baseDerivation R F.D ((C.res₁ R).restrictScalars k x) =
      1 * (C.res₁ R).restrictScalars k (baseDerivation R F.D₁ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | tmul r a => simp [F.map₁]

end ClassicalLanglands.Picard.TwoChartCurve

namespace HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B']

/-- An equivariant derivation of a torsor over a derivation of the base. -/
structure IsConnectionOver (T : AffineTorsor k H B) (d : Derivation k B B)
    (δ : Derivation k T.A T.A) : Prop where
  isEquivariant : T.coaction.IsEquivariant T.coaction δ.toLinearMap
  apply_algebraMap : ∀ b, δ (algebraMap B T.A b) = algebraMap B T.A (d b)

/-- `δ'` restricts `δ` with the factor `e` along a map of torsors. -/
def Hom.IsRestriction {ψ : B →ₐ[k] B'} {T : AffineTorsor k H B} {T' : AffineTorsor k H B'}
    (f : Hom ψ T T') (e : B') (δ : Derivation k T.A T.A) (δ' : Derivation k T'.A T'.A) : Prop :=
  ∀ a, δ' (f.toAlgHom a) = algebraMap B' T'.A e * f.toAlgHom (δ a)

/-- Two derivations of the target of a map of torsors agree if they do on the source and on the
base. -/
theorem Hom.derivation_ext {ψ : B →ₐ[k] B'} {T : AffineTorsor k H B} {T' : AffineTorsor k H B'}
    (f : Hom ψ T T') {δ δ' : Derivation k T'.A T'.A}
    (hf : ∀ a, δ (f.toAlgHom a) = δ' (f.toAlgHom a))
    (hb : ∀ b, δ (algebraMap B' T'.A b) = δ' (algebraMap B' T'.A b)) : δ = δ' := by
  refine Derivation.ext fun z ↦ ?_
  induction z using f.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x a => simp [hf, hb]

variable {n : ℕ} {d : Fin n → Fin n → H} {T : AffineTorsor k H B}
  {b : Module.Basis (Fin n) k (PointDerivation k H)} [Algebra.FiniteType k H]
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

variable (T) in
/-- The vertical derivation of an adjoint row. -/
def rowDerivation :
    T.rows (fun i l ↦ antipode k (d l i)) →ₗ[k] Derivation k T.A T.A :=
  formDerivation ∘ₗ (T.isTorsor.adjointFormsEquivEquivariantRows b hb).toLinearMap

/-- Its values. -/
theorem rowDerivation_apply (v : T.rows (fun i l ↦ antipode k (d l i))) (a : T.A) :
    T.rowDerivation hb v a = formPairing (formOfRow b (v : Fin n → T.A)) (T.coaction.coact a) :=
  rfl

/-- It is linear over the base. -/
theorem rowDerivation_smul (β : B) (v : T.rows (fun i l ↦ antipode k (d l i))) (a : T.A) :
    T.rowDerivation hb (β • v) a = algebraMap B T.A β * T.rowDerivation hb v a := by
  simp only [rowDerivation_apply, SetLike.val_smul]
  induction T.coaction.coact a with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | tmul x f =>
    simp only [formPairing_tmul, formOfRow_apply, Pi.smul_apply, Algebra.smul_def (A := T.A),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- It commutes with maps of torsors. -/
theorem Hom.apply_rowDerivation {ψ : B →ₐ[k] B'} {T' : AffineTorsor k H B'} (f : Hom ψ T T')
    (v : T.rows (fun i l ↦ antipode k (d l i))) (a : T.A) :
    f.toAlgHom (T.rowDerivation hb v a) = T'.rowDerivation hb (f.mapRows v) (f.toAlgHom a) := by
  rw [rowDerivation_apply, rowDerivation_apply,
    show T'.coaction.coact (f.toAlgHom a) = _ from (f.isEquivariant.apply a).symm,
    show ((f.mapRows v : T'.rows _) : Fin n → T'.A) = f.toAlgHom ∘ (v : Fin n → T.A) from rfl,
    ← comp_formOfRow]
  induction T.coaction.coact a with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x f => simp

/-- Changing a connection by a row gives a connection. -/
theorem IsConnectionOver.add_row {D : Derivation k B B} {δ : Derivation k T.A T.A}
    (h : T.IsConnectionOver D δ) (v : T.rows (fun i l ↦ antipode k (d l i))) :
    T.IsConnectionOver D (δ + T.rowDerivation hb v) where
  isEquivariant := LinearMap.ext fun a ↦ by
    have h₁ := h.isEquivariant.apply a
    have h₂ : T.coaction.coact (T.rowDerivation hb v a) =
        (T.rowDerivation hb v).toLinearMap.rTensor H (T.coaction.coact a) :=
      ((T.isEquivariant_formDerivation
        (T.isTorsor.adjointFormsEquivEquivariantRows b hb v)).apply a).symm
    show ((δ + T.rowDerivation hb v).toLinearMap).rTensor H (T.coaction.coact a) =
      T.coaction.coact (δ a + T.rowDerivation hb v a)
    rw [map_add, h₂, show (δ + T.rowDerivation hb v).toLinearMap =
      δ.toLinearMap + (T.rowDerivation hb v).toLinearMap from rfl, LinearMap.rTensor_add,
      LinearMap.add_apply]
    exact congrArg (· + _) h₁
  apply_algebraMap b' := by
    rw [Derivation.add_apply, h.apply_algebraMap]
    exact add_eq_left.2 (formDerivation_algebraMap _ b')

/-- Connections over one field differ by exactly one row. -/
theorem IsConnectionOver.existsUnique_row {D : Derivation k B B} {δ δ' : Derivation k T.A T.A}
    (h : T.IsConnectionOver D δ) (h' : T.IsConnectionOver D δ') :
    ∃! v : T.rows (fun i l ↦ antipode k (d l i)), δ' = δ + T.rowDerivation hb v := by
  obtain ⟨η, hη, huniq⟩ := existsUnique_form_sub δ δ' h.isEquivariant h'.isEquivariant
    h.apply_algebraMap h'.apply_algebraMap
  refine ⟨(T.isTorsor.adjointFormsEquivEquivariantRows b hb).symm η, Derivation.ext fun a ↦ ?_,
    fun v hv ↦ ?_⟩
  · rw [Derivation.add_apply, hη a]
    exact congrArg (δ a + ·) (congrArg (fun ξ ↦ formDerivation ξ a)
      (LinearEquiv.apply_symm_apply (T.isTorsor.adjointFormsEquivEquivariantRows b hb) η).symm)
  · exact (LinearEquiv.eq_symm_apply _).2 (huniq _ fun a ↦ by rw [hv]; rfl)

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {C : TwoChartCurve k} (F : C.CoordinateFields) (T : TwoChartTorsor H C R) {n : ℕ}
  {d : Fin n → Fin n → H} {b : Module.Basis (Fin n) k (PointDerivation k H)}
  [Algebra.FiniteType k H] (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
  {a : ℕ} (ψ : (Fin a → R) →ₗ[R] T.P.rows (fun i l ↦ antipode k (d l i)))

/-- Connections on the charts over the coordinate fields, their restrictions to the overlap and a
vector whose image is the difference of the restrictions. -/
structure AdjustedConnections where
  /-- The connection on the first chart. -/
  conn₀ : Derivation k T.P₀.A T.P₀.A
  /-- The connection on the second chart. -/
  conn₁ : Derivation k T.P₁.A T.P₁.A
  /-- Its restriction of the first. -/
  res₀ : Derivation k T.P.A T.P.A
  /-- Its restriction of the second. -/
  res₁ : Derivation k T.P.A T.P.A
  /-- The difference. -/
  shift : Fin a → R
  isConnection₀ : T.P₀.IsConnectionOver (baseDerivation R F.D₀) conn₀
  isConnection₁ : T.P₁.IsConnectionOver (baseDerivation R F.D₁) conn₁
  isConnection_res₀ : T.P.IsConnectionOver (baseDerivation R F.D) res₀
  isConnection_res₁ : T.P.IsConnectionOver (baseDerivation R F.D) res₁
  isRestriction₀ : T.ι₀.IsRestriction ((1 : R) ⊗ₜ[k] (F.g : C.A)) conn₀ res₀
  isRestriction₁ : T.ι₁.IsRestriction 1 conn₁ res₁
  res₀_eq : res₀ = res₁ + T.P.rowDerivation hb (ψ shift)

variable {F T} in
/-- Changing a connection on the first chart by a row changes its restriction by `g` times the
restricted row. -/
theorem isRestriction_add₀ {δ : Derivation k T.P₀.A T.P₀.A} {δ' : Derivation k T.P.A T.P.A}
    (h : T.ι₀.IsRestriction ((1 : R) ⊗ₜ[k] (F.g : C.A)) δ δ')
    (v : T.P₀.rows (fun i l ↦ antipode k (d l i))) :
    T.ι₀.IsRestriction ((1 : R) ⊗ₜ[k] (F.g : C.A)) (δ + T.P₀.rowDerivation hb v)
      (δ' + T.P.rowDerivation hb (((1 : R) ⊗ₜ[k] (F.g : C.A)) • T.ι₀.mapRows v)) := fun x ↦ by
  rw [Derivation.add_apply, Derivation.add_apply, map_add, mul_add, h x,
    AffineTorsor.rowDerivation_smul, ← AffineTorsor.Hom.apply_rowDerivation]

variable {T} in
/-- Changing a connection on the second chart by a row changes its restriction by the restricted
row. -/
theorem isRestriction_add₁ {δ : Derivation k T.P₁.A T.P₁.A} {δ' : Derivation k T.P.A T.P.A}
    (h : T.ι₁.IsRestriction 1 δ δ') (v : T.P₁.rows (fun i l ↦ antipode k (d l i))) :
    T.ι₁.IsRestriction 1 (δ + T.P₁.rowDerivation hb v)
      (δ' + T.P.rowDerivation hb (T.ι₁.mapRows v)) := fun x ↦ by
  rw [Derivation.add_apply, Derivation.add_apply, map_add, mul_add, h x, map_one, one_mul,
    one_mul, ← AffineTorsor.Hom.apply_rowDerivation]

variable {T ψ hb}

/-- **Connections with difference in the image of `ψ` exist.** -/
theorem nonempty_adjustedConnections [Algebra.Smooth k H]
    {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    (hψ : Function.Surjective ((T.scaledCech (fun i l ↦ antipode k (d l i)) F.g).coprod ψ)) :
    Nonempty (AdjustedConnections F T hb ψ) := by
  obtain ⟨δ₀, h₀, hd₀⟩ := T.P₀.exists_equivariant_derivation hμ (baseDerivation R F.D₀)
  obtain ⟨δ₁, h₁, hd₁⟩ := T.P₁.exists_equivariant_derivation hμ (baseDerivation R F.D₁)
  obtain ⟨ρ₀, r₀, rd₀, rf₀⟩ := T.ι₀.exists_derivation δ₀ h₀ hd₀ (baseDerivation R F.D)
    (F.baseDerivation_res₀ R)
  obtain ⟨ρ₁, r₁, rd₁, rf₁⟩ := T.ι₁.exists_derivation δ₁ h₁ hd₁ (baseDerivation R F.D)
    (F.baseDerivation_res₁ R)
  obtain ⟨v, hv, -⟩ := (AffineTorsor.IsConnectionOver.mk r₁ rd₁).existsUnique_row hb
    (AffineTorsor.IsConnectionOver.mk r₀ rd₀)
  obtain ⟨⟨⟨v₀, v₁⟩, w⟩, hvw⟩ := hψ v
  rw [LinearMap.coprod_apply, scaledCech_apply, val_overlapUnit] at hvw
  refine ⟨{
    conn₀ := δ₀ + T.P₀.rowDerivation hb (-v₀)
    conn₁ := δ₁ + T.P₁.rowDerivation hb (-v₁)
    res₀ := ρ₀ + T.P.rowDerivation hb (((1 : R) ⊗ₜ[k] (F.g : C.A)) • T.ι₀.mapRows (-v₀))
    res₁ := ρ₁ + T.P.rowDerivation hb (T.ι₁.mapRows (-v₁))
    shift := w
    isConnection₀ := (AffineTorsor.IsConnectionOver.mk h₀ hd₀).add_row hb _
    isConnection₁ := (AffineTorsor.IsConnectionOver.mk h₁ hd₁).add_row hb _
    isConnection_res₀ := (AffineTorsor.IsConnectionOver.mk r₀ rd₀).add_row hb _
    isConnection_res₁ := (AffineTorsor.IsConnectionOver.mk r₁ rd₁).add_row hb _
    isRestriction₀ := isRestriction_add₀ hb rf₀ _
    isRestriction₁ := isRestriction_add₁ hb rf₁ _
    res₀_eq := ?_ }⟩
  rw [hv, add_assoc, add_assoc, ← map_add, ← map_add, map_neg, map_neg, smul_neg, ← hvw]
  congr 2
  abel

namespace AdjustedConnections

variable {F} (A : AdjustedConnections F T hb ψ)

/-- **The difference of changed connections.** -/
theorem add_eq_add (v₀ : T.P₀.rows (fun i l ↦ antipode k (d l i)))
    (v₁ : T.P₁.rows (fun i l ↦ antipode k (d l i))) :
    A.res₀ + T.P.rowDerivation hb (((1 : R) ⊗ₜ[k] (F.g : C.A)) • T.ι₀.mapRows v₀) =
      A.res₁ + T.P.rowDerivation hb (T.ι₁.mapRows v₁) +
        T.P.rowDerivation hb ((T.scaledCech (fun i l ↦ antipode k (d l i)) F.g) (v₀, v₁) +
          ψ A.shift) := by
  rw [A.res₀_eq, scaledCech_apply, val_overlapUnit, add_assoc, add_assoc, ← map_add, ← map_add]
  congr 2
  abel

variable {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R']
  {T' : TwoChartTorsor H C R'}

omit [Algebra R R'] [IsScalarTower k R R'] in
/-- A field of a chart is carried along a change of parameters. -/
theorem baseDerivation_map {A₀ : Type u} [CommRing A₀] [Algebra k A₀] (D : Derivation k A₀ A₀)
    (f : R →ₐ[k] R') (x : R ⊗[k] A₀) :
    baseDerivation R' D (Algebra.TensorProduct.map f (AlgHom.id k A₀) x) =
      1 * Algebra.TensorProduct.map f (AlgHom.id k A₀) (baseDerivation R D x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | tmul r a => simp

omit [Algebra.FiniteType k H] in
/-- The restriction of a base-changed connection. -/
theorem isRestriction_of_square {B B₀ B' B₀' : Type u} [CommRing B] [Algebra k B] [CommRing B₀]
    [Algebra k B₀] [CommRing B'] [Algebra k B'] [CommRing B₀'] [Algebra k B₀']
    {ι : B₀ →ₐ[k] B} {ι' : B₀' →ₐ[k] B'} {φ₀ : B₀ →ₐ[k] B₀'} {φ : B →ₐ[k] B'}
    {P : AffineTorsor k H B} {P₀ : AffineTorsor k H B₀} {P' : AffineTorsor k H B'}
    {P₀' : AffineTorsor k H B₀'} (i : AffineTorsor.Hom ι P₀ P) (i' : AffineTorsor.Hom ι' P₀' P')
    (h₀ : AffineTorsor.Hom φ₀ P₀ P₀') (h : AffineTorsor.Hom φ P P')
    (comm : ∀ x, h.toAlgHom (i.toAlgHom x) = i'.toAlgHom (h₀.toAlgHom x))
    {D₀ : Derivation k B₀' B₀'} {D : Derivation k B' B'} {e : B} {e' : B'} (he' : φ e = e')
    (hD : ∀ y, D (ι' y) = e' * ι' (D₀ y)) {δ₀ : Derivation k P₀.A P₀.A} {δ : Derivation k P.A P.A}
    (hres : i.IsRestriction e δ₀ δ) {δ₀' : Derivation k P₀'.A P₀'.A}
    {δ' : Derivation k P'.A P'.A} (h₀' : ∀ y, δ₀' (algebraMap B₀' P₀'.A y) = algebraMap _ _ (D₀ y))
    (h' : ∀ y, δ' (algebraMap B' P'.A y) = algebraMap _ _ (D y))
    (hf₀ : h₀.IsRestriction 1 δ₀ δ₀') (hf : h.IsRestriction 1 δ δ') :
    i'.IsRestriction e' δ₀' δ' := fun z ↦ by
  induction z using h₀.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | mul y x =>
    have h₁ : δ' (i'.toAlgHom (h₀.toAlgHom x)) =
        algebraMap B' P'.A e' * i'.toAlgHom (h₀.toAlgHom (δ₀ x)) := by
      rw [← comm, hf, hres, map_one, one_mul, map_mul, h.map_algebraMap, he', comm]
    rw [map_mul, i'.map_algebraMap, δ'.leibniz, δ₀'.leibniz, h₁, h', hD, h₀', hf₀ x, map_one,
      one_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      map_mul, i'.map_algebraMap, i'.map_algebraMap]
    ring

/-- **Adjusted connections are carried along a map of families.** -/
theorem exists_baseChange (h : Hom (IsScalarTower.toAlgHom k R R') T T') :
    ∃ A' : AdjustedConnections F T' hb (h.mapFree ψ),
      A'.shift = (fun i ↦ algebraMap R R' (A.shift i)) ∧
      h.hom₀.IsRestriction 1 A.conn₀ A'.conn₀ ∧ h.hom₁.IsRestriction 1 A.conn₁ A'.conn₁ ∧
      h.homOverlap.IsRestriction 1 A.res₀ A'.res₀ ∧
      h.homOverlap.IsRestriction 1 A.res₁ A'.res₁ := by
  obtain ⟨δ₀, e₀, d₀, f₀⟩ := h.hom₀.exists_derivation A.conn₀ A.isConnection₀.isEquivariant
    A.isConnection₀.apply_algebraMap (baseDerivation R' F.D₀) (baseDerivation_map F.D₀ _)
  obtain ⟨δ₁, e₁, d₁, f₁⟩ := h.hom₁.exists_derivation A.conn₁ A.isConnection₁.isEquivariant
    A.isConnection₁.apply_algebraMap (baseDerivation R' F.D₁) (baseDerivation_map F.D₁ _)
  obtain ⟨ρ₀, u₀, v₀, w₀⟩ := h.homOverlap.exists_derivation A.res₀
    A.isConnection_res₀.isEquivariant A.isConnection_res₀.apply_algebraMap (baseDerivation R' F.D)
    (baseDerivation_map F.D _)
  obtain ⟨ρ₁, u₁, v₁, w₁⟩ := h.homOverlap.exists_derivation A.res₁
    A.isConnection_res₁.isEquivariant A.isConnection_res₁.apply_algebraMap (baseDerivation R' F.D)
    (baseDerivation_map F.D _)
  have key : ρ₀ = ρ₁ + T'.P.rowDerivation hb (h.mapFree ψ fun i ↦ algebraMap R R' (A.shift i)) := by
    refine h.homOverlap.derivation_ext (fun x ↦ ?_) fun y ↦ ?_
    · rw [w₀, Derivation.add_apply, w₁, Hom.mapFree_comp, ← AffineTorsor.Hom.apply_rowDerivation,
        map_one, one_mul, one_mul, A.res₀_eq, Derivation.add_apply, map_add]
    · rw [v₀, Derivation.add_apply, v₁]
      exact (add_eq_left.2 (AffineTorsor.formDerivation_algebraMap _ y)).symm
  refine ⟨{
    conn₀ := δ₀
    conn₁ := δ₁
    res₀ := ρ₀
    res₁ := ρ₁
    shift := fun i ↦ algebraMap R R' (A.shift i)
    isConnection₀ := ⟨e₀, d₀⟩
    isConnection₁ := ⟨e₁, d₁⟩
    isConnection_res₀ := ⟨u₀, v₀⟩
    isConnection_res₁ := ⟨u₁, v₁⟩
    isRestriction₀ := isRestriction_of_square T.ι₀ T'.ι₀ h.hom₀ h.homOverlap
      (fun x ↦ DFunLike.congr_fun h.comm₀ x) (by simp) (F.baseDerivation_res₀ R')
      A.isRestriction₀ d₀ v₀ f₀ w₀
    isRestriction₁ := isRestriction_of_square T.ι₁ T'.ι₁ h.hom₁ h.homOverlap
      (fun x ↦ DFunLike.congr_fun h.comm₁ x) (map_one _) (F.baseDerivation_res₁ R')
      A.isRestriction₁ d₁ v₁ f₁ w₁
    res₀_eq := key }, rfl, f₀, f₁, w₀, w₁⟩

end AdjustedConnections

end ClassicalLanglands.BunG.TwoChartTorsor

end
