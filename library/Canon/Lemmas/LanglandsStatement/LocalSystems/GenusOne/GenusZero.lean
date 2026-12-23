/-
Bundles with connection on curves of genus zero.
-/
import Canon.Lemmas.AffineGroup.Torsor.LiftTrivialisation
import Canon.Lemmas.ClassicalLanglands.BunG.Assembly
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.AffineLines
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.JoinedSystems
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenusOne.AffineLines
import Canon.Lemmas.FurtherProofs.BasicBundle.GluedFamily

/-!
# Bundles with connection on curves of genus zero

A curve of genus zero is the union of two affine lines. Over an algebraically closed field every
torsor with connection on it is trivial, so any two are members of one family.

## Main definition

* `ClassicalLanglands.BunG.TwoChartTorsor.Connection.IsTrivial`: trivial torsors with connection.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.Connection.isTrivial_of_lines`
* `ClassicalLanglands.LocalSystemPoint.isJoined_of_finrank_eq_zero`
-/

noncomputable section

open TensorProduct Polynomial Module CategoryTheory AlgebraicGeometry
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open LanglandsStatement.ProjectiveLine

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}

/-- A trivialised torsor has a connection with horizontal trivialisation. -/
theorem exists_isConnectionOver_of_trivialisation (s : P.Trivialisation) (d : Derivation k B B) :
    ∃ δ : Derivation k P.A P.A, P.IsConnectionOver d δ ∧ ∀ x, δ (s.toAlgHom x) = 0 := by
  obtain ⟨δ, h₁, h₂, h₃⟩ := s.exists_derivation (0 : Derivation k H H)
    (LinearMap.ext fun x ↦ by simp) (d := (0 : Derivation k k k)) (fun b ↦ by simp) d (e := 1)
    (fun b ↦ by simp [Algebra.ofId_apply])
  exact ⟨δ, ⟨h₁, h₂⟩, fun x ↦ by simp [h₃]⟩

/-- Connections with horizontal trivialisation restrict to each other if the derivations of the
bases do. -/
theorem Hom.isRestriction_of_trivialisation {ψ : B →ₐ[k] B'} (f : Hom ψ P P')
    (s : P.Trivialisation) {d : Derivation k B B} {d' : Derivation k B' B'} {e : B'}
    (he : ∀ b, d' (ψ b) = e * ψ (d b)) {δ : Derivation k P.A P.A} {δ' : Derivation k P'.A P'.A}
    (hδ : P.IsConnectionOver d δ) (hδ' : P'.IsConnectionOver d' δ') (hs : ∀ x, δ (s.toAlgHom x) = 0)
    (hs' : ∀ x, δ' (f.toAlgHom (s.toAlgHom x)) = 0) : f.IsRestriction e δ δ' := fun a ↦ by
  induction a using s.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | mul b x =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, hs, hs', f.map_algebraMap,
      hδ'.apply_algebraMap, hδ.apply_algebraMap, he]
    simp only [smul_eq_mul, mul_zero, zero_add, map_mul, f.map_algebraMap]
    ring

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {C : TwoChartCurve k} {F : C.CoordinateFields}
  {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}

/-- A torsor with connection is trivial if it has horizontal trivialisations on both charts that
agree on the overlap. -/
def Connection.IsTrivial (D : T.Connection F) : Prop :=
  ∃ (s₀ : T.P₀.Trivialisation) (s₁ : T.P₁.Trivialisation), T.IsTransition s₀ s₁ 1 ∧
    (∀ x, D.conn₀ (s₀.toAlgHom x) = 0) ∧ ∀ x, D.conn₁ (s₁.toAlgHom x) = 0

variable (H F R) in
/-- There is a trivial torsor with connection. -/
theorem exists_isTrivial : ∃ (T : TwoChartTorsor H C R) (D : T.Connection F), D.IsTrivial := by
  obtain ⟨T, s₀, s₁, hT⟩ : ∃ (T : TwoChartTorsor H C R) (s₀ : T.P₀.Trivialisation)
      (s₁ : T.P₁.Trivialisation), T.IsTransition s₀ s₁ 1 := ⟨_, _, _, isTransition_glue 1⟩
  obtain ⟨δ₀, d₀, e₀⟩ := AffineTorsor.exists_isConnectionOver_of_trivialisation s₀
    (baseDerivation R F.D₀)
  obtain ⟨δ₁, d₁, e₁⟩ := AffineTorsor.exists_isConnectionOver_of_trivialisation s₁
    (baseDerivation R F.D₁)
  obtain ⟨δ, d, e⟩ := AffineTorsor.exists_isConnectionOver_of_trivialisation
    (T.ι₁.mapTrivialisation s₁) (baseDerivation R F.D)
  have h : T.ι₀.mapTrivialisation s₀ = T.ι₁.mapTrivialisation s₁ :=
    hT.trans (AffineTorsor.translateLeft_one _)
  exact ⟨T, ⟨δ₀, δ₁, δ, d₀, d₁, d,
    T.ι₀.isRestriction_of_trivialisation s₀ (F.baseDerivation_res₀ R) d₀ d e₀ fun x ↦
      (congrArg (fun s : T.P.Trivialisation ↦ δ (s.toAlgHom x)) h).trans (e x),
    T.ι₁.isRestriction_of_trivialisation s₁ (F.baseDerivation_res₁ R) d₁ d e₁ e⟩,
    s₀, s₁, hT, e₀, e₁⟩

/-- Trivial torsors with connection over different parameters are carried to each other. -/
theorem Connection.IsTrivial.exists_carries {D : T.Connection F} {D' : T'.Connection F}
    (h : D.IsTrivial) (h' : D'.IsTrivial) (f : R →ₐ[k] R') : ∃ φ : Hom f T T', φ.Carries D D' := by
  obtain ⟨s₀, s₁, hs, h₀, h₁⟩ := h
  obtain ⟨s₀', s₁', hs', h₀', h₁'⟩ := h'
  obtain ⟨φ, hφ₀, hφ₁⟩ := hs.exists_hom hs' f 1 1 (by simp)
  rw [AffineTorsor.translateLeft_one] at hφ₀ hφ₁
  exact ⟨φ, φ.hom₀.isRestriction_of_trivialisation s₀ (AdjustedConnections.baseDerivation_map _ _)
    D.isConnection₀ D'.isConnection₀ h₀ fun x ↦
      (congrArg (fun s : T'.P₀.Trivialisation ↦ D'.conn₀ (s.toAlgHom x)) hφ₀).trans (h₀' x),
    φ.hom₁.isRestriction_of_trivialisation s₁ (AdjustedConnections.baseDerivation_map _ _)
    D.isConnection₁ D'.isConnection₁ h₁ fun x ↦
      (congrArg (fun s : T'.P₁.Trivialisation ↦ D'.conn₁ (s.toAlgHom x)) hφ₁).trans (h₁' x)⟩

/-- Trivial torsors with connection are joined. -/
theorem Connection.IsTrivial.isJoined {D : T.Connection F} {D' : T'.Connection F}
    (h : D.IsTrivial) (h' : D'.IsTrivial) : D.IsJoined D' := by
  obtain ⟨T₀, D₀, h₀⟩ := exists_isTrivial H k F
  obtain ⟨φ, hφ⟩ := h₀.exists_carries h (Algebra.ofId k R)
  obtain ⟨φ', hφ'⟩ := h₀.exists_carries h' (Algebra.ofId k R')
  exact ⟨k, _, inferInstance, _, inferInstance, T₀, D₀, _, _, φ, φ', hφ, hφ'⟩

/-- **Over an algebraically closed field a torsor with connection on two affine lines is
trivial.** -/
theorem Connection.isTrivial_of_lines {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    [Algebra k K] [Algebra.FinitePresentation k H] {φ₀ : k[X] ≃ₐ[k] C.A₀} {φ₁ : k[X] ≃ₐ[k] C.A₁}
    (h : C.i₀ (φ₀ X) * C.i₁ (φ₁ X) = 1) (e₀ : F.D₀ (φ₀ X) = 1) (e₁ : F.D₁ (φ₁ X) = 1)
    {T : TwoChartTorsor H C K} (D : T.Connection F) : D.IsTrivial := by
  obtain ⟨V, i₀, i₁, hi, h₀, h₁⟩ := exists_horizontal h e₀ e₁ D
  have := V.isTorsor.finitePresentation
  have : Nontrivial V.A := V.injective_baseMap.nontrivial
  obtain ⟨v⟩ := Algebra.nonempty_algHom_of_finiteType K V.A
  obtain ⟨s, -⟩ := V.exists_hom_unit_of_section v
  exact ⟨i₀.mapTrivialisation s, i₁.mapTrivialisation s,
    (AffineTorsor.Hom.ext (AlgHom.ext fun x ↦ hi _)).trans (AffineTorsor.translateLeft_one _).symm,
    fun x ↦ h₀ _, fun x ↦ h₁ _⟩

end ClassicalLanglands.BunG.TwoChartTorsor

/-- **On a curve of genus zero any two bundles with connection are joined.** -/
theorem ClassicalLanglands.LocalSystemPoint.isJoined_of_finrank_eq_zero {k H : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)
    (hg : finrank k (C.toTwoChartCurve.A ⧸ (LinearMap.range C.toTwoChartCurve.i₀.toLinearMap ⊔
      LinearMap.range C.toTwoChartCurve.i₁.toLinearMap)) = 0)
    (σ σ' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) {F F' : Type u} [Field F]
    [IsAlgClosed F] (e : σ.toBunPoint.algebra ≃+* F) [Field F'] [IsAlgClosed F']
    (e' : σ'.toBunPoint.algebra ≃+* F') : σ.IsJoined σ' := by
  obtain ⟨D, φ₀, φ₁, h⟩ := C.exists_affineLines hg
  have het {A : Type u} [CommRing A] [Algebra k A] (φ : k[X] ≃ₐ[k] A) :
      φ.toAlgHom.toRingHom.Etale := .of_bijective φ.bijective
  obtain ⟨E, e₀, e₁⟩ := D.toTwoChartCurve.exists_coordinateFields _ _ (het φ₀) (het φ₁)
  have key (σ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) {F : Type u} [Field F]
      [IsAlgClosed F] (e : σ.toBunPoint.algebra ≃+* F) :
      ∃ (T : TwoChartTorsor H D.toTwoChartCurve σ.toBunPoint.algebra) (A : T.Connection E),
        σ.IsGivenBy A ∧ A.IsTrivial := by
    obtain ⟨T, A, hA⟩ := σ.exists_isGivenBy (C := D) (F := E)
    let := (e.toMulEquiv.isField (Field.toIsField F)).toField
    have : IsAlgClosed σ.toBunPoint.algebra := .of_ringEquiv F _ e.symm
    have : CharZero σ.toBunPoint.algebra :=
      charZero_of_injective_algebraMap (algebraMap k _).injective
    exact ⟨T, A, hA, TwoChartTorsor.Connection.isTrivial_of_lines h e₀ e₁ A⟩
  obtain ⟨T, A, hA, ht⟩ := key σ e
  obtain ⟨T', A', hA', ht'⟩ := key σ' e'
  exact hA.isJoined ⟨⟨_, het φ₀, e₀⟩, ⟨_, het φ₁, e₁⟩⟩ hA' (ht.isJoined ht')
