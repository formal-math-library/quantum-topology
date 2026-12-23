import Canon.Lemmas.ClassicalLanglands.CurveField.PlaceDerivation
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.KodairaSpencer
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.LieLattice
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PuncturedChart

/-!
# Kodaira–Spencer classes as deformations of bundles of Lie algebras

Let a derivation of the parameters of a family of torsors on a curve lift to both charts. The lifts
differ on the overlap by the Kodaira–Spencer class, a row of the adjoint bundle. They act on the
semisimple part of the adjoint bundle over the field of functions, keep its lattices at the points
of the charts, and differ there by the bracket with the class.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_derivation_functionField`: derivations of the
  parameters act on the functions of the curve.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_isDeformation`: the deformation of the bundle of
  Lie algebras.
-/

noncomputable section

open AlgebraicSet CurveField HopfAlgebra Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open LieAlgebra (IsCentralSplitting)
open SatakeTheory.CoarseFunctor (IsTorsorDerivation paramDerivation paramDerivation_map)

universe u

/-- Derivations of a torsor that differ by a row on the image of a torsor do so everywhere. -/
theorem SatakeTheory.CoarseFunctor.IsTorsorDerivation.eq_add_rowDerivation {k H B B' : Type u}
    [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing B] [Algebra k B]
    [CommRing B'] [Algebra k B'] {n : ℕ} {d : Fin n → Fin n → H}
    {b : Basis (Fin n) k (PointDerivation k H)}
    {hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j} {φ : B →ₐ[k] B'}
    {P : AffineTorsor k H B} {P' : AffineTorsor k H B'} {D : B' →ₗ[k] B'} {η₀ η₁ : P' →ₗ[k] P'}
    (h₀ : IsTorsorDerivation (AffineTorsor.Hom.id P') D η₀)
    (h₁ : IsTorsorDerivation (AffineTorsor.Hom.id P') D η₁) (g : AffineTorsor.Hom φ P P')
    {v : P.rows fun i l ↦ antipode k (d l i)} (h : ∀ a, η₀ (g.toAlgHom a) =
      η₁ (g.toAlgHom a) + g.toAlgHom (P.rowDerivation hb v a)) (a : P') :
    η₀ a = η₁ a + P'.rowDerivation hb (g.mapRows v) a := by
  have hid : ∀ a, (AffineTorsor.Hom.id P').toAlgHom a = a := fun _ ↦ rfl
  induction a using g.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | mul b a =>
    rw [h₀.leibniz, h₁.leibniz, Derivation.leibniz, h, h₀.apply_algebraMap, h₁.apply_algebraMap,
      hid, hid, smul_eq_mul, smul_eq_mul, g.apply_rowDerivation,
      show P'.rowDerivation hb _ (algebraMap _ _ b) = 0 from
        AffineTorsor.formDerivation_algebraMap _ b]
    ring

namespace HopfAlgebra.AffineTorsor

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing B] [Algebra k B] {m n : ℕ} {b : Basis (Fin m) k (PointDerivation k H)}
  {c : Fin n → Fin n → H}

/-- The vertical derivation of an adjoint row acts on the associated bundles. -/
theorem rowDerivation_apply_row (P : AffineTorsor k H B) (hb : ∀ j, adjointCoact k H (b j) =
    ∑ i, b i ⊗ₜ FDComod.coeff (adjointComodule k H) b i j) (hc : FDComod.IsComatrix (k := k) c)
    (a : P.rows (adjointCoeff b)) (v : P.rows c) (j : Fin n) :
    P.rowDerivation hb a ((v : Fin n → P) j) = (P.adjointAction b hc a v : Fin n → P) j := by
  refine (rowDerivation_apply hb a _).trans (Eq.trans ?_ (P.adjointAction_apply b hc a v j).symm)
  rw [(RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 v.2 j, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RightComodule.IsAlgebraCoaction.formPairing_tmul, RightComodule.formOfRow_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [mul_smul_comm, mul_comm]
  rfl

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H K F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field K] [Algebra k K]
  [Field F] [Algebra k F] [Algebra K F] [IsScalarTower k K F] {C : TwoChartCurve k}
  {T : TwoChartTorsor H C K} {ψ : K ⊗[k] C.A →ₐ[K] F}

/-- A derivation of the parameters extends to the field of functions and keeps its places. -/
theorem exists_derivation_functionField [IsAlgClosed k] [IsAlgClosed K]
    [IsDedekindDomain (K ⊗[k] C.A₀)] [IsDedekindDomain (K ⊗[k] C.A₁)]
    (hψ : TwoChartCurve.IsFunctionField ψ) (D : Derivation k K K) :
    ∃ δ : Derivation k F F, (∀ a, δ (ψ a) = ψ (paramDerivation D C.A a)) ∧
      ∀ x : Place K F, ∀ f ∈ x.ring, δ f ∈ x.ring := by
  let _ : Algebra (K ⊗[k] C.A) F := ψ.toRingHom.toAlgebra
  have : IsFractionRing (K ⊗[k] C.A) F := hψ.isFractionRing
  have : IsScalarTower k (K ⊗[k] C.A) F :=
    .of_algebraMap_eq fun r ↦ ((ψ.restrictScalars k).commutes r).symm
  let _ : Algebra (C.baseChange K).A F := ψ.toRingHom.toAlgebra
  have : IsScalarTower K (C.baseChange K).A F := .of_algebraMap_eq fun r ↦ (ψ.commutes r).symm
  have : IsFractionRing (C.baseChange K).A F := hψ.isFractionRing
  obtain ⟨δ, hδ⟩ := SatakeTheory.CoarseFunctor.exists_derivation_fractionRing (A := K ⊗[k] C.A)
    (K := F) (paramDerivation D C.A)
  refine ⟨δ, hδ, fun x f hf ↦ (C.baseChange K).derivation_mem_ring (δ := δ.restrictScalars ℤ)
    (d₀ := paramDerivation D C.A₀) (d₁ := paramDerivation D C.A₁) (fun a ↦ ?_) (fun a ↦ ?_) hf⟩
  · exact (hδ _).trans (congrArg ψ (paramDerivation_map D C.i₀ a))
  · exact (hδ _).trans (congrArg ψ (paramDerivation_map D C.i₁ a))

/-- A derivation of the torsor over the overlap extends to the generic torsor. -/
theorem exists_isTorsorDerivation_generic {D : Derivation k K K} {δ : Derivation k F F}
    (hδ : ∀ a, δ (ψ a) = ψ (paramDerivation D C.A a)) {ε : T.P →ₗ[k] T.P}
    (hε : IsTorsorDerivation (Hom.id T).homOverlap ((D : K →ₗ[k] K).rTensor C.A) ε) :
    ∃ η : T.generic ψ →ₗ[k] T.generic ψ,
      IsTorsorDerivation (AffineTorsor.Hom.id (T.generic ψ)) (δ : F →ₗ[k] F) η ∧
        ∀ a, η ((T.genericHom ψ).toAlgHom a) = (T.genericHom ψ).toAlgHom (ε a) :=
  IsTorsorDerivation.exists_extend (d := paramDerivation D C.A) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (T.genericHom ψ) hδ hε

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [IsAlgClosed K] [IsDedekindDomain (K ⊗[k] C.A₀)] [IsDedekindDomain (K ⊗[k] C.A₁)] {n : ℕ}
  {b : Basis (Fin n) k (PointDerivation k H)} {S : Type u} [LieRing S] [LieAlgebra k S]
  {p : (T.generic ψ).A →ₐ[F] F} {π : PointDerivation k H →ₗ⁅k⁆ S} {ι : S →ₗ[k] PointDerivation k H}
  {κ : Type*} [Fintype κ] {χ : κ → Dual k (PointDerivation k H)}

open Classical in
/-- **Kodaira–Spencer classes are deformations of bundles of Lie algebras.** -/
theorem exists_isDeformation (hπ : IsCentralSplitting π ι χ)
    (hψ : TwoChartCurve.IsFunctionField ψ) (hb : ∀ j, adjointCoact k H (b j) =
      ∑ i, b i ⊗ₜ FDComod.coeff (adjointComodule k H) b i j) {D : Derivation k K K}
    {v : T.P.rows (adjointCoeff b)} (h : (Hom.id T).IsKodairaSpencer hb D v) :
    ∃ (D' : Derivation ℤ F F) (δ : F ⊗[k] S →+ F ⊗[k] S)
      (δ' : Place K F → F ⊗[k] S →+ F ⊗[k] S), IsDeformation (T.lieLattice p b ι) D' δ δ'
        fun x ↦ if ψ (C.coord K) ∈ x.ring then 0
          else -(T.generic ψ).liePart p b π (T.toFibre ψ _ v) := by
  obtain ⟨δ₀, δ₁, ε₀, ε₁, h₀, h₁, g₀, g₁, e₀, e₁, e⟩ := h
  obtain ⟨δ, hδ, hδ'⟩ := exists_derivation_functionField hψ D
  obtain ⟨η₀, j₀, f₀⟩ := exists_isTorsorDerivation_generic hδ g₀
  obtain ⟨η₁, j₁, f₁⟩ := exists_isTorsorDerivation_generic hδ g₁
  have hc := (FDComod.isComatrix_coeff (adjointComodule k H) b).transpose_antipode
  let A {η : T.generic ψ →ₗ[k] T.generic ψ}
      (h : IsTorsorDerivation (AffineTorsor.Hom.id (T.generic ψ)) (δ : F →ₗ[k] F) η) :
      T.Fibre ψ (adjointCoeff b) →+ T.Fibre ψ (adjointCoeff b) := h.mapRows.toAddMonoidHom
  have hA {η : T.generic ψ →ₗ[k] T.generic ψ}
      (h : IsTorsorDerivation (AffineTorsor.Hom.id (T.generic ψ)) (δ : F →ₗ[k] F) η) (f : F)
      (v : T.Fibre ψ (adjointCoeff b)) : A h (f • v) = δ f • v + f • A h v :=
    (h.mapRows_smul f v).trans (add_comm _ _)
  have k₀ (w) : ∃ w', A j₀ (T.toFibre₀ ψ _ w) = T.toFibre₀ ψ _ w' :=
    ⟨h₀.mapRows w, Subtype.ext (funext fun j ↦
      (f₀ _).trans (congrArg (T.genericHom ψ).toAlgHom (e₀ _)))⟩
  have k₁ (w) : ∃ w', A j₁ (T.toFibre₁ ψ _ w) = T.toFibre₁ ψ _ w' :=
    ⟨h₁.mapRows w, Subtype.ext (funext fun j ↦
      (f₁ _).trans (congrArg (T.genericHom ψ).toAlgHom (e₁ _)))⟩
  let π' : T.Fibre ψ (adjointCoeff b) →ₗ[F] F ⊗[k] S := (T.generic ψ).liePart p b π
  have hπ' (v) : π' (T.lieFibre p b ι v) = v := (T.generic ψ).liePart_lieSection p b hπ v
  let E {η : T.generic ψ →ₗ[k] T.generic ψ}
      (h : IsTorsorDerivation (AffineTorsor.Hom.id (T.generic ψ)) (δ : F →ₗ[k] F) η) :
      F ⊗[k] S →+ F ⊗[k] S :=
    π'.toAddMonoidHom.comp ((A h).comp (T.lieFibre p b ι).toAddMonoidHom)
  have hE {η : T.generic ψ →ₗ[k] T.generic ψ}
      (h : IsTorsorDerivation (AffineTorsor.Hom.id (T.generic ψ)) (δ : F →ₗ[k] F) η) (f : F)
      (v : F ⊗[k] S) : E h (f • v) = δ f • v + f • E h v := by
    change π' (A h (T.lieFibre p b ι (f • v))) = δ f • v + f • π' (A h (T.lieFibre p b ι v))
    rw [map_smul, hA, map_add, map_smul, map_smul, hπ']
  have key (u : T.Fibre ψ (adjointCoeff b)) :
      A j₀ u - A j₁ u = adjointAction b T ψ hc (T.toFibre ψ _ v) u := by
    refine sub_eq_iff_eq_add'.2 (Subtype.ext (funext fun j ↦ ?_))
    refine (j₀.eq_add_rowDerivation j₁ (T.genericHom ψ) (hb := hb) (v := v) (fun a ↦ ?_) _).trans
      (congrArg _ ((T.generic ψ).rowDerivation_apply_row hb hc _ u j))
    rw [f₀, f₁, ← map_add]
    exact congrArg _ (e a)
  refine ⟨δ.restrictScalars ℤ, E j₀, fun x ↦ if ψ (C.coord K) ∈ x.ring then E j₀ else E j₁, hδ',
    hE j₀, fun x ↦ ?_, fun x w hw ↦ ?_, fun x w ↦ ?_⟩
  · split_ifs
    exacts [hE j₀, hE j₁]
  · rw [mem_lieLattice] at hw
    split_ifs with hx
    · refine liePart_mem_lieLattice hπ ?_
      rw [T.lattice_eq₀ hx] at hw ⊢
      exact derivation_mem_generatedLattice (hA j₀) k₀ (hδ' x) hw
    · refine liePart_mem_lieLattice hπ ?_
      rw [T.lattice_eq₁ hψ hc ((x.ring.mem_or_inv_mem _).resolve_left hx)] at hw ⊢
      exact derivation_mem_generatedLattice (hA j₁) k₁ (hδ' x) hw
  · split_ifs with hx
    · rw [zero_lie, sub_self]
    · change _ = π' (A j₀ (T.lieFibre p b ι w)) - π' (A j₁ (T.lieFibre p b ι w))
      rw [← map_sub, key, neg_lie]
      exact ((T.generic ψ).liePart_adjointAction p b (π := π) _ _).trans
        (congrArg (fun t ↦ -⁅_, t⁆) (hπ' w)) |>.symm

end ClassicalLanglands.BunG.TwoChartTorsor
