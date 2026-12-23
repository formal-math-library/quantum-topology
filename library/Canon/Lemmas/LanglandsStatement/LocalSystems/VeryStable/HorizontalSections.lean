/-
Horizontal subspaces of an associated bundle and its sections.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.HorizontalSubspace
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.RowLifts
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.VersalSections

/-!
# Sections in horizontal subspaces of an associated bundle

Let a torsor on a two-chart curve of genus at least two have a connection. A subspace of the generic
fibre of an associated bundle that is stable under the connection contains a global section with
values in the differentials, which is not zero.

## Main result

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_scaledCech_eq_zero_of_connection`.
-/

noncomputable section

open CurveField HopfAlgebra Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (rowsDerivative)
open LanglandsStatement.ProjectiveLine (baseDerivation baseDerivation_tmul)

universe u

attribute [local instance] AffineTorsor.rowsModule

/-- The Leibniz rule for the derivatives of rows. -/
theorem HopfAlgebra.AffineTorsor.IsConnectionOver.rowsDerivative_smul {k H B : Type u} [Field k]
    [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B] {T : AffineTorsor k H B}
    {δ : Derivation k B B} {D : Derivation k T.A T.A} (hD : T.IsConnectionOver δ D) {n : ℕ}
    {c : Fin n → Fin n → H} (f : B) (v : T.rows c) : rowsDerivative D hD.isEquivariant (f • v) =
      δ f • v + f • rowsDerivative D hD.isEquivariant v :=
  Subtype.ext (funext fun i ↦ by
    change D (f • (v : Fin n → T.A) i) = δ f • (v : Fin n → T.A) i + f • D ((v : Fin n → T.A) i)
    rw [Algebra.smul_def, D.leibniz, hD.apply_algebraMap, smul_eq_mul, smul_eq_mul, add_comm,
      mul_comm, Algebra.smul_def, Algebra.smul_def])

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H K F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field K] [Algebra k K]
  [Field F] [Algebra k F] [Algebra K F] [IsScalarTower k K F] {C : TwoChartCurve k}
  {E : C.CoordinateFields} {n : ℕ} {ψ : K ⊗[k] C.A →ₐ[K] F} {T : TwoChartTorsor H C K}
  {A : T.Connection E} {c : Fin n → Fin n → H} {δ : Derivation k F F}
  {D : Derivation k (T.generic ψ).A (T.generic ψ).A}

section Form

variable (hD : (T.generic ψ).IsConnectionOver δ D) (h : (T.genericHom ψ).IsRestriction 1 A.conn D)

include hD h

/-- A connection on the generic torsor is over the field of the overlap. -/
theorem derivation_apply_eq (b : K ⊗[k] C.A) : δ (ψ b) = ψ (baseDerivation K E.D b) := by
  have := (T.generic ψ).isTorsor.faithfullyFlat
  refine FaithfulSMul.algebraMap_injective F (T.generic ψ).A ?_
  have h1 := h (algebraMap _ _ b)
  rw [A.isConnection.apply_algebraMap, map_one, one_mul, (T.genericHom ψ).map_algebraMap,
    (T.genericHom ψ).map_algebraMap, hD.apply_algebraMap] at h1
  exact h1

/-- The derivative of a function is its differential divided by the one dual to the fields. -/
theorem kaehlerDifferential_eq_smul (hψ : TwoChartCurve.IsFunctionField ψ) {ω : Ω[F⁄K]}
    (hω : ∀ b, KaehlerDifferential.D K F (ψ b) = ψ (baseDerivation K E.D b) • ω) (f : F) :
    KaehlerDifferential.D K F f = δ f • ω := by
  obtain ⟨a, b, hf⟩ := hψ.exists_eq_div f
  obtain h0 | h0 := eq_or_ne (ψ b) 0
  · simp [hf, h0]
  have h1 : f * ψ b = ψ a := by rw [hf, div_mul_cancel₀ _ h0]
  have h2 (b) : KaehlerDifferential.D K F (ψ b) = δ (ψ b) • ω := by
    rw [hω, derivation_apply_eq hD h]
  have h3 := h2 a
  rw [← h1, Derivation.leibniz, Derivation.leibniz, h2, add_smul, smul_assoc, smul_assoc] at h3
  exact smul_right_injective _ h0 (add_left_cancel h3)

variable [IsAlgClosed k] [IsAlgClosed K] [CharZero K] [IsDedekindDomain (K ⊗[k] C.A₀)]
  [IsDedekindDomain (K ⊗[k] C.A₁)] [IsCurveField K F]

/-- A connection keeps the lattices up to the order of the differential dual to the fields. -/
theorem exists_smul_rowsDerivative_mem (hψ : TwoChartCurve.IsFunctionField ψ) (hE : E.IsDual)
    (hc : FDComod.IsComatrix (k := k) c) {ω : Ω[F⁄K]}
    (hω : ∀ b, KaehlerDifferential.D K F (ψ b) = ψ (baseDerivation K E.D b) • ω)
    (x : AlgebraicSet.Place K F) : ∃ f : F, f ≠ 0 ∧ ord x f = formOrder x ω ∧
      ∀ v ∈ T.lattice ψ c x, f • (rowsDerivative D hD.isEquivariant v : T.Fibre ψ c) ∈
        T.lattice ψ c x := by
  obtain ⟨hω0, h₀, h₁⟩ := hE.formOrder_eq hψ hω
  let D' : T.Fibre ψ c →+ T.Fibre ψ c := (rowsDerivative D hD.isEquivariant).toAddMonoidHom
  have h2 {f : F} (hf : ord x f = formOrder x ω) (g : F) (hg : g ∈ x.ring) : f * δ g ∈ x.ring := by
    have h3 := D_mem_regularForms hg
    rw [kaehlerDifferential_eq_smul hD h hψ hω, smul_mem_regularForms_iff x hω0] at h3
    have h4 := mul_mem_ordGE (Or.inr hf.ge : f ∈ ordGE x (formOrder x ω)) h3
    rwa [add_neg_cancel, ordGE_zero] at h4
  have h3 (f g : F) (v : T.Fibre ψ c) :
      (f • D') (g • v) = (f * δ g) • v + g • (f • D') v := by
    have h4 : D' (g • v) = δ g • v + g • D' v := hD.rowsDerivative_smul g v
    change f • D' (g • v) = _ + g • f • D' v
    rw [h4, smul_add, smul_smul, smul_comm f g]
  rcases x.ring.mem_or_inv_mem (ψ (C.coord K)) with hx | hx
  · have hu : ψ (overlapUnit C K E.g) ≠ 0 := ((overlapUnit C K E.g).isUnit.map ψ).ne_zero
    have hf : ord x (ψ (overlapUnit C K E.g))⁻¹ = formOrder x ω := by
      rw [ord_inv, h₀ x hx]
      rfl
    refine ⟨_, inv_ne_zero hu, hf, fun v hv ↦ ?_⟩
    rw [T.lattice_eq₀ hx] at hv ⊢
    refine derivation_mem_generatedLattice (η := (ψ (overlapUnit C K E.g))⁻¹ • D')
      (h3 _) (fun w ↦ ⟨rowsDerivative A.conn₀ A.isConnection₀.isEquivariant w, ?_⟩) (h2 hf) hv
    have h4 : (T.genericHom₀ ψ).IsRestriction (ψ (overlapUnit C K E.g)) A.conn₀ D := fun a ↦ by
      refine (h (T.ι₀.toAlgHom a)).trans ?_
      rw [map_one, one_mul, A.isRestriction₀, map_mul, (T.genericHom ψ).map_algebraMap]
      rfl
    exact (congrArg ((ψ (overlapUnit C K E.g))⁻¹ • ·)
      (AffineTorsor.Hom.mapRows_rowsDerivative _ _ hD.isEquivariant h4 w)).trans
        (inv_smul_smul₀ hu _)
  · have hf : ord x 1 = formOrder x ω := by rw [ord_one, h₁ x hx]
    refine ⟨1, one_ne_zero, hf, fun v hv ↦ ?_⟩
    rw [T.lattice_eq₁ hψ hc hx] at hv ⊢
    refine derivation_mem_generatedLattice (η := (1 : F) • D') (h3 _)
      (fun w ↦ ⟨rowsDerivative A.conn₁ A.isConnection₁.isEquivariant w, ?_⟩) (h2 hf) hv
    have h4 : (T.genericHom₁ ψ).IsRestriction 1 A.conn₁ D := fun a ↦ by
      refine (h (T.ι₁.toAlgHom a)).trans ?_
      rw [map_one, one_mul, A.isRestriction₁, map_one, one_mul, one_mul]
      rfl
    exact (one_smul F _).trans
      ((AffineTorsor.Hom.mapRows_rowsDerivative _ _ hD.isEquivariant h4 w).trans (one_smul F _))

end Form

variable [IsAlgClosed k] [CharZero k] [IsAlgClosed K]

/-- **A subspace of the generic fibre of an associated bundle that is stable under a connection has
global sections** with values in the differentials, in genus at least two. -/
theorem exists_scaledCech_eq_zero_of_connection (hψ : TwoChartCurve.IsFunctionField ψ)
    (hg : 2 ≤ finrank k
      (C.A ⧸ (LinearMap.range C.i₀.toLinearMap ⊔ LinearMap.range C.i₁.toLinearMap)))
    (hE : E.IsDual) (hc : FDComod.IsComatrix (k := k) c)
    (hD : (T.generic ψ).IsConnectionOver δ D)
    (h : (T.genericHom ψ).IsRestriction 1 A.conn D) {N : Submodule F ((T.generic ψ).rows c)}
    (hN : N ≠ ⊥) (hDN : ∀ v ∈ N, rowsDerivative D hD.isEquivariant v ∈ N) :
    ∃ v, v ≠ 0 ∧ T.scaledCech c E.g v = 0 ∧ (T.genericHom₁ ψ).mapRows v.2 ∈ N := by
  have := C.isDomain₀ (K := K)
  have := C.isDomain₁ (K := K)
  have := C.isDedekindDomain₀ K
  have := C.isDedekindDomain₁ K
  have := hψ.isCurveField
  have := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := T.finiteDimensional_fibre ψ hc
  obtain ⟨a, -, hω⟩ := hE.exists_forall_D_eq (ψ := ψ)
  set ω := KaehlerDifferential.D K F (ψ (1 ⊗ₜ C.i₁ a))
  obtain ⟨hω0, h₀, h₁⟩ := hE.formOrder_eq hψ hω
  have hg' : 2 ≤ genus K F := hg.trans_eq hψ.genus_eq.symm
  have hδ (r : K) : δ (algebraMap K F r) = 0 := by
    have h2 := derivation_apply_eq hD h (r ⊗ₜ[k] (1 : C.A))
    rw [baseDerivation_tmul, Derivation.map_one_eq_zero, tmul_zero, map_zero] at h2
    exact (congrArg δ (ψ.commutes r)).symm.trans h2
  let δ' : Derivation K F F := .mk'
    { toFun := δ
      map_add' := map_add δ
      map_smul' := fun r f ↦ by simp [Algebra.smul_def, hδ] } δ.leibniz
  let D' : T.Fibre ψ c →+ T.Fibre ψ c := (rowsDerivative D hD.isEquivariant).toAddMonoidHom
  obtain ⟨φ, hφN, hφ0, hφ⟩ := exists_mem_of_connection (V := T.Fibre ψ c) (N := N) hg'
    (T.isLatticeFamily_lattice hψ hc) hω0 (δ := δ') (kaehlerDifferential_eq_smul hD h hψ hω)
    (D := D') hD.rowsDerivative_smul (exists_smul_rowsDerivative_mem hD h hψ hE hc hω) hN hDN
  have hmem {x : AlgebraicSet.Place K F} {g : F} (hg : g ∈ ordGE x (formOrder x ω)) :
      g • φ ∈ T.lattice ψ c x := by
    obtain ⟨f, hf0, hf, hfω⟩ := hφ x
    rw [smul_mem_regularForms_iff x hω0] at hfω
    have h2 := mul_mem_ordGE hg hfω
    rw [add_neg_cancel, ordGE_zero] at h2
    have h3 := (T.isLatticeFamily_lattice hψ hc).smul_mem h2 hf
    rwa [smul_smul, inv_mul_cancel_right₀ hf0] at h3
  have hu : ψ (overlapUnit C K E.g) ≠ 0 := ((overlapUnit C K E.g).isUnit.map ψ).ne_zero
  obtain ⟨v₀, hv₀⟩ := (T.mem_range_toFibre₀_iff hψ hc ((ψ (overlapUnit C K E.g))⁻¹ • φ)).2
    fun x hx ↦ hmem (.inr (by rw [ord_inv, h₀ x hx]; rfl))
  obtain ⟨v₁, rfl⟩ := (T.mem_range_toFibre₁_iff hψ hc φ).2 fun x hx ↦ by
    rw [← one_smul F φ]
    exact hmem (.inr (by rw [ord_one, h₁ x hx]))
  refine ⟨(v₀, v₁), fun h0 ↦ hφ0 ?_, T.toFibre_injective hψ hc ?_, hφN⟩
  · exact (congrArg (T.toFibre₁ ψ c) (Prod.ext_iff.1 h0).2).trans (map_zero _)
  · rw [scaledCech_apply, map_sub, map_zero, toFibre_smul, toFibre_mapRows₀, toFibre_mapRows₁, hv₀,
      smul_inv_smul₀ hu, sub_self]

end ClassicalLanglands.BunG.TwoChartTorsor
