import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.Coordinates
import Canon.Lemmas.FurtherProofs.SemistableCriterion.AdjointRows
import Canon.Lemmas.FurtherProofs.SemistableCriterion.RowDegree
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.CohomologyMap
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.Main
import Canon.Lemmas.SatakeTheory.Existence.Spinor.InvariantForm

/-!
# Serre duality for the adjoint bundle on two charts

The adjoint bundle of a torsor under a reductive group is its own dual, by an invariant form on the
Lie algebra. So it has as many sections as classes of the first cohomology with values in the
differentials.

## Main definitions

* `HopfAlgebra.AffineTorsor.rowBilinForm`: the bilinear form on an associated bundle.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.finrank_quotient_scaledCech`.
-/

noncomputable section

open AlgebraicSet CurveField Module TensorProduct
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact adjointComodule antipode)
open ClassicalLanglands.Picard (TwoChartCurve)
open SatakeTheory.CoarseFunctor.Lambda (IsInvariantForm)

universe u

attribute [local instance] AffineTorsor.rowsModule

namespace HopfAlgebra.AffineTorsor

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  {n : ℕ} {c : Fin n → Fin n → H} (P : AffineTorsor k H B)

/-- An invariant matrix as an invariant form. -/
theorem isInvariantForm_of_matrix {β : Matrix (Fin n) (Fin n) k}
    (hβ : Matrix.of c * β.map (algebraMap k H) * (Matrix.of c).transpose = β.map (algebraMap k H)) :
    IsInvariantForm c fun I : Fin 2 → Fin n ↦ β (I 0) (I 1) := fun J ↦ by
  have h := congrFun (congrFun hβ (J 0)) (J 1)
  rw [Matrix.map_apply] at h
  rw [← h, ← (finTwoArrowEquiv (Fin n)).symm.sum_comp, Fintype.sum_prod_type_right]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.map_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Fin.prod_univ_two, Algebra.smul_def]
  ring

/-- An invariant matrix of a representation as an invariant form on the contragredient one. -/
theorem isInvariantForm_antipode (hc : FDComod.IsComatrix (k := k) c)
    {β : Matrix (Fin n) (Fin n) k}
    (hβ : (Matrix.of c).transpose * β.map (algebraMap k H) * Matrix.of c = β.map (algebraMap k H)) :
    IsInvariantForm (fun i l ↦ antipode k (c l i)) fun I : Fin 2 → Fin n ↦ β (I 0) (I 1) := by
  let S := Matrix.of fun i l ↦ antipode k (c l i)
  have h1 : Matrix.of c * S.transpose = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply]
    exact hc.sum_mul_antipode i j
  have h2 : S * (Matrix.of c).transpose = 1 := by
    rw [← Matrix.transpose_one, ← h1, Matrix.transpose_mul, Matrix.transpose_transpose]
  refine isInvariantForm_of_matrix ?_
  change S * β.map (algebraMap k H) * S.transpose = _
  conv_lhs => rw [← hβ]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one, ← Matrix.mul_assoc, h2,
    Matrix.one_mul]

/-- The bilinear form on an associated bundle of an invariant form. -/
def rowBilinForm {β : (Fin 2 → Fin n) → k} (hβ : IsInvariantForm c β) :
    P.rows c →ₗ[B] Module.Dual B (P.rows c) :=
  (MultilinearMap.ofSubsingletonₗ B B (P.rows c) B (0 : Fin 1)).symm.toLinearMap ∘ₗ
    (P.rowForm hβ).curryLeft

theorem rowBilinForm_apply {β : (Fin 2 → Fin n) → k} (hβ : IsInvariantForm c β) (v w : P.rows c) :
    P.rowBilinForm hβ v w = P.rowForm hβ ![v, w] := by
  refine congrArg (P.rowForm hβ) (funext fun i ↦ ?_)
  fin_cases i <;> rfl

/-- The bilinear form of an invertible matrix is nondegenerate. -/
theorem injective_rowBilinForm (hc : FDComod.IsComatrix (k := k) c) {M : Matrix (Fin n) (Fin n) k}
    (hM : IsUnit M.det) (hβ : IsInvariantForm c fun I : Fin 2 → Fin n ↦ M (I 0) (I 1)) :
    Function.Injective (P.rowBilinForm hβ) := (injective_iff_map_eq_zero _).2 fun v hv ↦ by
  let u : Fin n → P := fun j ↦ ∑ i, M i j • (v : Fin n → P) i
  have h1 (w : Fin n → P) : ∑ j, u j * w j = 0 := by
    have hw : w ∈ Submodule.span P (P.rows c : Set (Fin n → P)) :=
      P.span_rows hc ▸ Submodule.mem_top
    induction hw using Submodule.span_induction with
    | mem w hw =>
      have h := congrArg (algebraMap B P) (LinearMap.congr_fun hv ⟨w, hw⟩)
      rw [rowBilinForm_apply, algebraMap_rowForm, LinearMap.zero_apply, map_zero,
        ← (finTwoArrowEquiv (Fin n)).symm.sum_comp, Fintype.sum_prod_type_right] at h
      rw [← h]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [u, Finset.sum_mul, Fin.prod_univ_two]
    | zero => simp
    | add x y _ _ hx hy => simp [mul_add, Finset.sum_add_distrib, hx, hy]
    | smul r x _ hx =>
      have h : ∑ j, u j * (r • x) j = r * ∑ j, u j * x j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _
      rw [h, hx, mul_zero]
  have h2 : u = 0 := funext fun j ↦ by simpa [Pi.single_apply] using h1 (Pi.single j 1)
  refine Subtype.ext (funext fun l ↦ ?_)
  have h3 : ∑ j, M⁻¹ j l • u j = (v : Fin n → P) l := by
    simp only [u, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    have h4 (i) : ∑ j, M⁻¹ j l * M i j = if i = l then 1 else 0 := by
      rw [← Matrix.one_apply, ← Matrix.mul_nonsing_inv M hM, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    simp [h4]
  rw [← h3, h2]
  simp

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG.TwoChartTorsor

section

variable {k H K F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field K] [Algebra k K]
  [Field F] [Algebra k F] [Algebra K F] [IsScalarTower k K F] {C : TwoChartCurve k}
  {T : TwoChartTorsor H C K} {ψ : K ⊗[k] C.A →ₐ[K] F} {n : ℕ} {c : Fin n → Fin n → H}
  [IsAlgClosed k] [IsAlgClosed K] [IsDedekindDomain (K ⊗[k] C.A₀)]
  [IsDedekindDomain (K ⊗[k] C.A₁)]

/-- The sections of a bundle are those of its lattices. -/
theorem finrank_ker_cechBase (hψ : TwoChartCurve.IsFunctionField ψ)
    (hc : FDComod.IsComatrix (k := k) c) :
    finrank K (LinearMap.ker (T.cechBase c 0)) = finrank K (H0 (T.lattice ψ c)) := by
  have := hψ.isCurveField
  obtain ⟨P, -, hP₀, hP₁⟩ := exists_poles (k := K) (ψ (C.coord K))
  have h0 : twist (T.lattice ψ c) ((0 : ℤ) • P) = T.lattice ψ c := funext fun x ↦ by
    simpa using twist_smul_eq (T.isLatticeFamily_lattice hψ hc) (D := 0) (x := x) rfl 1
  have hmem := h0 ▸ T.mem_H0_twist_iff hψ hc hP₀ hP₁ 0
  have hs (v) : v ∈ LinearMap.ker (T.cechBase c 0) ↔ v ∈ T.sections c 0 := by
    rw [LinearMap.mem_ker, LinearMap.mem_ker, cechBase_apply]
  let f : LinearMap.ker (T.cechBase c 0) →ₗ[K] H0 (T.lattice ψ c) :=
    { toFun := fun v ↦ ⟨T.toFibre₀ ψ c v.1.1, (hmem _).2 ⟨v.1, (hs _).1 v.2, rfl⟩⟩
      map_add' := fun v w ↦ Subtype.ext (map_add (T.toFibre₀ ψ c) _ _)
      map_smul' := fun r v ↦ Subtype.ext ((T.toFibre₀_smul ψ _ _).trans
        (congrArg (· • T.toFibre₀ ψ c v.1.1) (by
          exact (congrArg ψ ((C.res₀ K).commutes r)).trans (ψ.commutes r)))) }
  exact (LinearEquiv.ofBijective f ⟨fun v w h ↦ Subtype.ext (T.eq_of_toFibre₀_eq hψ hc
    ((hs _).1 v.2) ((hs _).1 w.2) (congrArg Subtype.val h)), fun v ↦ by
      obtain ⟨w, hw, h⟩ := (hmem _).1 v.2
      exact ⟨⟨w, (hs _).2 hw⟩, Subtype.ext h⟩⟩).finrank_eq

/-- The first cohomology of a bundle with differentials. -/
theorem finrank_quotient_range_scaledCech (hψ : TwoChartCurve.IsFunctionField ψ)
    (hc : FDComod.IsComatrix (k := k) c) {g : C.Aˣ} {D : Place K F →₀ ℤ}
    (h₀ : ∀ x, ψ (C.coord K) ∈ x.ring → D x = -ord x (ψ (overlapUnit C K g)))
    (h₁ : ∀ x, (ψ (C.coord K))⁻¹ ∈ x.ring → D x = 0) :
    finrank K (T.P.rows c ⧸ LinearMap.range (T.scaledCech c g)) =
      finrank K (H1 (twist (T.lattice ψ c) D)) := by
  have := hψ.isCurveField
  have hL := T.isLatticeFamily_lattice hψ hc
  let g' : T.P.rows c →ₗ[K] T.Fibre ψ c :=
    { toFun := T.toFibre ψ c
      map_add' := map_add _
      map_smul' := fun r v ↦ (T.toFibre_smul ψ _ v).trans
        (congrArg (· • T.toFibre ψ c v) (ψ.commutes r)) }
  have hg0 : ψ (overlapUnit C K g) ≠ 0 := ((overlapUnit C K g).isUnit.map ψ).ne_zero
  have e₁ {x} (hx : (ψ (C.coord K))⁻¹ ∈ x.ring) : twist (T.lattice ψ c) D x = T.lattice ψ c x := by
    simpa using twist_smul_eq hL (h₁ x hx) 1
  have e₀ {x} (hx : ψ (C.coord K) ∈ x.ring) (v) : v ∈ twist (T.lattice ψ c) D x ↔
      (ψ (overlapUnit C K g))⁻¹ • v ∈ T.lattice ψ c x := by
    simpa using mem_twist_iff_zpow_inv_smul_mem hL hg0 (h₀ x hx) 1 v
  have hgM (v : T.Fibre ψ c) : v ∈ Set.range g' ↔ ∀ x : Place K F, ψ (C.coord K) ∈ x.ring →
      (ψ (C.coord K))⁻¹ ∈ x.ring → v ∈ twist (T.lattice ψ c) D x :=
    (T.mem_range_toFibre_iff hψ hc v).trans (forall₃_congr fun x _ hx ↦ by rw [e₁ hx])
  have hD (a : T.P.rows c) : a ∈ LinearMap.range (T.scaledCech c g) ↔ ∃ v₀ v₁ : T.Fibre ψ c,
      (∀ x : Place K F, ψ (C.coord K) ∈ x.ring → v₀ ∈ twist (T.lattice ψ c) D x) ∧
      (∀ x : Place K F, (ψ (C.coord K))⁻¹ ∈ x.ring → v₁ ∈ twist (T.lattice ψ c) D x) ∧
      v₀ + v₁ = g' a := by
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨ψ (overlapUnit C K g) • T.toFibre₀ ψ c v.1, -T.toFibre₁ ψ c v.2, fun x hx ↦ ?_,
        fun x hx ↦ ?_, ?_⟩
      · rw [e₀ hx, inv_smul_smul₀ hg0]
        exact (T.mem_range_toFibre₀_iff hψ hc _).1 ⟨_, rfl⟩ x hx
      · rw [e₁ hx, neg_mem_iff]
        exact (T.mem_range_toFibre₁_iff hψ hc _).1 ⟨_, rfl⟩ x hx
      · change _ = T.toFibre ψ c _
        rw [scaledCech_apply, map_sub, toFibre_smul, sub_eq_add_neg]
        rfl
    · rintro ⟨v₀, v₁, h, h', hv⟩
      obtain ⟨p, hp⟩ := (T.mem_range_toFibre₀_iff hψ hc _).2 fun x hx ↦ (e₀ hx v₀).1 (h x hx)
      obtain ⟨q, rfl⟩ := (T.mem_range_toFibre₁_iff hψ hc v₁).2 fun x hx ↦ e₁ hx ▸ h' x hx
      refine ⟨(p, -q), T.toFibre_injective hψ hc ?_⟩
      refine Eq.trans ?_ hv
      rw [scaledCech_apply, map_sub, toFibre_smul, toFibre_mapRows₀, toFibre_mapRows₁, hp, map_neg,
        sub_neg_eq_add, smul_inv_smul₀ hg0]
  obtain ⟨e, -⟩ := SatakeTheory.CoarseFunctor.Lambda.exists_quotient_equiv_H1 (hL.twist D)
    hψ.transcendental g' hgM hD
  exact e.finrank_eq

/-- An invariant bilinear form is regular on the lattices. -/
theorem rowBilinForm_mem_ring (hψ : TwoChartCurve.IsFunctionField ψ)
    (hc : FDComod.IsComatrix (k := k) c) {β : (Fin 2 → Fin n) → k} (hβ : IsInvariantForm c β)
    {x : Place K F} {v w : T.Fibre ψ c} (hv : v ∈ T.lattice ψ c x) (hw : w ∈ T.lattice ψ c x) :
    (T.generic ψ).rowBilinForm hβ v w ∈ x.ring := by
  have hvw : ∀ i, ![v, w] i ∈ T.lattice ψ c x := Fin.forall_fin_two.2 ⟨hv, hw⟩
  refine ((T.generic ψ).rowBilinForm_apply hβ v w).symm ▸ ?_
  rcases x.ring.mem_or_inv_mem (ψ (C.coord K)) with hx | hx
  · exact SatakeTheory.CoarseFunctor.Lambda.rowForm_mem_formLattice (T.genericHom₀ ψ)
      (fun b ↦ (hψ.mem_range_iff₀ _).1 ⟨b, rfl⟩ x hx) hβ _ fun i ↦ T.lattice_eq₀ hx ▸ hvw i
  · exact SatakeTheory.CoarseFunctor.Lambda.rowForm_mem_formLattice (T.genericHom₁ ψ)
      (fun b ↦ (hψ.mem_range_iff₁ _).1 ⟨b, rfl⟩ x hx) hβ _ fun i ↦ T.lattice_eq₁ hψ hc hx ▸ hvw i

/-- **Serre duality on two charts for a self-dual bundle.** -/
theorem finrank_quotient_scaledCech_of_pairing [CharZero K] (hψ : TwoChartCurve.IsFunctionField ψ)
    (hc : FDComod.IsComatrix (k := k) c) (hdet : (Matrix.of c).det = 1)
    {M : Matrix (Fin n) (Fin n) k} (hM : IsUnit M.det)
    (hβ : IsInvariantForm c fun I : Fin 2 → Fin n ↦ M (I 0) (I 1)) {Y : C.CoordinateFields}
    (hY : Y.IsDual) : finrank K (T.P.rows c ⧸ LinearMap.range (T.scaledCech c Y.g)) =
      finrank K (LinearMap.ker (T.cechBase c 0)) := by
  have := hψ.isCurveField
  have := T.finiteDimensional_fibre ψ hc
  obtain ⟨ω, hω, h₀, h₁⟩ := hY.exists_form hψ
  rw [T.finrank_quotient_range_scaledCech hψ hc (D := formDivisor ω) h₀ h₁,
    T.finrank_ker_cechBase hψ hc]
  exact finrank_H1_twist_formDivisor (T.isLatticeFamily_lattice hψ hc) hω
    (B := ((T.generic ψ).rowBilinForm hβ : T.Fibre ψ c →ₗ[F] Dual F (T.Fibre ψ c)))
    ((T.generic ψ).injective_rowBilinForm hc hM hβ)
    (fun x v hv w hw ↦ rowBilinForm_mem_ring hψ hc hβ hv hw) (by
      rw [T.chi_lattice hψ hc hdet, T.finrank_fibre ψ hc])

end

variable {k H F : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Field F] [IsAlgClosed F]
  [Algebra k F] {C : TwoChartCurve k} {Q : TwoChartTorsor H C F} {n : ℕ} {d : Fin n → Fin n → H}
  {b : Basis (Fin n) k (PointDerivation k H)} {E : C.CoordinateFields}

/-- **Serre duality for the adjoint bundle.** -/
theorem finrank_quotient_scaledCech (hH : HopfAlgebra.IsReductive k H)
    (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) (hE : E.IsDual) :
    finrank F (Q.P.rows (fun i l ↦ antipode k (d l i)) ⧸
        LinearMap.range (Q.scaledCech (fun i l ↦ antipode k (d l i)) E.g)) =
      finrank F (LinearMap.ker (Q.cechBase (fun i l ↦ antipode k (d l i)) 0)) := by
  obtain ⟨φ₀, hφ₀, -⟩ := hE.exists₀
  obtain ⟨φ₁, hφ₁, -⟩ := hE.exists₁
  have := C.isDomain₀ (K := F)
  have := C.isDomain₁ (K := F)
  have := isDedekindDomain_tensor_of_etale (K := F) hφ₀
  have := isDedekindDomain_tensor_of_etale (K := F) hφ₁
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have := C.isDomain (K := F)
  obtain ⟨K, _, _, ψ, hψ⟩ : ∃ (K : Type u) (_ : Field K) (_ : Algebra F K)
      (ψ : F ⊗[k] C.A →ₐ[F] K), TwoChartCurve.IsFunctionField ψ :=
    ⟨FractionRing (F ⊗[k] C.A), inferInstance, inferInstance, IsScalarTower.toAlgHom _ _ _,
      IsFractionRing.injective _ _, fun z ↦ by
        obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := F ⊗[k] C.A) z
        exact ⟨a, b, rfl⟩⟩
  let _ : Algebra k K := .compHom K (algebraMap k F)
  have : IsScalarTower k F K := .of_algebraMap_eq fun _ ↦ rfl
  obtain rfl := SatakeTheory.CoarseFunctor.Lambda.coeff_adjointComodule_eq b hb
  have hd := FDComod.isComatrix_coeff (adjointComodule k H) b
  obtain ⟨β, -, hβ, h⟩ := SatakeTheory.exists_invariantForm hH b
  exact finrank_quotient_scaledCech_of_pairing hψ hd.transpose_antipode
    (hd.det_transpose_antipode (hH.det_coeff_adjointComodule b)) hβ
    (AffineTorsor.isInvariantForm_antipode hd h) hE

end ClassicalLanglands.BunG.TwoChartTorsor
