/-
Local systems whose adjoint bundle has no sections have no horizontal sections.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.ConstantSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.BoxRows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.Main
import Canon.Lemmas.SatakeTheory.Existence.Spinor.InvariantForm

/-!
# Local systems without horizontal sections

The coadjoint representation of a reductive group is isomorphic to the adjoint one.  So if the
adjoint bundle of a local system has no sections, the coadjoint bundle has none, and in particular
no horizontal ones.

## Main results

* `FDComod.exists_basis_dual`: representations with an invariant form are self-dual.
* `SatakeTheory.CoarseFunctor.Presentation.Restriction.eq_zero_of_ker_cechBase`: sections on the curve
  and on two charts.
* `ClassicalLanglands.LocalSystemPoint.horizontalSections_eq_bot`.
-/

universe u v

open AlgebraicGeometry CategoryTheory ClassicalLanglands HopfAlgebra SatakeTheory.CoarseFunctor
open AlgebraicGeometry.DetCohomology (box box_mono)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open LanglandsSpectral (bijective_bundleRows bundleRows bundleRows_map)

/-- **Representations with a nondegenerate invariant form are self-dual**: the matrices of the
representation and of its dual are equal in suitable bases. -/
theorem FDComod.exists_basis_dual {k : Type u} {H : Type v} [Field k] [CommRing H] [HopfAlgebra k H]
    (M : FDComod k H) {n : ℕ} (b : Module.Basis (Fin n) k M) {β : Matrix (Fin n) (Fin n) k}
    (hβ : IsUnit β.det)
    (h : (Matrix.of (coeff M b)).transpose * β.map (algebraMap k H) * Matrix.of (coeff M b) =
      β.map (algebraMap k H)) :
    ∃ e : Module.Basis (Fin n) k M.dual, coeff M.dual e = coeff M b := by
  let S : Matrix (Fin n) (Fin n) H := Matrix.of fun i l ↦ antipode k (coeff M b l i)
  have h1 : S * β.map (algebraMap k H) = β.map (algebraMap k H) * Matrix.of (coeff M b) := by
    have h2 : S * (Matrix.of (coeff M b)).transpose = 1 := by
      ext i j
      simpa [S, Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm] using
        (isComatrix_coeff M b).sum_mul_antipode j i
    conv_lhs => rw [← h]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  let e : Module.Basis (Fin n) k (Module.Dual k M) :=
    b.dualBasis.map (LinearEquiv.ofIsUnitDet (f := Matrix.toLin b.dualBasis b.dualBasis β)
      (v := b.dualBasis) (v' := b.dualBasis) (by rwa [LinearMap.toMatrix_toLin]))
  have he (j : Fin n) : e j = ∑ i, β i j • b.coord i :=
    (Matrix.toLin_self b.dualBasis b.dualBasis β j).trans (by simp)
  refine ⟨e, coeff_eq_of_coact (M := M.dual) (b := e) fun j ↦ ?_⟩
  change dualCoact M (e j) = ∑ i, e i ⊗ₜ coeff M b i j
  simp only [he, map_sum, map_smul, dualCoact_coord, TensorProduct.sum_tmul, Finset.smul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have h2 := congrFun (congrFun h1 l) j
  simp only [S, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply] at h2
  simp only [TensorProduct.smul_tmul, ← TensorProduct.tmul_smul, ← TensorProduct.tmul_sum,
    Algebra.smul_def]
  rw [← h2]
  simp only [mul_comm]

attribute [local instance] AffineTorsor.rowsModule

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Rows which agree on the overlap form a section. -/
private theorem mem_ker_cechBase {R : Type u} [CommRing R] [Algebra k R] {C : TwoChartCurve k}
    {T : TwoChartTorsor H C R} {n : ℕ} {c : Fin n → Fin n → H} {v₀ : T.P₀.rows c} {v₁ : T.P₁.rows c}
    (h : T.ι₀.mapRows v₀ = T.ι₁.mapRows v₁) : (v₀, v₁) ∈ LinearMap.ker (T.cechBase c 0) := by
  rw [LinearMap.mem_ker, TwoChartTorsor.cechBase_apply]
  simp [TwoChartTorsor.cech, h]

variable [IsAlgClosed k] [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}

/-- An associated bundle has **no sections** if that of the family on two charts has none. -/
theorem SatakeTheory.CoarseFunctor.Presentation.Restriction.eq_zero_of_ker_cechBase
    {a : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (B : Restriction C a)
    {V : FDComod.{u, u} k H} {n : ℕ} (e : Module.Basis (Fin n) k V)
    (h : LinearMap.ker (B.family.cechBase (fun i l ↦ antipode k (FDComod.coeff V e l i)) 0) = ⊥)
    (s : Γ(a.torsor.associatedBundle V, ⊤)) : s = 0 := by
  let E := a.torsor.associatedBundle V
  let S := (Spec (.of a.algebra)).asOver (Spec (.of k))
  let r (U : X.left.Opens) : Γ(E, box X.hom S U ⊤) := E.presheaf.map (homOfLE le_top).op s
  have hr {U V : X.left.Opens} (hV : V ≤ U) :
      E.presheaf.map (homOfLE (box_mono hV le_rfl)).op (r U) = r V :=
    (ConcreteCategory.congr_hom (E.presheaf.map_comp (homOfLE le_top).op
      (homOfLE (box_mono hV le_rfl)).op) s).symm
  have q₀ := B.isRealisation.isBaseChange₀
  have q₁ := B.isRealisation.isBaseChange₁
  have h₀ := Bundles.chart₀_mem_box (C := C) a.algebra
  have h₁ := Bundles.chart₁_mem_box (C := C) a.algebra
  have h1 : (bundleRows q₀ h₀ e (r C.U₀), bundleRows q₁ h₁ e (r C.U₁)) = 0 := by
    refine h.le (mem_ker_cechBase ?_)
    have h2 := bundleRows_map q₀ h₀ e (B.family.ι₀.isBaseChange.comp q₀)
      (Bundles.overlap_mem_box _) B.family.ι₀ rfl (box_mono inf_le_left le_rfl) (r C.U₀)
    have h3 := bundleRows_map q₁ h₁ e (B.family.ι₀.isBaseChange.comp q₀)
      (Bundles.overlap_mem_box _) B.family.ι₁ B.isRealisation.comm.symm
      (box_mono inf_le_right le_rfl) (r C.U₁)
    exact h2.symm.trans ((congrArg _ ((hr inf_le_left).trans (hr inf_le_right).symm)).trans h3)
  have hj := C.isOpenPair_chart a.algebra
  have h2 : r C.U₀ = 0 := (bijective_bundleRows q₀ h₀ e hj.left
    (Bundles.box_le_opensRange_prodChart (A := C.toTwoChartCurve.A₀) (ι := C.ι₀) a.algebra hj.left
      C.isAffineOpen₀.range_fromSpec.ge)).1 ((congrArg Prod.fst h1).trans (map_zero _).symm)
  have h3 : r C.U₁ = 0 := (bijective_bundleRows q₁ h₁ e hj.right
    (Bundles.box_le_opensRange_prodChart (A := C.toTwoChartCurve.A₁) (ι := C.ι₁) a.algebra hj.right
      C.isAffineOpen₁.range_fromSpec.ge)).1 ((congrArg Prod.snd h1).trans (map_zero _).symm)
  refine TopCat.Sheaf.eq_of_locally_eq₂ ⟨E.presheaf, E.isSheaf⟩
    (homOfLE (le_top : box X.hom S C.U₀ ⊤ ≤ ⊤)) (homOfLE (le_top : box X.hom S C.U₁ ⊤ ≤ ⊤))
    (fun x _ ↦ ?_) s 0 (h2.trans (map_zero _).symm) (h3.trans (map_zero _).symm)
  have hx : Limits.pullback.fst X.hom S.hom x ∈ C.U₀ ⊔ C.U₁ := C.sup_eq_top.ge trivial
  exact hx.imp (⟨·, trivial⟩) (⟨·, trivial⟩)

/-- The coadjoint bundle of a local system has **no horizontal sections** if the adjoint bundle has
no sections. -/
theorem ClassicalLanglands.LocalSystemPoint.horizontalSections_eq_bot [CharZero k]
    [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} {n : ℕ} {d : Fin n → Fin n → H}
    {b : Module.Basis (Fin n) k (PointDerivation k H)}
    (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) (hH : IsReductive k H)
    (B : Presentation.Restriction C A.toBunPoint)
    (h : LinearMap.ker (B.family.cechBase (fun i l ↦ antipode k (d l i)) 0) = ⊥) :
    A.horizontalSections (coadjointComodule k H) = ⊥ := by
  obtain rfl := Lambda.coeff_adjointComodule_eq b hb
  obtain ⟨β, -, hβ, hd⟩ := SatakeTheory.exists_invariantForm hH b
  obtain ⟨e, he⟩ := (adjointComodule k H).exists_basis_dual b hβ hd
  rw [← he] at h
  exact (Submodule.eq_bot_iff _).2 fun s _ ↦ B.eq_zero_of_ker_cechBase e h s
