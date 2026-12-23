import Canon.Lemmas.LanglandsSpectral.LS.Nilp.CoadjointRestriction
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.AdjointDuality
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.VersalSections
import Canon.Lemmas.SatakeTheory.VacuumChart.LiftingSubmersive
import Canon.Lemmas.SatakeTheory.VacuumChart.SplitFamily

/-!
# Families induced from a subgroup on a curve of genus one

On a curve of genus one the adjoint bundle of a torsor has as many classes in the first cohomology
as sections.  Let a family of torsors of a reductive group be induced from a submersive family of a
reductive subgroup.  Where the adjoint bundle has no more sections than the centre of the Lie
algebra of the subgroup, the classes of the subgroup are all classes.  So the family is submersive
there.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.finrank_sub_finrank_cechBase`: the Riemann-Roch formula
  for bundles of determinant one.
* `ClassicalLanglands.BunG.exists_row_of_reduction`: sections of the adjoint bundle of a reduction.
* `ClassicalLanglands.BunG.TwoChartTorsor.isSubmersiveAt_of_familyAlong`
-/

noncomputable section

open AlgebraicSet CurveField Module TensorProduct
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact adjointComodule antipode IsReductive)
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (FamilyAlong HomAlong)
open RightComodule RightComodule.IsAlgebraCoaction
open SatakeTheory.CoarseFunctor

universe u

/-- A linear map with a section is injective modulo subspaces if their codimensions allow it. -/
theorem Submodule.sub_mem_of_finrank_le {F W V : Type*} [Field F] [AddCommGroup W] [Module F W]
    [AddCommGroup V] [Module F V] {q : W →ₗ[F] V} {Z : Submodule F W} {Z' : Submodule F V}
    (hq : Z ≤ Z'.comap q) {s : V → W} (hs : ∀ v, q (s v) = v) [Module.Finite F (W ⧸ Z)]
    (h : finrank F (W ⧸ Z) ≤ finrank F (V ⧸ Z')) (w : W) : w - s (q w) ∈ Z := by
  have hsurj : Function.Surjective (Z.mapQ Z' q hq) := fun v ↦ by
    obtain ⟨v, rfl⟩ := Z'.mkQ_surjective v
    exact ⟨Z.mkQ (s v), congrArg Z'.mkQ (hs v)⟩
  have := Module.Finite.of_surjective _ hsurj
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (h.antisymm (LinearMap.finrank_le_finrank_of_surjective hsurj))).2 hsurj
  refine (Submodule.Quotient.mk_eq_zero Z).1 (hinj ?_)
  rw [map_zero]
  refine (Submodule.Quotient.mk_eq_zero Z').2 ?_
  rw [map_sub, hs, sub_self]
  exact zero_mem _

namespace ClassicalLanglands.BunG

section Rows

variable {k H M B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing M]
  [HopfAlgebra k M] {π : H →ₐc[k] M} {n m : ℕ} [CommRing B] [Algebra k B] {P : AffineTorsor k H B}
  {Q : AffineTorsor k M B} [CommRing B'] [Algebra k B'] {P' : AffineTorsor k H B'}
  {Q' : AffineTorsor k M B'} {μ : M →ₗ[k] k} (hμ : IsNormalizedIntegral μ) {c : Fin n → Fin n → H}
  {c' : Fin m → Fin m → M} (hc' : FDComod.IsComatrix (k := k) c') (N : Fin m → Fin n → k)

/-- A section of an associated bundle, carried to a reduction, changed by a matrix and averaged. -/
def reductionRow (r : HomAlong π (AlgHom.id k B) P Q) : P.rows c →ₗ[B] Q.rows c' :=
  Q.rowAverage hμ hc' ∘ₗ (LinearMap.pi fun j ↦ ∑ l, N j l • LinearMap.proj l) ∘ₗ
    (Q.rows fun i j ↦ π (c i j)).subtype ∘ₗ r.mapRows

theorem reductionRow_apply (r : HomAlong π (AlgHom.id k B) P Q) (w : P.rows c) :
    reductionRow hμ hc' N r w =
      Q.rowAverage hμ hc' fun j ↦ ∑ l, N j l • r.toAlgHom ((w : Fin n → P) l) :=
  congrArg (Q.rowAverage hμ hc') (funext fun j ↦ by simp)

/-- A section that is `A v` on the reduction has the value `v` if `N A = 1`. -/
theorem reductionRow_eq {A : Fin n → Fin m → k}
    (hA : ∀ i j, ∑ l, N i l * A l j = if i = j then 1 else 0) {r : HomAlong π (AlgHom.id k B) P Q}
    {w : P.rows c} {v : Q.rows c'}
    (h : ∀ l, r.toAlgHom ((w : Fin n → P) l) = ∑ j, A l j • (v : Fin m → Q) j) :
    reductionRow hμ hc' N r w = v := by
  have hv : (fun j ↦ ∑ l, N j l • r.toAlgHom ((w : Fin n → P) l)) =
      (1 : Q) • (v : Fin m → Q) := funext fun i ↦ by
    simp only [h, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp [← Finset.sum_smul, hA]
  rw [reductionRow_apply, hv, AffineTorsor.rowAverage_smul, ← map_one (algebraMap B Q),
    AffineTorsor.average_algebraMap, one_smul]

/-- These maps commute with maps of torsors. -/
theorem reductionRow_mapRows {ψ : B →ₐ[k] B'} {ι : AffineTorsor.Hom ψ P P'}
    {κ : AffineTorsor.Hom ψ Q Q'} {r : HomAlong π (AlgHom.id k B) P Q}
    {r' : HomAlong π (AlgHom.id k B') P' Q'}
    (h : r'.toAlgHom.comp ι.toAlgHom = κ.toAlgHom.comp r.toAlgHom) (w : P.rows c) :
    reductionRow hμ hc' N r' (ι.mapRows w) = κ.mapRows (reductionRow hμ hc' N r w) := by
  rw [reductionRow_apply, reductionRow_apply, ← κ.rowAverage_apply]
  refine congrArg _ (funext fun j ↦ ?_)
  simp only [Function.comp_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun l _ ↦ congrArg _ (DFunLike.congr_fun h _)

/-- A left inverse of the differential in coordinates. -/
theorem exists_sum_mul_repr (hπ : Function.Surjective π) (b : Basis (Fin n) k (PointDerivation k H))
    (b' : Basis (Fin m) k (PointDerivation k M)) : ∃ N : Fin m → Fin n → k,
      ∀ i j, ∑ l, N i l * b.repr (PointDerivation.map π (b' j)) l = if i = j then 1 else 0 := by
  obtain ⟨g, hg⟩ := (PointDerivation.map π).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (HopfAlgebra.map_injective_of_surjective hπ))
  refine ⟨fun j l ↦ b'.repr (g (b l)) j, fun i j ↦ ?_⟩
  have h1 := congrArg (fun ξ ↦ b'.repr (g ξ) i) (b.sum_repr (PointDerivation.map π (b' j)))
  have h2 : g (PointDerivation.map π (b' j)) = b' j := LinearMap.congr_fun hg _
  simp only [map_sum, map_smul, h2, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul, Basis.repr_self, Finsupp.single_apply] at h1
  simp only [eq_comm (a := i), ← h1, mul_comm]

variable [Algebra.FiniteType k H] [Algebra.FiniteType k M]
  {b : Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
  {b' : Basis (Fin m) k (PointDerivation k M)} {d' : Fin m → Fin m → M}
  (hb' : ∀ j, adjointCoact k M (b' j) = ∑ i, b' i ⊗ₜ d' i j)

include hb hb'

/-- The coordinates of the differential intertwine the adjoint matrices. -/
theorem sum_repr_map_smul (i : Fin m) (l : Fin n) :
    ∑ j, b.repr (PointDerivation.map π (b' j)) l • d' j i =
      ∑ p, b.repr (PointDerivation.map π (b' i)) p • π (d l p) := by
  have h := LanglandsSpectral.rTensor_map_adjointCoact π (b' i)
  have h' (ξ : PointDerivation k H) : (π : H →ₐ[k] M).toLinearMap.lTensor (PointDerivation k H)
      (adjointCoact k H ξ) = ∑ p, b.repr ξ p • ∑ l, b l ⊗ₜ π (d l p) := by
    conv_lhs => rw [← b.sum_repr ξ]
    simp only [map_sum, map_smul, hb, LinearMap.lTensor_tmul]
    rfl
  rw [h', hb'] at h
  simpa [map_sum, Finsupp.single_apply] using
    congrArg (fun t ↦ TensorProduct.equivFinsuppOfBasisLeft b t l) h

/-- **The sections of the adjoint bundle of a reduction** are sections of the adjoint bundle, and
the derivation of such a section restricts to that of the reduction. -/
theorem exists_row_of_reduction (r : HomAlong π (AlgHom.id k B) P Q)
    (v : Q.rows fun i j ↦ antipode k (d' j i)) :
    ∃ w : P.rows fun i j ↦ antipode k (d j i),
      (∀ l, r.toAlgHom ((w : Fin n → P) l) =
        ∑ j, b.repr (PointDerivation.map π (b' j)) l • (v : Fin m → Q) j) ∧
      ∀ a, r.toAlgHom ((adjointDerivation P hb w).1 a) =
        (adjointDerivation Q hb' v).1 (r.toAlgHom a) := by
  let A (l : Fin n) (j : Fin m) : k := b.repr (PointDerivation.map π (b' j)) l
  have hv : (fun l ↦ ∑ j, A l j • (v : Fin m → Q) j) ∈
      Q.rows fun i j ↦ π (antipode k (d j i)) := by
    refine (mem_equivariantRows _ _).2 fun l ↦ ?_
    have h (i : Fin m) : ∑ j, A l j • antipode k (d' j i) =
        ∑ p, A p i • π (antipode k (d l p)) := by
      have h := congrArg (antipode k) (sum_repr_map_smul (π := π) hb hb' i l)
      simp only [map_sum, map_smul] at h
      exact h.trans (Finset.sum_congr rfl fun p _ ↦ congrArg _
        (LanglandsSpectral.antipode_bialgHom_apply π (d l p)))
    simp only [map_sum, map_smul, (mem_equivariantRows _ _).1 v.2, Finset.smul_sum, sum_tmul,
      smul_tmul, ← tmul_smul]
    rw [Finset.sum_comm]
    simp only [← tmul_sum, h]
    simp only [tmul_sum]
    exact Finset.sum_comm
  have hc : FDComod.IsComatrix (k := k) fun i j ↦ antipode k (d j i) :=
    (FDComod.isComatrix_of_coact (M := adjointComodule k H) hb).transpose_antipode
  obtain ⟨w, hw⟩ := (r.bijective_mapRows hc).2 ⟨_, hv⟩
  have hw (l) : r.toAlgHom ((w : Fin n → P) l) = ∑ j, A l j • (v : Fin m → Q) j :=
    congrFun (congrArg Subtype.val hw) l
  refine ⟨w, hw, fun a ↦ ?_⟩
  rw [adjointDerivation_apply, adjointDerivation_apply, r.coact_apply]
  induction P.coaction.coact a with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x h =>
    simp only [formPairing_tmul, map_mul, Algebra.TensorProduct.map_tmul, formOfRow_apply, map_sum,
      map_smul, hw]
    refine congrArg _ ?_
    have hA (j : Fin m) : PointDerivation.toForm k M (b' j) ((π : H →ₐ[k] M) h) =
        ∑ l, A l j * PointDerivation.toForm k H (b l) h := by
      have h1 := congrArg (fun ξ ↦ PointDerivation.toForm k H ξ h)
        (b.sum_repr (PointDerivation.map π (b' j)))
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] at h1
      exact h1.symm
    simp only [hA, Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]

end Rows

attribute [local instance] AffineTorsor.rowsModule

namespace TwoChartTorsor

section Cech

variable {k H M K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing M] [HopfAlgebra k M]
  [Field K] [Algebra k K] {C : TwoChartCurve k} (T : TwoChartTorsor H C K) {n m : ℕ}
  {c : Fin n → Fin n → H} {c' : Fin m → Fin m → M} {π : H →ₐc[k] M}

/-- The first cohomology has finite dimension. -/
theorem finite_quotient_range_cechBase (hc : FDComod.IsComatrix (k := k) c) :
    Module.Finite K (T.P.rows c ⧸ LinearMap.range (T.cechBase c 0)) := by
  obtain ⟨a, φ, hφ⟩ := T.exists_surjective_coprod hc 0
  refine Module.Finite.of_surjective (Submodule.mkQ _ ∘ₗ φ) fun q ↦ ?_
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
  obtain ⟨⟨u, r⟩, rfl⟩ := hφ v
  refine ⟨r, ?_⟩
  rw [LinearMap.coprod_apply, map_add, LinearMap.comp_apply, right_eq_add]
  exact (Submodule.Quotient.mk_eq_zero _).2 ⟨u, rfl⟩

variable {T} in
/-- The projection to the sections of a reduction keeps coboundaries. -/
theorem exists_reductionRow_cech {U : TwoChartTorsor M C K} (r : FamilyAlong π T U) {μ : M →ₗ[k] k}
    (hμ : IsNormalizedIntegral μ) (hc' : FDComod.IsComatrix (k := k) c') (N : Fin m → Fin n → k) :
    ∃ q : T.P.rows c →ₗ[K] U.P.rows c', (∀ v, q v = reductionRow hμ hc' N r.hom v) ∧
        LinearMap.range (T.cechBase _ 0) ≤ (LinearMap.range (U.cechBase _ 0)).comap q := by
  let q := reductionRow hμ hc' N r.hom (c := c)
  refine ⟨{ toFun := q, map_add' := map_add q, map_smul' := fun x v ↦ map_smul q _ v },
    fun _ ↦ rfl, ?_⟩
  rintro _ ⟨x, rfl⟩
  refine ⟨(reductionRow hμ hc' N r.hom₀ x.1, reductionRow hμ hc' N r.hom₁ x.2), ?_⟩
  rw [cechBase_apply, cechBase_apply]
  change U.ι₀.mapRows _ - _ • U.ι₁.mapRows _ = q (T.ι₀.mapRows _ - _ • T.ι₁.mapRows _)
  rw [map_sub, map_smul, reductionRow_mapRows hμ hc' N r.comm₀,
    reductionRow_mapRows hμ hc' N r.comm₁]

/-- **The Riemann-Roch formula** for the bundles of determinant one of a torsor on two charts. -/
theorem finrank_sub_finrank_cechBase [IsAlgClosed k] [IsAlgClosed K]
    (hc : FDComod.IsComatrix (k := k) c) (hdet : (Matrix.of c).det = 1) :
    (finrank K (LinearMap.ker (T.cechBase c 0)) : ℤ) -
        finrank K (T.P.rows c ⧸ LinearMap.range (T.cechBase c 0)) =
      n * (1 - finrank k (C.A ⧸ (LinearMap.range C.i₀.toLinearMap ⊔
        LinearMap.range C.i₁.toLinearMap))) := by
  have := C.isDomain₀ (K := K)
  have := C.isDomain₁ (K := K)
  have := C.isDedekindDomain₀ K
  have := C.isDedekindDomain₁ K
  have := C.isDomain (K := K)
  obtain ⟨F, _, _, ψ, hψ⟩ : ∃ (F : Type u) (_ : Field F) (_ : Algebra K F)
      (ψ : K ⊗[k] C.A →ₐ[K] F), TwoChartCurve.IsFunctionField ψ :=
    ⟨FractionRing (K ⊗[k] C.A), inferInstance, inferInstance, IsScalarTower.toAlgHom _ _ _,
      IsFractionRing.injective _ _, fun z ↦ by
        obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := K ⊗[k] C.A) z
        exact ⟨a, b, rfl⟩⟩
  let _ : Algebra k F := .compHom F (algebraMap k K)
  have : IsScalarTower k K F := .of_algebraMap_eq fun _ ↦ rfl
  have := hψ.isCurveField
  have h1 : T.scaledCech c 1 = T.cechBase c 0 := LinearMap.ext fun x ↦ by
    rw [scaledCech_apply, cechBase_apply]
    change _ = T.ι₀.mapRows x.1 - (↑(C.coord K ^ (0 : ℤ)) : K ⊗[k] C.A) • T.ι₁.mapRows x.2
    rw [zpow_zero, Units.val_one, one_smul]
    simp [overlapUnit]
  have h2 : CurveField.twist (T.lattice ψ c) 0 = T.lattice ψ c := funext fun x ↦ by
    simpa using twist_smul_eq (T.isLatticeFamily_lattice hψ hc) (D := 0) (x := x) rfl 1
  have h3 := T.finrank_quotient_range_scaledCech hψ hc (g := 1) (D := 0) (fun x _ ↦ by
    simp [overlapUnit]) fun _ _ ↦ rfl
  rw [h1, h2] at h3
  rw [h3, T.finrank_ker_cechBase hψ hc, ← hψ.genus_eq]
  exact T.chi_lattice hψ hc hdet

end Cech

variable {k H M : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing M] [HopfAlgebra k M]
  [Algebra.FiniteType k M] [ConnectedSpace (PrimeSpectrum M)] {C : TwoChartCurve k}

/-- **On a curve of genus one** the adjoint bundle has as many classes as sections. -/
theorem finrank_quotient_range_cechBase (hH : IsReductive k H) {K : Type u} [Field K]
    [IsAlgClosed K] [Algebra k K] (T : TwoChartTorsor H C K)
    (hg : finrank k (C.A ⧸ (LinearMap.range C.i₀.toLinearMap ⊔ LinearMap.range C.i₁.toLinearMap)) =
      1) {n : ℕ} {b : Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
    (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) :
    finrank K (T.P.rows (fun i l ↦ antipode k (d l i)) ⧸
        LinearMap.range (T.cechBase (fun i l ↦ antipode k (d l i)) 0)) =
      finrank K (LinearMap.ker (T.cechBase (fun i l ↦ antipode k (d l i)) 0)) := by
  obtain rfl := SatakeTheory.CoarseFunctor.Lambda.coeff_adjointComodule_eq b hb
  have hd := FDComod.isComatrix_coeff (adjointComodule k H) b
  have h := T.finrank_sub_finrank_cechBase hd.transpose_antipode
    (hd.det_transpose_antipode (hH.det_coeff_adjointComodule b))
  rw [hg] at h
  lia

variable {π : H →ₐc[k] M} {n : ℕ} {b : Basis (Fin n) k (PointDerivation k H)}
  {d : Fin n → Fin n → H}

/-- **The classes of the subgroup are all classes** where the adjoint bundle has no more sections
than the centre of the subgroup. -/
theorem exists_row_sub_cech (hM : IsReductive k M) (hH : IsReductive k H)
    (hg : finrank k (C.A ⧸ (LinearMap.range C.i₀.toLinearMap ⊔ LinearMap.range C.i₁.toLinearMap)) =
      1) (hπ : Function.Surjective π) (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
    {T : TwoChartTorsor H C k} {U : TwoChartTorsor M C k} (r : FamilyAlong π T U)
    (s : finrank k (LinearMap.ker (T.cechBase (fun i l ↦ antipode k (d l i)) 0)) ≤
      finrank k (LieAlgebra.center k (PointDerivation k M)))
    (w : T.P.rows fun i j ↦ antipode k (d j i)) :
    ∃ w' x, ∃ ε ∈ verticalDerivations U.P, w' + T.cech _ 0 x = w ∧
      ∀ a, r.hom.toAlgHom ((adjointDerivation T.P hb w').1 a) = ε (r.hom.toAlgHom a) := by
  obtain ⟨μ, hμ⟩ := hM.exists_isNormalizedIntegral
  obtain ⟨m, b', d', hb', hc'⟩ := exists_adjointMatrix k M
  obtain ⟨N, hN⟩ := exists_sum_mul_repr hπ b b'
  obtain ⟨q, hq, hq'⟩ := exists_reductionRow_cech r hμ hc' N (c := fun i j ↦ antipode k (d j i))
  choose e he he' using exists_row_of_reduction hb hb' r.hom
  have := T.finite_quotient_range_cechBase
    (FDComod.isComatrix_of_coact (M := adjointComodule k H) hb).transpose_antipode
  obtain ⟨x, hx⟩ := Submodule.sub_mem_of_finrank_le hq' (s := e)
    (fun v ↦ (hq _).trans (reductionRow_eq hμ hc' N hN (he v))) (by
      rw [T.finrank_quotient_range_cechBase hH hg hb, U.finrank_quotient_range_cechBase hM hg hb']
      exact s.trans (U.finrank_center_le_finrank_sections hb')) w
  exact ⟨e (q w), x, _, (adjointDerivation U.P hb' (q w)).2, by
    rw [← cechBase_apply, hx, add_sub_cancel], he' _⟩

/-- **A family induced from a submersive family** is submersive where the adjoint bundle has no more
sections than the centre of the subgroup. -/
theorem isSubmersiveAt_of_familyAlong (hM : IsReductive k M) (hH : IsReductive k H)
    (hg : finrank k (C.A ⧸ (LinearMap.range C.i₀.toLinearMap ⊔ LinearMap.range C.i₁.toLinearMap)) =
      1) (hπ : Function.Surjective π) (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
    {R : Type u} [CommRing R] [Algebra k R] {T : TwoChartTorsor H C R} {U : TwoChartTorsor M C R}
    (r : FamilyAlong π T U) (hU : IsSubmersive U) {y : R →ₐ[k] k} {T₀ : TwoChartTorsor H C k}
    (h : Hom y T T₀)
    (s : finrank k (LinearMap.ker (T₀.cechBase (fun i l ↦ antipode k (d l i)) 0)) ≤
      finrank k (LieAlgebra.center k (PointDerivation k M))) : IsSubmersiveAt h := by
  intro η hη
  have hy : Function.Surjective y := fun x ↦ ⟨algebraMap k R x, y.commutes x⟩
  obtain ⟨U₀, ⟨u⟩⟩ := U.exists_hom y
  obtain ⟨r₀, hr⟩ := r.exists_familyAlong_hom h u
  obtain ⟨w, hw⟩ := (adjointDerivation T₀.P hb).surjective ⟨η, hη⟩
  obtain ⟨w₀, x, ε, hε, rfl, hw₀⟩ := exists_row_sub_cech hM hH hg hπ hb r₀ s w
  obtain ⟨D, e₀, e₁, h₁, h₁'⟩ := hU.isSubmersiveAt hy u ε hε
  obtain ⟨⟨l, a, σ, ha, hσ, -, htop⟩, -, ⟨ν, hν⟩, -⟩ := hH.exists_representation
  obtain ⟨e₀', e₁', h₂, hr₀, hr₁⟩ := h₁.exists_along hσ ha hν htop r
  obtain ⟨f₀, f₁, h₃, hf⟩ := exists_extendChartLifts_cech hb hy h x
  refine ⟨_, _, _, h₂.add h₃, fun z ↦ ?_⟩
  obtain ⟨w', hw'⟩ := (adjointDerivation T.P hb).surjective ⟨_, h₂.sub_mem⟩
  have h₄ (z) : h.map (e₀' z - e₁' z) =
      (adjointDerivation T₀.P hb (h.homOverlap.mapRows w')).1 (h.map z) := by
    refine Eq.trans ?_ (apply_adjointDerivation hb h.homOverlap w' z)
    rw [hw']
    rfl
  have key := eq_of_apply_homAlong r₀.hom
    (adjointDerivation T₀.P hb (h.homOverlap.mapRows w')).2 (adjointDerivation T₀.P hb w₀).2
    fun a ↦ by
      obtain ⟨z, rfl⟩ := h.homOverlap.surjective (TwoChartTorsor.surjective_map_id hy _) a
      have hp (z) : r₀.hom.toAlgHom (h.map z) = u.map (r.hom.toAlgHom z) :=
        DFunLike.congr_fun hr.comp z
      refine (congrArg r₀.hom.toAlgHom (h₄ z).symm).trans ?_
      rw [hp, map_sub, hr₀, hr₁, h₁', ← hp]
      exact (hw₀ _).symm
  have hη' : η =
      (adjointDerivation T₀.P hb w₀).1 + (adjointDerivation T₀.P hb (T₀.cech _ 0 x)).1 := by
    rw [← Submodule.coe_add, ← map_add, hw]
  have h₅ : η (h.map z) = h.map (e₀' z - e₁' z) + h.map (f₀ z - f₁ z) := by
    rw [h₄, key, hf, hη']
    rfl
  rw [h₅, ← map_add, ← add_sub_add_comm]
  rfl

end TwoChartTorsor

end ClassicalLanglands.BunG
