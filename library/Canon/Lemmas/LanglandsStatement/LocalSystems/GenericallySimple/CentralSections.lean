import Canon.Lemmas.ClassicalLanglands.BunG.Frames.Vanishing
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.AdjointDuality
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.CentralResidue

/-!
# Central sections of the adjoint bundle

For a torsor on a curve with two charts under a reductive group the central elements of the Lie
algebra times a function on the overlap give classes in the first cohomology of the adjoint bundle
with values in the differentials. Their residues against the invariant functionals show that they
are independent. If the adjoint bundle has no other sections than central ones, they span, and they
do so on neighbouring members of a family.

## Main definitions

* `HopfAlgebra.AffineTorsor.constantRow`: central elements as sections.
* `ClassicalLanglands.BunG.TwoChartTorsor.centralMap`: the classes.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.eq_zero_of_scaledCech_add_eq_zero`: independence.
* `ClassicalLanglands.BunG.TwoChartTorsor.surjective_coprod_centralMap`: simple torsors.
* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.exists_forall_smul_mem_range`,
  `ClassicalLanglands.BunG.TwoChartTorsor.Hom.surjective_coprod_of_isUnit`: families.
-/

noncomputable section

universe u

open Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)

attribute [local instance] AffineTorsor.rowsModule

/-- A map that is surjective at a point is so up to a function that does not vanish there, if its
cokernel is finite. -/
theorem LinearMap.exists_forall_smul_mem_range {R K M N : Type*} [CommRing R] [Field K]
    [Algebra R K] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {D : M →ₗ[R] N}
    (hD : Function.Surjective (D.baseChange K)) {m : ℕ} {ψ : (Fin m → R) →ₗ[R] N}
    (hψ : Function.Surjective (D.coprod ψ)) :
    ∃ s, algebraMap R K s ≠ 0 ∧ ∀ v, s • v ∈ LinearMap.range D := by
  let p : Ideal R := RingHom.ker (algebraMap R K)
  have : p.IsPrime := RingHom.ker_isPrime (algebraMap R K)
  have : Module.Finite R (N ⧸ LinearMap.range D) := by
    refine Module.Finite.of_surjective ((LinearMap.range D).mkQ ∘ₗ ψ) fun q ↦ ?_
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨⟨x, w⟩, rfl⟩ := hψ y
    exact ⟨w, (Submodule.Quotient.eq _).2 ⟨-x, by simp⟩⟩
  have hQ : Subsingleton (K ⊗[R] (N ⧸ LinearMap.range D)) := by
    refine subsingleton_of_forall_eq 0 fun z ↦ ?_
    obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective K
      (Submodule.mkQ_surjective (LinearMap.range D)) z
    obtain ⟨x, rfl⟩ := hD y
    rw [LinearMap.baseChange_eq_ltensor, ← LinearMap.lTensor_comp_apply,
      show (LinearMap.range D).mkQ ∘ₗ D = 0 from
        LinearMap.ext fun w ↦ (Submodule.Quotient.mk_eq_zero _).2 ⟨w, rfl⟩,
      LinearMap.lTensor_zero, LinearMap.zero_apply]
  have hQ' : Subsingleton (p.ResidueField ⊗[R] (N ⧸ LinearMap.range D)) := by
    let e := Ideal.ResidueField.liftₐ p (Algebra.ofId R K) le_rfl fun s hs ↦ isUnit_iff_ne_zero.2 hs
    let _ : Algebra p.ResidueField K := e.toRingHom.toAlgebra
    have : IsScalarTower R p.ResidueField K := .of_algHom e
    have := (AlgebraTensorModule.cancelBaseChange R p.ResidueField K K
      (N ⧸ LinearMap.range D)).toEquiv.subsingleton
    exact (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right p.ResidueField K).1 this
  obtain ⟨s, hsp, hs'⟩ := Module.exists_notMem_forall_smul_eq_zero ⟨p, inferInstance⟩ hQ'
  exact ⟨s, hsp, fun v ↦ (Submodule.Quotient.mk_eq_zero _).1
    ((Submodule.Quotient.mk_smul _ _ _).trans (hs' _))⟩

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {n z : ℕ} {d : Fin n → Fin n → H} {v ζ : Fin z → Fin n → k}

/-- A central element of the Lie algebra as a section of the adjoint bundle. -/
def HopfAlgebra.AffineTorsor.constantRow (P : AffineTorsor k H R) {ξ : Fin n → k}
    (hξ : ∀ i, ∑ j, ξ j • d i j = algebraMap k H (ξ i)) : P.rows fun i l ↦ antipode k (d l i) :=
  ⟨_, P.algebraMap_mem_rows fun j ↦ by
    simpa [Algebra.algebraMap_eq_smul_one] using congrArg (antipode k) (hξ j)⟩

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {C : TwoChartCurve k} {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}
  {f : R →ₐ[k] R'} {E : C.CoordinateFields} {ρ : C.A →ₗ[k] k}

variable (T) in
/-- Central elements of the Lie algebra times a function on the overlap. -/
def centralMap (hζ : ∀ p i, ∑ j, ζ p j • d i j = algebraMap k H (ζ p i)) (a : C.A) :
    (Fin z → R) →ₗ[R] T.P.rows fun i l ↦ antipode k (d l i) :=
  Fintype.linearCombination R fun p ↦ (1 ⊗ₜ a : R ⊗[k] C.A) • T.P.constantRow (hζ p)

section Central

variable (hζ : ∀ p i, ∑ j, ζ p j • d i j = algebraMap k H (ζ p i))
  (hd : ∀ p q, ∑ i, v p i * ζ q i = if p = q then 1 else 0)

include hd in
/-- The dual functionals on central sections. -/
theorem centralPart_centralMap (a : C.A) (w : Fin z → R) {p : Fin z}
    (hv : ∀ j, ∑ i, v p i • d i j = algebraMap k H (v p j)) :
    T.P.centralPart hv (T.centralMap hζ a w) = w p ⊗ₜ a := by
  have h (q : Fin z) : T.P.centralPart hv (T.P.constantRow (hζ q)) = if p = q then 1 else 0 :=
    AffineTorsor.centralPart_eq (by
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
        ((map_sum (algebraMap k T.P.A) _ _).symm.trans ((congrArg _ (hd p q)).trans ?_))
      · rw [map_mul]
        exact Algebra.smul_def _ _
      · split_ifs <;> simp)
  rw [centralMap, Fintype.linearCombination_apply, map_sum]
  refine (Finset.sum_congr rfl fun q _ ↦ ?_).trans
    ((Finset.sum_ite_eq Finset.univ p fun q ↦ w q ⊗ₜ[k] a).trans (if_pos (Finset.mem_univ p)))
  change T.P.centralPart hv (algebraMap R (R ⊗[k] C.A) (w q) • (1 ⊗ₜ a : R ⊗[k] C.A) •
    T.P.constantRow (hζ q)) = _
  rw [map_smul, map_smul, h]
  split_ifs <;> simp

include hd in
/-- Central sections with a residue are not differences of sections on the charts. -/
theorem eq_zero_of_scaledCech_add_eq_zero (hρ : E.IsResidue ρ) {a : C.A} (ha : ρ a = 1)
    (hv : ∀ p j, ∑ i, v p i • d i j = algebraMap k H (v p j))
    {x : (T.P₀.rows fun i l ↦ antipode k (d l i)) × T.P₁.rows fun i l ↦ antipode k (d l i)}
    {w : Fin z → R}
    (h : T.scaledCech (fun i l ↦ antipode k (d l i)) E.g x + T.centralMap hζ a w = 0) :
    w = 0 := by
  refine funext fun p ↦ ?_
  have h1 := congrArg (fun y ↦ ρ.lTensor R (T.P.centralPart (hv p) y)) h
  simp only [map_add, map_zero, lTensor_centralPart_scaledCech hρ, zero_add,
    centralPart_centralMap hζ hd, LinearMap.lTensor_tmul, ha] at h1
  simpa using congrArg (TensorProduct.rid k R) h1

/-- Maps of families carry central sections to central sections. -/
theorem Hom.mapFree_centralMap [Algebra R R'] [IsScalarTower k R R']
    (h : Hom (IsScalarTower.toAlgHom k R R') T T') (a : C.A) :
    h.mapFree (T.centralMap hζ a) = T'.centralMap hζ a := by
  refine congrArg (Fintype.linearCombination R') (funext fun p ↦ ?_)
  rw [centralMap, Fintype.linearCombination_apply_single, one_smul, AffineTorsor.Hom.mapRows_smul]
  refine congrArg₂ (· • ·) (by simp) (Subtype.ext (funext fun i ↦ ?_))
  exact h.homOverlap.toAlgHom.commutes _

include hd in
/-- **On a simple torsor the central sections span** the first cohomology of the adjoint bundle with
values in the differentials. -/
theorem surjective_coprod_centralMap {K : Type u} [IsAlgClosed k] [CharZero k] [Field K]
    [IsAlgClosed K] [Algebra k K] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) {b : Basis (Fin n) k (PointDerivation k H)}
    (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) (hE : E.IsDual) (hρ : E.IsResidue ρ)
    {a : C.A} (ha : ρ a = 1) (hv : ∀ p j, ∑ i, v p i • d i j = algebraMap k H (v p j))
    {T₀ : TwoChartTorsor H C K}
    (h : finrank K (LinearMap.ker (T₀.cechBase (fun i l ↦ antipode k (d l i)) 0)) ≤ z) :
    Function.Surjective ((T₀.scaledCech (fun i l ↦ antipode k (d l i)) E.g).coprod
      (T₀.centralMap hζ a)) := by
  rw [← finrank_quotient_scaledCech hH hb hE] at h
  let D := T₀.scaledCech (fun i l ↦ antipode k (d l i)) E.g
  let q := (LinearMap.range D).mkQ ∘ₗ T₀.centralMap hζ a
  have hq : Function.Injective q := (injective_iff_map_eq_zero q).2 fun w hw ↦ by
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1 hw
    exact eq_zero_of_scaledCech_add_eq_zero hζ hd hρ ha hv (x := -x)
      (by rw [map_neg, hx, neg_add_cancel])
  have : Module.Finite K (T₀.P.rows (fun i l ↦ antipode k (d l i)) ⧸ LinearMap.range D) := by
    have hc : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i) := by
      rw [← SatakeTheory.CoarseFunctor.Lambda.coeff_adjointComodule_eq b hb]
      exact (FDComod.isComatrix_coeff (HopfAlgebra.adjointComodule k H) b).transpose_antipode
    obtain ⟨N, ψ, hψ, -⟩ := T₀.exists_scaledCech_model E.g hc
    refine Module.Finite.of_surjective ((LinearMap.range D).mkQ ∘ₗ ψ) fun r ↦ ?_
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ r
    obtain ⟨⟨x, w⟩, rfl⟩ := hψ y
    exact ⟨w, (Submodule.Quotient.eq _).2 ⟨-x, by simp [D]⟩⟩
  have hq' : Function.Surjective q :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((finrank_fin_fun K).trans (le_antisymm ((finrank_fin_fun K).symm.trans_le
        (LinearMap.finrank_le_finrank_of_injective hq)) h))).1 hq
  intro y
  obtain ⟨w, hw⟩ := hq' ((LinearMap.range D).mkQ y)
  obtain ⟨x, hx⟩ := (Submodule.Quotient.eq _).1 hw
  exact ⟨(-x, w), by rw [LinearMap.coprod_apply, map_neg, hx]; abel⟩

end Central

section Near

variable (hζ : ∀ p i, ∑ j, ζ p j • d i j = algebraMap k H (ζ p i)) {g : C.Aˣ} {a : C.A}

set_option maxHeartbeats 1000000 in -- unifying the module structures on the rows is slow
/-- If the central sections span after a change of parameters they span after extension of
scalars. -/
theorem Hom.surjective_baseChange_coprod [Algebra R R'] [IsScalarTower k R R']
    (h : Hom (IsScalarTower.toAlgHom k R R') T T')
    (hc : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i))
    (hs : Function.Surjective ((T'.scaledCech (fun i l ↦ antipode k (d l i)) g).coprod
      (T'.centralMap hζ a))) :
    Function.Surjective (((T.scaledCech (fun i l ↦ antipode k (d l i)) g).coprod
      (T.centralMap hζ a)).baseChange R') := fun y ↦ by
  obtain ⟨e, e', -, he⟩ := h.exists_scaledCechEquiv (g := g) hc (T.centralMap hζ a)
  obtain ⟨x, hx⟩ := hs (e' y)
  refine ⟨e.symm x, e'.injective ((he _).symm.trans ?_)⟩
  rw [e.apply_symm_apply, h.mapFree_centralMap hζ, hx]

/-- Near a point of the parameters where the central sections span the cohomology a function that
does not vanish at the point kills the rest of the cohomology. -/
theorem Hom.exists_forall_smul_mem_range {K : Type u} [Field K] [Algebra k K] {x : R →ₐ[k] K}
    {T₀ : TwoChartTorsor H C K} (h : Hom x T T₀)
    (hc : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i))
    (hs : Function.Surjective ((T₀.scaledCech (fun i l ↦ antipode k (d l i)) g).coprod
      (T₀.centralMap hζ a))) :
    ∃ s : R, x s ≠ 0 ∧ ∀ v : T.P.rows fun i l ↦ antipode k (d l i), s • v ∈
      LinearMap.range ((T.scaledCech (fun i l ↦ antipode k (d l i)) g).coprod
        (T.centralMap hζ a)) := by
  let _ : Algebra R K := x.toRingHom.toAlgebra
  have : IsScalarTower k R K := .of_algHom x
  let h' : Hom (IsScalarTower.toAlgHom k R K) T T₀ := h
  obtain ⟨N, ψ, hψ, -⟩ := T.exists_scaledCech_model g hc
  exact LinearMap.exists_forall_smul_mem_range (h'.surjective_baseChange_coprod hζ hc hs) (ψ := ψ)
    fun y ↦ (hψ y).elim fun x hx ↦ ⟨((x.1, 0), x.2), by
      rw [← hx, LinearMap.coprod_apply, LinearMap.coprod_apply, map_zero, add_zero]
      rfl⟩

set_option maxHeartbeats 1000000 in -- unifying the module structures on the rows is slow
/-- Where a function that kills the rest of the cohomology is invertible the central sections span
it. -/
theorem Hom.surjective_coprod_of_isUnit [Algebra R R'] [IsScalarTower k R R']
    (h : Hom (IsScalarTower.toAlgHom k R R') T T')
    (hc : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i)) {s : R}
    (hs : ∀ v : T.P.rows fun i l ↦ antipode k (d l i), s • v ∈
      LinearMap.range ((T.scaledCech (fun i l ↦ antipode k (d l i)) g).coprod (T.centralMap hζ a)))
    (hu : IsUnit (algebraMap R R' s)) :
    Function.Surjective ((T'.scaledCech (fun i l ↦ antipode k (d l i)) g).coprod
      (T'.centralMap hζ a)) := fun y ↦ by
  obtain ⟨e, e', -, he⟩ := h.exists_scaledCechEquiv (g := g) hc (T.centralMap hζ a)
  obtain ⟨z, hz⟩ := LinearMap.surjective_baseChange_of_isUnit
    ((T.scaledCech (fun i l ↦ antipode k (d l i)) g).coprod (T.centralMap hζ a)) hs hu (e'.symm y)
  refine ⟨e z, ?_⟩
  rw [← h.mapFree_centralMap hζ]
  exact (he z).trans ((congrArg e' hz).trans (e'.apply_symm_apply y))

end Near

end ClassicalLanglands.BunG.TwoChartTorsor
