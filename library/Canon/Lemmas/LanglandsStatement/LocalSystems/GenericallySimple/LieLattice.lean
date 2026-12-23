import Canon.Lemmas.ClassicalLanglands.CurveField.BundleLattices
import Canon.Lemmas.ClassicalLanglands.CurveField.Deformation
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.LieValue
import Canon.Lemmas.FurtherProofs.SemistableCriterion.AdjointLattice
import Canon.Lemmas.FurtherProofs.SemistableCriterion.BlockSemistable
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Comparison

/-!
# The semisimple part of the adjoint bundle

Let the Lie algebra of a reductive group split into a part and central elements. Over the field of
functions of a curve the adjoint bundle of a torsor splits accordingly. The part becomes a bundle of
Lie algebras on which the Killing form is perfect, and the sections of the adjoint bundle are at
most those of the part and as many constants as there are coordinates on the centre.

## Main definitions

* `ClassicalLanglands.BunG.TwoChartTorsor.lieLattice`: the lattices.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.mem_lieLattice_iff_killingForm`: the Killing form.
* `ClassicalLanglands.BunG.TwoChartTorsor.finrank_H0_lattice_le`: sections.
-/

noncomputable section

open AlgebraicSet CurveField HopfAlgebra LinearMap.BilinForm Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open LieAlgebra (IsCentralSplitting)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H K F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Field K] [Algebra k K] [Field F] [Algebra k F] [Algebra K F] [IsScalarTower k K F]
  {C : TwoChartCurve k} {ψ : K ⊗[k] C.A →ₐ[K] F} {n : ℕ} {b : Basis (Fin n) k (PointDerivation k H)}

section Definition

variable {S : Type u} [LieRing S] [LieAlgebra k S] (T : TwoChartTorsor H C K)
  (p : (T.generic ψ).A →ₐ[F] F) (b : Basis (Fin n) k (PointDerivation k H))
  (ι : S →ₗ[k] PointDerivation k H)

/-- The sections of the adjoint bundle with values in a part of the Lie algebra. -/
def lieFibre : F ⊗[k] S →ₗ[F] T.Fibre ψ (adjointCoeff b) :=
  (T.generic ψ).lieSection p b ι

/-- The lattices of a part of the Lie algebra in the adjoint bundle. -/
def lieLattice (x : Place K F) : Submodule K (F ⊗[k] S) :=
  (T.lattice ψ (adjointCoeff b) x).comap ((T.lieFibre p b ι).restrictScalars K)

variable {T p b ι}

theorem mem_lieLattice {x : Place K F} {v : F ⊗[k] S} : v ∈ T.lieLattice p b ι x ↔
    T.lieFibre p b ι v ∈ T.lattice ψ (adjointCoeff b) x :=
  Iff.rfl

end Definition

variable [IsAlgClosed k] {T : TwoChartTorsor H C K} {x : Place K F}

/-- Invariant functionals are regular on the lattices. -/
theorem centralPart_mem_ring [IsAlgClosed K] [IsDedekindDomain (K ⊗[k] C.A₀)]
    [IsDedekindDomain (K ⊗[k] C.A₁)] (hψ : TwoChartCurve.IsFunctionField ψ) {v : Fin n → k}
    (hv : ∀ j, ∑ i, v i • FDComod.coeff (adjointComodule k H) b i j = algebraMap k H (v j))
    {w : T.Fibre ψ (adjointCoeff b)} (hw : w ∈ T.lattice ψ (adjointCoeff b) x) :
    (T.generic ψ).centralPart hv w ∈ x.ring := by
  let φ : T.Fibre ψ (adjointCoeff b) →ₗ[F] F := (T.generic ψ).centralPart hv
  have key {ι : Type u} {u : ι → T.Fibre ψ (adjointCoeff b)} (hu : ∀ i, φ (u i) ∈ x.ring) :
      generatedLattice u x ≤ (regular x).comap (φ.restrictScalars K) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨f, hf, i, rfl⟩
    have h : φ (f • u i) ∈ x.ring := by
      rw [map_smul]
      exact mul_mem hf (hu i)
    exact h
  rcases x.ring.mem_or_inv_mem (ψ (C.coord K)) with hx | hx
  · refine key (fun u ↦ ?_) (T.lattice_eq₀ hx ▸ hw)
    exact ((T.genericHom₀ ψ).centralPart_mapRows u).symm ▸ (hψ.mem_range_iff₀ _).1 ⟨_, rfl⟩ x hx
  · refine key (fun u ↦ ?_) (T.lattice_eq₁ hψ
      (FDComod.isComatrix_coeff (adjointComodule k H) b).transpose_antipode hx ▸ hw)
    exact ((T.genericHom₁ ψ).centralPart_mapRows u).symm ▸ (hψ.mem_range_iff₁ _).1 ⟨_, rfl⟩ x hx

variable {S : Type u} [LieRing S] [LieAlgebra k S] {p : (T.generic ψ).A →ₐ[F] F}
  {π : PointDerivation k H →ₗ⁅k⁆ S} {ι : S →ₗ[k] PointDerivation k H} {κ : Type*} [Fintype κ]
  {χ : κ → Dual k (PointDerivation k H)} (hπ : IsCentralSplitting π ι χ)

include hπ

/-- The lattices form a lattice family. -/
theorem isLatticeFamily_lieLattice [IsAlgClosed K] [IsDedekindDomain (K ⊗[k] C.A₀)]
    [IsDedekindDomain (K ⊗[k] C.A₁)] (hψ : TwoChartCurve.IsFunctionField ψ) :
    IsLatticeFamily (T.lieLattice p b ι) := by
  have hc := (FDComod.isComatrix_coeff (adjointComodule k H) b).transpose_antipode
  have := hψ.isCurveField
  have := T.finiteDimensional_fibre ψ hc
  have hinj : Function.Injective (T.lieFibre p b ι) := fun v w hvw ↦ by
    rw [← (T.generic ψ).liePart_lieSection p b hπ v]
    exact (congrArg ((T.generic ψ).liePart p b π) hvw).trans
      ((T.generic ψ).liePart_lieSection p b hπ w)
  exact ((T.isLatticeFamily_lattice hψ hc).restrict (LinearMap.range (T.lieFibre p b ι))).of_equiv
    (LinearEquiv.ofInjective _ hinj).symm fun x v ↦ iff_of_eq (congrArg (· ∈ T.lattice ψ _ x)
      (congrArg Subtype.val ((LinearEquiv.ofInjective _ hinj).apply_symm_apply v)))

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)]

/-- The projection to the part of the Lie algebra keeps the lattices. -/
theorem liePart_mem_lieLattice {v : T.Fibre ψ (adjointCoeff b)}
    (hv : v ∈ T.lattice ψ (adjointCoeff b) x) :
    (T.generic ψ).liePart p b π v ∈ T.lieLattice p b ι x := by
  let f := ι ∘ₗ (π : PointDerivation k H →ₗ[k] S)
  have h1 : T.lieFibre p b ι ((T.generic ψ).liePart p b π v) =
      (T.generic ψ).adjointMap b (f := f) hπ.section_lie v :=
    (T.generic ψ).lieSection_liePart p b hπ v
  rw [mem_lieLattice, h1]
  exact T.map_mem_lattice ψ ((T.generic ψ).adjointMap b (f := f) hπ.section_lie)
    (fun v ↦ ⟨_, (T.genericHom₀ ψ).mapRows_adjointMap b (f := f) hπ.section_lie v⟩)
    (fun v ↦ ⟨_, (T.genericHom₁ ψ).mapRows_adjointMap b (f := f) hπ.section_lie v⟩) hv

/-- The lattices are closed under brackets. -/
theorem lie_mem_lieLattice {u v : F ⊗[k] S} (hu : u ∈ T.lieLattice p b ι x)
    (hv : v ∈ T.lieLattice p b ι x) : ⁅u, v⁆ ∈ T.lieLattice p b ι x := by
  have h1 := (T.generic ψ).liePart_lieSection p b hπ
  rw [← neg_mem_iff, ← ((T.generic ψ).liePart_adjointAction p b (π := π) (T.lieFibre p b ι u)
    (T.lieFibre p b ι v)).trans (congrArg Neg.neg (congrArg₂ Bracket.bracket (h1 u) (h1 v)))]
  exact liePart_mem_lieLattice hπ (adjointAction_mem_lattice b _ hu hv)

variable [IsAlgClosed K] [IsDedekindDomain (K ⊗[k] C.A₀)] [IsDedekindDomain (K ⊗[k] C.A₁)]
  [FiniteDimensional k S] (hψ : TwoChartCurve.IsFunctionField ψ)

include hψ

/-- **The Killing form is perfect on the lattices.** -/
theorem mem_lieLattice_iff_killingForm (hH : HopfAlgebra.IsReductive k H) {v : F ⊗[k] S} :
    v ∈ T.lieLattice p b ι x ↔ ∀ u ∈ T.lieLattice p b ι x, killingForm F _ v u ∈ x.ring := by
  have hd := FDComod.isComatrix_coeff (adjointComodule k H) b
  have hc := hd.transpose_antipode
  have := hψ.isCurveField
  have := T.finiteDimensional_fibre ψ hc
  constructor
  · intro hv u hu
    obtain ⟨e, he⟩ := (isLatticeFamily_lieLattice (T := T) (p := p) (b := b) hπ hψ).exists_basis x
    rw [killingForm_apply_apply]
    refine trace_mem_ring e fun w hw ↦ ?_
    rw [← he] at hw ⊢
    rw [LinearMap.comp_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply]
    exact lie_mem_lieLattice hπ hv (lie_mem_lieLattice hπ hu hw)
  · intro hv
    rw [mem_lieLattice]
    let B : T.Fibre ψ (adjointCoeff b) →ₗ[F] Dual F (T.Fibre ψ (adjointCoeff b)) :=
      (T.generic ψ).rowBilinForm (isInvariantForm_killingForm_add b hπ.functional_lie)
    refine mem_of_forall_apply_mem_ring (T.isLatticeFamily_lattice hψ hc) (B := B)
      ((T.generic ψ).injective_rowBilinForm hc
        ((nondegenerate_iff_det_ne_zero b).1 hπ.nondegenerate).isUnit _)
      (fun x v hv w hw ↦ rowBilinForm_mem_ring hψ hc _ hv hw) ?_ fun w hw ↦ ?_
    · rw [T.chi_lattice hψ hc (hd.det_transpose_antipode (hH.det_coeff_adjointComodule b)),
        T.finrank_fibre ψ hc]
    have h1 : B w (T.lieFibre p b ι v) =
        killingForm F (F ⊗[k] S) v ((T.generic ψ).liePart p b π w) := by
      refine ((T.generic ψ).rowBilinForm_killingForm_add p b hπ w (T.lieFibre p b ι v)).trans ?_
      refine (congrArg₂ (· + ·) (congrArg (killingForm F (F ⊗[k] S) _)
        ((T.generic ψ).liePart_lieSection p b hπ v)) (Finset.sum_eq_zero fun l _ ↦
          (congrArg (_ * ·) ((T.generic ψ).centralPart_lieSection p b hπ l v)).trans
            (mul_zero _))).trans ?_
      rw [add_zero]
      exact LieModule.traceForm_comm F _ _ _ _
    exact h1 ▸ hv _ (liePart_mem_lieLattice hπ hw)

/-- **The sections of the adjoint bundle** in terms of those with values in a part of the Lie
algebra. -/
theorem finrank_H0_lattice_le : finrank K (H0 (T.lattice ψ (adjointCoeff b))) ≤
    finrank K (H0 (T.lieLattice p b ι)) + Fintype.card κ := by
  have hc := (FDComod.isComatrix_coeff (adjointComodule k H) b).transpose_antipode
  have := hψ.isCurveField
  have : FiniteDimensional K (H0 (T.lieLattice p b ι)) :=
    (isLatticeFamily_lieLattice hπ hψ).isFiniteFamily.1
  have hχ (l) := sum_smul_coeff_of_forall_lie b (hπ.functional_lie l)
  let χ' (l : κ) : T.Fibre ψ (adjointCoeff b) →ₗ[F] F := (T.generic ψ).centralPart (hχ l)
  let π' : T.Fibre ψ (adjointCoeff b) →ₗ[F] F ⊗[k] S := (T.generic ψ).liePart p b π
  let R := LinearMap.range (Algebra.linearMap K F)
  have hR : finrank K R = 1 :=
    (LinearMap.finrank_range_of_inj (algebraMap K F).injective).trans (finrank_self K)
  let f : H0 (T.lattice ψ (adjointCoeff b)) →ₗ[K] H0 (T.lieLattice p b ι) × (κ → R) :=
    ((π'.restrictScalars K).restrict fun v hv ↦ mem_H0.2 fun x ↦
      liePart_mem_lieLattice hπ (mem_H0.1 hv x)).prod
      (LinearMap.pi fun l ↦ ((χ' l).restrictScalars K).restrict fun v hv ↦ by
        obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_forall_mem (k := K) fun x ↦
          centralPart_mem_ring hψ (hχ l) (mem_H0.1 hv x)
        exact ⟨c, hc.symm⟩)
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun v hv ↦ by
    have h1 : π' v = 0 := congrArg Subtype.val (congrArg Prod.fst hv)
    have h2 (l) : χ' l v = 0 := congrArg Subtype.val (congrFun (congrArg Prod.snd hv) l)
    refine Subtype.ext ((injective_iff_map_eq_zero _).1 ((T.generic ψ).injective_rowBilinForm hc
      ((nondegenerate_iff_det_ne_zero b).1 hπ.nondegenerate).isUnit
        (isInvariantForm_killingForm_add b hπ.functional_lie)) v.1 (LinearMap.ext fun w ↦ ?_))
    refine ((T.generic ψ).rowBilinForm_killingForm_add p b hπ v.1 w).trans ?_
    refine (congrArg₂ (· + ·) (congrArg (fun t ↦ killingForm F (F ⊗[k] S) t _) h1)
      (Finset.sum_eq_zero fun l _ ↦ (congrArg (· * _) (h2 l)).trans (zero_mul _))).trans ?_
    rw [map_zero, LinearMap.zero_apply, add_zero]
    rfl
  refine (LinearMap.finrank_le_finrank_of_injective hf).trans_eq ?_
  rw [Module.finrank_prod, Module.finrank_pi_fintype]
  simp [hR]

end ClassicalLanglands.BunG.TwoChartTorsor
