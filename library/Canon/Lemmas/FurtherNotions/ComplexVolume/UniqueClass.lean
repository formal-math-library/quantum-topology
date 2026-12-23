/-
The Cheeger–Chern–Simons class exists and is unique.
-/
import Canon.Lemmas.FurtherNotions.ComplexVolume.BarFillingExists
import Canon.Lemmas.FurtherNotions.ComplexVolume.FillingTuples
import Canon.Lemmas.FurtherNotions.ComplexVolume.RelativeGroupHomology

/-!
# Exactly one Cheeger–Chern–Simons class

The integrals of the invariant three-form over a filling of the bar resolution of `SL(n, ℂ)` add up,
on relative cycles, to the values of equivariant fillings of tuples relative to cosets. These vanish
on boundaries, and by the comparison of chain maps relative to the tuples in one coset they do not
depend on the filling. So the class exists and is unique.

## Main results

* `Gauge.IsCheegerChernSimonsClass.exists_isTupleMap`: the class by fillings of tuples.
* `Gauge.existsUnique_isCheegerChernSimonsClass`: there is exactly one class.
-/

open Finsupp SingularSubdivision Matrix
open scoped Manifold ContDiff Matrix.Norms.L2Operator Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

/-- A left invariant function of tuples on the boundary of the inhomogeneous chains is the function
on the boundary of the tuples of partial products. -/
theorem linearCombination_barBoundary {G : Type} [Group G] {A : Type*} [AddCommGroup A] {k : ℕ}
    {F : (Fin (k + 1) → G) → A} (hF : ∀ (g : G) x, F (g • x) = F x)
    (z : (Fin (k + 1) → G) →₀ ℤ) :
    linearCombination ℤ (fun h => F (Fin.partialProd h)) (barBoundary G k z) =
      linearCombination ℤ F (TupleComplex.bdry G (k + 1) (mapDomain Fin.partialProd z)) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, mapDomain_add, ha, hb]
  | single g m =>
    rw [← smul_single_one g m, map_smul, map_smul, mapDomain_smul, map_smul, map_smul,
      barBoundary_single, mapDomain_single, TupleComplex.bdry_single]
    simp only [map_add, map_sum, map_smul, linearCombination_single, one_smul]
    conv_rhs => rw [Fin.sum_univ_succ]
    rw [show Fin.partialProd g ∘ (0 : Fin (k + 2)).succAbove = g 0 • Fin.partialProd (Fin.tail g)
      from funext fun i => Fin.partialProd_succ' g i, hF, Fin.val_zero, pow_zero, one_smul]
    simp only [Fin.partialProd_contractNth, Fin.val_succ]

end Gauge

namespace Ptolemy.CosetChains

open EquivariantChain Gauge

variable {n k : ℕ} {Φ Φ' : ∀ k, (Fin (k + 1) → SpecialLinearGroup (Fin n) ℂ) → CosetChains n k}

/-- The value of the filling on the tuples of partial products. -/
def barValue (Φ : ∀ k, (Fin (k + 1) → SpecialLinearGroup (Fin n) ℂ) → CosetChains n k) :
    ((Fin 3 → SpecialLinearGroup (Fin n) ℂ) →₀ ℤ) →+
      ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ) :=
  (value n).comp (linearCombination ℤ fun g => Φ 3 (Fin.partialProd g)).toAddMonoidHom

/-- The value on one tuple. -/
theorem barValue_single (g : Fin 3 → SpecialLinearGroup (Fin n) ℂ) (m : ℤ) :
    barValue Φ (single g m) = m • value n (Φ 3 (Fin.partialProd g)) := by
  show value n (linearCombination ℤ _ (single g m)) = _
  rw [linearCombination_single, map_zsmul]

/-- The partial products of elements of `N` lie in one coset. -/
theorem partialProd_mem {g : Fin k → SpecialLinearGroup (Fin n) ℂ}
    (hg : ∀ i, g i ∈ unipotentSubgroup n) (i : Fin (k + 1)) :
    (↑(Fin.partialProd g i : SpecialLinearGroup (Fin n) ℂ) :
      SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) =
        ↑(Fin.partialProd g 0 : SpecialLinearGroup (Fin n) ℂ) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j hj => rw [Fin.partialProd_succ, QuotientGroup.mk_mul_of_mem _ (hg j), hj]

/-- The values add up linearly. -/
theorem barValue_apply (z : (Fin 3 → SpecialLinearGroup (Fin n) ℂ) →₀ ℤ) :
    barValue Φ z = linearCombination ℤ (fun g => value n (Φ 3 (Fin.partialProd g))) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single g m => rw [barValue_single, linearCombination_single]

/-- The values vanish on boundaries. -/
theorem IsTupleMap.barValue_barBoundary (hΦ : IsTupleMap Φ)
    (z : (Fin 4 → SpecialLinearGroup (Fin n) ℂ) →₀ ℤ) : barValue Φ (barBoundary _ 3 z) = 0 := by
  rw [barValue_apply, linearCombination_barBoundary (F := fun x => value n (Φ 3 x))
    fun g x => (congrArg (value n) (hΦ.smul 3 g x)).trans (value_smul n g _)]
  generalize mapDomain Fin.partialProd z = c
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | single x m =>
    rw [← smul_single_one, map_smul, map_smul, TupleComplex.bdry_single, map_sum]
    refine smul_eq_zero_of_right m ?_
    have h := congrArg (value n) (hΦ.boundary 3 x)
    rw [value_boundary, map_sum] at h
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h.symm
    rw [map_smul, linearCombination_single, one_smul, map_zsmul]

/-- **The values do not depend on the filling.** -/
theorem IsTupleMap.barValue_eq (hΦ : IsTupleMap Φ) (hΦ' : IsTupleMap Φ')
    {z : (Fin 3 → SpecialLinearGroup (Fin n) ℂ) →₀ ℤ}
    (hz : ∀ g ∈ (barBoundary _ 2 z).support, ∀ i, g i ∈ unipotentSubgroup n) :
    barValue Φ z = barValue Φ' z := by
  classical
  have hlin : ∀ k (z : TupleComplex.Chain (SpecialLinearGroup (Fin n) ℂ) (k + 2)),
      linearCombination ℤ (fun x => TupleComplex.bdry _ (k + 1) (single x 1)) z =
        TupleComplex.bdry _ (k + 1) z := fun k z => by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | single x m => rw [linearCombination_single, ← map_smul, smul_single_one]
  have hcm : ∀ {Ψ : ∀ k, (Fin (k + 1) → SpecialLinearGroup (Fin n) ℂ) → CosetChains n k},
      IsTupleMap Ψ → IsChainMap (G := SpecialLinearGroup (Fin n) ℂ)
        (fun k x => TupleComplex.bdry _ (k + 1) (single x 1)) (CosetChains.boundary n) Ψ :=
    fun {Ψ} hΨ =>
    ⟨hΨ.smul, fun k x => by
      simp only [hΨ.boundary, TupleComplex.bdry_single, map_sum, map_smul,
        linearCombination_single, one_smul]⟩
  have key := value_eq_of_eqOn (G := SpecialLinearGroup (Fin n) ℂ)
    (S := fun k => Fin (k + 1) → SpecialLinearGroup (Fin n) ℂ)
    (d := fun k x => TupleComplex.bdry _ (k + 1) (single x 1)) (δ := CosetChains.boundary n)
    (ε := augmentation n)
    (fun k g x => by
      simp only [TupleComplex.bdry_single, mapDomain_finsetSum, mapDomain_smul, mapDomain_single]
      rfl)
    (fun k x => by rw [hlin, TupleComplex.bdry_bdry])
    (fun k g x hx => mul_eq_right.1 (congrFun hx 0))
    (boundary_smul n) (exists_boundary_eq n) (exists_boundary_eq_of_augmentation n)
    (hcm hΦ') (hcm hΦ) (fun x => by rw [hΦ.zero, hΦ'.zero])
    (fun k => {x | ∀ i, (x i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = x 0})
    (fun k g x hx i => congrArg (g • ·) (hx i))
    (fun k x hx y hy => by
      rw [TupleComplex.bdry_single] at hy
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hy)
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset (Finsupp.support_smul hi))]
      exact fun j => (hx _).trans (hx _).symm)
    (fun k x hx => by
      cases k with
      | zero => rw [hΦ.zero, hΦ'.zero]
      | succ k => rw [hΦ.coset k x hx, hΦ'.coset k x hx])
    (value n) (value_smul n) (value_boundary n) (n := 2) (c := mapDomain Fin.partialProd z)
    (fun q hq => by
      have e : ∀ {α β : Type} (f : α → β) (c : α →₀ ℤ),
          mapDomain f c = linearCombination ℤ (fun x => single (f x) (1 : ℤ)) c := fun f c => by
        simp only [linearCombination_apply, smul_single_one]
        rfl
      rw [hlin, e, ← linearCombination_barBoundary fun g x => by
        rw [Quotient.sound' (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)], ← e] at hq
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 (mapDomain_support hq)
      exact ⟨_, partialProd_mem (hz h hh), rfl⟩)
  rw [linearCombination_mapDomain, linearCombination_mapDomain] at key
  exact key

end Ptolemy.CosetChains

namespace Gauge

open Ptolemy Ptolemy.CosetChains

variable {n : ℕ}

/-- On relative cycles the integrals over a bar filling add up to values of fillings of tuples. -/
theorem IsBarFilling.exists_barValue {S : ∀ k, (Fin k → SpecialLinearGroup (Fin n) ℂ) →
    MatrixChain n k} (hS : IsBarFilling S) :
    ∃ Φ : ∀ k, (Fin (k + 1) → SpecialLinearGroup (Fin n) ℂ) → CosetChains n k, IsTupleMap Φ ∧
      ∀ z : (Fin 3 → SpecialLinearGroup (Fin n) ℂ) →₀ ℤ,
        (relativeGroupChains (unipotentSubgroup n)).d 3 2 (relativeGroupChains.mk _ 3 z) = 0 →
          QuotientAddGroup.mk (z.sum fun g m => m * (S 3 g).integral) = barValue Φ z := by
  obtain ⟨Φ, hΦ, E, hE, hv⟩ := hS.exists_isTupleMap
  refine ⟨Φ, hΦ, fun z hz => ?_⟩
  have key : ∀ z : (Fin 3 → SpecialLinearGroup (Fin n) ℂ) →₀ ℤ, barValue Φ z =
      QuotientAddGroup.mk (z.sum fun g m => m * (S 3 g).integral) +
        linearCombination ℤ E (barBoundary _ 2 z) := fun z => by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, map_add, map_add, ha, hb, sum_add_index' (by simp)
        fun _ _ _ => by push_cast; ring, QuotientAddGroup.mk_add]
      abel
    | single g m =>
      rw [barValue_single, hv, sum_single_index (by simp), ← smul_single_one g m, map_smul,
        map_smul, barBoundary_single, smul_add, ← zsmul_eq_mul]
      simp only [map_add, map_sum, map_smul, linearCombination_single, one_smul]
      rfl
  rw [relativeGroupChains.d_mk, relativeGroupChains.mk_eq_zero_iff] at hz
  have h0 : linearCombination ℤ E (barBoundary _ 2 z) = 0 := by
    rw [linearCombination_apply]
    exact Finset.sum_eq_zero fun g hg => smul_eq_zero_of_right _ (hE g (hz g hg))
  rw [key, h0, add_zero]

/-- **There is exactly one Cheeger–Chern–Simons class.** -/
theorem existsUnique_isCheegerChernSimonsClass (n : ℕ) :
    ∃! c, IsCheegerChernSimonsClass (n := n) c := by
  obtain ⟨S, hS⟩ := exists_isBarFilling n
  obtain ⟨Φ, hΦ, hv⟩ := hS.exists_barValue
  obtain ⟨c, hc⟩ := relativeGroupHomology.exists_hom (unipotentSubgroup n) (barValue Φ)
    (fun g hg => by
      rw [barValue_single, hΦ.coset 2 _ (partialProd_mem hg), map_zero, smul_zero])
    hΦ.barValue_barBoundary
  refine ⟨c, ⟨S, hS, fun z hz => (hc z hz).trans (hv z hz).symm⟩, fun c' ⟨S', hS', hc'⟩ => ?_⟩
  obtain ⟨Φ', hΦ', hv'⟩ := hS'.exists_barValue
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨z, hz, rfl⟩ := relativeGroupHomology.exists_ofChain _ x
  rw [hc' z hz, hc z hz, hv' z hz]
  rw [relativeGroupChains.d_mk, relativeGroupChains.mk_eq_zero_iff] at hz
  exact hΦ'.barValue_eq hΦ hz

end Gauge

end
