/-
The determinants of values of sections detect general covectors.
-/
import Canon.Lemmas.LanglandsTheory.CartanPosition.Section
import Canon.Lemmas.FurtherProofs.BundleQuotient.ThetaValues
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Covectors
import Canon.Lemmas.FurtherProofs.SemistableCriterion.RowCohomology

/-!
# Determinants and general covectors

For a bundle associated with a torsor the covectors at the marked points are general exactly if the
determinant `theta` is not zero.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.toFibre₀_mem_twist_iff`: rows without value at a point.
* `BundleQuotient.Setting.exists_place`: the places of the marked points.
* `BundleQuotient.Setting.isGeneral_iff`: the determinant and general covectors.
-/

noncomputable section

open AlgebraicSet CurveField Module TensorProduct
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

/-- The elements that are not invertible at a place have a zero there. -/
theorem CurveField.mem_ordGE_one {k K : Type*} [Field k] [Field K] [Algebra k K] {x : Place k K}
    {f : K} (hf : f ∈ x.ring.nonunits) : f ∈ ordGE x 1 :=
  (x.ring.mem_nonunits_iff_or.1 hf).imp_right fun h ↦ by
    have := ord_neg_of_notMem x h
    rw [ord_inv] at this
    omega

namespace HopfAlgebra.AffineTorsor

variable {k H B K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [Field K] (P : AffineTorsor k H B)

/-- **Points of a torsor** over a point of the base with values in an algebraically closed field. -/
theorem exists_algHom_apply_eq [IsAlgClosed K] [Algebra k K] [Algebra.FinitePresentation k H]
    (e : B →ₐ[k] K) : ∃ p : P →ₐ[k] K, ∀ b, p (algebraMap B P b) = e b := by
  let _ := e.toRingHom.toAlgebra
  have : IsScalarTower k B K := .of_algebraMap_eq fun a ↦ (e.commutes a).symm
  have := P.isTorsor.faithfullyFlat
  have := P.isTorsor.finitePresentation
  have : Nontrivial (K ⊗[B] P.A) := Module.FaithfullyFlat.rTensor_nontrivial B P.A K
  obtain ⟨z⟩ := LanglandsTheory.exists_algHom_of_finiteType (k := K) (B := K ⊗[B] P.A)
  let p : P →ₐ[B] K := (z.restrictScalars B).comp Algebra.TensorProduct.includeRight
  exact ⟨p.restrictScalars k, p.commutes⟩

variable [Algebra K B] {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
  {p : P →+* K} {e : B →ₐ[K] K} (hp : ∀ b, p (algebraMap B P b) = e b)

include hc hp

/-- Rows take all values at a point of the torsor. -/
theorem exists_rows_forall_apply_eq (u : Fin n → K) : ∃ v : P.rows c, ∀ i, p (v.1 i) = u i := by
  have h (z) : ∃ v : P.rows c, ∀ i, p (v.1 i) = p (P.isTorsor.rowsMap c z i) := by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, fun i ↦ by simp⟩
    | add y z hy hz =>
      obtain ⟨v, hv⟩ := hy
      obtain ⟨w, hw⟩ := hz
      exact ⟨v + w, fun i ↦ by simp [hv, hw]⟩
    | tmul y w =>
      refine ⟨algebraMap K B (p y) • ⟨w.1, w.2⟩, fun i ↦ ?_⟩
      rw [RightComodule.IsAlgebraCoaction.IsTorsor.rowsMap_tmul]
      simp [Algebra.smul_def, hp]
  obtain ⟨z, hz⟩ := (P.isTorsor.bijective_rowsMap hc).2
    fun i ↦ algebraMap B P (algebraMap K B (u i))
  obtain ⟨v, hv⟩ := h z
  exact ⟨v, fun i ↦ by rw [hv, hz, hp, e.commutes]; rfl⟩

/-- Rows without value at a point of the torsor. -/
theorem mem_ker_smul_top {v : P.rows c} (hv : ∀ i, p (v.1 i) = 0) :
    v ∈ RingHom.ker e • (⊤ : Submodule B (P.rows c)) := by
  let N : Submodule B (P.rows c) := RingHom.ker e • ⊤
  have hN (b : B) (w : P.rows c) : N.mkQ (algebraMap K B (e b) • w) = b • N.mkQ w := by
    refine (Submodule.Quotient.eq N).2 ?_
    rw [show algebraMap K B (e b) • w - b • w = (algebraMap K B (e b) - b) • w from
      (sub_smul _ _ _).symm]
    exact Submodule.smul_mem_smul (by simp [RingHom.mem_ker]) trivial
  let Φ : P ⊗[B] P.rows c →ₗ[B] P.rows c ⧸ N := TensorProduct.lift <|
    LinearMap.mk₂ B (fun y w ↦ N.mkQ (algebraMap K B (p y) • w))
      (fun y z w ↦ by simp [add_smul])
      (fun b y w ↦ by
        rw [Algebra.smul_def, map_mul, hp, map_mul, mul_smul, hN, map_smul])
      (fun y w w' ↦ by simp)
      fun b y w ↦ by rw [smul_comm, map_smul]
  have hΦ (y : P) (z) : Φ (y • z) = algebraMap K B (p y) • Φ z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => rw [smul_add, map_add, map_add, hz, hz', smul_add]
    | tmul x w =>
      rw [smul_tmul']
      simp [Φ, mul_smul]
  let R : P ⊗[B] P.rows c →ₗ[P] Fin n → P := P.isTorsor.rowsMap c
  have hR : Function.Bijective R := P.isTorsor.bijective_rowsMap hc
  choose z hz using fun i ↦ hR.2 (Pi.single i 1)
  have h : (1 : P) ⊗ₜ[B] v = ∑ i, v.1 i • z i :=
    hR.1 <| (P.isTorsor.rowsMap_tmul 1 v).trans <| by
      simp only [map_sum, map_smul, hz]
      exact funext fun i ↦ by simp [Pi.single_apply]
  have h' := congrArg Φ h
  rw [map_sum, Finset.sum_eq_zero fun i _ ↦ by rw [hΦ, hv, map_zero, zero_smul]] at h'
  refine (Submodule.Quotient.mk_eq_zero N).1 (Eq.trans ?_ h')
  simp [Φ]

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H K F : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [Field K]
  [IsAlgClosed K] [Algebra k K] [Field F] [Algebra k F] [Algebra K F] [IsScalarTower k K F]
  {C : TwoChartCurve k} [IsDedekindDomain (K ⊗[k] C.A₀)] [IsDedekindDomain (K ⊗[k] C.A₁)]
  (T : TwoChartTorsor H C K) {ψ : K ⊗[k] C.A →ₐ[K] F} (hψ : TwoChartCurve.IsFunctionField ψ)
  {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)

include hψ hc

/-- **Rows without value at a point of the torsor** are those without value at its place. -/
theorem toFibre₀_mem_twist_iff {x : Place K F} (hx : ψ (C.coord K) ∈ x.ring) {p : T.P₀ →+* K}
    {e : K ⊗[k] C.A₀ →ₐ[K] K} (hp : ∀ b, p (algebraMap _ T.P₀ b) = e b)
    (he : ∀ b, e b = 0 → ψ (C.res₀ K b) ∈ x.ring.nonunits) (v : T.P₀.rows c) :
    T.toFibre₀ ψ c v ∈ twist (T.lattice ψ c) (-Finsupp.single x 1) x ↔
      ∀ i, p (v.1 i) = 0 := by
  have := hψ.isCurveField
  have := T.finiteDimensional_fibre ψ hc
  have hL := T.isLatticeFamily_lattice hψ hc
  let N := twist (T.lattice ψ c) (-Finsupp.single x 1) x
  have hmem (w : T.P₀.rows c) : T.toFibre₀ ψ c w ∈ T.lattice ψ c x :=
    (T.mem_range_toFibre₀_iff hψ hc _).1 ⟨w, rfl⟩ x hx
  have hzero (w : T.P₀.rows c) (hw : ∀ i, p (w.1 i) = 0) : T.toFibre₀ ψ c w ∈ N := by
    refine Submodule.smul_induction_on (T.P₀.mem_ker_smul_top hc hp hw)
      (fun b hb w _ ↦ ?_) fun a b ha hb ↦ by rw [map_add]; exact add_mem ha hb
    rw [T.toFibre₀_smul]
    exact smul_mem_twist_single hL (mem_ordGE_one (he b hb)) (hmem w)
  refine ⟨fun hv ↦ ?_, hzero v⟩
  choose u hu using fun j ↦ T.P₀.exists_rows_forall_apply_eq hc hp (Pi.single j 1)
  have hmap (a : K) (w : T.P₀.rows c) :
      T.toFibre₀ ψ c (algebraMap K (K ⊗[k] C.A₀) a • w) = a • T.toFibre₀ ψ c w := by
    rw [T.toFibre₀_smul, (C.res₀ K).commutes, ψ.commutes, algebraMap_smul]
  have hval (a : K) (w : T.P₀.rows c) (i) :
      p ((algebraMap K (K ⊗[k] C.A₀) a • w).1 i) = a * p (w.1 i) := by
    rw [Submodule.coe_smul, Pi.smul_apply, Algebra.smul_def, map_mul, hp, e.commutes]
    rfl
  have hsum (w : T.P₀.rows c) : N.mkQ (T.toFibre₀ ψ c w) =
      ∑ j, p (w.1 j) • N.mkQ (T.toFibre₀ ψ c (u j)) := by
    have h := hzero (w - ∑ j, algebraMap K (K ⊗[k] C.A₀) (p (w.1 j)) • u j) fun i ↦ by
      rw [Submodule.coe_sub, Submodule.coe_sum, Pi.sub_apply, Finset.sum_apply, map_sub, map_sum,
        sub_eq_zero]
      simp only [hval, hu]
      simp [Pi.single_apply]
    rw [map_sub, map_sum] at h
    simp only [hmap] at h
    refine ((Submodule.Quotient.eq N).2 h).trans ?_
    exact (map_sum N.mkQ _ _).trans (Finset.sum_congr rfl fun j _ ↦ map_smul N.mkQ _ _)
  have hle : (T.lattice ψ c x).map N.mkQ ≤
      Submodule.span K (Set.range fun j ↦ N.mkQ (T.toFibre₀ ψ c (u j))) := by
    rw [T.lattice_eq₀ hx, generatedLattice, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨f, hf, w, rfl⟩, rfl⟩
    obtain ⟨a, ha⟩ := exists_sub_algebraMap_ord_pos x hf
    have h := smul_mem_twist_single hL (a := f - algebraMap K F a)
      (ha.imp sub_eq_zero.2 fun h ↦ h) (hmem w)
    rw [sub_smul, algebraMap_smul] at h
    rw [show N.mkQ (f • T.toFibre₀ ψ c w) = a • N.mkQ (T.toFibre₀ ψ c w) from
      (Submodule.Quotient.eq N).2 h, hsum]
    exact Submodule.smul_mem _ _ (sum_mem fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  have hli : LinearIndependent K fun j ↦ N.mkQ (T.toFibre₀ ψ c (u j)) := by
    have h := (quotDim_twist_single hL x).2
    rw [quotDim_eq_finrank_map, T.finrank_fibre ψ hc] at h
    have := FiniteDimensional.span_of_finite K
      (Set.finite_range fun j ↦ N.mkQ (T.toFibre₀ ψ c (u j)))
    rw [linearIndependent_iff_card_le_finrank_span, Fintype.card_fin]
    exact h.ge.trans (Submodule.finrank_mono hle)
  exact Fintype.linearIndependent_iff.1 hli _
    ((hsum v).symm.trans ((Submodule.Quotient.mk_eq_zero N).2 hv))

end ClassicalLanglands.BunG.TwoChartTorsor

namespace BundleQuotient.Setting

variable {k H K F : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {C : TwoChartCurve k} (D : Setting C H) [Field K] [IsAlgClosed K] [Algebra k K]
  [IsDedekindDomain (K ⊗[k] C.A₀)] [IsDedekindDomain (K ⊗[k] C.A₁)] [Field F] [Algebra K F]
  {ψ : K ⊗[k] C.A →ₐ[K] F} (hψ : TwoChartCurve.IsFunctionField ψ)
include hψ

/-- **The places of the marked points.** -/
theorem exists_place : ∃ x : Fin (D.r * D.e) → Place K F, Function.Injective x ∧
    ∀ i, ψ (C.coord K) ∈ (x i).ring ∧
      ∀ b, D.eval i b = 0 → ψ (C.res₀ K b) ∈ (x i).ring.nonunits := by
  have := hψ.isCurveField
  have h (i : Fin (D.r * D.e)) : ∃ x : Place K F, ψ (C.coord K) ∈ x.ring ∧
      ∀ b ∈ RingHom.ker (D.eval (R := K) i), ψ (C.res₀ K b) ∈ x.ring.nonunits :=
    exists_place_of_ideal hψ.transcendental (ψ := (ψ.comp (C.res₀ K) : K ⊗[k] C.A₀ →+* F))
      (hψ.injective.comp (C.res₀_injective K)) hψ.mem_range_iff₀ (RingHom.ker_ne_top _)
  choose x hx hxI using h
  refine ⟨x, fun i j hij ↦ D.injective_x (AlgHom.ext fun a ↦ ?_), fun i ↦ ⟨hx i, hxI i⟩⟩
  have hz (i) : ψ (C.res₀ K (1 ⊗ₜ a)) - algebraMap K F (algebraMap k K (D.x i a)) ∈
      ordGE (x i) 1 := by
    rw [← ψ.commutes, ← (C.res₀ K).commutes, ← map_sub, ← map_sub]
    refine mem_ordGE_one (hxI i _ ?_)
    simp [RingHom.mem_ker, eval, Algebra.ofId_apply]
  have h := sub_mem (hij ▸ hz j) (hz i)
  rw [sub_sub_sub_cancel_left, ← map_sub, ← map_sub, mem_ordGE, ord_algebraMap] at h
  simpa [sub_eq_zero] using h

/-- **The determinant is not zero** exactly if the covectors are general. -/
theorem isGeneral_iff [Algebra k F] [IsScalarTower k K F] [Algebra.FinitePresentation k H]
    {T : TwoChartTorsor H C K} {w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c}
    (hw : T.IsFrame D.c D.m w) {G₀ G₁} (hG : T.IsGram D.σ w G₀ G₁) {P : Place K F →₀ ℤ}
    (hP₀ : ∀ x, ψ (C.coord K) ∈ x.ring → P x = 0)
    (hP₁ : ∀ x, (ψ (C.coord K))⁻¹ ∈ x.ring → P x = -ord x (ψ (C.coord K)))
    {x : Fin (D.r * D.e) → Place K F} (hx : ∀ i, ψ (C.coord K) ∈ (x i).ring ∧
      ∀ b, D.eval i b = 0 → ψ (C.res₀ K b) ∈ (x i).ring.nonunits)
    (l : Fin (D.r * D.e) → Fin D.r → k) :
    IsGeneral (T.lattice ψ D.c) (D.m • P) x (fun i p ↦ algebraMap k K (l i p)) ↔
      D.theta l l G₀ ≠ 0 := by
  choose p hp using fun i ↦ T.P₀.exists_algHom_apply_eq ((D.eval (R := K) i).restrictScalars k)
  have hc := D.isComatrix
  obtain ⟨hli, hspan⟩ := (T.isFrame_iff_linearIndependent hψ hc hP₀ hP₁ D.m hw.mem).1 hw
  have htw (i) : twist (T.lattice ψ D.c) (D.m • P - Finsupp.single (x i) 1) (x i) =
      twist (T.lattice ψ D.c) (-Finsupp.single (x i) 1) (x i) := by
    simp [twist, hP₀ _ (hx i).1]
  have hkey (u : Fin D.r → Fin D.a → K) (i) : ∑ t, algebraMap k K (l i t) •
      ∑ j, u t j • T.toFibre₀ ψ D.c (w j).1 ∈
        twist (T.lattice ψ D.c) (D.m • P - Finsupp.single (x i) 1) (x i) ↔
      ∀ s, ∑ t, ∑ j, algebraMap k K (l i t) * u t j * p i ((w j).1.1 s) = 0 := by
    have h : ∑ t, algebraMap k K (l i t) • ∑ j, u t j • T.toFibre₀ ψ D.c (w j).1 =
        T.toFibre₀ ψ D.c (∑ j, T.baseSMul D.c (∑ t, algebraMap k K (l i t) * u t j) (w j)).1 := by
      rw [T.toFibre₀_sum_baseSMul]
      simp only [Finset.smul_sum, Finset.sum_smul, smul_smul]
      exact Finset.sum_comm
    rw [h, htw, T.toFibre₀_mem_twist_iff hψ hc (hx i).1 (p := (p i : T.P₀ →+* K)) (e := D.eval i)
      (hp i) (hx i).2]
    refine forall_congr' fun s ↦ ?_
    rw [Finset.sum_comm, Prod.fst_sum, Submodule.coe_sum, Finset.sum_apply, map_sum]
    refine iff_of_eq (congrArg (· = 0) (Finset.sum_congr rfl fun j _ ↦ ?_))
    rw [← Finset.sum_mul, TwoChartTorsor.baseSMul, Submodule.coe_smul, Pi.smul_apply,
      Algebra.smul_def, map_mul, RingHom.coe_coe, hp]
    exact congrArg (· * _) ((D.eval i).commutes _)
  rw [D.theta_ne_zero_iff hG hp]
  constructor
  · intro h u hu
    have h' := h (fun t ↦ ∑ j, u t j • T.toFibre₀ ψ D.c (w j).1) (fun t ↦ ?_)
      fun i ↦ (hkey u i).2 (hu i)
    · exact funext fun t ↦ funext (Fintype.linearIndependent_iff.1 hli _ (congrFun h' t))
    · rw [← hspan]
      exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro h s hs hsum
    rw [← hspan] at hs
    choose u hu using fun t ↦ (Submodule.mem_span_range_iff_exists_fun K).1 (hs t)
    obtain rfl : (fun t ↦ ∑ j, u t j • T.toFibre₀ ψ D.c (w j).1) = s := funext hu
    have := h u fun i ↦ (hkey u i).1 (hsum i)
    simp [this, Pi.zero_def]

end BundleQuotient.Setting
