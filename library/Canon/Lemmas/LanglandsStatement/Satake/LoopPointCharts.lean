/-
Closed points of loops in the charts of the lattice ambient.
-/
import Canon.LanglandsStatement.Satake.SchubertVariety
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Representable
import Canon.Lemmas.LanglandsStatement.Satake.AmbientCharts
import Canon.Lemmas.LanglandsStatement.Satake.WindowEquations
import Mathlib.RingTheory.Nullstellensatz

/-!
# Points of loops in charts

The closed point of a loop is the point `x` of a chart exactly when its windows are the row spans
of the matrices of `x`.

## Main results

* `MatrixRealisation.loopClosedPoint_eq_standardChart_iff`: that criterion.
* `MatrixRealisation.loopClosedPoint_eq_iff_window_eq`: points of loops are their windows.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial
open scoped Matrix

universe u

namespace MvPolynomial

/-- Points of affine space are determined by their ideals. -/
theorem pointToPoint_injective {k : Type*} [Field k] {σ : Type*} :
    Function.Injective (MvPolynomial.pointToPoint (k := k) (K := k) (σ := σ)) := fun x y h => by
  funext i
  have h1 : MvPolynomial.X i - MvPolynomial.C (x i) ∈
      (MvPolynomial.pointToPoint (k := k) y).asIdeal := h ▸ by
    change MvPolynomial.X i - MvPolynomial.C (x i) ∈ MvPolynomial.vanishingIdeal k {x}
    simp [MvPolynomial.mem_vanishingIdeal_iff]
  change MvPolynomial.X i - MvPolynomial.C (x i) ∈ MvPolynomial.vanishingIdeal k {y} at h1
  simpa [MvPolynomial.mem_vanishingIdeal_iff, sub_eq_zero, eq_comm] using h1

end MvPolynomial

namespace Grassmannian

variable {K : Type u} [Field K] {ι : Type u} [Fintype ι] {d : ℕ}

/-- Matrices giving the same point have the same row span. -/
theorem span_row_eq_of_chartPoint_eq {k : Type u} [CommRing k] [Algebra k K]
    {M M' : Matrix (Fin d) ι K} {J J' : Fin d → ι} {h : IsUnit (M.submatrix id J).det}
    {h' : IsUnit (M'.submatrix id J').det}
    (he : chartPoint (k := k) M J h = chartPoint M' J' h') :
    Submodule.span K (Set.range M.row) = Submodule.span K (Set.range M'.row) := by
  have hle : ∀ {M M' : Matrix (Fin d) ι K} {J J' : Fin d → ι}
      {h : IsUnit (M.submatrix id J).det} {h' : IsUnit (M'.submatrix id J').det},
      chartPoint (k := k) M J h = chartPoint M' J' h' →
        Submodule.span K (Set.range M'.row) ≤ Submodule.span K (Set.range M.row) := by
    intro M M' J J' h h' he
    have h'' := isUnit_minor_of_chartPoint_eq he
    have key := normalize_eq_of_chartPoint_eq (k := k) (M := M) (M' := M') (J := J') (h := h'')
      (h' := h') ((point_eq_point M _ _ _ _ _ _).trans he)
    have hM' : M' = M'.submatrix id J' * (M.submatrix id J')⁻¹ * M := by
      rw [Matrix.mul_assoc, key, Matrix.mul_nonsing_inv_cancel_left _ _ h']
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, rfl⟩
    refine (Submodule.mem_span_range_iff_exists_fun K).2
      ⟨(M'.submatrix id J' * (M.submatrix id J')⁻¹) a, funext fun i => ?_⟩
    conv_rhs => rw [hM']
    simp [Matrix.mul_apply, Matrix.row]
  exact le_antisymm (hle he.symm) (hle he)

end Grassmannian

namespace LanglandsStatement.MatrixRealisation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {N : ℕ} {d : ρ.AmbientDim N} {J : ∀ j, Fin (d j) → ρ.Slots j N}
  (hJ : ∀ j, Function.Injective (J j))

theorem isUnit_det_pointMatrix (hJ : ∀ j, Function.Injective (J j))
    (x : Grassmannian.ProductVariables J → k) (j : Fin ρ.count) :
    IsUnit ((ρ.pointMatrix J x j).submatrix id (J j)).det := by
  rw [ρ.pointMatrix_submatrix hJ, Matrix.det_one]
  exact isUnit_one

/-- The evaluation at a point followed by the chart is the point of the matrices. -/
theorem map_aeval_standardChart (x : Grassmannian.ProductVariables J → k) :
    Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := k) x).toRingHom) ≫
        ρ.standardChart N k hJ =
      ρ.ambientPoint N (ρ.pointMatrix J x) J (ρ.isUnit_det_pointMatrix hJ x) := by
  rw [standardChart, ρ.map_ambientPoint (K := k) N _ _ _ _
    fun j => ρ.isUnit_det_map_productNormal N k hJ _ j]
  rfl

theorem aeval_closedPoint (x : Grassmannian.ProductVariables J → k) :
    (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := k) x).toRingHom)).base
      (IsLocalRing.closedPoint k) = MvPolynomial.pointToPoint x := by
  refine PrimeSpectrum.ext ?_
  change Ideal.comap (MvPolynomial.aeval (R := k) x).toRingHom (IsLocalRing.maximalIdeal k) =
    MvPolynomial.vanishingIdeal k {x}
  ext f
  simp [IsLocalRing.maximalIdeal_eq_bot, MvPolynomial.mem_vanishingIdeal_iff]

/-- The map of a subspace is that of any frame of it. -/
theorem subspacePoint_left_eq {ι : Type u} [Fintype ι] {d : Fin (Fintype.card ι + 1)}
    {M : Matrix (Fin d) ι k} {J : Fin d → ι} (hM : IsUnit (M.submatrix id J).det)
    (W : Submodule k (ι → k)) (h : Module.finrank k W < Fintype.card ι + 1)
    (hW : W = Submodule.span k (Set.range M.row)) :
    (subspacePoint (k := k) W h).left =
      Grassmannian.chartPoint (k := k) M J hM ≫ latticeFactorι k ι d := by
  classical
  have hli : ∀ {e : ℕ} {A : Matrix (Fin e) ι k} {I : Fin e → ι},
      IsUnit (A.submatrix id I).det →
        Module.finrank k (Submodule.span k (Set.range A.row)) = e := by
    intro e A I hA
    have hA' : LinearIndependent k A.row := by
      refine Fintype.linearIndependent_iff.2 fun c hc a => ?_
      exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hA.ne_zero
        (funext fun b => by
          simpa [Matrix.vecMul, dotProduct, Matrix.row] using congrFun hc (I b))) a
    rw [finrank_span_eq_card hA', Fintype.card_fin]
  have key : ∀ (e : Fin (Fintype.card ι + 1)) (A : Matrix (Fin e) ι k) (I : Fin e → ι)
      (hA : IsUnit (A.submatrix id I).det),
      Submodule.span k (Set.range A.row) = Submodule.span k (Set.range M.row) →
        Grassmannian.chartPoint (k := k) A I hA ≫ latticeFactorι k ι e =
          Grassmannian.chartPoint (k := k) M J hM ≫ latticeFactorι k ι d := by
    intro e A I hA hAM
    have he : (e : ℕ) = (d : ℕ) := by rw [← hli hA, ← hli hM, hAM]
    obtain rfl : e = d := Fin.ext he
    exact congrArg (· ≫ latticeFactorι k ι _) (Grassmannian.chartPoint_eq_of_span_eq hA hM hAM)
  have hspec := (Grassmannian.exists_frame W).choose_spec.choose_spec
  exact key ⟨Module.finrank k W, h⟩ (Grassmannian.exists_frame W).choose
    (Grassmannian.exists_frame W).choose_spec.choose hspec.1 (hspec.2.trans hW)

theorem loopPoint_left_factor (g : LoopGroup k H k) (j : Fin ρ.count) :
    (ρ.loopPoint N g).left ≫ ρ.ambientFactor N k j =
      (subspacePoint (k := k) (ρ.window N g j) (ρ.finrank_window_lt N g j)).left :=
  over_pi_lift_left _ j

theorem loopPoint_left_eq_ambientPoint (x : Grassmannian.ProductVariables J → k)
    {g : LoopGroup k H k}
    (h : ∀ j, ρ.window N g j = Submodule.span k (Set.range (ρ.pointMatrix J x j).row)) :
    (ρ.loopPoint N g).left =
      ρ.ambientPoint N (ρ.pointMatrix J x) J (ρ.isUnit_det_pointMatrix hJ x) := by
  refine ρ.ambient_hom_ext N ?_ fun j => ?_
  · rw [ambientPoint_hom]
    exact Over.w (ρ.loopPoint N g)
  · rw [loopPoint_left_factor, ambientPoint_factor]
    exact subspacePoint_left_eq _ _ _ (h j)

theorem window_eq_of_loopPoint_eq (x : Grassmannian.ProductVariables J → k) {g : LoopGroup k H k}
    (h : (ρ.loopPoint N g).left =
      ρ.ambientPoint N (ρ.pointMatrix J x) J (ρ.isUnit_det_pointMatrix hJ x)) (j : Fin ρ.count) :
    ρ.window N g j = Submodule.span k (Set.range (ρ.pointMatrix J x j).row) := by
  obtain ⟨d', J', hJ', x', hx'⟩ := ρ.exists_pointMatrix g N
  rw [ρ.loopPoint_left_eq_ambientPoint hJ' x' hx'] at h
  have hj := congrArg (· ≫ ρ.ambientFactor N k j) h
  simp only [ambientPoint_factor] at hj
  have hd : d' j = d j :=
    latticeFactorι_eq k (ρ.Slots j N)
      (z := (Grassmannian.chartPoint (k := k) (ρ.pointMatrix J' x' j) (J' j)
        (ρ.isUnit_det_pointMatrix hJ' x' j)).base (IsLocalRing.closedPoint k))
      (z' := (Grassmannian.chartPoint (k := k) (ρ.pointMatrix J x j) (J j)
        (ρ.isUnit_det_pointMatrix hJ x j)).base (IsLocalRing.closedPoint k))
      (congrArg (fun f => f.base (IsLocalRing.closedPoint k)) hj)
  rw [hx' j]
  revert hj
  generalize ρ.isUnit_det_pointMatrix hJ' x' j = u'
  generalize ρ.pointMatrix J' x' j = M' at u' ⊢
  generalize J' j = C' at u' ⊢
  revert u' M' C'
  generalize d' j = e at hd ⊢
  subst hd
  exact fun M' C' u' hj => Grassmannian.span_row_eq_of_chartPoint_eq
    ((cancel_mono (latticeFactorι k (ρ.Slots j N) _)).1 hj)

include hJ in
/-- **The closed point of a loop in a chart.** -/
theorem loopClosedPoint_eq_standardChart_iff (g : LoopGroup k H k)
    (x : Grassmannian.ProductVariables J → k) :
    ρ.loopClosedPoint N g = ρ.standardChart N k hJ (MvPolynomial.pointToPoint x) ↔
      ∀ j, ρ.window N g j = Submodule.span k (Set.range (ρ.pointMatrix J x j).row) := by
  have hval : ∀ x' : Grassmannian.ProductVariables J → k, (ρ.loopPoint N g).left =
      ρ.ambientPoint N (ρ.pointMatrix J x') J (ρ.isUnit_det_pointMatrix hJ x') →
      ρ.loopClosedPoint N g = ρ.standardChart N k hJ (MvPolynomial.pointToPoint x') := by
    intro x' h'
    rw [loopClosedPoint, h', ← ρ.map_aeval_standardChart hJ]
    rw [← aeval_closedPoint]
    rfl
  refine ⟨fun h => ?_, fun h => hval x (ρ.loopPoint_left_eq_ambientPoint hJ x h)⟩
  have := ρ.isOpenImmersion_standardChart N k hJ
  have hrange : Set.range (ρ.loopPoint N g).left ⊆ Set.range (ρ.standardChart N k hJ) := by
    rintro _ ⟨z, rfl⟩
    obtain rfl : z = IsLocalRing.closedPoint k := Subsingleton.elim (α := PrimeSpectrum k) _ _
    exact ⟨_, h.symm⟩
  obtain ⟨φ, hφ⟩ := Spec.map_surjective
    (IsOpenImmersion.lift (ρ.standardChart N k hJ) (ρ.loopPoint N g).left hrange)
  have hfac : Spec.map φ ≫ ρ.standardChart N k hJ = (ρ.loopPoint N g).left := by
    rw [hφ, IsOpenImmersion.lift_fac]
  have hw := congrArg (· ≫ (ρ.latticeAmbient N k).hom) hfac
  simp only [Category.assoc, standardChart_hom] at hw
  rw [← Spec.map_comp, show (ρ.loopPoint N g).left ≫ (ρ.latticeAmbient N k).hom = _ from
    Over.w (ρ.loopPoint N g)] at hw
  have hc := Spec.map_injective hw
  let φ' : MvPolynomial (Grassmannian.ProductVariables J) k →ₐ[k] k :=
    { φ.hom with commutes' := fun c => RingHom.congr_fun (congrArg CommRingCat.Hom.hom hc) c }
  have hφ' : φ = CommRingCat.ofHom (MvPolynomial.aeval (R := k) fun p => φ' (X p)).toRingHom := by
    refine Eq.trans ?_ (congrArg (fun f : MvPolynomial _ k →ₐ[k] k =>
      CommRingCat.ofHom f.toRingHom) (MvPolynomial.aeval_unique φ'))
    rfl
  rw [hφ', ρ.map_aeval_standardChart hJ] at hfac
  have h2 := h.symm.trans (hval _ hfac.symm)
  have h3 := MvPolynomial.pointToPoint_injective
    ((ρ.standardChart N k hJ).isOpenEmbedding.injective h2)
  rw [h3]
  exact ρ.window_eq_of_loopPoint_eq hJ _ hfac.symm

/-- Two loops give one point exactly when they have the same windows. -/
theorem loopClosedPoint_eq_iff_window_eq {g g' : LoopGroup k H k} :
    ρ.loopClosedPoint N g = ρ.loopClosedPoint N g' ↔
      ∀ j, ρ.window N g j = ρ.window N g' j := by
  obtain ⟨d, J, hJ, x, hx⟩ := ρ.exists_pointMatrix g' N
  rw [(ρ.loopClosedPoint_eq_standardChart_iff hJ g' x).2 hx,
    ρ.loopClosedPoint_eq_standardChart_iff hJ g x]
  exact forall_congr' fun j => by rw [hx j]

end LanglandsStatement.MatrixRealisation

end
