/-
Charts of the lattice ambient in the Plücker coordinates of the model band.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Cone.LinearRatio
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Topology
import Canon.Lemmas.LanglandsStatement.Satake.WindowEquations

/-!
# Charts in Plücker coordinates

The matrices of a point of a chart of the lattice ambient give a vector of minors, polynomial in
the point; the Plücker point of a bounded loop in the model representation is that of the point
exactly when its windows are the row spans, which happens for some point exactly where one linear
form is non-zero, and the point is then given by ratios of linear forms to it.

## Main results

* `Grassmannian.minors_mul_right`: the minors of a product with a matrix on the right.
* `MatrixRealisation.degree_eq_zero_of_isBounded`: bounded loops have degree zero.
* `MatrixRealisation.exists_chartPlucker`: the charts.
-/

noncomputable section

open Matrix MvPolynomial
open AlgebraicGeometry (LoopGroup)
open LaurentSeries (bandWindow InBand)

universe u

namespace Grassmannian

/-- The minors of `A * B` are linear in those of `A`. -/
theorem minors_mul_right {k : Type*} [Field k] {ι κ : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (A : Matrix (Fin d) ι k) (B : Matrix ι κ k) (I : Fin d → κ) :
    minors (A * B) I = ∑ f : Fin d → ι, (∏ a, B (f a) (I a)) * minors A f := by
  have h : ((A * B).submatrix id I)ᵀ = fun a => ∑ q, B q (I a) • Aᵀ q := by
    ext a i
    simp [Matrix.mul_apply, mul_comm]
  rw [minors, ← Matrix.det_transpose, h]
  refine ((Matrix.detRowAlternating (R := k) (n := Fin d)).toMultilinearMap.map_sum
    fun a q => B q (I a) • Aᵀ q).trans (Finset.sum_congr rfl fun f _ => ?_)
  rw [MultilinearMap.map_smul_univ, smul_eq_mul, minors, ← Matrix.det_transpose]
  rfl

/-- A subspace cut out by a matrix with a non-zero maximal minor has that codimension. -/
theorem finrank_quotient_of_presents {k : Type*} [Field k] {ι : Type*} [Fintype ι] {m : ℕ}
    {A : Matrix (Fin m) ι k} {W : Submodule k (ι → k)} (h : Presents A W) :
    Module.finrank k ((ι → k) ⧸ W) = m := by
  classical
  obtain ⟨I, hI⟩ := h.exists_isUnit_minor
  obtain ⟨S, hS⟩ := exists_rightInverse hI
  rw [h.eq_ker, (A.mulVecLin.quotKerEquivOfSurjective fun w => ⟨S *ᵥ w, by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hS, Matrix.one_mulVec]⟩).finrank_eq,
    Module.finrank_pi, Fintype.card_fin]

end Grassmannian

namespace LanglandsStatement.MatrixRealisation

attribute [local instance] AffineVariety.zariskiTopology AffineVariety.projectiveTopology

open Grassmannian (minors Presents ProductVariables productNormal pluckerPoint)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {ι Λ₁ Λ₂ : Type*} [AddCommGroup Λ₁] [AddCommGroup Λ₂]
  {D : HopfAlgebra.CellDatum k H ι Λ₁ Λ₂}
  {n N : ℕ} (V : HopfAlgebra.WeightRep D.torus n)
  (L : (Fin n × Fin (2 * N) → k) ≃ₗ[k] (ρ.ModelSlots N → k))

include L in
/-- There are as many rows as the codimension of windows of degree zero. -/
theorem natCard_chartRows {d : ρ.AmbientDim N} {J : ∀ j, Fin (d j) → ρ.Slots j N}
    (hJ : ∀ j, Function.Injective (J j)) : Nat.card (ρ.ChartRows J) = n * N := by
  classical
  have h := L.finrank_eq
  rw [Module.finrank_pi, Module.finrank_pi] at h
  have hblock : ∀ j, Fintype.card ({p : ρ.Slots j N // p ∉ Set.range (J j)} ⊕ Fin (d j)) =
      Fintype.card (ρ.Slots j N) := fun j => by
    rw [Fintype.card_sum, Fintype.card_fin]
    refine (congrArg (_ + ·) ((Fintype.card_fin _).symm.trans
      (Set.card_range_of_injective (hJ j)).symm)).trans ?_
    rw [Fintype.card_subtype_compl, Nat.sub_add_cancel]
    exact Fintype.card_subtype_le _
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  simp only [hblock]
  simp only [Fintype.card_prod, Fintype.card_fin, ModelSlots, Fintype.card_sum, Fintype.card_sigma,
    Finset.sum_add_distrib] at h
  rw [Nat.mul_left_comm] at h
  omega

variable {d : ρ.AmbientDim N} {J : ∀ j, Fin (d j) → ρ.Slots j N}
  (hJ : ∀ j, Function.Injective (J j)) (e₀ : ρ.ChartRows J ≃ Fin (n * N))

open scoped Classical in
/-- The matrix cutting out the window of a point of a chart in the model representation. -/
def chartPresentation (x : ProductVariables J → k) :
    Matrix (Fin (n * N)) (Fin n × Fin (2 * N)) k :=
  (ρ.modelEquations J (ρ.pointMatrix J x)).submatrix e₀.symm id *
    LinearMap.toMatrix' L.toLinearMap

open scoped Classical in
theorem chartPresentation_mulVec (x : ProductVariables J → k) (v : Fin n × Fin (2 * N) → k) :
    ρ.chartPresentation L e₀ x *ᵥ v = 0 ↔
      ρ.modelEquations J (ρ.pointMatrix J x) *ᵥ L v = 0 := by
  rw [chartPresentation, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  refine ⟨fun h => funext fun r => ?_, fun h => funext fun a => congrFun h (e₀.symm a)⟩
  have h1 := congrFun h (e₀ r)
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.symm_apply_apply] at h1
  exact h1

open scoped Classical in
/-- The linear form whose value on minors is the minor in the columns `I` after the change to the
coordinates of the model. -/
def modelMinor (I : Fin (n * N) → ρ.ModelSlots N) :
    MvPolynomial (Fin (n * N) → Fin n × Fin (2 * N)) k :=
  ∑ f, C (∏ a, LinearMap.toMatrix' L.symm.toLinearMap (f a) (I a)) * X f

theorem modelMinor_isHomogeneous (I : Fin (n * N) → ρ.ModelSlots N) :
    (ρ.modelMinor L I).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun _ _ => MvPolynomial.IsHomogeneous.C_mul
    (MvPolynomial.isHomogeneous_X _ _) _

open scoped Classical in
theorem eval_modelMinor (I : Fin (n * N) → ρ.ModelSlots N)
    (A : Matrix (Fin (n * N)) (Fin n × Fin (2 * N)) k) :
    eval (minors A) (ρ.modelMinor L I) =
      minors (A * LinearMap.toMatrix' L.symm.toLinearMap) I := by
  simp [modelMinor, Grassmannian.minors_mul_right]

open scoped Classical in
theorem chartPresentation_mul (x : ProductVariables J → k) :
    ρ.chartPresentation L e₀ x * LinearMap.toMatrix' L.symm.toLinearMap =
      (ρ.modelEquations J (ρ.pointMatrix J x)).submatrix e₀.symm id := by
  rw [chartPresentation, Matrix.mul_assoc, ← LinearMap.toMatrix'_comp,
    LinearEquiv.comp_symm, LinearMap.toMatrix'_id, Matrix.mul_one]

include hJ in
theorem eval_modelMinor_pivot (x : ProductVariables J → k) :
    eval (minors (ρ.chartPresentation L e₀ x))
      (ρ.modelMinor L (ρ.modelPivot J ∘ e₀.symm)) = 1 := by
  classical
  rw [eval_modelMinor, chartPresentation_mul, minors, Matrix.submatrix_submatrix, Function.comp_id,
    Function.id_comp, show (ρ.modelEquations J (ρ.pointMatrix J x)).submatrix e₀.symm
      (ρ.modelPivot J ∘ e₀.symm) = ((ρ.modelEquations J (ρ.pointMatrix J x)).submatrix id
        (ρ.modelPivot J)).submatrix e₀.symm e₀.symm from rfl,
    ρ.modelEquations_submatrix (ρ.pointMatrix_submatrix hJ x), Matrix.det_submatrix_equiv_self,
    Matrix.det_one]

include hJ in
open scoped Classical in
theorem eval_modelMinor_update (x : ProductVariables J → k) (p : ProductVariables J) :
    eval (minors (ρ.chartPresentation L e₀ x))
      (ρ.modelMinor L (Function.update (ρ.modelPivot J ∘ e₀.symm)
        (e₀ (.inl ⟨p.1, .inr p.2.1⟩)) (.inl ⟨p.1, .inr p.2.2.1⟩))) = x p := by
  rw [eval_modelMinor, chartPresentation_mul, Grassmannian.minors_update,
    Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp,
    show (ρ.modelEquations J (ρ.pointMatrix J x)).submatrix e₀.symm
      (ρ.modelPivot J ∘ e₀.symm) = ((ρ.modelEquations J (ρ.pointMatrix J x)).submatrix id
        (ρ.modelPivot J)).submatrix e₀.symm e₀.symm from rfl,
    ρ.modelEquations_submatrix (ρ.pointMatrix_submatrix hJ x), Matrix.submatrix_one_equiv,
    ← Matrix.cramer_apply, Matrix.cramer_one]
  obtain ⟨j, a, i⟩ := p
  have h : (productNormal J k j a i.1 : MvPolynomial (ProductVariables J) k) =
      MvPolynomial.X ⟨j, a, i⟩ := Grassmannian.productNormal_apply J j a i.2
  simp [modelEquations, pointMatrix, h]

include hJ in
/-- The Plücker coordinates of a point of a chart do not all vanish. -/
theorem minors_chartPresentation_ne_zero (x : ProductVariables J → k) :
    minors (ρ.chartPresentation L e₀ x) ≠ 0 := fun h => by
  have h1 := ρ.eval_modelMinor_pivot L hJ e₀ x
  rw [h] at h1
  simp [modelMinor] at h1

open scoped Classical in
theorem continuous_chartPlucker :
    Continuous fun x : ProductVariables J → k => Projectivization.mk k _
      (ρ.minors_chartPresentation_ne_zero L hJ e₀ x) := by
  let T := LinearMap.toMatrix' L.toLinearMap
  let Φ : (Fin (n * N) → Fin n × Fin (2 * N)) → MvPolynomial (ProductVariables J) k := fun I =>
    (((ρ.modelEquations J (productNormal J k)).submatrix e₀.symm id * T.map C).submatrix id I).det
  have hΦ : ∀ (x : ProductVariables J → k) I,
      eval x (Φ I) = minors (ρ.chartPresentation L e₀ x) I := fun x I => by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, minors, chartPresentation]
    rw [← Matrix.submatrix_map, Matrix.map_mul, ← Matrix.submatrix_map, map_modelEquations]
    congr 3
    ext a b
    simp [T]
  refine continuous_coinduced_rng.comp (((continuous_congr fun x => funext (hΦ x)).1
    (AffineVariety.continuous_polynomialMap Φ)).subtype_mk fun x =>
      ρ.minors_chartPresentation_ne_zero L hJ e₀ x)

include hJ in
/-- A window equal to that of the point of a chart is presented by the matrix of the point. -/
theorem presents_chartPresentation {g : LoopGroup k H k}
    (hL : ∀ v, v ∈ bandWindow N (V.lattice g) ↔ L v ∈ ρ.modelWindow N g)
    {x : ProductVariables J → k}
    (hx : ∀ j, ρ.window N g j = Submodule.span k (Set.range (ρ.pointMatrix J x j).row)) :
    Presents (ρ.chartPresentation L e₀ x) (bandWindow N (V.lattice g)) := by
  obtain ⟨I, hI⟩ := Function.ne_iff.1 (ρ.minors_chartPresentation_ne_zero L hJ e₀ x)
  refine ⟨⟨I, isUnit_iff_ne_zero.2 hI⟩, SetLike.ext fun v => ?_⟩
  rw [hL, LinearMap.mem_ker, Matrix.mulVecLin_apply, chartPresentation_mulVec]
  exact (ρ.modelWindow_eq_iff hJ x).2 hx _

section Band

variable [IsAlgClosed k] [Finite ι] [D.P.IsReduced] [Module.Finite ℤ Λ₁] (b : D.P.Base)
  (hband : ∀ N g, InBand N (V.lattice g) ↔ ρ.IsBounded N g)
  (hmodel : ∀ g, ρ.IsBounded N g →
    ∀ v, v ∈ bandWindow N (V.lattice g) ↔ L v ∈ ρ.modelWindow N g)
include b hband hmodel

/-- Bounded loops have degree zero. -/
theorem degree_eq_zero_of_isBounded {g : LoopGroup k H k} (hg : ρ.IsBounded N g) :
    V.degree g = 0 := by
  obtain ⟨d, J, hJ, x, hx⟩ := ρ.exists_pointMatrix g N
  let e₀ : ρ.ChartRows J ≃ Fin (n * N) :=
    (Finite.equivFinOfCardEq (ρ.natCard_chartRows L hJ))
  have h1 := Grassmannian.finrank_quotient_of_presents
    (ρ.presents_chartPresentation V L hJ e₀ (hmodel g hg) hx)
  have h2 := V.finrank_window_lattice b ((hband N g).2 hg)
  rw [h1] at h2
  push_cast at h2
  omega

/-- The bounded loops are the band of degree zero. -/
theorem band_zero_eq : V.band N 0 = {g | ρ.IsBounded N g} :=
  Set.ext fun g => ⟨fun h => (hband N g).1 h.1,
    fun h => ⟨(hband N g).2 h, ρ.degree_eq_zero_of_isBounded V L b hband hmodel h⟩⟩

variable [Nonempty (Fin (n * N) → Fin n × Fin (2 * N))]

include hJ in
/-- **A chart in Plücker coordinates.** -/
theorem exists_chartPlucker :
    ∃ (ψ : (ProductVariables J → k) → Projectivization k ((Fin (n * N) → Fin n × Fin (2 * N)) → k))
      (ℓ₀ : MvPolynomial (Fin (n * N) → Fin n × Fin (2 * N)) k)
      (ℓ : ProductVariables J → MvPolynomial (Fin (n * N) → Fin n × Fin (2 * N)) k),
      Continuous ψ ∧ ℓ₀.IsHomogeneous 1 ∧ (∀ p, (ℓ p).IsHomogeneous 1) ∧
      ∀ g, ρ.IsBounded N g →
        (∀ x, (∀ j, ρ.window N g j = Submodule.span k (Set.range (ρ.pointMatrix J x j).row)) ↔
          V.point N (n * N) g = ψ x) ∧
        (eval (V.point N (n * N) g).rep ℓ₀ ≠ 0 ↔ ∃ x, ∀ j,
          ρ.window N g j = Submodule.span k (Set.range (ρ.pointMatrix J x j).row)) ∧
        ∀ x, V.point N (n * N) g = ψ x →
          (fun p => eval (V.point N (n * N) g).rep (ℓ p) / eval (V.point N (n * N) g).rep ℓ₀) =
            x := by
  classical
  let e₀ : ρ.ChartRows J ≃ Fin (n * N) := Finite.equivFinOfCardEq (ρ.natCard_chartRows L hJ)
  let I₀ : Fin (n * N) → ρ.ModelSlots N := ρ.modelPivot J ∘ e₀.symm
  refine ⟨fun x => Projectivization.mk k _ (ρ.minors_chartPresentation_ne_zero L hJ e₀ x),
    ρ.modelMinor L I₀,
    fun p => ρ.modelMinor L (Function.update I₀ (e₀ (.inl ⟨p.1, .inr p.2.1⟩))
      (.inl ⟨p.1, .inr p.2.2.1⟩)),
    ρ.continuous_chartPlucker L hJ e₀, ρ.modelMinor_isHomogeneous L _,
    fun p => ρ.modelMinor_isHomogeneous L _, fun g hg => ?_⟩
  have hL := hmodel g hg
  have hfr : Module.finrank k
      ((Fin n × Fin (2 * N) → k) ⧸ bandWindow N (V.lattice g)) = n * N :=
    V.finrank_of_mem_band b le_rfl (by push_cast; ring) (e := 0)
      ⟨(hband N g).2 hg, ρ.degree_eq_zero_of_isBounded V L b hband hmodel hg⟩
  have hiff : ∀ x, (∀ j, ρ.window N g j =
      Submodule.span k (Set.range (ρ.pointMatrix J x j).row)) ↔
      V.point N (n * N) g = Projectivization.mk k _
        (ρ.minors_chartPresentation_ne_zero L hJ e₀ x) := fun x => by
    refine ⟨fun hx => Grassmannian.pluckerPoint_eq
      (ρ.presents_chartPresentation V L hJ e₀ hL hx), fun h => ?_⟩
    obtain ⟨I, hI⟩ := Function.ne_iff.1 (ρ.minors_chartPresentation_ne_zero L hJ e₀ x)
    have hA : Presents (ρ.chartPresentation L e₀ x)
        (LinearMap.ker (ρ.chartPresentation L e₀ x).mulVecLin) :=
      ⟨⟨I, isUnit_iff_ne_zero.2 hI⟩, rfl⟩
    have hW := Grassmannian.pluckerPoint_inj hfr (Grassmannian.finrank_quotient_of_presents hA)
      (h.trans (Grassmannian.pluckerPoint_eq hA).symm)
    refine (ρ.modelWindow_eq_iff hJ x).1 fun y => ?_
    have h1 := SetLike.ext_iff.1 hW (L.symm y)
    rw [hL, LinearEquiv.apply_symm_apply, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      chartPresentation_mulVec, LinearEquiv.apply_symm_apply] at h1
    exact h1
  have hrep : ∀ (x : ProductVariables J → k) (I : Fin (n * N) → ρ.ModelSlots N),
      V.point N (n * N) g = Projectivization.mk k _
          (ρ.minors_chartPresentation_ne_zero L hJ e₀ x) →
        ∃ c : kˣ, eval (V.point N (n * N) g).rep (ρ.modelMinor L I) =
          c * eval (minors (ρ.chartPresentation L e₀ x)) (ρ.modelMinor L I) ∧
          eval (V.point N (n * N) g).rep (ρ.modelMinor L I₀) = c := by
    intro x I h
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep k _
      (ρ.minors_chartPresentation_ne_zero L hJ e₀ x)
    refine ⟨c, ?_, ?_⟩ <;>
      rw [h, ← hc, Units.smul_def,
        AffineVariety.eval_smul_of_isHomogeneous (ρ.modelMinor_isHomogeneous L _), pow_one]
    rw [ρ.eval_modelMinor_pivot L hJ e₀ x, mul_one]
  refine ⟨hiff, ⟨fun hne => ?_, fun ⟨x, hx⟩ => ?_⟩, fun x h => funext fun p => ?_⟩
  · obtain ⟨A, hA⟩ := Grassmannian.exists_presents hfr
    obtain ⟨c, hc⟩ := Grassmannian.exists_rep_pluckerPoint hA
    rw [HopfAlgebra.WeightRep.point, hc, Units.smul_def,
      AffineVariety.eval_smul_of_isHomogeneous (ρ.modelMinor_isHomogeneous L _), pow_one,
      mul_ne_zero_iff, eval_modelMinor] at hne
    refine ρ.exists_pointMatrix_of_transverse hJ fun y hy hsupp => ?_
    have hinj : Function.Injective I₀ :=
      (ρ.modelPivot_injective hJ).comp e₀.symm.injective
    have h0 : A *ᵥ L.symm y = 0 := by
      have h1 : L.symm y ∈ bandWindow N (V.lattice g) := by
        rw [hL, LinearEquiv.apply_symm_apply]
        exact hy
      rwa [hA.eq_ker] at h1
    have h2 : (A * LinearMap.toMatrix' L.symm.toLinearMap).submatrix id I₀ *ᵥ (y ∘ I₀) = 0 := by
      have h3 : (A * LinearMap.toMatrix' L.symm.toLinearMap) *ᵥ y = 0 := by
        rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
        exact h0
      refine funext fun a => Eq.trans ?_ (congrFun h3 a)
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Function.comp_apply]
      refine (Finset.sum_image (s := Finset.univ)
        (f := fun c => (A * LinearMap.toMatrix' L.symm.toLinearMap) a c * y c)
        hinj.injOn).symm.trans (Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_)
      rw [hsupp c (fun ⟨r, hr⟩ => hc (Finset.mem_image.2
        ⟨e₀ r, Finset.mem_univ _, by simp [I₀, hr]⟩)), mul_zero]
    have h4 := Matrix.eq_zero_of_mulVec_eq_zero hne.2 h2
    funext c
    by_cases hc : c ∈ Set.range (ρ.modelPivot J)
    · obtain ⟨r, rfl⟩ := hc
      simpa [I₀] using congrFun h4 (e₀ r)
    · exact hsupp c hc
  · obtain ⟨c, -, hc⟩ := hrep x I₀ ((hiff x).1 hx)
    rw [hc]
    exact c.ne_zero
  · obtain ⟨c, h1, h2⟩ := hrep x (Function.update I₀ (e₀ (.inl ⟨p.1, .inr p.2.1⟩))
      (.inl ⟨p.1, .inr p.2.2.1⟩)) h
    rw [h1, h2, ρ.eval_modelMinor_update L hJ e₀ x p, mul_div_cancel_left₀ _ c.ne_zero]

end Band

end LanglandsStatement.MatrixRealisation

end
