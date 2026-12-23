import Canon.Hopf.FRT.Classical.Quotient
import Canon.Hopf.FRT.Classical.VectorRep
import Canon.Lemmas.Hopf.FRT.ClassicalDeterminantA
import Canon.Lemmas.Hopf.FRT.TypeAEmbedding
import Canon.Lemmas.Hopf.TensorPowerCoefficient
import Canon.RingTheory.HopfAlgebra.DualityPairing
import Mathlib.Algebra.Category.HopfAlgCat.Basic

/-!
# The classical quotient of type `A` and its pairing with `U_t(sl_n)`

In type `A` the classical quotient of the FRT bialgebra is `O_{t⁻¹}(SL_n)`. The vector
representation intertwines the standard matrix, its coefficients give a Hopf pairing with the
quotient, and for a parameter that is no root of unity this pairing embeds the quotient into the
restricted dual, onto the coefficients of the tensor powers.

## Main results

* `ClassicalSeries.exists_equiv_oqSL_A`: the quotient is `O_{t⁻¹}(SL_n)`.
* `ClassicalSeries.exists_slRep_A`: the representation and the intertwining.
* `ClassicalSeries.coordinateAlgebra_A_pairing`: Hopf algebra, pairing, injectivity and image.
-/

open scoped TensorProduct

open QuantumGroup Coalgebra Bialgebra.FRT WithConv
open Bialgebra (IsComatrix)

universe u

noncomputable section

namespace ClassicalSeries

variable {k : Type u} [Field k] {n : ℕ} {t : kˣ}

/-- The classical quotient of type `A` is `O_{t⁻¹}(SL_n)`, generators to generators. -/
theorem exists_equiv_oqSL_A :
    ∃ e : ClassicalSeries.A.CoordinateAlgebra n t ≃ₐ[k] (OqSL k t⁻¹ (ClassicalSeries.A.dim n)).1,
      ∀ i j, e (CoordinateAlgebra.gen ClassicalSeries.A n t i j) = OqSL.x i j := by
  let R := ClassicalSeries.A.rMatrix n t
  have hR := rMatrix_A_apply (n := n) t
  let T : Fin (ClassicalSeries.A.dim n) → Fin (ClassicalSeries.A.dim n) →
      ClassicalSeries.A.CoordinateAlgebra n t := fun i j =>
    CoordinateAlgebra.gen ClassicalSeries.A n t i j
  let X : Matrix (Fin (ClassicalSeries.A.dim n)) (Fin (ClassicalSeries.A.dim n))
      (OqSL k t⁻¹ (ClassicalSeries.A.dim n)).1 := Matrix.of fun i j => OqSL.x i j
  let f : FRTBialgebra R →ₐ[k] (OqSL k t⁻¹ (ClassicalSeries.A.dim n)).1 :=
    FRTBialgebra.lift X ((isRTT_iff_isQMatrix hR X).2 OqSL.isQMatrix_x)
  have hfgen : ∀ i j, f (FRTBialgebra.gen (ClassicalSeries.A.rMatrix n t) i j) = OqSL.x i j :=
    fun i j => FRTBialgebra.lift_gen _ _ i j
  have hf : ∀ ⦃x y⦄, ClassicalSeries.A.QuotientRel n t x y → f x = f y := by
    rintro x y (⟨-, hx, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · rw [(isQuantumDeterminant_A_iff x).1 hx, map_one]
      refine (map_qdet (R := k) f t⁻¹ _).trans ?_
      simp only [hfgen]
      exact OqSL.qdet_x
    · exact absurd rfl h
    · exact absurd rfl h
  have hdet : CoordinateAlgebra.mk ClassicalSeries.A n t (qdet t⁻¹ fun i j =>
      FRTBialgebra.gen (ClassicalSeries.A.rMatrix n t) i j) = 1 := by
    have h : ClassicalSeries.A.QuotientRel n t (qdet t⁻¹ fun i j =>
        FRTBialgebra.gen (ClassicalSeries.A.rMatrix n t) i j) 1 :=
      Or.inl ⟨by decide, (isQuantumDeterminant_A_iff _).2 rfl, rfl⟩
    exact (RingQuot.mkAlgHom_rel k h).trans (map_one _)
  have hT : ∀ ⦃a b : ClassicalSeries.A.CoordinateAlgebra n t⦄, Rel t⁻¹ T a b → a = b :=
    rel_iff.2 ⟨((isRTT_iff_isQMatrix hR _).1 (FRTBialgebra.isRTT_gen R)).map
      (CoordinateAlgebra.mk ClassicalSeries.A n t),
      (map_qdet (R := k) (CoordinateAlgebra.mk ClassicalSeries.A n t) t⁻¹ _).symm.trans hdet⟩
  let F : ClassicalSeries.A.CoordinateAlgebra n t →ₐ[k]
      (OqSL k t⁻¹ (ClassicalSeries.A.dim n)).1 := RingQuot.liftAlgHom k ⟨f, hf⟩
  have hF : ∀ i j, F (CoordinateAlgebra.gen ClassicalSeries.A n t i j) = OqSL.x i j := fun i j =>
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (hfgen i j)
  refine ⟨AlgEquiv.ofAlgHom F (OqSL.lift T hT) (OqSL.hom_ext fun i j => ?_)
    (RingQuot.ringQuot_ext' _ _ _ (FRTBialgebra.hom_ext fun i j => ?_)), hF⟩
  · rw [AlgHom.comp_apply, OqSL.lift_x]
    exact hF i j
  · change OqSL.lift T hT (F (CoordinateAlgebra.gen ClassicalSeries.A n t i j)) =
      CoordinateAlgebra.gen ClassicalSeries.A n t i j
    rw [hF, OqSL.lift_x]

/-- The vector representation of type `A`, obtained from that of `U_t(gl_n)`. -/
theorem exists_slRep_A (ht : t ^ 2 ≠ 1) :
    ∃ (j : Uq k t (RootDatum.rootLattice (ClassicalSeries.A.cartanDatum n)) →ₐc[k]
        Uq k t (glLattice (ClassicalSeries.A.dim n)))
      (π : Uq k t (RootDatum.rootLattice (ClassicalSeries.A.cartanDatum n)) →ₐ[k]
        Matrix (Fin (ClassicalSeries.A.dim n)) (Fin (ClassicalSeries.A.dim n)) k),
      ClassicalSeries.A.IsVectorRepresentation n t π ∧
      (∀ u, j u ∈ Algebra.adjoin k (Set.range (Uq.E k t (glLattice (ClassicalSeries.A.dim n))) ∪
        Set.range (Uq.F k t (glLattice (ClassicalSeries.A.dim n))) ∪
        Uq.K k t (glLattice (ClassicalSeries.A.dim n)) ''
          {μ : Fin (ClassicalSeries.A.dim n) → ℤ | ∑ a, μ a = 0})) ∧
      (∀ i, ∃ u, j u = Uq.E k t (glLattice (ClassicalSeries.A.dim n)) i) ∧
      (∀ i, ∃ u, j u = Uq.F k t (glLattice (ClassicalSeries.A.dim n)) i) ∧
      (∀ i, ∃ u, j u = Uq.K k t (glLattice (ClassicalSeries.A.dim n))
        ((glLattice (ClassicalSeries.A.dim n)).root i)) ∧
      ∀ u a b, π u a b = glVectorRep t (ClassicalSeries.A.dim n) ht (j u)
        (Pi.basisFun k (Fin (ClassicalSeries.A.dim n)) b.rev) a.rev := by
  obtain ⟨j, hjE, hjF, hjK, hj⟩ :=
    GlPairing.exists_slHom (k := k) t (ClassicalSeries.A.dim n)
  let π : Uq k t (RootDatum.rootLattice (ClassicalSeries.A.cartanDatum n)) →ₐ[k]
      Matrix (Fin (ClassicalSeries.A.dim n)) (Fin (ClassicalSeries.A.dim n)) k :=
    ((Matrix.reindexAlgEquiv k k Fin.revPerm).toAlgHom.comp
      LinearMap.toMatrixAlgEquiv'.toAlgHom).comp
      ((glVectorRep t (ClassicalSeries.A.dim n) ht).comp
        (j : Uq k t (RootDatum.rootLattice (glCartan (ClassicalSeries.A.dim n))) →ₐ[k]
          Uq k t (glLattice (ClassicalSeries.A.dim n))))
  have hK : ∀ i : Fin (ClassicalSeries.A.dim n - 1), Matrix.reindex Fin.revPerm Fin.revPerm
      (LinearMap.toMatrixAlgEquiv' (glVectorRep t (ClassicalSeries.A.dim n) ht
        (j (Uq.K k t _ (Finsupp.single i 1))))) =
      Matrix.diagonal fun a =>
        ((t ^ ClassicalSeries.A.rootWeightPairing n i a : kˣ) : k) := by
    intro i
    rw [hjK, GlPairing.rootSum_single, one_zsmul]
    ext a b
    have hi : (i : ℕ) + 1 < n := Nat.add_lt_of_lt_sub i.isLt
    simp [glVectorRep, Matrix.diagonal_apply, rootWeightPairing, simpleRoot, vectorWeight, scale,
      dotProduct, QuantumSchurWeyl.root_apply, QuantumSchurWeyl.rootLeft,
      QuantumSchurWeyl.rootRight, Fin.ext_iff, Fin.val_rev, hi]
    have hn : ClassicalSeries.A.dim n = n := rfl
    have ha := a.isLt
    have hb := b.isLt
    refine if_congr (by omega) (congrArg _ ?_) rfl
    rw [Finset.sum_eq_single (⟨ClassicalSeries.A.dim n - ((a : ℕ) + 1), by omega⟩ : Fin n)
      (fun x _ hx => if_neg fun h => hx (Fin.ext h)) (by simp), if_pos rfl]
  have hE : ∀ i : Fin (ClassicalSeries.A.dim n - 1), Matrix.reindex Fin.revPerm Fin.revPerm
      (LinearMap.toMatrixAlgEquiv' (glVectorRep t (ClassicalSeries.A.dim n) ht
        (j (Uq.E k t _ i)))) = ClassicalSeries.A.vectorE n t i := by
    intro i
    rw [hjE]
    ext a b
    have hi : (i : ℕ) + 1 < n := Nat.add_lt_of_lt_sub i.isLt
    simp [glVectorRep, vectorE, unitAt, Matrix.single_apply, Fin.ext_iff, Fin.val_rev, hi]
    have hn : ClassicalSeries.A.dim n = n := rfl
    have := a.isLt
    have := b.isLt
    refine if_congr ?_ rfl rfl
    omega
  have hF : ∀ i : Fin (ClassicalSeries.A.dim n - 1), Matrix.reindex Fin.revPerm Fin.revPerm
      (LinearMap.toMatrixAlgEquiv' (glVectorRep t (ClassicalSeries.A.dim n) ht
        (j (Uq.F k t _ i)))) = ClassicalSeries.A.vectorF n t i := by
    intro i
    rw [hjF]
    ext a b
    have hi : (i : ℕ) + 1 < n := Nat.add_lt_of_lt_sub i.isLt
    simp [glVectorRep, vectorE, vectorF, unitAt, Matrix.single_apply, Fin.ext_iff, Fin.val_rev, hi]
    have hn : ClassicalSeries.A.dim n = n := rfl
    have := a.isLt
    have := b.isLt
    refine if_congr ?_ rfl rfl
    omega
  exact ⟨j, π, fun i => ⟨hK i, hE i, hF i⟩, hj, fun i => ⟨_, hjE i⟩, fun i => ⟨_, hjF i⟩,
    fun i => ⟨_, (hjK (Finsupp.single i 1)).trans
      (by rw [GlPairing.rootSum_single, one_zsmul])⟩, fun u a b => by simp [π]; rfl⟩

/-- An `R`-matrix intertwines the two coproducts in a representation whose coefficients satisfy its
relations. -/
theorem intertwine_of_isRTT {U : Type*} [Ring U] [Bialgebra k U] {ι : Type} [Fintype ι]
    [DecidableEq ι] {R : Matrix (ι × ι) (ι × ι) k} {π : U →ₐ[k] Matrix ι ι k}
    (h : IsRTT R (coordFun π)) (x : U) :
    let pair := fun a b : ι × ι => LinearMap.mul' k k ∘ₗ TensorProduct.map
      (Matrix.entryLinearMap k k a.1 b.1 ∘ₗ π.toLinearMap)
      (Matrix.entryLinearMap k k a.2 b.2 ∘ₗ π.toLinearMap)
    R * Matrix.of (fun a b => pair a b (comul x)) =
      Matrix.of (fun a b => pair a b (TensorProduct.comm k _ _ (comul x))) * R := by
  intro pair
  have h₁ : ∀ a b : ι × ι, pair a b (comul x) = (coordFun π a.1 b.1 * coordFun π a.2 b.2) x :=
    fun a b => rfl
  have h₂ : ∀ a b : ι × ι, pair a b (TensorProduct.comm k U U (comul x)) =
      (coordFun π a.2 b.2 * coordFun π a.1 b.1) x := by
    intro a b
    simp only [LinearMap.convMul_def, LinearMap.comp_apply, pair, coordFun,
      Matrix.of_apply, ofConv_toConv]
    induction comul (R := k) x using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [mul_comm]
    | add u v hu hv => simp only [map_add, hu, hv]
  ext ⟨i, j⟩ ⟨m, l⟩
  have e := congrArg (fun f : WithConv (U →ₗ[k] k) => f x) (h i j m l)
  simp only [Matrix.mul_apply, Matrix.of_apply, h₁, h₂, Fintype.sum_prod_type]
  simp only [WithConv.ofConv_sum, WithConv.ofConv_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul] at e
  rw [e]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- Type `A` of the theorem on the classical quotients: a Hopf algebra, paired with `U_t(sl_n)`
by the vector representation, which intertwines the standard matrix; the pairing embeds it into
the restricted dual, onto the coefficients of the tensor powers. -/
theorem coordinateAlgebra_A_pairing (hn : 0 < n) (ht : ∀ m : ℕ, 0 < m → t ^ m ≠ 1) :
    (∃! D, ClassicalSeries.A.IsQuantumDeterminant n t D) ∧
    ∃ (O : HopfAlgCat.{u} k) (e : ClassicalSeries.A.CoordinateAlgebra n t ≃ₐ[k] O),
      (∀ i j, comul (R := k) (e (CoordinateAlgebra.gen ClassicalSeries.A n t i j)) =
          ∑ l, e (CoordinateAlgebra.gen ClassicalSeries.A n t i l) ⊗ₜ[k]
            e (CoordinateAlgebra.gen ClassicalSeries.A n t l j) ∧
        counit (R := k) (e (CoordinateAlgebra.gen ClassicalSeries.A n t i j)) =
          if i = j then 1 else 0) ∧
      ∃ (π : Uq k t (RootDatum.rootLattice (ClassicalSeries.A.cartanDatum n)) →ₐ[k]
          Matrix (Fin (ClassicalSeries.A.dim n)) (Fin (ClassicalSeries.A.dim n)) k)
        (P : Uq k t (RootDatum.rootLattice (ClassicalSeries.A.cartanDatum n)) →ₗ[k] O →ₗ[k] k),
        ClassicalSeries.A.IsVectorRepresentation n t π ∧
        (let pair := fun a b : Fin (ClassicalSeries.A.dim n) × Fin (ClassicalSeries.A.dim n) =>
            LinearMap.mul' k k ∘ₗ TensorProduct.map
              (Matrix.entryLinearMap k k a.1 b.1 ∘ₗ π.toLinearMap)
              (Matrix.entryLinearMap k k a.2 b.2 ∘ₗ π.toLinearMap)
         ∀ x, ClassicalSeries.A.rMatrix n t * Matrix.of (fun a b => pair a b (comul x)) =
           Matrix.of (fun a b => pair a b (TensorProduct.comm k _ _ (comul x))) *
             ClassicalSeries.A.rMatrix n t) ∧
        HopfAlgebra.IsHopfPairing P ∧
        (∀ x i j, P x (e (CoordinateAlgebra.gen ClassicalSeries.A n t i j)) = π x i j) ∧
        Function.Injective P.flip ∧
        (∀ a, P.flip a ∈ Algebra.restrictedDual k
          (Uq k t (RootDatum.rootLattice (ClassicalSeries.A.cartanDatum n)))) ∧
        LinearMap.range P.flip = Bialgebra.tensorPowerCoefficientSpan π := by
  refine ⟨⟨_, (isQuantumDeterminant_A_iff _).2 rfl,
    fun D hD => (isQuantumDeterminant_A_iff D).1 hD⟩, ?_⟩
  obtain ⟨e, he⟩ := exists_equiv_oqSL_A (n := n) (t := t)
  obtain ⟨j, π, hπ, hj, hjE, hjF, hjK, hπj⟩ := exists_slRep_A (n := n) (ht 2 two_pos)
  obtain ⟨Φ, hinj, hΦ, -, -, hrange⟩ :=
    exists_injective_coordHom_of_slHom (n := ClassicalSeries.A.dim n) hn ht j hj hjE hjF hjK π hπj
  let T : Matrix (Fin (ClassicalSeries.A.dim n)) (Fin (ClassicalSeries.A.dim n))
      (OqSL k t⁻¹ (ClassicalSeries.A.dim n)).1 := Matrix.of fun a b => OqSL.x a b
  obtain ⟨P, hP⟩ := exists_isDualPairing (T := T) Φ hΦ
  have hT : IsComatrix (k := k) T := ⟨OqSL.coalgebra_comul_x, OqSL.coalgebra_counit_x⟩
  have hgen := OqSL.adjoin_range_x (R := k) (q := t⁻¹) (n := ClassicalSeries.A.dim n)
  have hhom : hP.toHom = Φ := OqSL.hom_ext fun a b =>
    WithConv.ofConv_injective (LinearMap.ext fun u => by
      rw [IsDualPairing.toHom_apply, hΦ, coordFun_apply]
      exact hP.apply_gen u a b)
  have hflip : P.flip = (WithConv.linearEquiv k _).toLinearMap ∘ₗ Φ.toLinearMap :=
    LinearMap.ext fun a => LinearMap.ext fun u => by rw [← hhom]; simp
  have hrtt : IsRTT (ClassicalSeries.A.rMatrix n t) (coordFun π) :=
    (isRTT_iff_isQMatrix (rMatrix_A_apply t) _).2 (by
      simpa only [hΦ] using (OqSL.isQMatrix_x (R := k) (q := t⁻¹)).map Φ)
  have hspan : LinearMap.range P.flip = Bialgebra.tensorPowerCoefficientSpan π := by
    rw [hflip, hrange, Bialgebra.tensorPowerCoefficientSpan_eq_span_entries]
  refine ⟨HopfAlgCat.of k (OqSL k t⁻¹ (ClassicalSeries.A.dim n)).1, e, fun a b => ?_, π, P, hπ,
    intertwine_of_isRTT hrtt,
    ⟨hP.map_comul hT hgen, hP.apply_mul, hP.map_one hT hgen, hP.apply_one, hP.antipode hT hgen⟩,
    fun x a b => ?_, fun a b h => hinj ?_, fun a =>
      Bialgebra.tensorPowerCoefficientSpan_le_restrictedDual π (hspan ▸ LinearMap.mem_range_self _ a),
    hspan⟩
  · simp only [he]
    exact ⟨OqSL.coalgebra_comul_x a b, OqSL.coalgebra_counit_x a b⟩
  · rw [he]
    exact hP.apply_gen x a b
  · rw [hflip] at h
    exact WithConv.ofConv_injective h

end ClassicalSeries
