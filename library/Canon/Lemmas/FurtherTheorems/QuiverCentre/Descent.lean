/-
The matrices of powers are equivariant before the localisation.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.PowerGauge
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Twist

/-!
# Equivariant matrices over `D_q(Mat(Q, d))`

A quantum change of basis of `f` over an algebra `B` comes from one of the inclusion into
`D_q(Mat(Q, d)) ⊗ E`, where `E` is the centraliser of the image of `f`.  This algebra embeds into
`D_q(Mat(Q, d))° ⊗ E`, over which the matrices of `ℓ`-th powers transform classically.

* `FurtherTheorems.QuiverCentre.IsEquivariantMatrix`: the entrywise powers of a change of basis act.
* `FurtherTheorems.QuiverCentre.isEquivariantMatrix_of_toLocalized`: a matrix that the localisation
  takes to one of `ℓ`-th powers is equivariant.
-/

noncomputable section

open Matrix
open scoped TensorProduct

namespace FurtherTheorems.QuiverCentre

open QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}
  {q : ℂˣ} {ℓ : ℕ}

/-- The matrix `M` over `D_q(Mat(Q, d))` is **equivariant**: if `g` is the homomorphism `f` after a
quantum change of basis `T` that commutes with the image of `f`, then `g (M)` is `f (M)` after the
change of basis by the entrywise `ℓ`-th powers of `T`. -/
def IsEquivariantMatrix (ℓ : ℕ) {v w : Q.I₀}
    (M : Matrix (Fin (d v)) (Fin (d w)) (QuantumQuiverAlgebra q Q d)) : Prop :=
  ∀ {B : Type} [Ring B] [Algebra ℂ B] {f g : QuantumQuiverAlgebra q Q d →ₐ[ℂ] B}
    {T T' : ∀ u, Matrix (Fin (d u)) (Fin (d u)) B}, IsExchangeFamily d q T T' →
    (∀ a u i j, Commute (f a) (T u i j)) →
    (∀ x, (QuantumQuiverAlgebra.gen q Q d x).map g = T (Q.doubledSource x) *
      (QuantumQuiverAlgebra.gen q Q d x).map f * T' (Q.doubledTarget x)) →
    M.map g = (T v).map (· ^ ℓ) * M.map f * (T' w).map (· ^ ℓ)

/-- Two homomorphisms out of `D_q(Mat(Q, d))` that agree on the generators agree. -/
theorem quiverAlgHom_ext {B : Type} [Ring B] [Algebra ℂ B]
    {φ ψ : QuantumQuiverAlgebra q Q d →ₐ[ℂ] B}
    (h : ∀ x i j, φ (QuantumQuiverAlgebra.gen q Q d x i j) =
      ψ (QuantumQuiverAlgebra.gen q Q d x i j)) : φ = ψ :=
  RingQuot.ringQuot_ext' ℂ _ _ (FreeAlgebra.hom_ext (funext fun e => h e.1 e.2.1 e.2.2))

omit [LinearOrder Q.I₁] in
/-- An exchanged family with entries in a subalgebra is one over it. -/
theorem exists_exchangeFamily {B : Type} [Ring B] [Algebra ℂ B] (E : Subalgebra ℂ B)
    {T T' : ∀ w, Matrix (Fin (d w)) (Fin (d w)) B} (hT : IsExchangeFamily d q T T')
    (h : ∀ w i j, T w i j ∈ E) (h' : ∀ w i j, T' w i j ∈ E) :
    ∃ U U' : ∀ w, Matrix (Fin (d w)) (Fin (d w)) E, IsExchangeFamily d q U U' ∧
      (∀ w, (U w).map E.val = T w) ∧ ∀ w, (U' w).map E.val = T' w := by
  have hE : ∀ {m n : Type} {M M' : Matrix m n E}, M.map E.val = M'.map E.val → M = M' :=
    fun h => Matrix.map_injective Subtype.val_injective h
  refine ⟨fun w => Matrix.of fun i j => ⟨T w i j, h w i j⟩,
    fun w => Matrix.of fun i j => ⟨T' w i j, h' w i j⟩, ⟨fun w => hE ?_, fun w => hE ?_,
      fun v w => hE ?_⟩, fun w => rfl, fun w => rfl⟩
  · rw [Matrix.map_mul, map_one_matrix]
    exact hT.mul_inv w
  · rw [Matrix.map_mul, map_one_matrix]
    exact hT.inv_mul w
  · simp only [Matrix.map_mul, map_kronecker, map_vertexRMatrix, map_one_matrix]
    exact hT.exch_eq v w

/-- The two factors of a tensor product of algebras commute. -/
theorem commute_includeLeft_includeRight {A E : Type} [Ring A] [Algebra ℂ A] [Ring E] [Algebra ℂ E]
    (a : A) (b : E) : Commute (Algebra.TensorProduct.includeLeft (R := ℂ) (S := ℂ) a : A ⊗[ℂ] E)
      (Algebra.TensorProduct.includeRight b) := by
  simp [Commute, SemiconjBy]

/-- A multiple of a matrix transforms as the matrix does. -/
theorem smul_map_gauge {A C m n : Type} [Fintype m] [Fintype n] [Ring A] [Algebra ℂ A] [Ring C]
    [Algebra ℂ C] {f g : A →ₐ[ℂ] C} {M : Matrix m n A} {S : Matrix m m C} {S' : Matrix n n C}
    (h : M.map g = S * M.map f * S') (a : ℂ) : (a • M).map g = S * (a • M).map f * S' := by
  have e : ∀ φ : A →ₐ[ℂ] C, (a • M).map φ = a • M.map φ := fun φ =>
    Matrix.ext fun i j => map_smul φ a _
  rw [e, e, h, Matrix.mul_smul, Matrix.smul_mul]

/-- A matrix that the localisation takes to a multiple of one of `ℓ`-th powers is equivariant. -/
theorem isEquivariantMatrix_of_toLocalized (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) (hinj : Function.Injective (toLocalized q Q d))
    {x : Q.I₁ ⊕ Q.I₁}
    {M : Matrix (Fin (d (Q.doubledSource x))) (Fin (d (Q.doubledTarget x)))
      (QuantumQuiverAlgebra q Q d)}
    {a : ℂ} (hM : M.map (toLocalized q Q d) =
      a • frobMatrix q Q d ℓ (fun N => reflectionCoeff q N ℓ) x) : IsEquivariantMatrix ℓ M := by
  intro B _ _ f g T T' hT hfT hg
  let E : Subalgebra ℂ B := Subalgebra.centralizer ℂ (Set.range f)
  have hE : ∀ z, (∀ a, Commute (f a) z) → z ∈ E := fun z hz =>
    (Subalgebra.mem_centralizer_iff ℂ).2 (Set.forall_mem_range.2 hz)
  obtain ⟨U, U', hU, hUT, hUT'⟩ := exists_exchangeFamily E hT
    (fun w i j => hE _ fun a => hfT a w i j) (fun w i j => hE _ fun a =>
      commute_inverse_entry (hT.mul_inv w) (hT.inv_mul w) (hfT a w) i j)
  let iL : LocalizedQuantumQuiverAlgebra q Q d →ₐ[ℂ] LocalizedQuantumQuiverAlgebra q Q d ⊗[ℂ] E :=
    Algebra.TensorProduct.includeLeft
  let iD : QuantumQuiverAlgebra q Q d →ₐ[ℂ] QuantumQuiverAlgebra q Q d ⊗[ℂ] E :=
    Algebra.TensorProduct.includeLeft
  let rL : E →ₐ[ℂ] LocalizedQuantumQuiverAlgebra q Q d ⊗[ℂ] E := Algebra.TensorProduct.includeRight
  let rD : E →ₐ[ℂ] QuantumQuiverAlgebra q Q d ⊗[ℂ] E := Algebra.TensorProduct.includeRight
  let ι : QuantumQuiverAlgebra q Q d ⊗[ℂ] E →ₐ[ℂ] LocalizedQuantumQuiverAlgebra q Q d ⊗[ℂ] E :=
    Algebra.TensorProduct.map (toLocalized q Q d) (AlgHom.id ℂ E)
  have hι : Function.Injective ι :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := E) (toLocalized q Q d).toLinearMap hinj
  have cL : ∀ a b, Commute (iL a) (rL b) := commute_includeLeft_includeRight
  have cD : ∀ a b, Commute (iD a) (rD b) := commute_includeLeft_includeRight
  have hL := ((isLocalizedFamily_gen (q := q) (Q := Q) (d := d)).map iL).gauge (hU.map rL)
    fun x w i j a b => cL _ _
  have hD := ((isQuiverFamily_gen (q := q) (Q := Q) (d := d)).map iD).gauge (hU.map rD)
    fun x w i j a b => cD _ _
  let gL := localizedLift _ _ _ hL
  let gD := quiverLift _ hD
  have hgL : ∀ x, (LocalizedQuantumQuiverAlgebra.gen q Q d x).map gL =
      (U (Q.doubledSource x)).map rL * (LocalizedQuantumQuiverAlgebra.gen q Q d x).map iL *
        (U' (Q.doubledTarget x)).map rL := fun x =>
    Matrix.ext fun i j => localizedLift_gen _ hL x i j
  have hgD : ∀ x, (QuantumQuiverAlgebra.gen q Q d x).map gD =
      (U (Q.doubledSource x)).map rD * (QuantumQuiverAlgebra.gen q Q d x).map iD *
        (U' (Q.doubledTarget x)).map rD := fun x => Matrix.ext fun i j => quiverLift_gen _ hD x i j
  have hιr : ∀ {m n : Type} (Z : Matrix m n E), (Z.map rD).map ι = Z.map rL := fun Z =>
    Matrix.ext fun i j => by simp [ι, rD, rL]
  have hιi : ∀ {m n : Type} (Z : Matrix m n (QuantumQuiverAlgebra q Q d)),
      (Z.map iD).map ι = (Z.map (toLocalized q Q d)).map iL := fun Z =>
    Matrix.ext fun i j => by simp [ι, iD, iL]
  have hgen : ∀ x, (QuantumQuiverAlgebra.gen q Q d x).map (toLocalized q Q d) =
      LocalizedQuantumQuiverAlgebra.gen q Q d x := fun x => Matrix.ext fun i j => toLocalized_gen ..
  have hcomp : ι.comp gD = gL.comp (toLocalized q Q d) := quiverAlgHom_ext fun x i j => by
    have e := congrFun (congrFun (congrArg (fun Z => Z.map ι) (hgD x)) i) j
    rw [Matrix.map_mul, Matrix.map_mul, hιr, hιr, hιi, hgen, ← hgL] at e
    exact e.trans (congrArg gL (toLocalized_gen q Q d x i j).symm)
  have hpow : ∀ {A C : Type} [Ring A] [Algebra ℂ A] [Ring C] [Algebra ℂ C] (φ : A →ₐ[ℂ] C)
      {m n : Type} (Z : Matrix m n A), (Z.map (· ^ ℓ)).map φ = (Z.map φ).map (· ^ ℓ) :=
    fun φ _ _ Z => Matrix.ext fun i j => map_pow φ _ _
  have key : M.map gD = ((U (Q.doubledSource x)).map rD).map (· ^ ℓ) * M.map iD *
      ((U' (Q.doubledTarget x)).map rD).map (· ^ ℓ) := by
    refine Matrix.map_injective hι ?_
    calc (M.map gD).map ι = (M.map (toLocalized q Q d)).map gL :=
          Matrix.ext fun i j => DFunLike.congr_fun hcomp (M i j)
      _ = ((U (Q.doubledSource x)).map rL).map (· ^ ℓ) * (M.map (toLocalized q Q d)).map iL *
            ((U' (Q.doubledTarget x)).map rL).map (· ^ ℓ) := by
          rw [hM]
          exact smul_map_gauge (map_frobMatrix_gauge hq hℓ hℓ1 (hU.map rL)
            (fun x w i j a b => cL _ _) hgL x) a
      _ = _ := by
          beta_reduce
          rw [Matrix.map_mul, Matrix.map_mul, hpow, hpow, hιr, hιr, hιi]
  let m : QuantumQuiverAlgebra q Q d ⊗[ℂ] E →ₐ[ℂ] B := Algebra.TensorProduct.lift f E.val
    fun a z => (Subalgebra.mem_centralizer_iff ℂ).1 z.2 _ ⟨a, rfl⟩
  have hmr : ∀ {n p : Type} (Z : Matrix n p E), (Z.map rD).map m = Z.map E.val := fun Z =>
    Matrix.ext fun i j => by
      simp only [Matrix.map_apply, m, rD]
      exact (Algebra.TensorProduct.lift_tmul ..).trans (by rw [map_one, one_mul])
  have hmi : ∀ {n p : Type} (Z : Matrix n p (QuantumQuiverAlgebra q Q d)),
      (Z.map iD).map m = Z.map f := fun Z => Matrix.ext fun i j => by
    simp only [Matrix.map_apply, m, iD]
    exact (Algebra.TensorProduct.lift_tmul ..).trans (by rw [map_one, mul_one])
  have hmg : m.comp gD = g := quiverAlgHom_ext fun x i j => by
    have e := congrFun (congrFun (congrArg (fun Z => Z.map m) (hgD x)) i) j
    rw [Matrix.map_mul, Matrix.map_mul, hmr, hmr, hmi, hUT, hUT', ← hg] at e
    exact e
  have e := congrArg (fun Z => Z.map m) key
  rw [Matrix.map_mul, Matrix.map_mul, hpow, hpow, hmr, hmr, hmi, hUT, hUT'] at e
  rw [← e, ← hmg]
  rfl

end FurtherTheorems.QuiverCentre
