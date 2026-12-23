import Canon.Lemmas.FloerLinks.Webster.ClassEuler
import Canon.Lemmas.FloerLinks.Webster.ClassScale
import Canon.Lemmas.KLR.TensorProductK0
import Canon.Lemmas.KTheory.IdemOperations

/-!
# The functional of a complex on the Grothendieck group of a block

A homogeneous idempotent matrix over a block, in the degrees of the source, has in each degree `j`
of units `1 / D` a space of vectors of a module fixed by it: the degree `j` part of the
homomorphisms from the projective module of the matrix. For a complex in `C↑` the alternating
sums of their dimensions give a homomorphism from the Grothendieck group of the block to series
in `q^(-1/D)`, which is antilinear and takes the class of a triple to the Euler characteristic.

## Main results

* `FloerLinks.Webster.k0Euler`: the homomorphism.
* `FloerLinks.Webster.k0Euler_T_smul`, `FloerLinks.Webster.k0Euler_projClass`
-/

universe u v

open CategoryTheory

open scoped LaurentPolynomial

namespace FloerLinks.Webster

open KLR KLR.CupCap QuantumGroup FoamCat.Webster IdemModule

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}

/-- The grading of a block in the degrees of the source. -/
noncomputable abbrev plainGrading (C : CartanDatum I) (Q : I → I → MvPolynomial (Fin 2) k)
    (ls : Fin l → I → ℕ) (ν : Multiset I) : ℤ → Submodule k (TensorProductAlgebra Q ls ν) :=
  TensorProductAlgebra.grading C.pairing (fun i => (C.d i : ℤ)) Q ls ν

variable {ι ι' : Type} [Fintype ι] [Fintype ι']

omit [Fintype ι] in
/-- Acting by two matrices in turn is acting by their product. -/
theorem sum_smul_sum_smul {ι'' R M : Type*} [Fintype ι''] [Ring R] [AddCommGroup M] [Module R M]
    (A : Matrix ι ι' R) (B : Matrix ι' ι'' R) (v : ι'' → M) (i : ι) :
    ∑ i', A i i' • ∑ x, B i' x • v x = ∑ x, (A * B) i x • v x := by
  simp only [Finset.smul_sum, ← mul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply]

/-- The vectors of degree `j`, entry by entry shifted by the matrix, that the matrix fixes. -/
noncomputable def fixedVectors (P : Datum (plainGrading C Q ls ν) ι) (j : ℤ)
    (M : Mod C Q D ls ν) : Submodule k (ι → (toVector C Q D ls).obj M) where
  carrier := {v | ∀ i, ofVector (v i) ∈ M.obj.deg (j + D * P.shift i) ∧
    ∑ i', P.matrix i i' • ofVector (v i') = ofVector (v i)}
  zero_mem' i := ⟨(M.obj.deg _).zero_mem,
    Finset.sum_eq_zero fun i' _ => smul_zero (A := M.obj.carrier) _⟩
  add_mem' {x y} hx hy i := by
    refine ⟨(M.obj.deg _).add_mem (hx i).1 (hy i).1, ?_⟩
    show ∑ i', P.matrix i i' • (ofVector (x i') + ofVector (y i')) = ofVector (x i) + ofVector (y i)
    simp only [smul_add, Finset.sum_add_distrib, (hx i).2, (hy i).2]
  smul_mem' r x hx i := by
    refine ⟨?_, ?_⟩
    · have h := M.obj.smul_mem (SetLike.algebraMap_mem_graded
        (TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ls ν) r) (hx i).1
      rw [zero_add] at h
      exact h
    · show ∑ i', P.matrix i i' • (algebraMap k (TensorProductAlgebra Q ls ν) r • ofVector (x i')) =
        algebraMap k (TensorProductAlgebra Q ls ν) r • ofVector (x i)
      simp only [GradedModuleCatB.smul_algebraMap_smul, ← Finset.smul_sum, (hx i).2]

/-- These spaces have finite dimension. -/
instance finite_fixedVectors (P : Datum (plainGrading C Q ls ν) ι) (j : ℤ) (M : Mod C Q D ls ν) :
    Module.Finite k (fixedVectors P j M) := by
  have : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) M.obj) := M.property
  have : Module.Finite k ((toVector C Q D ls).obj M) :=
    Module.Finite.of_surjective
      ({ toFun := fun x : RestrictScalars k (TensorProductAlgebra Q ls ν) M.obj =>
          ((show M.obj.carrier from x) : (toVector C Q D ls).obj M)
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } :
        RestrictScalars k (TensorProductAlgebra Q ls ν) M.obj →ₗ[k] (toVector C Q D ls).obj M)
      fun x => ⟨x, rfl⟩
  exact inferInstance

/-- A matrix of degree zero between two idempotent matrices maps fixed vectors to fixed ones. -/
noncomputable def mapFixedVectors [NeZero D] {P : Datum (plainGrading C Q ls ν) ι}
    {P' : Datum (plainGrading C Q ls ν) ι'} {a : Matrix ι ι' (TensorProductAlgebra Q ls ν)}
    (ha : IsHomog (plainGrading C Q ls ν) P.shift P'.shift a)
    (hPa : P.matrix * a = a * P'.matrix) (j : ℤ) (M : Mod C Q D ls ν) :
    fixedVectors P' j M →ₗ[k] fixedVectors P j M where
  toFun v := ⟨fun i => (show (toVector C Q D ls).obj M from
      ∑ i', a i i' • ofVector (v.1 i')), fun i => by
    refine ⟨?_, ?_⟩
    · refine AddSubgroup.sum_mem _ fun i' _ => ?_
      have h1 : a i i' ∈ grading C Q D ls ν (D * (P.shift i - P'.shift i')) := by
        rw [grading_mul]
        exact ha i i'
      have h := M.obj.smul_mem h1 (v.2 i').1
      rwa [show (D : ℤ) * (P.shift i - P'.shift i') + (j + D * P'.shift i') = j + D * P.shift i by
        ring] at h
    · show ∑ i'', P.matrix i i'' • (∑ i', a i'' i' • ofVector (v.1 i')) =
        ∑ i', a i i' • ofVector (v.1 i')
      rw [sum_smul_sum_smul, hPa, ← sum_smul_sum_smul]
      exact Finset.sum_congr rfl fun i' _ => congrArg (a i i' • ·) (v.2 i').2⟩
  map_add' x y := Subtype.ext (funext fun i => by
    show ∑ i', a i i' • (ofVector (x.1 i') + ofVector (y.1 i')) =
      ∑ i', a i i' • ofVector (x.1 i') + ∑ i', a i i' • ofVector (y.1 i')
    simp only [smul_add, Finset.sum_add_distrib])
  map_smul' r x := Subtype.ext (funext fun i => by
    show ∑ i', a i i' • (algebraMap k (TensorProductAlgebra Q ls ν) r • ofVector (x.1 i')) =
      algebraMap k (TensorProductAlgebra Q ls ν) r • ∑ i', a i i' • ofVector (x.1 i')
    simp only [GradedModuleCatB.smul_algebraMap_smul, ← Finset.smul_sum])

/-- Equivalent matrices have isomorphic spaces of fixed vectors. -/
theorem finrank_fixedVectors_of_equivalent [NeZero D] {P : Datum (plainGrading C Q ls ν) ι}
    {P' : Datum (plainGrading C Q ls ν) ι'}
    (h : Equivalent (plainGrading C Q ls ν) P.shift P.matrix P'.shift P'.matrix) (j : ℤ)
    (M : Mod C Q D ls ν) :
    Module.finrank k (fixedVectors P j M) = Module.finrank k (fixedVectors P' j M) := by
  obtain ⟨a, b, ha, hb, hab, hba⟩ := h
  have key : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (R : Datum (plainGrading C Q ls ν) κ)
      (a : Matrix κ κ' (TensorProductAlgebra Q ls ν)) (b : Matrix κ' κ (TensorProductAlgebra Q ls ν))
      (v : fixedVectors (D := D) R j M), a * b = R.matrix →
      ∀ i, ∑ i', a i i' • ∑ i'', b i' i'' • ofVector (v.1 i'') = ofVector (v.1 i) := by
    intro κ κ' _ _ R a b v hR i
    rw [sum_smul_sum_smul, hR]
    exact (v.2 i).2
  let f := mapFixedVectors (P := P) (P' := P') ha
    (by rw [← hab, ← hba, Matrix.mul_assoc]) j M
  let g := mapFixedVectors (P := P') (P' := P) hb
    (by rw [← hab, ← hba, Matrix.mul_assoc]) j M
  exact (LinearEquiv.ofLinearMap g f
    (LinearMap.ext fun v => Subtype.ext (funext fun i => key P' b a v hba i))
    (LinearMap.ext fun v => Subtype.ext (funext fun i => key P a b v hab i))).finrank_eq

/-- A block sum has the product of the spaces. -/
theorem finrank_fixedVectors_sum (P : Datum (plainGrading C Q ls ν) ι)
    (P' : Datum (plainGrading C Q ls ν) ι') (j : ℤ) (M : Mod C Q D ls ν) :
    Module.finrank k (fixedVectors (P.sum P') j M) =
      Module.finrank k (fixedVectors P j M) + Module.finrank k (fixedVectors P' j M) := by
  have hl : ∀ (v : ι ⊕ ι' → M.obj.carrier) (i : ι),
      ∑ x, (P.sum P').matrix (.inl i) x • v x = ∑ i', P.matrix i i' • v (.inl i') := fun v i => by
    rw [Fintype.sum_sum_type]
    simp [Datum.sum]
  have hr : ∀ (v : ι ⊕ ι' → M.obj.carrier) (i : ι'),
      ∑ x, (P.sum P').matrix (.inr i) x • v x = ∑ i', P'.matrix i i' • v (.inr i') := fun v i => by
    rw [Fintype.sum_sum_type]
    simp [Datum.sum]
  let e : fixedVectors (P.sum P') j M ≃ₗ[k] fixedVectors P j M × fixedVectors P' j M :=
    { toFun := fun v =>
        (⟨fun i => v.1 (.inl i), fun i =>
          ⟨(v.2 (.inl i)).1, (hl (fun x => ofVector (v.1 x)) i).symm.trans (v.2 (.inl i)).2⟩⟩,
         ⟨fun i => v.1 (.inr i), fun i =>
          ⟨(v.2 (.inr i)).1, (hr (fun x => ofVector (v.1 x)) i).symm.trans (v.2 (.inr i)).2⟩⟩)
      invFun := fun p => ⟨Sum.elim p.1.1 p.2.1, fun x => by
        cases x with
        | inl i => exact ⟨(p.1.2 i).1,
            (hl (fun x => ofVector (Sum.elim p.1.1 p.2.1 x)) i).trans (p.1.2 i).2⟩
        | inr i => exact ⟨(p.2.2 i).1,
            (hr (fun x => ofVector (Sum.elim p.1.1 p.2.1 x)) i).trans (p.2.2 i).2⟩⟩
      left_inv := fun v => Subtype.ext (funext fun x => by cases x <;> rfl)
      right_inv := fun p => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_prod]

variable [NeZero D] (K : Cplx C Q D ls ν)

/-- Only finitely many terms have fixed vectors in a given degree. -/
theorem finite_fixedVectors_ne_zero (P : Datum (plainGrading C Q ls ν) ι) (j : ℤ) :
    (Function.support fun i : ℤ => (i.negOnePow : ℤ) *
      (Module.finrank k (fixedVectors P j (K.obj.X i)) : ℤ)).Finite := by
  refine (Set.finite_iUnion fun x : ι => finite_deg_ne_bot K (j + D * P.shift x)).subset
    fun i hi => ?_
  by_contra hc
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hc
  have : Subsingleton (fixedVectors P j (K.obj.X i)) := ⟨fun v w => Subtype.ext (funext fun x =>
    ((AddSubgroup.eq_bot_iff_forall _).1 (hc x) _ (v.2 x).1).trans
      ((AddSubgroup.eq_bot_iff_forall _).1 (hc x) _ (w.2 x).1).symm)⟩
  exact hi (by
    show (i.negOnePow : ℤ) * _ = 0
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero])

/-- The alternating dimensions of the fixed vectors of a matrix in a complex, as a series. -/
noncomputable def datumEuler (P : Datum (plainGrading C Q ls ν) ι) : QSeries :=
  (⟨fun j => ∑ᶠ i : ℤ, (i.negOnePow : ℤ) *
    (Module.finrank k (fixedVectors P j (K.obj.X i)) : ℤ), by
    obtain ⟨M, N, h⟩ := K.property
    refine (BddBelow.isWF ⟨M - D * N - ∑ x : ι, |(D : ℤ) * P.shift x|, fun j hj =>
      le_of_not_gt fun hlt => Function.mem_support.1 hj (finsum_eq_zero_of_forall_eq_zero
        fun i => ?_)⟩).isPWO
    have hb : ∀ x : ι, (K.obj.X i).obj.deg (j + D * P.shift x) = ⊥ := fun x => h i _ <| by
      rcases le_or_gt N i with hi | hi
      · exact Or.inl hi
      · refine Or.inr ?_
        have h1 := Finset.single_le_sum (f := fun x : ι => |(D : ℤ) * P.shift x|)
          (fun x _ => abs_nonneg _) (Finset.mem_univ x)
        have h2 := le_abs_self ((D : ℤ) * P.shift x)
        have h3 : (D : ℤ) * i ≤ D * N :=
          Int.mul_le_mul_of_nonneg_left hi.le (Int.natCast_nonneg D)
        omega
    have : Subsingleton (fixedVectors P j (K.obj.X i)) := ⟨fun v w => Subtype.ext (funext fun x =>
      ((AddSubgroup.eq_bot_iff_forall _).1 (hb x) _ (v.2 x).1).trans
        ((AddSubgroup.eq_bot_iff_forall _).1 (hb x) _ (w.2 x).1).symm)⟩
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]⟩ : LaurentSeries ℤ)

/-- The alternating sums of the fixed vectors on the Grothendieck group of the block. -/
noncomputable def k0Euler : KTheory.GradedK0 (plainGrading C Q ls ν) →+ QSeries :=
  KTheory.GradedK0.liftIdem (fun _ _ P => datumEuler K P)
    (fun _ _ _ _ P P' h => HahnSeries.ext (funext fun j => finsum_congr fun i => by
      rw [finrank_fixedVectors_of_equivalent h]))
    (fun _ _ _ _ P P' => HahnSeries.ext (funext fun j => by
      show (∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank k (fixedVectors (P.sum P') j
        (K.obj.X i)) : ℤ)) = (∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank k
          (fixedVectors P j (K.obj.X i)) : ℤ)) + ∑ᶠ i : ℤ, (i.negOnePow : ℤ) *
            (Module.finrank k (fixedVectors P' j (K.obj.X i)) : ℤ)
      rw [← finsum_add_distrib (finite_fixedVectors_ne_zero K P j)
        (finite_fixedVectors_ne_zero K P' j)]
      exact finsum_congr fun i => by rw [finrank_fixedVectors_sum]; push_cast; ring))

/-- The value on the class of a matrix. -/
theorem k0Euler_ofIdem (P : Datum (plainGrading C Q ls ν) ι) :
    k0Euler K (KTheory.GradedK0.ofIdem P) = datumEuler K P :=
  KTheory.GradedK0.liftIdem_ofIdem _ _ _ P

/-- The homomorphism is antilinear for the shift: `T` multiplies by `q^(-1)` in the source's
units, which is `q^(-D/D)`. -/
theorem k0Euler_T_smul (a : ℤ) (x : KTheory.GradedK0 (plainGrading C Q ls ν)) :
    k0Euler K ((LaurentPolynomial.T a : ℤ[T;T⁻¹]) • x) =
      QSeries.single (-(D * a)) 1 * k0Euler K x := by
  have key : (k0Euler K).comp (DistribSMul.toAddMonoidHom _ (LaurentPolynomial.T a : ℤ[T;T⁻¹])) =
      (AddMonoidHom.mulLeft (QSeries.single (-(D * a)) 1)).comp (k0Euler K) := by
    refine KTheory.GradedK0.hom_ext_ofIdem fun m P => HahnSeries.ext (funext fun j => ?_)
    show HahnSeries.coeff (Γ := ℤ) (k0Euler K
      ((LaurentPolynomial.T a : ℤ[T;T⁻¹]) • KTheory.GradedK0.ofIdem P)) j =
      HahnSeries.coeff ((HahnSeries.single (-(D * a)) 1 : LaurentSeries ℤ) *
        (show LaurentSeries ℤ from k0Euler K (KTheory.GradedK0.ofIdem P))) j
    rw [KTheory.GradedK0.T_smul_ofIdem, HahnSeries.coeff_single_mul, one_mul, k0Euler_ofIdem,
      k0Euler_ofIdem]
    refine finsum_congr fun i => ?_
    have he : fixedVectors (P.shiftBy a) j (K.obj.X i) =
        fixedVectors P (j - -(D * a)) (K.obj.X i) := by
      ext v
      refine forall_congr' fun x => ?_
      show (_ ∈ (K.obj.X i).obj.deg (j + D * (P.shift x + a)) ∧ _) ↔
        (_ ∈ (K.obj.X i).obj.deg (j - -(D * a) + D * P.shift x) ∧ _)
      rw [show j + (D : ℤ) * (P.shift x + a) = j - -(D * a) + D * P.shift x by ring]
      rfl
    rw [he]
  exact DFunLike.congr_fun key x

/-- On the class of the projective module of a triple it is the Euler characteristic. -/
theorem k0Euler_projClass (s : StendhalTriple ls ν) :
    k0Euler K (TensorProductAlgebra.K0.projClass C.pairing (fun i => (C.d i : ℤ)) Q ls s) =
      eulerSeries s ((scaledQuasiIso C Q D ls ν).Q.obj K) := by
  rw [TensorProductAlgebra.K0.projClass_eq_ofIdem, k0Euler_ofIdem]
  refine HahnSeries.ext (funext fun j => Eq.trans ?_ (eulerCoeff_Q_obj s K j).symm)
  refine finsum_congr fun i => ?_
  let e : fixedVectors (Datum.single (TensorProductAlgebra.idem Q ls s)
      (TensorProductAlgebra.idem_mul_idem Q ls s)
      (TensorProductAlgebra.idem_mem_grading C.pairing (fun i => (C.d i : ℤ)) Q ls s) 0) j
      (K.obj.X i) ≃ₗ[k] pieceSubspace C Q D ls s j (K.obj.X i) :=
    { toFun := fun v => ⟨v.1 (), by
        have h := (v.2 ()).1
        simp only [Datum.single, mul_zero, add_zero] at h
        exact ⟨h, (Fintype.sum_unique (ι := Unit) fun _ =>
          TensorProductAlgebra.idem Q ls s • ofVector (v.1 ())).symm.trans (v.2 ()).2⟩⟩
      invFun := fun x => ⟨fun _ => x.1, fun _ => by
        refine ⟨?_, (Fintype.sum_unique (ι := Unit) fun _ =>
          TensorProductAlgebra.idem Q ls s • ofVector x.1).trans x.2.2⟩
        show _ ∈ (K.obj.X i).obj.deg (j + D * 0)
        rw [mul_zero, add_zero]
        exact x.2.1⟩
      left_inv := fun v => rfl
      right_inv := fun x => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq]
  rfl

end FloerLinks.Webster
