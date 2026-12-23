/-
Matrices of the endomorphisms of the tensor powers of the vector representation.
-/
import Canon.Lemmas.InvariantTheory.PairingInvariants
import Canon.Lemmas.KazhdanWenzl.BCD.Classical.VectorPairing

/-!
# Endomorphisms of tensor powers of the vector representation as matrices

The tensor power `lpow (polyVector ι) n` has the basis of the index functions `Fin n → d`.

* `TubaWenzl.endMat`: the matrix of an endomorphism; it is injective and its image is the
  matrices commuting with the tensor powers of `ι g` (`TubaWenzl.exists_endMat_eq`).
* `TubaWenzl.endMat_whiskerRight`, `TubaWenzl.endMat_lastTwo`,
  `TubaWenzl.PreservesForm.endMat_partialTrace`: the matrices of the operations of the tower.
-/

open CategoryTheory MonoidalCategory KazhdanWenzl InvariantTheory
open scoped Matrix TensorProduct

namespace TubaWenzl

variable {G : Type} [Group G] {d : Type} [Fintype d] [DecidableEq d] {ι : G →* Matrix d d ℂ}

section Coordinates

variable {M : Type} [AddCommGroup M] [Module ℂ M] {n : ℕ} (b : Module.Basis (Fin n → d) ℂ M)

/-- The basis of the index functions on one more factor. -/
noncomputable def snocBasis : Module.Basis (Fin (n + 1) → d) ℂ (M ⊗[ℂ] (d → ℂ)) :=
  (b.tensorProduct (Pi.basisFun ℂ d)).reindex
    ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ : Fin (n + 1) => d))

/-- A basis vector on one more factor. -/
theorem snocBasis_apply (i : Fin (n + 1) → d) :
    snocBasis b i = b (Fin.init i) ⊗ₜ[ℂ] Pi.single (i (Fin.last n)) (1 : ℂ) := by
  rw [snocBasis, Module.Basis.reindex_apply]
  simp [Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Fin.snocEquiv]

omit [DecidableEq d] in
/-- The coordinates of a pure tensor on one more factor. -/
theorem snocBasis_repr_tmul (u : M) (x : d → ℂ) (i : Fin (n + 1) → d) :
    (snocBasis b).repr (u ⊗ₜ[ℂ] x) i = b.repr u (Fin.init i) * x (i (Fin.last n)) := by
  rw [snocBasis, Module.Basis.repr_reindex_apply]
  simp [Module.Basis.tensorProduct_repr_tmul_apply, Fin.snocEquiv, mul_comm]

omit [DecidableEq d] in
/-- The coordinates of a tensor on two more factors. -/
theorem snocBasis_repr_assoc_symm (u : M) (z : (d → ℂ) ⊗[ℂ] (d → ℂ)) (i : Fin (n + 2) → d) :
    (snocBasis (snocBasis b)).repr
        ((TensorProduct.assoc ℂ M (d → ℂ) (d → ℂ)).symm (u ⊗ₜ[ℂ] z)) i =
      b.repr u (Fin.init (Fin.init i)) *
        ((Pi.basisFun ℂ d).tensorProduct (Pi.basisFun ℂ d)).repr z
          (i (Fin.castSucc (Fin.last n)), i (Fin.last (n + 1))) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [TensorProduct.assoc_symm_tmul, snocBasis_repr_tmul, snocBasis_repr_tmul,
      Module.Basis.tensorProduct_repr_tmul_apply]
    simp [Fin.init]
    ring
  | add a c ha hc => simp only [TensorProduct.tmul_add, map_add, Finsupp.add_apply, ha, hc, mul_add]

/-- The coordinates of a linear map with the last factor closed by a tensor and a bilinear form. -/
theorem repr_closeLast {B ω : Matrix d d ℂ} {e : ℂ} (h : ω * Bᵀ = e • 1)
    (L : M ⊗[ℂ] (d → ℂ) →ₗ[ℂ] M ⊗[ℂ] (d → ℂ)) (i j : Fin n → d) :
    b.repr (TensorProduct.rid ℂ M (TensorProduct.map LinearMap.id (capLin B)
      (TensorProduct.assoc ℂ M (d → ℂ) (d → ℂ) (TensorProduct.map L LinearMap.id
        ((TensorProduct.assoc ℂ M (d → ℂ) (d → ℂ)).symm (b j ⊗ₜ[ℂ] cupLin ω 1)))))) i =
      e * ∑ a, (snocBasis b).repr (L (snocBasis b (Fin.snoc j a))) (Fin.snoc i a) := by
  have hΦ : ∀ (z : M ⊗[ℂ] (d → ℂ)) (y : d → ℂ),
      b.repr (TensorProduct.rid ℂ M (TensorProduct.map LinearMap.id (capLin B)
        (TensorProduct.assoc ℂ M (d → ℂ) (d → ℂ) (z ⊗ₜ[ℂ] y)))) i =
        ∑ c, (snocBasis b).repr z (Fin.snoc i c) * (B *ᵥ y) c := by
    intro z y
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u x =>
      simp [capLin_tmul, snocBasis_repr_tmul, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => by ring
    | add a c ha hc =>
      simp only [TensorProduct.add_tmul, map_add, Finsupp.add_apply, ha, hc, add_mul,
        Finset.sum_add_distrib]
  have hwB : ∀ a c, ∑ f, ω a f * B c f = e * (1 : Matrix d d ℂ) a c := fun a c => by
    have := congrFun (congrFun h a) c
    simpa [Matrix.mul_apply] using this
  simp only [cupLin, LinearMap.toSpanSingleton_apply, one_smul, TensorProduct.tmul_sum,
    TensorProduct.tmul_smul, map_sum, map_smul, TensorProduct.assoc_symm_tmul,
    TensorProduct.map_tmul, LinearMap.id_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul, hΦ, snocBasis_apply, Fin.init_snoc, Fin.snoc_last,
    Matrix.mulVec_single_one, Matrix.col_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp only [mul_left_comm (ω a _), ← Finset.mul_sum, hwB]
  simp [Matrix.one_apply, mul_comm]

end Coordinates

variable (ι) in
/-- The basis of the index functions of a tensor power of the vector representation. -/
noncomputable def powBasis : ∀ n, Module.Basis (Fin n → d) ℂ (lpow (polyVector ι) n).obj
  | 0 => Module.Basis.singleton (Fin 0 → d) ℂ
  | n + 1 => snocBasis (powBasis n)

/-- A basis vector of the next power. -/
theorem powBasis_succ (n : ℕ) (i : Fin (n + 1) → d) :
    powBasis ι (n + 1) i =
      powBasis ι n (Fin.init i) ⊗ₜ[ℂ] (Pi.single (i (Fin.last n)) (1 : ℂ) : d → ℂ) :=
  snocBasis_apply (powBasis ι n) i

/-- The coordinates of a pure tensor in the next power. -/
theorem powBasis_repr_tmul {n : ℕ} (u : (lpow (polyVector ι) n).obj) (x : d → ℂ)
    (i : Fin (n + 1) → d) :
    (powBasis ι (n + 1)).repr (u ⊗ₜ[ℂ] x) i =
      (powBasis ι n).repr u (Fin.init i) * x (i (Fin.last n)) :=
  snocBasis_repr_tmul (powBasis ι n) u x i

/-- The action on a tensor power is the tensor power of the matrix. -/
theorem powBasis_repr_ρ (n : ℕ) (g : G) (j i : Fin n → d) :
    (powBasis ι n).repr ((lpow (polyVector ι) n).obj.ρ g (powBasis ι n j)) i =
      piPower (Fin n) (ι g) i j := by
  induction n with
  | zero =>
    simp only [piPower, piProd, Matrix.of_apply, Finset.univ_eq_empty, Finset.prod_empty]
    refine Eq.trans ?_ (Module.Basis.singleton_repr (Fin 0 → d) ℂ (1 : ℂ) i)
    refine congrArg (fun x : ℂ => (Module.Basis.singleton (Fin 0 → d) ℂ).repr x i) ?_
    exact Module.Basis.singleton_apply (Fin 0 → d) ℂ j
  | succ n ih =>
    rw [powBasis_succ]
    change (powBasis ι (n + 1)).repr ((lpow (polyVector ι) n).obj.ρ g
      (powBasis ι n (Fin.init j)) ⊗ₜ[ℂ] (ι g *ᵥ Pi.single (j (Fin.last n)) 1)) i = _
    rw [powBasis_repr_tmul, ih]
    simp [piPower, piProd, Fin.prod_univ_castSucc, Fin.init]

/-- The matrix of a morphism between tensor powers. -/
noncomputable def homMat {m n : ℕ} :
    (lpow (polyVector ι) m ⟶ lpow (polyVector ι) n) →ₗ[ℂ] Matrix (Fin n → d) (Fin m → d) ℂ where
  toFun f := LinearMap.toMatrix (powBasis ι m) (powBasis ι n) (polyLin f)
  map_add' _ _ := map_add _ _ _
  map_smul' c f := map_smul _ c (polyLin f)

/-- The entries of the matrix of a morphism. -/
theorem homMat_apply {m n : ℕ} (f : lpow (polyVector ι) m ⟶ lpow (polyVector ι) n)
    (i : Fin n → d) (j : Fin m → d) :
    homMat f i j = (powBasis ι n).repr (polyLin f (powBasis ι m j)) i :=
  LinearMap.toMatrix_apply _ _ _ _ _

/-- A morphism is determined by its matrix. -/
theorem homMat_injective {m n : ℕ} : Function.Injective (homMat (ι := ι) (m := m) (n := n)) :=
  (LinearMap.toMatrix _ _).injective.comp polyLin_injective

/-- The matrix of a composite. -/
theorem homMat_comp {m n p : ℕ} (f : lpow (polyVector ι) m ⟶ lpow (polyVector ι) n)
    (f' : lpow (polyVector ι) n ⟶ lpow (polyVector ι) p) :
    homMat (f ≫ f') = homMat f' * homMat f :=
  LinearMap.toMatrix_comp _ _ _ (polyLin f') (polyLin f)

/-- The action as a matrix. -/
theorem toMatrix_ρ (n : ℕ) (g : G) :
    LinearMap.toMatrix (powBasis ι n) (powBasis ι n) ((lpow (polyVector ι) n).obj.ρ g) =
      piPower (Fin n) (ι g) := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  exact powBasis_repr_ρ n g j i

/-- The matrix of a morphism commutes with the tensor powers of the group. -/
theorem homMat_mul_piPower {m n : ℕ} (f : lpow (polyVector ι) m ⟶ lpow (polyVector ι) n) (g : G) :
    homMat f * piPower (Fin m) (ι g) = piPower (Fin n) (ι g) * homMat f := by
  rw [← toMatrix_ρ, ← toMatrix_ρ]
  refine (LinearMap.toMatrix_comp _ _ _ (polyLin f) _).symm.trans
    (Eq.trans ?_ (LinearMap.toMatrix_comp _ _ _ _ (polyLin f)))
  exact congrArg _ (congrArg (fun l => l.hom.hom) (f.hom.comm g))

/-- A matrix that commutes with the tensor powers of the group is the matrix of a morphism. -/
theorem exists_homMat_eq {m n : ℕ} {M : Matrix (Fin n → d) (Fin m → d) ℂ}
    (hM : ∀ g, M * piPower (Fin m) (ι g) = piPower (Fin n) (ι g) * M) :
    ∃ f : lpow (polyVector ι) m ⟶ lpow (polyVector ι) n, homMat f = M := by
  refine ⟨polyHom (Matrix.toLin (powBasis ι m) (powBasis ι n) M) fun g v => ?_, ?_⟩
  · have e : Matrix.toLin (powBasis ι m) (powBasis ι n) M ∘ₗ (lpow (polyVector ι) m).obj.ρ g =
        (lpow (polyVector ι) n).obj.ρ g ∘ₗ Matrix.toLin (powBasis ι m) (powBasis ι n) M :=
      (LinearMap.toMatrix (powBasis ι m) (powBasis ι n)).injective (by
        rw [LinearMap.toMatrix_comp _ (powBasis ι m), LinearMap.toMatrix_comp _ (powBasis ι n),
          LinearMap.toMatrix_toLin, toMatrix_ρ, toMatrix_ρ, hM])
    exact LinearMap.congr_fun e v
  · exact LinearMap.toMatrix_toLin _ _ _

/-- The matrix of an endomorphism of a tensor power. -/
noncomputable def endMat (n : ℕ) :
    End (lpow (polyVector ι) n) →ₐ[ℂ] Matrix (Fin n → d) (Fin n → d) ℂ :=
  AlgHom.ofLinearMap homMat (LinearMap.toMatrix_id (powBasis ι n))
    (fun f f' => homMat_comp f' f)

/-- An endomorphism is determined by its matrix. -/
theorem endMat_injective (n : ℕ) : Function.Injective (endMat (ι := ι) n) := homMat_injective

/-- A matrix that commutes with the tensor powers of the group is that of an endomorphism. -/
theorem exists_endMat_eq {n : ℕ} {M : Matrix (Fin n → d) (Fin n → d) ℂ}
    (hM : ∀ g, M * piPower (Fin n) (ι g) = piPower (Fin n) (ι g) * M) :
    ∃ f : End (lpow (polyVector ι) n), endMat n f = M :=
  exists_homMat_eq hM

/-- The matrix of an endomorphism next to a free strand. -/
theorem endMat_whiskerRight {n : ℕ} (f : End (lpow (polyVector ι) n)) (i j : Fin (n + 1) → d) :
    endMat (n + 1) (f ▷ polyVector ι) i j =
      endMat n f (Fin.init i) (Fin.init j) *
        (1 : Matrix d d ℂ) (i (Fin.last n)) (j (Fin.last n)) := by
  change homMat _ i j = homMat f _ _ * _
  rw [homMat_apply, homMat_apply, powBasis_succ]
  change (powBasis ι (n + 1)).repr (polyLin f (powBasis ι n (Fin.init j)) ⊗ₜ[ℂ]
    Pi.single (j (Fin.last n)) (1 : ℂ)) i = _
  rw [powBasis_repr_tmul]
  simp [Matrix.one_apply, Pi.single_apply]

/-- The last two places of an index function. -/
abbrev lastPair {n : ℕ} (i : Fin (n + 2) → d) : d × d :=
  (i (Fin.castSucc (Fin.last n)), i (Fin.last (n + 1)))

/-- The matrix on the tensor square. -/
noncomputable def pairMat (h : polyVector ι ⊗ polyVector ι ⟶ polyVector ι ⊗ polyVector ι) :
    Matrix (d × d) (d × d) ℂ :=
  LinearMap.toMatrix ((Pi.basisFun ℂ d).tensorProduct (Pi.basisFun ℂ d))
    ((Pi.basisFun ℂ d).tensorProduct (Pi.basisFun ℂ d)) (polyLin h)

/-- The matrix of an endomorphism placed on the last two factors. -/
theorem endMat_lastTwo {n : ℕ}
    (h : polyVector ι ⊗ polyVector ι ⟶ polyVector ι ⊗ polyVector ι) (i j : Fin (n + 2) → d) :
    endMat (n + 2) (lastTwo h (lpow (polyVector ι) n)) i j =
      (1 : Matrix (Fin n → d) (Fin n → d) ℂ) (Fin.init (Fin.init i)) (Fin.init (Fin.init j)) *
        pairMat h (lastPair i) (lastPair j) := by
  change homMat _ i j = _
  rw [homMat_apply, powBasis_succ, powBasis_succ]
  change (powBasis ι (n + 2)).repr (polyLin (α_ _ _ _).inv (powBasis ι n (Fin.init (Fin.init j))
    ⊗ₜ[ℂ] polyLin h (Pi.single (Fin.init j (Fin.last n)) (1 : ℂ) ⊗ₜ[ℂ]
      Pi.single (j (Fin.last (n + 1))) (1 : ℂ)))) i = _
  rw [PreservesForm.polyLin_associator_inv]
  refine (snocBasis_repr_assoc_symm (powBasis ι n) _ _ i).trans (congrArg₂ (· * ·) ?_ ?_)
  · rw [Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
    exact if_congr eq_comm rfl rfl
  · refine Eq.trans ?_ (LinearMap.toMatrix_apply _ _ _ _ _).symm
    exact congrArg (fun z => ((Pi.basisFun ℂ d).tensorProduct (Pi.basisFun ℂ d)).repr
      (polyLin h z) (lastPair i))
      (Eq.symm ((Module.Basis.tensorProduct_apply _ _ _ _).trans
        (congrArg₂ (fun a b => a ⊗ₜ[ℂ] b) (Pi.basisFun_apply ℂ d _) (Pi.basisFun_apply ℂ d _))))

/-- The linear map of the right unitor. -/
theorem polyLin_rightUnitor (U : (FDRep.IsPolynomial ι).FullSubcategory) :
    polyLin (ρ_ U).hom = (TensorProduct.rid ℂ U.obj).toLinearMap :=
  TensorProduct.ext' fun _ _ => rfl

/-- The linear map of a partial trace. -/
theorem polyLin_partialTrace {Y V : (FDRep.IsPolynomial ι).FullSubcategory}
    (η : 𝟙_ _ ⟶ V ⊗ V) (ν : V ⊗ V ⟶ 𝟙_ _) (f : Y ⊗ V ⟶ Y ⊗ V) (v : Y.obj) :
    polyLin (partialTrace ℂ η ν Y f) v =
      TensorProduct.rid ℂ Y.obj (TensorProduct.map LinearMap.id (polyLin ν)
        (TensorProduct.assoc ℂ Y.obj V.obj V.obj (TensorProduct.map (polyLin f) LinearMap.id
          ((TensorProduct.assoc ℂ Y.obj V.obj V.obj).symm (v ⊗ₜ[ℂ] polyLin η (1 : ℂ)))))) := by
  change polyLin (ρ_ Y).hom (TensorProduct.map LinearMap.id (polyLin ν)
    (polyLin (α_ Y V V).hom (TensorProduct.map (polyLin f) LinearMap.id
      (polyLin (α_ Y V V).inv (v ⊗ₜ[ℂ] polyLin η (1 : ℂ)))))) = _
  rw [polyLin_rightUnitor, PreservesForm.polyLin_associator_hom,
    PreservesForm.polyLin_associator_inv]
  rfl

namespace PreservesForm

variable {ω : Matrix d d ℂ} {ε : ℂ} (hF : PreservesForm ι ω ε)
include hF

/-- Closing the last strand with the pairing is `ε` times the partial trace of matrices. -/
theorem endMat_partialTrace {n : ℕ} (f : End (lpow (polyVector ι) (n + 1)))
    (i j : Fin n → d) :
    endMat n (partialTrace ℂ hF.exactPairing.coevaluation' hF.exactPairing.evaluation'
        (lpow (polyVector ι) n) f) i j =
      ε * ∑ a, endMat (n + 1) f (Fin.snoc i a) (Fin.snoc j a) := by
  change homMat _ i j = ε * ∑ a, homMat f _ _
  simp only [homMat_apply]
  rw [polyLin_partialTrace]
  have hη : polyLin hF.exactPairing.coevaluation' (1 : ℂ) = cupLin ω 1 := rfl
  have hν : polyLin hF.exactPairing.evaluation' = capLin (ε • ω) := rfl
  have key := repr_closeLast (powBasis ι n) (B := ε • ω) (ω := ω) (e := ε)
    (by rw [Matrix.transpose_smul, hF.transpose, smul_smul, hF.eps_sq, one_smul, hF.sq])
    (polyLin f) i j
  rw [← hη, ← hν] at key
  refine Eq.trans ?_ (key.trans (congrArg (ε * ·)
    (Finset.sum_congr rfl fun a _ => (homMat_apply f _ _).symm)))
  rfl

end PreservesForm

end TubaWenzl
