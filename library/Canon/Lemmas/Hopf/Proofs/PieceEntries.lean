import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Hopf.FDRep.RibbonTwist
import Canon.Hopf.TangleForm
import Canon.Lemmas.Hopf.FDRepPartialTrace
import Canon.Lemmas.Hopf.TwistElement
import Canon.Lemmas.TensorCat.DualKink
import Canon.Other.Proofs.QuantumInvariant.Evaluation

/-!
# The pieces of a tangle diagram in the modules of a ribbon Hopf algebra

Let `V` be a finite-dimensional module of a ribbon Hopf algebra, with a basis.  A strand directed
upwards stands for `V`, with this basis, and one directed downwards for the dual module, with the
dual basis.  The entries of the braidings, evaluations and coevaluations of the ribbon category of
modules are the numbers `Hopf.pieceWeight` of the matrix representation of `V`.

## Main definitions

* `Hopf.toMatrixRep b`: the matrix representation of a module with a basis `b`.
* `Hopf.stateVec b x`: the basis vector of a strand in the state `x`.

## Main results

* `Hopf.crossingMap_stateVec`, `Hopf.cupMap_stateVec`, `Hopf.capMap_stateVec`: the entries of the
  crossings, the minima and the maxima.
-/

open CategoryTheory MonoidalCategory TensorProduct Canon Canon.SlicedTangle

namespace Hopf

universe u v

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {n : ℕ}

/-- The matrix representation of a module with a basis. -/
noncomputable def toMatrixRep {V : FDRep k A} (b : Module.Basis (Fin n) k V.V) :
    A →ₐ[k] Matrix (Fin n) (Fin n) k :=
  (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp V.ρ

/-- The vector of a strand in the state `x`: a vector of the basis upwards, one of the dual basis
downwards. -/
noncomputable def stateVec {V : FDRep k A} (b : Module.Basis (Fin n) k V.V) :
    ∀ x : Bool × Fin n, (endObject (id : FDRep k A → FDRep k A) (V, x.1)).V
  | (true, i) => b i
  | (false, i) => b.coord i

variable {V : FDRep k A} (b : Module.Basis (Fin n) k V.V)

/-- The entries of the matrix representation. -/
theorem toMatrixRep_apply (a : A) (i j : Fin n) :
    toMatrixRep b a i j = b.repr (V.ρ a (b j)) i :=
  LinearMap.toMatrixAlgEquiv_apply b (V.ρ a) i j

/-- The Hopf algebra acts on the vectors of a strand by `Hopf.strandWeight`. -/
theorem rho_stateVec (x : Bool × Fin n) (a : A) :
    (endObject (id : FDRep k A → FDRep k A) (V, x.1)).ρ a (stateVec b x) =
      ∑ i, strandWeight (toMatrixRep b) x (x.1, i) a • stateVec b (x.1, i) := by
  obtain ⟨_ | _, i⟩ := x
  · refine b.ext fun j => ?_
    have h1 : (∑ p, strandWeight (toMatrixRep b) (false, i) (false, p) a •
        (b.coord p : Module.Dual k V.V)) (b j) = toMatrixRep b (HopfAlgebra.antipode k a) i j := by
      simp [strandWeight, Finsupp.single_apply]
    refine Eq.trans ?_ h1.symm
    rw [toMatrixRep_apply]
    rfl
  · refine (b.sum_repr (V.ρ a (b i))).symm.trans (Finset.sum_congr rfl fun p _ => ?_)
    rw [← toMatrixRep_apply]
    simp only [strandWeight, and_self, if_true]
    rfl

/-- A two-tensor acts on the vectors of two strands by `Hopf.legPair`. -/
theorem tensorAction_stateVec (x y : Bool × Fin n) (T : A ⊗[k] A) :
    FDRep.tensorAction (endObject id (V, x.1)) (endObject id (V, y.1)) T
        (stateVec b x ⊗ₜ[k] stateVec b y) =
      ∑ i, ∑ j, legPair (strandWeight (toMatrixRep b) x (x.1, i))
        (strandWeight (toMatrixRep b) y (y.1, j)) T •
          (stateVec b (x.1, i) ⊗ₜ[k] stateVec b (y.1, j)) := by
  induction T using TensorProduct.induction_on with
  | zero => simp [legPair]
  | tmul a c =>
    change (endObject id (V, x.1)).ρ a (stateVec b x) ⊗ₜ[k]
      (endObject id (V, y.1)).ρ c (stateVec b y) = _
    rw [rho_stateVec, rho_stateVec, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TensorProduct.smul_tmul_smul]
    rfl
  | add T T' h h' =>
    rw [map_add, LinearMap.add_apply, h, h', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_smul]
    simp [legPair]

variable {R : A ⊗[k] A} {κ : A} (hR : IsUniversalRMatrix k R)

/-- **The entries of a crossing.** -/
theorem crossingMap_stateVec (o : Bool) (x₀ x₁ : Bool × Fin n) :
    letI := FDRep.braidedCategory hR
    (crossingMap id (V, x₀.1) (V, x₁.1) o).1 (stateVec b x₀ ⊗ₜ[k] stateVec b x₁) =
      ∑ i, ∑ j, pieceWeight (toMatrixRep b) R κ
        (if o then Diagram.Elementary.crossPos else Diagram.Elementary.crossNeg) [x₀, x₁]
          [(x₁.1, i), (x₀.1, j)] • (stateVec b (x₁.1, i) ⊗ₜ[k] stateVec b (x₀.1, j)) := by
  cases o
  · exact tensorAction_stateVec b x₁ x₀ (Ring.inverse R)
  · change TensorProduct.comm k _ _ (FDRep.tensorAction _ _ R _) = _
    rw [tensorAction_stateVec, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    rfl

/-- The evaluation after the action of a two-tensor and the flip. -/
theorem evaluation_comm_tensorAction (x : V.V) (φ : Module.Dual k V.V) (T : A ⊗[k] A) :
    (ε_ V (Vᘁ : FDRep k A)).1 (TensorProduct.comm k V.V (Module.Dual k V.V)
        (FDRep.tensorAction V (Vᘁ : FDRep k A) T (x ⊗ₜ[k] φ))) = φ (V.ρ (drinfeldMap k T) x) := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul a c =>
    rw [drinfeldMap_tmul, map_mul]
    rfl
  | add T T' h h' => simp only [map_add, LinearMap.add_apply, h, h']

variable (hκ : IsPivotalElem k κ) {θ : 𝟭 (FDRep k A) ≅ 𝟭 (FDRep k A)}
  (hθ : letI := FDRep.braidedCategory hR; TensorCat.IsRibbon θ)
  (ht : ∀ X : FDRep k A, (θ.hom.app X).1 = X.ρ (twistElement k R κ))

include hκ ht in
/-- The evaluation of the pairing of `V` with its dual that is twisted by the ribbon structure. -/
theorem twistedPairing_evaluation_tmul (i j : Fin n) :
    letI := FDRep.braidedCategory hR
    (TensorCat.twistedPairing θ V).evaluation'.1 (b i ⊗ₜ[k] b.dualBasis j) =
      toMatrixRep b κ j i := by
  let _ := FDRep.braidedCategory hR
  change (ε_ V (Vᘁ : FDRep k A)).1 (TensorProduct.comm k V.V (Module.Dual k V.V)
    (FDRep.tensorAction V (Vᘁ : FDRep k A) R ((θ.hom.app V).1 (b i) ⊗ₜ[k] b.dualBasis j))) = _
  rw [evaluation_comm_tensorAction, ht, ← Module.End.mul_apply, ← map_mul, twistElement,
    hκ.mul'_comm_mul_tmul_one, ← mul_assoc, hR.drinfeldMap_mul_drinfeldInvMap, one_mul,
    b.dualBasis_apply, toMatrixRep_apply]

include hκ ht in
/-- **The entries of a maximum.** -/
theorem capMap_stateVec (x₀ : Bool × Fin n) (j : Fin n) :
    letI := FDRep.braidedCategory hR
    letI := TensorCat.toOtherRibbonCategory θ hθ
    (capMap (id : FDRep k A → FDRep k A) (V, x₀.1)).1
        (stateVec b x₀ ⊗ₜ[k] stateVec b (!x₀.1, j)) =
      pieceWeight (toMatrixRep b) R κ Diagram.Elementary.max [x₀, (!x₀.1, j)] [] := by
  obtain ⟨_ | _, i⟩ := x₀
  · change b.coord i (b j) = _
    simp [pieceWeight, Finsupp.single_apply, eq_comm]
  · refine Eq.trans ?_ (twistedPairing_evaluation_tmul b hR hκ ht i j)
    rw [b.coe_dualBasis]
    rfl

include hκ ht in
/-- The coevaluation of the pairing of `V` with its dual that is twisted by the ribbon structure. -/
theorem twistedPairing_coevaluation_one :
    letI := FDRep.braidedCategory hR
    (TensorCat.twistedPairing θ V).coevaluation'.1 (1 : k) =
      ∑ i, ∑ j, toMatrixRep b (HopfAlgebra.antipode k κ) j i • (b.dualBasis i ⊗ₜ[k] b j) := by
  let _ := FDRep.braidedCategory hR
  let P := TensorCat.twistedPairing θ V
  let B := b.dualBasis.tensorProduct b
  let c : Matrix (Fin n) (Fin n) k :=
    Matrix.of fun j i => B.repr (P.coevaluation'.1 (1 : k)) (i, j)
  have hc : P.coevaluation'.1 (1 : k) = ∑ i, ∑ j, c j i • (b.dualBasis i ⊗ₜ[k] b j) := by
    rw [← Fintype.sum_prod_type']
    exact (B.sum_repr _).symm.trans (Finset.sum_congr rfl fun x _ =>
      congrArg _ (Module.Basis.tensorProduct_apply' _ _ _))
  have h1 : c * toMatrixRep b κ = 1 := by
    ext j i
    let L : Module.Dual k V.V ⊗[k] V.V →ₗ[k] V.V := (TensorProduct.lid k V.V).toLinearMap ∘ₗ
      (P.evaluation' ▷ V).1 ∘ₗ
        (TensorProduct.assoc k V.V (Module.Dual k V.V) V.V).symm.toLinearMap ∘ₗ
          TensorProduct.mk k V.V _ (b i)
    have h2 : L (P.coevaluation'.1 (1 : k)) = b i := by
      refine (congrArg (TensorProduct.lid k V.V) (LinearMap.congr_fun
        (congrArg Subtype.val P.coevaluation_evaluation') (b i ⊗ₜ[k] (1 : k)))).trans ?_
      refine (LinearEquiv.apply_symm_apply (TensorProduct.lid k V.V) _).trans ?_
      exact one_smul k (b i)
    have h3 : ∀ p q, L (b.dualBasis p ⊗ₜ[k] b q) = toMatrixRep b κ p i • b q := fun p q =>
      congrArg (· • b q) (twistedPairing_evaluation_tmul b hR hκ ht i p)
    have h4 : b i = ∑ p, ∑ q, (c q p * toMatrixRep b κ p i) • b q := by
      rw [← h2, hc]
      refine (map_sum L _ _).trans (Finset.sum_congr rfl fun p _ =>
        (map_sum L _ _).trans (Finset.sum_congr rfl fun q _ => ?_))
      exact (map_smul L _ _).trans ((congrArg _ (h3 p q)).trans (smul_smul _ _ _))
    have h5 := congrArg (fun x => b.repr x j) h4
    simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at h5
    rw [Matrix.mul_apply, Matrix.one_apply, ← h5]
    simp [eq_comm]
  have h6 : c = toMatrixRep b (HopfAlgebra.antipode k κ) := by
    rw [← one_mul (toMatrixRep b _), ← h1, mul_assoc, ← map_mul, hκ.mul_antipode_cancel,
      map_one, mul_one]
  rw [← h6]
  exact hc

include hκ ht in
/-- **The entries of a minimum.** -/
theorem cupMap_stateVec (d : Bool) :
    letI := FDRep.braidedCategory hR
    letI := TensorCat.toOtherRibbonCategory θ hθ
    (cupMap (id : FDRep k A → FDRep k A) (V, d)).1 (1 : k) =
      ∑ i, ∑ j, pieceWeight (toMatrixRep b) R κ Diagram.Elementary.min [] [(d, i), (!d, j)] •
        (stateVec b (d, i) ⊗ₜ[k] stateVec b (!d, j)) := by
  let _ := FDRep.braidedCategory hR
  let _ := TensorCat.toOtherRibbonCategory θ hθ
  cases d
  · have h1 : cupMap (id : FDRep k A → FDRep k A) (V, false) =
        (TensorCat.twistedPairing θ V).coevaluation' :=
      ((Category.assoc _ _ _).trans (hθ.twistedPairing_coevaluation_eq V)).symm
    refine (congrArg (fun f => f.1 (1 : k)) h1).trans
      ((twistedPairing_coevaluation_one b hR hκ ht).trans ?_)
    rw [b.coe_dualBasis]
    rfl
  · refine (coevaluation_apply_one_eq_sum b).trans (Finset.sum_congr rfl fun i _ => ?_)
    refine Eq.trans ?_ (Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)).symm
    · rw [show pieceWeight (toMatrixRep b) R κ Diagram.Elementary.min []
        [(true, i), (!true, i)] = 1 by simp [pieceWeight]]
      exact (one_smul k _).symm
    · rw [show pieceWeight (toMatrixRep b) R κ Diagram.Elementary.min []
        [(true, i), (!true, j)] = 0 by simp [pieceWeight, hj.symm]]
      exact zero_smul k _

end Hopf
