import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.AdjointInvariants
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.CentralPart
import Canon.Lemmas.Lie.CentralSplitting
import Canon.Lemmas.FurtherNotions.Semistable.RowValues

/-!
# Values of sections of the adjoint bundle in a part of the Lie algebra

At a point of a torsor over a field the sections of the adjoint bundle have values in the Lie
algebra. If the Lie algebra splits into a part and central elements, the sections split accordingly.

## Main definitions

* `HopfAlgebra.AffineTorsor.liePart`, `HopfAlgebra.AffineTorsor.lieSection`: the values in a part of
  the Lie algebra and the sections with given values there.

## Main results

* `HopfAlgebra.AffineTorsor.liePart_adjointAction`: brackets.
* `HopfAlgebra.AffineTorsor.rowBilinForm_killingForm_add`: forms.
-/

noncomputable section

open LieAlgebra (IsCentralSplitting)
open LinearMap.BilinForm Module TensorProduct

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ}

section Map

variable [Algebra.FiniteType k H] [CharZero k] [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
  {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] (P : AffineTorsor k H B)
  (b : Basis (Fin n) k (PointDerivation k H)) {f : PointDerivation k H →ₗ[k] PointDerivation k H}
  (hf : ∀ x y : PointDerivation k H, f ⁅x, y⁆ = ⁅x, f y⁆)

/-- An endomorphism of the adjoint representation acts on the adjoint bundle. -/
def adjointMap : P.rows (adjointCoeff b) →ₗ[B] P.rows (adjointCoeff b) where
  toFun v := ⟨_, P.sum_smul_mem_rows (sum_repr_smul_adjointCoeff b hf) v.2⟩
  map_add' v w := Subtype.ext (funext fun j ↦ by simp [Finset.sum_add_distrib])
  map_smul' r v := Subtype.ext (funext fun j ↦ by simp [Finset.smul_sum, smul_comm r])

/-- The coordinates of the action. -/
theorem adjointMap_apply (v : P.rows (adjointCoeff b)) (j : Fin n) :
    (P.adjointMap b hf v : Fin n → P) j = ∑ i, b.repr (f (b i)) j • (v : Fin n → P) i :=
  rfl

variable {P} in
/-- Maps of torsors keep the action. -/
theorem Hom.mapRows_adjointMap {φ : B →ₐ[k] B'} {P' : AffineTorsor k H B'} (g : Hom φ P P')
    (v : P.rows (adjointCoeff b)) :
    g.mapRows (P.adjointMap b hf v) = P'.adjointMap b hf (g.mapRows v) :=
  Subtype.ext (funext fun j ↦ by simp [mapRows, adjointMap])

end Map

variable {F : Type u} [Field F] [Algebra k F] (Q : AffineTorsor k H F) (p : Q.A →ₐ[F] F)
  [Algebra.FiniteType k H] (b : Basis (Fin n) k (PointDerivation k H)) {S : Type u} [LieRing S]
  [LieAlgebra k S] (π : PointDerivation k H →ₗ⁅k⁆ S) (ι : S →ₗ[k] PointDerivation k H)

/-- The values of sections of the adjoint bundle in a quotient of the Lie algebra. -/
def liePart : Q.rows (adjointCoeff b) →ₗ[F] F ⊗[k] S :=
  (π : PointDerivation k H →ₗ[k] S).baseChange F ∘ₗ (Q.lieValue p b).toLinearMap

/-- The sections of the adjoint bundle with values in a part of the Lie algebra. -/
def lieSection : F ⊗[k] S →ₗ[F] Q.rows (adjointCoeff b) :=
  (Q.lieValue p b).symm.toLinearMap ∘ₗ ι.baseChange F

variable {π ι} {κ : Type*} [Fintype κ] {χ : κ → Dual k (PointDerivation k H)}

theorem liePart_apply (v : Q.rows (adjointCoeff b)) :
    Q.liePart p b π v = ∑ j, p ((v : Fin n → Q) j) ⊗ₜ[k] π (b j) :=
  (congrArg ((π : PointDerivation k H →ₗ[k] S).baseChange F) (Q.lieValue_apply p b v)).trans
    (map_sum _ _ _)

/-- The values turn the action into the opposite of the bracket. -/
theorem liePart_adjointAction (a v : Q.rows (adjointCoeff b)) :
    Q.liePart p b π (Q.adjointAction b
      (FDComod.isComatrix_coeff (adjointComodule k H) b).transpose_antipode a v) =
        -⁅Q.liePart p b π a, Q.liePart p b π v⁆ := by
  have h (x y : F ⊗[k] PointDerivation k H) :
      (π : PointDerivation k H →ₗ[k] S).baseChange F ⁅x, y⁆ =
        ⁅(π : PointDerivation k H →ₗ[k] S).baseChange F x,
          (π : PointDerivation k H →ₗ[k] S).baseChange F y⁆ :=
    (LieAlgebra.ExtendScalars.map (AlgHom.id k F) π).map_lie x y
  exact (congrArg ((π : PointDerivation k H →ₗ[k] S).baseChange F)
    (Q.lieValue_adjointAction p b a v)).trans ((map_neg _ _).trans (congrArg Neg.neg (h _ _)))

variable (hπ : IsCentralSplitting π ι χ)

include hπ

/-- The sections have the given values. -/
theorem liePart_lieSection (v : F ⊗[k] S) : Q.liePart p b π (Q.lieSection p b ι v) = v := by
  rw [liePart, lieSection, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r s => simp [hπ.apply_section]

/-- The Killing form of the values in coordinates. -/
theorem killingForm_liePart [FiniteDimensional k S] (v w : Q.rows (adjointCoeff b)) :
    killingForm F (F ⊗[k] S) (Q.liePart p b π v) (Q.liePart p b π w) =
      ∑ i, ∑ j, killingForm k (PointDerivation k H) (b i) (b j) •
        (p ((v : Fin n → Q) i) * p ((w : Fin n → Q) j)) := by
  rw [liePart_apply, liePart_apply, killingForm, LieModule.traceForm_baseChange]
  simp only [map_sum, LinearMap.sum_apply, baseChange_tmul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    congrArg (· • _) (hπ.killingForm_apply (b i) (b j)))

variable [CharZero k] [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]

/-- The section with the values of a given one. -/
theorem lieSection_liePart (v : Q.rows (adjointCoeff b)) :
    Q.lieSection p b ι (Q.liePart p b π v) =
      Q.adjointMap b (f := ι ∘ₗ (π : PointDerivation k H →ₗ[k] S)) hπ.section_lie v := by
  have h (j) : p ((Q.adjointMap b (f := ι ∘ₗ (π : PointDerivation k H →ₗ[k] S)) hπ.section_lie v :
      Fin n → Q) j) = ∑ i, b.repr (ι (π (b i))) j • p ((v : Fin n → Q) i) :=
    (congrArg p (Q.adjointMap_apply b (f := ι ∘ₗ (π : PointDerivation k H →ₗ[k] S)) _ v j)).trans
      ((map_sum p _ _).trans (Finset.sum_congr rfl fun i _ ↦ p.map_smul_of_tower _ _))
  refine (Q.lieValue p b).injective ((LinearEquiv.apply_symm_apply _ _).trans ?_)
  rw [liePart_apply, lieValue_apply, map_sum]
  simp only [h, sum_tmul, smul_tmul, LinearMap.baseChange_tmul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← tmul_sum, b.sum_repr]

/-- The value of a functional on a section. -/
theorem centralPart_eq_sum (l : κ) (v : Q.rows (adjointCoeff b)) :
    Q.centralPart (sum_smul_coeff_of_forall_lie b (hπ.functional_lie l)) v =
      ∑ i, χ l (b i) • p ((v : Fin n → Q) i) :=
  (p.commutes _).symm.trans ((congrArg p (algebraMap_centralPart v)).trans
    ((map_sum p _ _).trans (Finset.sum_congr rfl fun _ _ ↦ p.map_smul_of_tower _ _)))

/-- The functionals vanish on the sections with values in the part of the Lie algebra. -/
theorem centralPart_lieSection (l : κ) (v : F ⊗[k] S) : Q.centralPart
    (sum_smul_coeff_of_forall_lie b (hπ.functional_lie l)) (Q.lieSection p b ι v) = 0 := by
  have h0 : χ l ∘ₗ ι = 0 := LinearMap.ext (hπ.functional_section l)
  have h := congrArg (fun t ↦ TensorProduct.rid k F ((χ l).baseChange F t))
    ((Q.lieValue_apply p b _).symm.trans ((Q.lieValue p b).apply_symm_apply (ι.baseChange F v)))
  rw [← LinearMap.comp_apply ((χ l).baseChange F), ← LinearMap.baseChange_comp, h0,
    LinearMap.baseChange_zero, LinearMap.zero_apply, map_zero] at h
  refine (Q.centralPart_eq_sum p b hπ l _).trans (Eq.trans ?_ h)
  simp only [map_sum, LinearMap.baseChange_tmul, TensorProduct.rid_tmul]
  rfl

/-- The invariant form of two sections in terms of their values. -/
theorem rowBilinForm_killingForm_add [FiniteDimensional k S] (v w : Q.rows (adjointCoeff b)) :
    Q.rowBilinForm (isInvariantForm_killingForm_add b hπ.functional_lie) v w =
      killingForm F (F ⊗[k] S) (Q.liePart p b π v) (Q.liePart p b π w) +
        ∑ l, Q.centralPart (sum_smul_coeff_of_forall_lie b (hπ.functional_lie l)) v *
          Q.centralPart (sum_smul_coeff_of_forall_lie b (hπ.functional_lie l)) w := by
  refine (Q.rowBilinForm_apply _ v w).trans ((p.commutes _).symm.trans ((congrArg p
    (Q.algebraMap_rowForm (isInvariantForm_killingForm_add b hπ.functional_lie) ![v, w])).trans ?_))
  rw [Q.killingForm_liePart p b hπ, ← (finTwoArrowEquiv (Fin n)).symm.sum_comp,
    Fintype.sum_prod_type]
  have h1 (i j : Fin n) : p (toMatrix b (killingForm k (PointDerivation k H) +
      ∑ l, linMulLin (χ l) (χ l)) i j • ((v : Fin n → Q) i * (w : Fin n → Q) j)) =
      killingForm k (PointDerivation k H) (b i) (b j) •
        (p ((v : Fin n → Q) i) * p ((w : Fin n → Q) j)) +
      ∑ l, (χ l (b i) • p ((v : Fin n → Q) i)) * (χ l (b j) • p ((w : Fin n → Q) j)) := by
    rw [p.map_smul_of_tower, map_mul, toMatrix_apply, LinearMap.add_apply, LinearMap.add_apply,
      add_smul, LinearMap.sum_apply, LinearMap.sum_apply, Finset.sum_smul]
    simp only [linMulLin_apply, smul_mul_smul_comm]
  refine (map_sum p _ _).trans ((Finset.sum_congr rfl fun i _ ↦ (map_sum p _ _).trans
    (Finset.sum_congr rfl fun j _ ↦ (congrArg (fun t ↦ p (_ • t)) (Fin.prod_univ_two _)).trans
      (h1 i j))).trans ?_)
  simp only [Finset.sum_add_distrib]
  refine congrArg (_ + ·) (Eq.trans ?_ (Finset.sum_congr rfl fun l _ ↦ (congrArg₂ (· * ·)
    (Q.centralPart_eq_sum p b hπ l v) (Q.centralPart_eq_sum p b hπ l w)).symm))
  simp only [Finset.sum_mul_sum]
  exact (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans Finset.sum_comm

end HopfAlgebra.AffineTorsor
