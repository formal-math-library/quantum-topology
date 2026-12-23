import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.LanglandsStatement.Satake.AdjointRepresentation
import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Canon.RingTheory.HopfAlgebra.Radical

/-!
# A matrix realisation with the adjoint representation

The matrix of coefficients of the adjoint comodule in a basis of `Lie G`, next to a faithful
matrix of coefficients, gives a realisation that contains the adjoint representation, as the
lattice model of the affine Grassmannian needs.  A point of `G` acts through that matrix.

## Main results

* `LanglandsSatake.exists_isAdjointRepresentation`: a realisation containing `Ad`.
* `LanglandsSatake.exists_basis_adjoint_eq_sum`: in a suitable basis of `Lie G` the adjoint
  action of a point has the matrix of that place of the realisation.
-/

noncomputable section

universe u

open TensorProduct WithConv HopfAlgebra

namespace LanglandsSatake

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- A point acts on the adjoint comodule by `Ad`. -/
theorem rid_lTensor_coact_adjointComodule [Algebra.FiniteType k H] (g : H →ₐ[k] k)
    (ξ : PointDerivation k H) :
    TensorProduct.rid k (PointDerivation k H)
        (g.toLinearMap.lTensor (PointDerivation k H) ((adjointComodule k H).coact ξ)) =
      PointDerivation.adjoint g ξ := by
  refine PointDerivation.ext fun f => ?_
  have h : ∀ z : PointDerivation k H ⊗[k] H,
      PointDerivation.toForm k H (TensorProduct.rid k (PointDerivation k H)
          (g.toLinearMap.lTensor (PointDerivation k H) z)) f =
        g (evalTensor k H H z f) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul η a => simp [mul_comm]
  refine (h _).trans ?_
  show g (evalTensor k H H (adjointCoact k H ξ) f) = _
  rw [evalTensor_adjointCoact, conjugatedForm_apply, PointDerivation.adjoint_apply]
  let φ : H ⊗[k] H →ₐ[k] H := (Algebra.TensorProduct.rid k k H).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k H) g)
  have hgen : ∀ z : H ⊗[k] H,
      g (TensorProduct.lid k H ((PointDerivation.toForm k H ξ).rTensor H z)) =
        PointDerivation.toForm k H ξ (φ z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [φ, mul_comm]
  rw [hgen]
  congr 1
  let c : H →ₐ[k] H := (Algebra.ofId k H).comp g
  have hr : φ.comp Algebra.TensorProduct.includeRight = c :=
    AlgHom.ext fun a => by simp [φ, c, Algebra.algebraMap_eq_smul_one]
  have hl : φ.comp Algebra.TensorProduct.includeLeft = AlgHom.id k H :=
    AlgHom.ext fun a => by simp [φ]
  have hconj : toConv (φ.comp (conjugationAlgHom k H)) =
      toConv c * toConv (AlgHom.id k H) * toConv ((Algebra.ofId k H).comp (pointInv g)) := by
    have h := congrArg Units.val (comp_conjugationAlgHom φ)
    rw [hr, hl] at h
    simp only [Units.val_mul, Points.val_ofAlgHom] at h
    rw [h]
    congr 1
  have hL : ∀ b : H, leftShift g b = (toConv c * toConv (AlgHom.id k H)).ofConv b := fun b => by
    rw [AlgHom.convMul_apply]
    simp only [leftShift, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Bialgebra.comulAlgHom_apply]
    induction Coalgebra.comul (R := k) b using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [c, Algebra.algebraMap_eq_smul_one]
  have hR : ∀ b : H, rightShift (pointInv g) b = (toConv (AlgHom.id k H) *
      toConv ((Algebra.ofId k H).comp (pointInv g))).ofConv b := fun b => by
    rw [AlgHom.convMul_apply]
    simp only [rightShift, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Bialgebra.comulAlgHom_apply]
    induction Coalgebra.comul (R := k) b using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [Algebra.algebraMap_eq_smul_one]
  rw [show φ (conjugationAlgHom k H f) = _ from DFunLike.congr_fun (congrArg ofConv hconj) f,
    pointConjugation, AlgHom.comp_apply, hR]
  refine Eq.trans ?_ (DFunLike.congr_fun (AlgHom.comp_convMul_distrib (leftShift g)
    (toConv (AlgHom.id k H)) (toConv ((Algebra.ofId k H).comp (pointInv g)))) f).symm
  congr 2
  congr 1
  · exact ofConv_injective (AlgHom.ext fun b => (hL b).symm)
  · exact ofConv_injective (AlgHom.ext fun b => ((leftShift g).commutes _).symm)

/-- In some basis of `Lie G` the adjoint action of a point has the matrix of the place of the
realisation that holds the adjoint representation. -/
theorem exists_basis_adjoint_eq_sum {ρ : LanglandsStatement.MatrixRealisation k H}
    {j : Fin ρ.count} (h : ρ.IsAdjointRepresentation j) :
    ∃ b : Module.Basis (Fin (ρ.size j)) k (PointDerivation k H),
      ∀ (g : H →ₐ[k] k) (i : Fin (ρ.size j)),
        PointDerivation.adjoint g (b i) = ∑ a, g (ρ.coeff j a i) • b a := by
  have := ρ.finiteType
  obtain ⟨f⟩ := h
  let e : (Fin (ρ.size j) → k) ≃ₗ[k] PointDerivation k H :=
    LinearEquiv.ofLinearMap (FDComod.Hom.toLinearMap f.inv) (FDComod.Hom.toLinearMap f.hom)
      (congrArg FDComod.Hom.toLinearMap f.hom_inv_id)
      (congrArg FDComod.Hom.toLinearMap f.inv_hom_id)
  refine ⟨(Pi.basisFun k _).map e, fun g i => ?_⟩
  have hco : (adjointComodule k H).coact (e (Pi.single i 1)) =
      ∑ a, e (Pi.single a 1) ⊗ₜ[k] ρ.coeff j a i := by
    change (adjointComodule k H).coact (FDComod.Hom.toLinearMap f.inv (Pi.single i 1)) = _
    rw [FDComod.Hom.comm_apply f.inv, FDComod.ofMatrix_coact_single, map_sum]
    rfl
  simp only [Module.Basis.map_apply, Pi.basisFun_apply]
  refine (rid_lTensor_coact_adjointComodule g (e (Pi.single i 1))).symm.trans ?_
  refine (congrArg (fun z => TensorProduct.rid k (PointDerivation k H)
    (g.toLinearMap.lTensor (PointDerivation k H) z)) hco).trans ?_
  rw [map_sum, map_sum]
  rfl

/-- An affine group of finite type has a faithful matrix realisation one of whose
representations is the adjoint one. -/
theorem exists_isAdjointRepresentation [Algebra.FiniteType k H] :
    ∃ (ρ : LanglandsStatement.MatrixRealisation k H) (j : Fin ρ.count),
      ρ.IsAdjointRepresentation j := by
  obtain ⟨n, c, hc, hadj⟩ := exists_comatrix_adjoin_eq_top k H
  obtain ⟨d, ⟨b⟩⟩ : ∃ d, Nonempty (Module.Basis (Fin d) k (PointDerivation k H)) :=
    ⟨_, ⟨Module.finBasis k (PointDerivation k H)⟩⟩
  let ρ : LanglandsStatement.MatrixRealisation k H :=
    { count := 2
      size := fun j => Fin.cases d (fun _ => n) j
      coeff := fun j => Fin.cases (FDComod.coeff (adjointComodule k H) b) (fun _ => c) j
      isComatrix := fun j =>
        Fin.cases (FDComod.isComatrix_coeff (adjointComodule k H) b) (fun _ => hc) j
      generates := by
        refine eq_top_iff.2 (hadj.ge.trans (Algebra.adjoin_mono ?_))
        rintro _ ⟨p, rfl⟩
        simp only [Set.mem_iUnion]
        exact ⟨1, p.1, p.2, Or.inl rfl⟩ }
  exact ⟨ρ, (0 : Fin 2), ⟨FDComod.isoOfMatrix (adjointComodule k H) b⟩⟩

/-- A reductive group has such a realisation. -/
theorem exists_isAdjointRepresentation_of_isReductive
    {H : Type u} [CommRing H] [HopfAlgebra k H] (hG : HopfAlgebra.IsReductive k H) :
    ∃ (ρ : LanglandsStatement.MatrixRealisation k H) (j : Fin ρ.count),
      ρ.IsAdjointRepresentation j :=
  have : Algebra.Smooth k H := hG.1
  exists_isAdjointRepresentation

end LanglandsSatake

end
