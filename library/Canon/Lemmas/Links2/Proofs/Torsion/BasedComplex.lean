/-
Torsions of based complexes given by matrices are the official torsions.
-/
import Canon.Bridge.Proofs.CGP.Torsion.EulerBased
import Canon.Lemmas.Torsion.BasisMatrix

/-!
# The torsion and the sign-refined torsion of based chain complexes

A `Canon.BasedChainComplex` over a field is a finite sequence of matrices.  The official torsions
`Torsion.acyclicTorsion` and `Torsion.signRefinedTorsion` are those of a chain complex of vector
spaces with bases.  Every such complex of finite length has a based complex of matrices
(`ofComplex`), and every based complex of matrices is that of a complex with bases
(`ofComplex_toComplex`).  The torsions of the two agree, for all inputs.

## Main results

* `acyclicTorsion_eq`: the torsions of acyclic complexes agree.
* `signRefinedTorsion_eq`: the sign-refined torsions agree, for every basis of the homology.
-/

open CategoryTheory Module Canon

noncomputable section

namespace Published2.Links.Torsion

universe u v

variable {F : Type u} [Field F]

/-! ### From complexes with bases to matrices and back -/

section OfComplex

variable (C : ChainComplex (ModuleCat.{v} F) ℕ) {n : ℕ → ℕ}
  (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) (m : ℕ) (hm : ∀ i, m < i → n i = 0)

/-- The based complex of the matrices of the differentials of `C` in the bases `c`, for a complex
`C` of length `m`. -/
def ofComplex : BasedChainComplex F where
  length := m
  rank := n
  rank_eq_zero := hm
  differential := _root_.Torsion.basisMatrix C c
  differential_mul := _root_.Torsion.basisMatrix_mul C c

/-- The differentials of `C` are given by the matrices of `ofComplex`. -/
theorem d_eq_sum (i : ℕ) (j : Fin (n (i + 1))) : (C.d (i + 1) i).hom (c (i + 1) j) =
    ∑ k, (ofComplex C c m hm).differential i k j • c i k := by
  refine ((c i).sum_repr ((C.d (i + 1) i).hom (c (i + 1) j))).symm.trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  exact congrArg (· • c i k)
    (LinearMap.toMatrix_apply (c (i + 1)) (c i) (C.d (i + 1) i).hom k j).symm

end OfComplex

section ToComplex

variable (B : BasedChainComplex F)

/-- The chain complex of the coordinate spaces of a based complex of matrices. -/
def toComplex : ChainComplex (ModuleCat.{u} F) ℕ :=
  _root_.Torsion.matrixComplex B.differential B.differential_mul

/-- The standard bases of the coordinate spaces. -/
def toBasis (i : ℕ) : Module.Basis (Fin (B.rank i)) F ((toComplex B).X i) :=
  _root_.Torsion.matrixBasis B.differential B.differential_mul (fun _ => Equiv.refl _) i

/-- The matrices of the complex of coordinate spaces in the standard bases. -/
theorem basisMatrix_toComplex (i : ℕ) :
    _root_.Torsion.basisMatrix (toComplex B) (toBasis B) i = B.differential i := by
  ext k j
  refine (LinearMap.toMatrix_apply _ _ _ k j).trans ?_
  refine (_root_.Torsion.matrixBasis_repr _ _ _ i _ k).trans ?_
  have h := _root_.Torsion.matrixComplex_d_apply B.differential B.differential_mul i
    (Pi.single j (1 : F))
  have hb : toBasis B (i + 1) j = (Pi.single j (1 : F) : Fin (B.rank (i + 1)) → F) :=
    _root_.Torsion.matrixBasis_apply B.differential B.differential_mul (fun _ => Equiv.refl _) _ j
  rw [hb]
  refine (congrFun h k).trans ?_
  rw [Matrix.mulVec_single_one]
  rfl

/-- The differentials of the complex of coordinate spaces are given by the matrices. -/
theorem d_toBasis (i : ℕ) (j : Fin (B.rank (i + 1))) :
    ((toComplex B).d (i + 1) i).hom (toBasis B (i + 1) j) =
      ∑ k, B.differential i k j • toBasis B i k :=
  (d_eq_sum (toComplex B) (toBasis B) B.length B.rank_eq_zero i j).trans <|
    Finset.sum_congr rfl fun k _ =>
      congrArg (· • toBasis B i k) (congrFun (congrFun (basisMatrix_toComplex B i) k) j)

/-- Every based complex of matrices is that of a chain complex with bases. -/
theorem ofComplex_toComplex : ofComplex (toComplex B) (toBasis B) B.length B.rank_eq_zero = B := by
  have h := funext (basisMatrix_toComplex B)
  unfold ofComplex
  congr 1

end ToComplex

/-! ### The torsions -/

section Torsions

variable (C : ChainComplex (ModuleCat.{v} F) ℕ) {n : ℕ → ℕ}
  (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) (m : ℕ) (hm : ∀ i, m < i → n i = 0)

/-- A complex of vector spaces is acyclic exactly when its based complex of matrices is. -/
theorem isAcyclic_ofComplex_iff : (ofComplex C c m hm).IsAcyclic ↔ C.Acyclic :=
  (BasedChainComplex.Coordinates.acyclic_iff (B := ofComplex C c m hm) (d_eq_sum C c m hm)).symm

/-- **The torsion of an acyclic based complex is the official one.**  For every acyclic chain
complex `C` of finite length with bases, the torsion `IsAcyclic.torsion` of its matrices is
`Torsion.acyclicTorsion C c`. -/
theorem acyclicTorsion_eq (h : (ofComplex C c m hm).IsAcyclic) :
    h.torsion = _root_.Torsion.acyclicTorsion C c :=
  (BasedChainComplex.Coordinates.acyclicTorsion_eq (B := ofComplex C c m hm)
    (d_eq_sum C c m hm) h).symm

/-- The torsion of an acyclic based complex `B` of matrices is the official torsion of the complex
of coordinate spaces in the standard bases. -/
theorem torsion_eq_acyclicTorsion_toComplex {B : BasedChainComplex F} (h : B.IsAcyclic) :
    h.torsion = _root_.Torsion.acyclicTorsion (toComplex B) (toBasis B) :=
  (BasedChainComplex.Coordinates.acyclicTorsion_eq (d_toBasis B) h).symm

variable {k : ℕ → ℕ} (h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i))

include h in
/-- The number of vectors in a basis of the homology is the Betti number of the based complex. -/
theorem betti_ofComplex (i : ℕ) : (ofComplex C c m hm).betti i = k i := by
  rw [BasedChainComplex.betti, (BasedChainComplex.Coordinates.homologyEquiv
    (B := ofComplex C c m hm) (d_eq_sum C c m hm) i).finrank_eq, finrank_eq_card_basis (h i),
    Fintype.card_fin]

/-- The bases of the homology of the based complex of matrices that correspond to bases `h` of the
homology of `C`. -/
def homologyBasis : (ofComplex C c m hm).HomologyBasis := fun i =>
  ((h i).map (BasedChainComplex.Coordinates.homologyEquiv
    (B := ofComplex C c m hm) (d_eq_sum C c m hm) i).symm).reindex
      (finCongr (betti_ofComplex C c m hm h i).symm)

/-- Renaming the number of vectors in the bases of the homology does not change the torsion. -/
theorem torsion_reindex {k' : ℕ → ℕ} (e : ∀ i, k i = k' i) :
    _root_.Torsion.torsion C c (fun i => (h i).reindex (finCongr (e i))) =
      _root_.Torsion.torsion C c h := by
  obtain rfl : k = k' := funext e
  exact congrArg _ (funext fun i => Module.Basis.eq_of_apply_eq fun j => by simp)

/-- **The torsion of a based complex with based homology is the official one.** -/
theorem torsion_eq : (ofComplex C c m hm).torsion (homologyBasis C c m hm h) =
    _root_.Torsion.torsion C c h := by
  rw [← BasedChainComplex.Coordinates.torsion_map (B := ofComplex C c m hm) (d_eq_sum C c m hm),
    ← torsion_reindex C c h fun i => (betti_ofComplex C c m hm h i).symm]
  congr 1
  funext i
  refine Module.Basis.eq_of_apply_eq fun j => ?_
  simp [homologyBasis]

/-- **The sign-refined torsion of a based complex is the official one.**  For every chain complex
`C` of length `m` with bases `c` and bases `h` of its homology, the sign-refined torsion of its
matrices is `Torsion.signRefinedTorsion m C c h`. -/
theorem signRefinedTorsion_eq :
    (ofComplex C c m hm).signRefinedTorsion (homologyBasis C c m hm h) =
      _root_.Torsion.signRefinedTorsion m C c h := by
  have hk : (ofComplex C c m hm).betti = k := funext (betti_ofComplex C c m hm h)
  rw [BasedChainComplex.signRefinedTorsion, torsion_eq, _root_.Torsion.signRefinedTorsion,
    if_pos hm, BasedChainComplex.signExponent, hk]
  rfl

/-- The sign-refined torsion of a based complex `B` of matrices with any bases `hb` of its homology
is the official one of the complex of coordinate spaces in the standard bases. -/
theorem signRefinedTorsion_eq_toComplex {B : BasedChainComplex F} (hb : B.HomologyBasis) :
    B.signRefinedTorsion hb = _root_.Torsion.signRefinedTorsion B.length (toComplex B) (toBasis B)
      fun i => (hb i).map (BasedChainComplex.Coordinates.homologyEquiv (d_toBasis B) i) := by
  rw [BasedChainComplex.signRefinedTorsion, _root_.Torsion.signRefinedTorsion,
    if_pos B.rank_eq_zero, BasedChainComplex.Coordinates.torsion_map (d_toBasis B)]
  rfl

end Torsions

end Published2.Links.Torsion

end
