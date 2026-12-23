import Canon.Lemmas.Links2.Proofs.Torsion.MatrixHomology
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Expansion
import Canon.Lemmas.Links2.ElementaryExpansion.Matrix

/-!
# Elementary expansions of based complexes of matrices

The theorems on torsions expand a based complex of matrices by elementary pairs.  The matrices, the
complex and the isomorphism of the homology are those of the official elementary expansion; only the
order of the basis differs: the lower elements of the new pairs come first.

## Main results

* `Published2.Links.Torsion.expandMatrix_eq`: the matrices.
* `Published2.Links.Torsion.expandIso`, `Published2.Links.Torsion.expandIso_single`: the complexes
  with their bases.
* `Published2.Links.Torsion.homologyMap_projection_expandHomologyEquiv`: the isomorphisms of the
  homology.
-/

open CategoryTheory Canon.BasedChainComplex

noncomputable section

namespace Published2.Links.Torsion

universe u

variable {R : Type u} [CommRing R] (C : Canon.BasedChainComplex R) (r : ℕ → ℕ)

/-- The numbers of pairs, as a function with finite support. -/
def pairs {r : ℕ → ℕ} {L : ℕ} (hr : ∀ i, L ≤ i → r i = 0) : ℕ →₀ ℕ :=
  .onFinset (Finset.range L) r fun i hi => Finset.mem_range.2 (not_le.1 fun h => hi (hr i h))

/-- The order of the three groups of basis elements: the old ones, the upper and the lower ones. -/
def expandBlock (i : ℕ) : (Fin (r i) ⊕ Fin (C.rank i)) ⊕ Fin (pairTops r i) ≃
    Fin (C.rank i) ⊕ Fin (ElementaryExpansion.upper r i) ⊕ Fin (r i) where
  toFun := Sum.elim (Sum.elim (.inr ∘ .inr) .inl) (.inr ∘ .inl)
  invFun := Sum.elim (.inl ∘ .inr) (Sum.elim .inr (.inl ∘ .inl))
  left_inv := by rintro ((k | k) | k) <;> rfl
  right_inv := by rintro (k | k | k) <;> rfl

/-- **The matrices of an elementary expansion** are the matrices of the differentials of the
official one in its bases. -/
theorem expandMatrix_eq {L : ℕ} (hr : ∀ i, L ≤ i → r i = 0) (i : ℕ) : C.expandMatrix r i =
    (LinearMap.toMatrix
      (ElementaryExpansion.basis (C := chainComplex C) (fun i => Pi.basisFun R (Fin (C.rank i)))
        (pairs hr) (i + 1))
      (ElementaryExpansion.basis (fun i => Pi.basisFun R (Fin (C.rank i))) (pairs hr) i)
      ((ElementaryExpansion.expand (chainComplex C) (pairs hr)).d (i + 1) i).hom).submatrix
        (expandBlock C r i) (expandBlock C r (i + 1)) := by
  have h : LinearMap.toMatrix (Pi.basisFun R (Fin (C.rank (i + 1))))
      (Pi.basisFun R (Fin (C.rank i))) ((chainComplex C).d (i + 1) i).hom = C.differential i := by
    rw [chainComplex_d]
    exact LinearMap.toMatrix'_toLin' (C.differential i)
  refine Eq.trans ?_ (congrArg (Matrix.submatrix · _ _) ((ElementaryExpansion.toMatrix_expand_d
    (C := chainComplex C) (fun i => Pi.basisFun R (Fin (C.rank i))) (pairs hr) i).trans
      (congrArg (Matrix.fromBlocks · 0 0 (.fromBlocks 0 0 1 0)) h)).symm)
  ext k j
  rcases k with (k | k) | k <;> rcases j with (j | j) | j
  case inl.inl.inr =>
    refine Eq.trans ?_ (Matrix.one_apply (n := Fin (r i)) (i := k) (j := j)).symm
    exact if_congr (Fin.ext_iff (n := r i)).symm rfl rfl
  all_goals rfl

variable {C r}

/-- The coefficients of a chain with given components. -/
theorem join_apply_symm {i : ℕ} (a : Fin (r i) → R) (c : C.Chains i) (b : Fin (pairTops r i) → R)
    (k : (Fin (r i) ⊕ Fin (C.rank i)) ⊕ Fin (pairTops r i)) :
    join a c b ((C.expandPart r i).symm k) = Sum.elim (Sum.elim a c) b k :=
  congrArg (Sum.elim (Sum.elim a c) b) ((C.expandPart r i).apply_symm_apply k)

variable {L : ℕ} (hL : C.length ≤ L) (hr : ∀ i, L ≤ i → r i = 0)

/-- A chain of the expansion has three components: a chain of the given complex and combinations of
the upper and of the lower elements. -/
def expandChainsEquiv (i : ℕ) : (C.expand r hL hr).Chains i ≃ₗ[R]
    (ElementaryExpansion.expand (chainComplex C) (pairs hr)).X i where
  toFun x := (fun k => x ((C.expandPart r i).symm (.inl (.inr k))),
    fun k => x ((C.expandPart r i).symm (.inr k)),
    fun k => x ((C.expandPart r i).symm (.inl (.inl k))))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := join (C := C) (r := r) x.2.2 x.1 x.2.1
  left_inv x := by
    obtain ⟨a, c, b, rfl⟩ := join_surjective x
    simp only [join_apply_symm]
    rfl
  right_inv x := Prod.ext (funext fun k => join_apply_symm (C := C) x.2.2 x.1 x.2.1 (.inl (.inr k)))
    (Prod.ext (funext fun k => join_apply_symm (C := C) x.2.2 x.1 x.2.1 (.inr k))
      (funext fun k => join_apply_symm (C := C) x.2.2 x.1 x.2.1 (.inl (.inl k))))

/-- The components of a chain. -/
theorem expandChainsEquiv_join {i : ℕ} (a : Fin (r i) → R) (c : C.Chains i)
    (b : Fin (pairTops r i) → R) : expandChainsEquiv hL hr i (join a c b) = (c, b, a) :=
  (expandChainsEquiv hL hr i).apply_symm_apply (c, b, a)

/-- **The elementary expansion** of a based complex of matrices is the official one. -/
def expandIso :
    chainComplex (C.expand r hL hr) ≅ ElementaryExpansion.expand (chainComplex C) (pairs hr) :=
  HomologicalComplex.Hom.isoOfComponents (fun i => (expandChainsEquiv hL hr i).toModuleIso) (by
    rintro _ i rfl
    rw [chainComplex_d, ElementaryExpansion.expand_d, chainComplex_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨a, c, b, rfl⟩ := join_surjective x
    have h := expandChainsEquiv_join hL hr b (C.d i c) 0
    rw [← d_join hL hr i a c b] at h
    exact (congrArg (fun x => (C.d i x.1, (0 : Fin (pairTops r i) → R), x.2.1))
      (expandChainsEquiv_join hL hr a c b)).trans h.symm)

/-- The isomorphism of the complexes takes the standard basis to the official basis. -/
theorem expandIso_single (i : ℕ) (k : (Fin (r i) ⊕ Fin (C.rank i)) ⊕ Fin (pairTops r i)) :
    ((expandIso hL hr).hom.f i).hom
        (Pi.single ((C.expandPart r i).symm k) 1 : (C.expand r hL hr).Chains i) =
      ElementaryExpansion.basis (fun i => Pi.basisFun R (Fin (C.rank i))) (pairs hr) i
        (expandBlock C r i k) := by
  have h (j) : (Pi.single ((C.expandPart r i).symm k) 1 : Fin (C.expandRank r i) → R)
      ((C.expandPart r i).symm j) = if j = k then 1 else 0 := by
    rw [Pi.single_apply]
    exact if_congr (C.expandPart r i).symm.apply_eq_iff_eq rfl rfl
  have e : ((expandIso hL hr).hom.f i).hom
      (Pi.single ((C.expandPart r i).symm k) 1 : (C.expand r hL hr).Chains i) =
      (fun j => if .inl (.inr j) = k then 1 else 0, fun j => if .inr j = k then 1 else 0,
        fun j => if .inl (.inl j) = k then 1 else 0) :=
    Prod.ext (funext fun j => h (.inl (.inr j))) (Prod.ext (funext fun j => h (.inr j))
      (funext fun j => h (.inl (.inl j))))
  refine e.trans (Eq.trans ?_ (Module.Basis.prod_apply (Pi.basisFun R (Fin (C.rank i)))
    ((Pi.basisFun R (Fin (pairTops r i))).prod (Pi.basisFun R (Fin (r i)))) _).symm)
  rcases k with (k | k) | k <;>
    refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) (funext fun j => ?_)) <;>
    simp [expandBlock, Module.Basis.prod_apply, Pi.single_apply]

/-- **The isomorphism of the homology** with that of an elementary expansion is inverse to the one
that the projection of the official elementary expansion induces. -/
theorem homologyMap_projection_expandHomologyEquiv (i : ℕ) (x : C.Homology i) :
    (HomologicalComplex.homologyMap
        (ElementaryExpansion.projection (chainComplex C) (pairs hr)) i).hom
      ((HomologicalComplex.homologyMap (expandIso hL hr).hom i).hom
        (matrixHomologyEquiv (C.expand r hL hr) i (expandHomologyEquiv hL hr i x))) =
      matrixHomologyEquiv C i x := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  let p := ElementaryExpansion.projection (chainComplex C) (pairs hr)
  let y := matrixCyclesEquiv (C.expand r hL hr) i ⟨_, expandIncl_mem_cycles hL hr z.2⟩
  have h := congrArg (fun f => f.hom y)
    (HomologicalComplex.homologyπ_naturality ((expandIso hL hr).hom ≫ p) i)
  rw [HomologicalComplex.homologyMap_comp] at h
  refine h.trans (congrArg ((chainComplex C).homologyπ i).hom
    (_root_.Torsion.iCycles_injective (chainComplex C) i ?_))
  have h' := congrArg (fun f => f.hom y)
    (HomologicalComplex.cyclesMap_i ((expandIso hL hr).hom ≫ p) i)
  refine h'.trans (Eq.trans ?_ (iCycles_matrixCyclesEquiv C i z).symm)
  refine (congrArg (fun c => (expandChainsEquiv hL hr i c).1)
    (iCycles_matrixCyclesEquiv (C.expand r hL hr) i _)).trans ?_
  exact congrArg Prod.fst (expandChainsEquiv_join hL hr 0 z.1 0)

end Published2.Links.Torsion
