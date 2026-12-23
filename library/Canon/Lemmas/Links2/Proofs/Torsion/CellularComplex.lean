/-
The cellular chain complex of the maximal abelian covering, in a proof's version and officially.
-/
import Canon.AlgebraicTopology.CellularBasis
import Canon.AlgebraicTopology.ReidemeisterTorsion
import Canon.Bridge.Proofs.CGP.Torsion.EulerTransfer
import Canon.Lemmas.CWComplex.CellularComparison

/-!
# The cellular chain complex of the maximal abelian covering

A proof has its own version `Canon.CellularChainComplex` of the based cellular chain complex of the
maximal abelian covering `E` of a CW complex `X`: matrices over the group ring `ℤ[H₁(X)]` with a
property of singular chains.  Its real version is `Canon.CellularChainComplex.realComplex`.  Both
agree with the official complexes, for all inputs.

## Main results

* `bijective_choices`: a complex of the proof's version is a choice of lifts, orientations and an
  order of the cells.
* `complexIso`, `complexIso_single`: the complex of the proof's version is the official
  `Topology.CWComplex.coveringCellularChainComplex` with the official basis
  `Topology.CWComplex.FundamentalFamily.cellularBasis` of these choices.
* `realComplexIso`, `realComplexIso_single`: the real complex of the proof's version is the official
  `Topology.CWComplex.twistedCellularChainComplex` for the homomorphism from `ℤ[H₁(X)]` to the real
  numbers that sends every element of `H₁(X)` to `1`, with the official basis.
* `baseChangeIso`, `baseChangeIso_single`: the same for every homomorphism to a field.
-/

open CategoryTheory AlgebraicTopology Set Metric Topology Topology.CWComplex

noncomputable section

namespace Published2.Links.Torsion

/-! ### Chains of the two versions -/

section Chains

variable (R : Type) [CommRing R] {E : Type} [TopologicalSpace E]

/-- The singular chains of a space in the proof's version are the official ones. -/
def toChain (n : ℕ) :
    (Canon.singularChainsOver R E).X n ≃ₗ[R] (singularChainComplexB R E).X n :=
  ((HomologicalComplex.eval _ _ n).mapIso (otherComplexIso R E)).toLinearEquiv

theorem toChain_simplexChain (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 1)), E)) :
    toChain R n (Canon.simplexChain R σ) = singularChainComplexB.ofSimplex R n σ :=
  otherComplexIso_simplexChain R σ

theorem toChain_d (n : ℕ) (c : (Canon.singularChainsOver R E).X (n + 1)) :
    toChain R n (((Canon.singularChainsOver R E).d (n + 1) n).hom c) =
      ((singularChainComplexB R E).d (n + 1) n).hom (toChain R (n + 1) c) :=
  (congrArg (fun f => f.hom c) ((otherComplexIso R E).hom.comm (n + 1) n)).symm

/-- Chains carried by a subset are the same in both versions. -/
theorem toChain_mem_iff (A : Set E) (n : ℕ) (c : (Canon.singularChainsOver R E).X n) :
    toChain R n c ∈ supportedChains R A n ↔ c ∈ Canon.chainsSupportedIn R n A := by
  have h : (Canon.chainsSupportedIn R n A).map (toChain R n).toLinearMap =
      supportedChains R A n := by
    refine le_antisymm ?_ ?_
    · rw [Canon.chainsSupportedIn, Submodule.map_span_le]
      rintro _ ⟨σ, hσ, rfl⟩
      rw [LinearEquiv.coe_coe, toChain_simplexChain]
      exact ofSimplex_mem_supportedChains R fun x => hσ ⟨x, rfl⟩
    · rintro _ ⟨y, rfl⟩
      have h0 : ((Canon.chainsSupportedIn R n A).map (toChain R n).toLinearMap).mkQ ∘ₗ
          inclChain R A n = 0 :=
        singularChainComplexB.linearMap_ext R fun s => by
          rw [LinearMap.comp_apply, inclChain_ofSimplex, LinearMap.zero_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
          exact ⟨_, Submodule.subset_span ⟨_, range_subset_iff.2 fun y => (s y).2, rfl⟩,
            toChain_simplexChain R n _⟩
      exact (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun h0 y)
  rw [← h]
  exact (toChain R n).injective.mem_set_image

/-- A chain of `A` whose relative chain vanishes is a chain of `B`. -/
theorem mem_supportedChains_of_relativeChainHom_eq_zero {A B : Set E} (h : B ⊆ A) {n : ℕ}
    {z : (singularChainComplexB R E).X n} (hz : z ∈ supportedChains R A n)
    (h0 : relativeChainHom R A B h n z = 0) : z ∈ supportedChains R B n := by
  obtain ⟨x, rfl⟩ := hz
  rw [relativeChainHom_inclChain] at h0
  obtain ⟨y, rfl⟩ := (range_inclusionChainMap_f R A B h n).symm ▸ LinearMap.mem_ker.2 h0
  refine ⟨y, (LinearMap.congr_fun (singularChainComplexB.linearMap_ext R
    (f := inclChain R A n ∘ₗ ((inclusionChainMap R A B h).f n).hom) (g := inclChain R B n)
    fun s => ?_) y).symm⟩
  rw [LinearMap.comp_apply, inclusionChainMap, singularChainComplexB.map_ofSimplex,
    inclChain_ofSimplex, inclChain_ofSimplex]
  rfl

/-- **Classes of relative cycles**: two cycles of the pair `(A, B)` have one class exactly when
they differ by a boundary in `A` and a chain in `B`. -/
theorem pairClass_eq_iff {A B : Set E} (h : B ⊆ A) {n : ℕ}
    {z z' : (Canon.singularChainsOver R E).X n} (hz : IsPairCycle R A B n (toChain R n z))
    (hz' : IsPairCycle R A B n (toChain R n z')) :
    pairClass R A B h n (toChain R n z) = pairClass R A B h n (toChain R n z') ↔
      ∃ w ∈ Canon.chainsSupportedIn R (n + 1) A,
        z - z' - ((Canon.singularChainsOver R E).d (n + 1) n).hom w ∈
          Canon.chainsSupportedIn R n B := by
  constructor
  · intro he
    obtain ⟨y, hy⟩ := (cycleClass_eq_cycleClass_iff R n _ _ (hz.isCycle h) (hz'.isCycle h)).1 he
    obtain ⟨x, rfl⟩ := relativeHomology.toRelativeChainComplex_f_surjective R A B h (n + 1) y
    have hx : inclChain R A (n + 1) x ∈ supportedChains R A (n + 1) := ⟨x, rfl⟩
    refine ⟨(toChain R (n + 1)).symm (inclChain R A (n + 1) x), ?_, ?_⟩
    · rw [← toChain_mem_iff, LinearEquiv.apply_symm_apply]
      exact hx
    · rw [← toChain_mem_iff, map_sub, map_sub, toChain_d, LinearEquiv.apply_symm_apply]
      refine mem_supportedChains_of_relativeChainHom_eq_zero R h
        (sub_mem (sub_mem hz.1 hz'.1) ⟨_, inclChain_d R A (n + 1) n x⟩) ?_
      rw [map_sub, map_sub, relativeChainHom_d R A B h n hx, relativeChainHom_inclChain, hy,
        sub_self]
  · rintro ⟨w, hw, hd⟩
    refine pairClass_eq_of_sub_mem h ((toChain_mem_iff R A _ w).2 hw) hz' ?_
    rw [← toChain_d, ← map_sub, ← map_sub]
    exact (toChain_mem_iff R B n _).2 hd

end Chains

/-! ### The classes of lifted cells -/

section Cells

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] {x : X}
  {P : Canon.MaximalAbelianCover X x}

/-- The class of a lifted cell in the official cellular chain complex of the covering. -/
def liftClass {n : ℕ} {a : Canon.Cell X n} (L : Canon.CellLift P n a) :
    (coveringCellularChainComplex P.isQuotientCoveringMap).X n :=
  haveI := P.isQuotientCoveringMap.toContinuousConstSMul
  RelCWComplex.equivariantCellClass ℤ (univ : Set X) (Abelianization (FundamentalGroup X x))
    (fun g _ => P.isQuotientCoveringMap.map_smul g) n L.map

variable (P) in
/-- The official cellular chains with the action of the group forgotten. -/
def forget (n : ℕ) : (coveringCellularChainComplex P.isQuotientCoveringMap).X n ≃+
    RelCWComplex.cellularChainGroup ℤ P.proj (univ : Set X) n :=
  haveI := P.isQuotientCoveringMap.toContinuousConstSMul
  let ρ := RelCWComplex.deckRepresentation ℤ (univ : Set X)
    (Abelianization (FundamentalGroup X x)) (fun g _ => P.isQuotientCoveringMap.map_smul g) n
  { toFun := fun y => ρ.asModuleEquiv y
    invFun := fun y => ρ.asModuleEquiv.symm y
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl }

theorem forget_d (n : ℕ) (y : (coveringCellularChainComplex P.isQuotientCoveringMap).X (n + 1)) :
    forget P n (((coveringCellularChainComplex P.isQuotientCoveringMap).d (n + 1) n).hom y) =
      (RelCWComplex.cellularDifferential ℤ P.proj (univ : Set X) n).hom (forget P (n + 1) y) := by
  delta coveringCellularChainComplex RelCWComplex.equivariantCellularComplex
  dsimp only [ChainComplex.of]
  rw [ChainComplex.of_d]
  rfl

omit [T2Space X] in
/-- The simplex of a lifted cell. -/
theorem toChain_simplex {n : ℕ} {a : Canon.Cell X n} (L : Canon.CellLift P n a) :
    toChain ℤ n (Canon.simplexChain ℤ L.simplex) =
      singularChainComplexB.ofSimplex ℤ n (L.map.comp (stdSimplex.toClosedBall n)) := by
  rw [toChain_simplexChain, stdSimplex.toClosedBall_eq_simplexToCube]
  rfl

/-- The simplex of a lifted cell is a relative cycle. -/
theorem isPairCycle_simplex {n : ℕ} {a : Canon.Cell X n} (L : Canon.CellLift P n a) :
    IsPairCycle ℤ (RelCWComplex.liftedSkeletonLT P.proj (univ : Set X) (n + 1))
      (RelCWComplex.liftedSkeletonLT P.proj (univ : Set X) n) n
      (toChain ℤ n (Canon.simplexChain ℤ L.simplex)) := by
  rw [toChain_simplex]
  exact isPairCycle_liftedSimplex ℤ a L.map L.proj_map

/-- Its class is the official class of the cell. -/
theorem pairClass_simplex {n : ℕ} {a : Canon.Cell X n} (L : Canon.CellLift P n a) :
    pairClass ℤ (RelCWComplex.liftedSkeletonLT P.proj (univ : Set X) (n + 1))
      (RelCWComplex.liftedSkeletonLT P.proj (univ : Set X) n)
      (RelCWComplex.liftedSkeletonLT_subset_succ P.proj (univ : Set X) n) n
      (toChain ℤ n (Canon.simplexChain ℤ L.simplex)) = forget P n (liftClass L) := by
  rw [toChain_simplex]
  exact (RelCWComplex.cellClass_eq_pairClass (R := ℤ) (p := P.proj) (C := (univ : Set X)) n
    L.map).symm

/-- The translate of a lifted cell by a covering transformation. -/
def translate {n : ℕ} {a : Canon.Cell X n} (g : Abelianization (FundamentalGroup X x))
    (L : Canon.CellLift P n a) : Canon.CellLift P n a where
  map := ⟨fun v => g • L.map v,
    (P.isQuotientCoveringMap.toContinuousConstSMul.continuous_const_smul g).comp L.map.continuous⟩
  proj_map v := (P.isQuotientCoveringMap.map_smul g).trans (L.proj_map v)

/-- Its class is the translate of the class. -/
theorem liftClass_translate {n : ℕ} {a : Canon.Cell X n}
    (g : Abelianization (FundamentalGroup X x)) (L : Canon.CellLift P n a) :
    liftClass (translate g L) = MonoidAlgebra.of ℤ _ g • liftClass L :=
  haveI := P.isQuotientCoveringMap.toContinuousConstSMul
  (RelCWComplex.of_smul_equivariantCellClass ℤ (univ : Set X)
    (Abelianization (FundamentalGroup X x)) (fun g _ => P.isQuotientCoveringMap.map_smul g) n g
    L.map).symm

/-- **Combinations of translates of a lifted cell** with coefficients in the group ring are
relative cycles; their classes are the multiples of the official class of the cell. -/
theorem cellChain_class {n : ℕ} {a : Canon.Cell X n} (L : Canon.CellLift P n a)
    (c : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))) :
    IsPairCycle ℤ (RelCWComplex.liftedSkeletonLT P.proj (univ : Set X) (n + 1))
        (RelCWComplex.liftedSkeletonLT P.proj (univ : Set X) n) n
        (toChain ℤ n (P.cellChain L c)) ∧
      pairClass ℤ (RelCWComplex.liftedSkeletonLT P.proj (univ : Set X) (n + 1))
        (RelCWComplex.liftedSkeletonLT P.proj (univ : Set X) n)
        (RelCWComplex.liftedSkeletonLT_subset_succ P.proj (univ : Set X) n) n
        (toChain ℤ n (P.cellChain L c)) = forget P n (c • liftClass L) := by
  induction c using MonoidAlgebra.induction_linear with
  | zero =>
    simp only [Canon.MaximalAbelianCover.cellChain, MonoidAlgebra.coeff_zero,
      Finsupp.sum_zero_index, map_zero, zero_smul]
    exact ⟨IsPairCycle.zero n, pairClass_zero _ n⟩
  | add a b ha hb =>
    have hab : P.cellChain L (a + b) = P.cellChain L a + P.cellChain L b := by
      simp only [Canon.MaximalAbelianCover.cellChain, MonoidAlgebra.coeff_add]
      exact Finsupp.sum_add_index' (fun _ => zero_zsmul _) fun _ _ _ => add_zsmul _ _ _
    rw [hab, map_add, add_smul, map_add, pairClass_add _ ha.1 hb.1, ha.2, hb.2]
    exact ⟨ha.1.add hb.1, rfl⟩
  | single g r =>
    have h1 : P.cellChain L (MonoidAlgebra.single g r) =
        r • Canon.simplexChain ℤ (translate g L).simplex := by
      simp only [Canon.MaximalAbelianCover.cellChain, MonoidAlgebra.coeff_single]
      exact Finsupp.sum_single_index (zero_zsmul _)
    rw [h1, map_zsmul, pairClass_zsmul _ (isPairCycle_simplex _), pairClass_simplex,
      liftClass_translate, show MonoidAlgebra.single g r = r • MonoidAlgebra.of ℤ _ g by simp,
      zsmul_eq_mul, mul_smul, Int.cast_smul_eq_zsmul, map_zsmul]
    exact ⟨(isPairCycle_simplex _).zsmul r, rfl⟩

/-- **The boundary of a lifted cell.**  In the proof's version the boundary of an oriented lifted
cell is a combination of oriented lifted cells, up to boundaries in a skeleton and chains in the
skeleton below it, exactly when this holds in the official cellular chain complex. -/
theorem boundary_iff {n : ℕ} {a : Canon.Cell X (n + 1)} (L : Canon.CellLift P (n + 1) a) (ε : ℤˣ)
    {ι : Type*} [Fintype ι] {b : ι → Canon.Cell X n} (M : ∀ k, Canon.CellLift P n (b k))
    (η : ι → ℤˣ) (c : ι → MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))) :
    (∃ w ∈ Canon.chainsSupportedIn ℤ (n + 1) (P.skeletonPreimage (n + 1)),
      ((Canon.singularChainsOver ℤ P.Total).d (n + 1) n).hom
          ((ε : ℤ) • Canon.simplexChain ℤ L.simplex) -
        ∑ k, (η k : ℤ) • P.cellChain (M k) (c k) -
        ((Canon.singularChainsOver ℤ P.Total).d (n + 1) n).hom w ∈
      Canon.chainsSupportedIn ℤ n (P.skeletonPreimage n)) ↔
    ((coveringCellularChainComplex P.isQuotientCoveringMap).d (n + 1) n).hom (ε • liftClass L) =
      ∑ k, c k • η k • liftClass (M k) := by
  have hL := isPairCycle_simplex L
  have hbd : IsPairCycle ℤ (RelCWComplex.liftedSkeletonLT P.proj (univ : Set X) (n + 1))
      (RelCWComplex.liftedSkeletonLT P.proj (univ : Set X) n) n
      (toChain ℤ n (((Canon.singularChainsOver ℤ P.Total).d (n + 1) n).hom
        (Canon.simplexChain ℤ L.simplex))) := by
    rw [toChain_d]
    refine ⟨hL.mem_d, ?_⟩
    have h0 : ((singularChainComplexB ℤ P.Total).d n ((ComplexShape.down ℕ).next n)).hom
        (((singularChainComplexB ℤ P.Total).d (n + 1) n).hom
          (toChain ℤ (n + 1) (Canon.simplexChain ℤ L.simplex))) = 0 :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        ((singularChainComplexB ℤ P.Total).d_comp_d (n + 1) n ((ComplexShape.down ℕ).next n))) _
    rw [h0]
    exact zero_mem _
  have hsum : IsPairCycle ℤ (RelCWComplex.liftedSkeletonLT P.proj (univ : Set X) (n + 1))
      (RelCWComplex.liftedSkeletonLT P.proj (univ : Set X) n) n
      (toChain ℤ n (∑ k, (η k : ℤ) • P.cellChain (M k) (c k))) := by
    rw [map_sum]
    refine IsPairCycle.sum _ fun k => ?_
    rw [map_zsmul]
    exact (cellChain_class (M k) (c k)).1.zsmul _
  have hl : IsPairCycle ℤ (RelCWComplex.liftedSkeletonLT P.proj (univ : Set X) (n + 1))
      (RelCWComplex.liftedSkeletonLT P.proj (univ : Set X) n) n
      (toChain ℤ n (((Canon.singularChainsOver ℤ P.Total).d (n + 1) n).hom
        ((ε : ℤ) • Canon.simplexChain ℤ L.simplex))) := by
    rw [map_zsmul, map_zsmul]
    exact hbd.zsmul _
  refine (pairClass_eq_iff ℤ (RelCWComplex.liftedSkeletonLT_subset_succ P.proj (univ : Set X) n) hl
    hsum).symm.trans ?_
  rw [← (forget P n).injective.eq_iff]
  have h1 : pairClass ℤ (RelCWComplex.liftedSkeletonLT P.proj (univ : Set X) (n + 1))
      (RelCWComplex.liftedSkeletonLT P.proj (univ : Set X) n)
      (RelCWComplex.liftedSkeletonLT_subset_succ P.proj (univ : Set X) n) n
      (toChain ℤ n (((Canon.singularChainsOver ℤ P.Total).d (n + 1) n).hom
        ((ε : ℤ) • Canon.simplexChain ℤ L.simplex))) =
      forget P n (((coveringCellularChainComplex P.isQuotientCoveringMap).d (n + 1) n).hom
        (ε • liftClass L)) := by
    rw [forget_d, Units.smul_def, map_zsmul, map_zsmul, map_zsmul, map_zsmul, ← pairClass_simplex,
      pairClass_zsmul _ hbd, toChain_d]
    exact congrArg ((ε : ℤ) • ·) (RelCWComplex.cellularDifferential_pairClass hL).symm
  have h2 : pairClass ℤ (RelCWComplex.liftedSkeletonLT P.proj (univ : Set X) (n + 1))
      (RelCWComplex.liftedSkeletonLT P.proj (univ : Set X) n)
      (RelCWComplex.liftedSkeletonLT_subset_succ P.proj (univ : Set X) n) n
      (toChain ℤ n (∑ k, (η k : ℤ) • P.cellChain (M k) (c k))) =
      forget P n (∑ k, c k • η k • liftClass (M k)) := by
    simp only [map_sum, map_zsmul]
    rw [pairClass_sum _ _ fun k => (cellChain_class (M k) (c k)).1.zsmul _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pairClass_zsmul _ (cellChain_class (M k) (c k)).1, (cellChain_class (M k) (c k)).2,
      Units.smul_def, smul_comm, map_zsmul]
    rfl
  exact Eq.congr h1 h2

end Cells

/-! ### Choices of lifts, orientations and an order of the cells -/

section Choices

variable {X : Type} [TopologicalSpace X] [CWComplex (univ : Set X)] {x : X}

/-- The choices behind a based cellular chain complex of the maximal abelian covering: an order and
orientations of the cells of `X`, and a lift of each of them. -/
structure Choices (P : Canon.MaximalAbelianCover X x) where
  /-- An upper bound for the dimensions of the cells. -/
  length : ℕ
  /-- The number of cells in each dimension. -/
  rank : ℕ → ℕ
  /-- There are no cells above the bound. -/
  rank_eq_zero : ∀ i, length < i → rank i = 0
  /-- The order of the cells. -/
  order : ∀ i, Fin (rank i) ≃ Canon.Cell X i
  /-- The orientations of the cells. -/
  orientation : ∀ i, Fin (rank i) → ℤˣ
  /-- The lifts of the cells. -/
  lift : ∀ i j, Canon.CellLift P i (order i j)

namespace Choices

variable {P : Canon.MaximalAbelianCover X x} (c : Choices P)

/-- The lifted cells, as an official fundamental family. -/
def family : FundamentalFamily P.proj :=
  FundamentalFamily.mk P.isQuotientCoveringMap.isCoveringMap
    (fun n i => (c.lift n ((c.order n).symm i)).map)
    fun n i v => by
      rw [(c.lift n _).proj_map, Equiv.apply_symm_apply]
      rfl

/-- The orientations, as signs of the cells. -/
def sign (n : ℕ) (i : cell (univ : Set X) n) : ℤˣ :=
  c.orientation n ((c.order n).symm i)

theorem family_lift_order (n : ℕ) (j : Fin (c.rank n)) :
    c.family.lift n (c.order n j) = (c.lift n j).map := by
  have h : ∀ k, k = j → (c.lift n k).map = (c.lift n j).map := by
    rintro _ rfl
    rfl
  exact h _ ((c.order n).symm_apply_apply j)

theorem sign_order (n : ℕ) (j : Fin (c.rank n)) : c.sign n (c.order n j) = c.orientation n j := by
  rw [sign, Equiv.symm_apply_apply]

variable [T2Space X]

/-- The official cellular basis over `ℤ[H₁(X)]` given by the choices, in the chosen order. -/
def basis (n : ℕ) : Module.Basis (Fin (c.rank n))
    (MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)))
    ((coveringCellularChainComplex P.isQuotientCoveringMap).X n) :=
  (c.family.cellularBasis P.isQuotientCoveringMap c.sign n).reindex (c.order n).symm

theorem basis_apply (n : ℕ) (j : Fin (c.rank n)) :
    c.basis n j = c.orientation n j • liftClass (c.lift n j) := by
  have := P.isQuotientCoveringMap.toContinuousConstSMul
  rw [basis, Module.Basis.reindex_apply, Equiv.symm_symm]
  refine (Module.Basis.mk_apply _ _ _).trans ?_
  rw [family_lift_order, sign_order]
  rfl

/-- Matrices have the property that the proof's version asks for exactly when they are the matrices
of the official complex in the official basis. -/
theorem differential_spec_iff (n : ℕ)
    (D : Matrix (Fin (c.rank n)) (Fin (c.rank (n + 1)))
      (MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)))) (j : Fin (c.rank (n + 1))) :
    (∃ w ∈ Canon.chainsSupportedIn ℤ (n + 1) (P.skeletonPreimage (n + 1)),
      ((Canon.singularChainsOver ℤ P.Total).d (n + 1) n).hom
          ((c.orientation (n + 1) j : ℤ) • Canon.simplexChain ℤ (c.lift (n + 1) j).simplex) -
        ∑ k, (c.orientation n k : ℤ) • P.cellChain (c.lift n k) (D k j) -
        ((Canon.singularChainsOver ℤ P.Total).d (n + 1) n).hom w ∈
      Canon.chainsSupportedIn ℤ n (P.skeletonPreimage n)) ↔
    ((coveringCellularChainComplex P.isQuotientCoveringMap).d (n + 1) n).hom (c.basis (n + 1) j) =
      ∑ k, D k j • c.basis n k := by
  simp only [basis_apply]
  exact boundary_iff (c.lift (n + 1) j) (c.orientation (n + 1) j) (c.lift n) (c.orientation n)
    fun k => D k j

section Twisted

universe v

variable {F : Type v} [Field F] (φ : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+* F)

/-- The basis of the official complex `F ⊗_φ C_*(E)` given by the choices. -/
def twistedBasis (n : ℕ) : Module.Basis (Fin (c.rank n)) F
    ((twistedCellularChainComplex P.isQuotientCoveringMap φ).X n) :=
  ExtendScalars.basis φ (c.basis n)

theorem twistedBasis_eq_mk (n : ℕ) (j : Fin (c.rank n)) :
    c.twistedBasis φ n j = ExtendScalars.mk φ (c.basis n j) :=
  ExtendScalars.basis_apply φ (c.basis n) j

theorem twistedBasis_apply (n : ℕ) (j : Fin (c.rank n)) :
    c.twistedBasis φ n j =
      c.family.twistedCellClass P.isQuotientCoveringMap φ c.sign n (c.order n j) := by
  rw [twistedBasis_eq_mk, basis_apply]
  refine congrArg (ExtendScalars.mk φ) ?_
  rw [family_lift_order, sign_order]
  rfl

end Twisted

end Choices

variable [T2Space X] {P : Canon.MaximalAbelianCover X x}

/-- The choices behind a complex of the proof's version. -/
def choices (K : Canon.CellularChainComplex P) : Choices P :=
  ⟨K.complex.length, K.complex.rank, K.complex.rank_eq_zero, K.order, K.orientation, K.lift⟩

/-- **The matrices of the proof's complex** are those of the official cellular chain complex of the
maximal abelian covering over `ℤ[H₁(X)]`, in the official basis. -/
theorem d_basis (K : Canon.CellularChainComplex P) (n : ℕ) (j : Fin (K.complex.rank (n + 1))) :
    ((coveringCellularChainComplex P.isQuotientCoveringMap).d (n + 1) n).hom
        ((choices K).basis (n + 1) j) =
      ∑ k, K.complex.differential n k j • (choices K).basis n k :=
  ((choices K).differential_spec_iff n (K.complex.differential n) j).1 (K.differential_spec n j)

theorem differential_eq_repr (K : Canon.CellularChainComplex P) (n : ℕ)
    (k : Fin (K.complex.rank n)) (j : Fin (K.complex.rank (n + 1))) :
    K.complex.differential n k j = ((choices K).basis n).repr
      (((coveringCellularChainComplex P.isQuotientCoveringMap).d (n + 1) n).hom
        ((choices K).basis (n + 1) j)) k := by
  rw [d_basis]
  exact (congrFun (((choices K).basis n).repr_sum_self fun k => K.complex.differential n k j)
    k).symm

/-- **Every choice of lifts, orientations and an order of the cells belongs to exactly one complex
of the proof's version**: its matrices are those of the official cellular chain complex. -/
theorem bijective_choices : Function.Bijective (choices (P := P)) := by
  refine ⟨?_, fun c => ?_⟩
  · rintro ⟨⟨l, r, h0, D, hD⟩, ord, ori, L, hs⟩ ⟨⟨l', r', h0', D', hD'⟩, ord', ori', L', hs'⟩ h
    obtain ⟨rfl, rfl, h1, h2, h3⟩ := Choices.mk.inj h
    obtain rfl := eq_of_heq h1
    obtain rfl := eq_of_heq h2
    obtain rfl := eq_of_heq h3
    have hDD : D = D' := funext fun n => Matrix.ext fun k j =>
      (differential_eq_repr (⟨⟨l, r, h0, D, hD⟩, ord, ori, L, hs⟩ : Canon.CellularChainComplex P)
        n k j).trans
      (differential_eq_repr (⟨⟨l, r, h0, D', hD'⟩, ord, ori, L, hs'⟩ :
        Canon.CellularChainComplex P) n k j).symm
    subst hDD
    rfl
  · let C := coveringCellularChainComplex P.isQuotientCoveringMap
    refine ⟨⟨⟨c.length, c.rank, c.rank_eq_zero,
      fun n => LinearMap.toMatrix (c.basis (n + 1)) (c.basis n) (C.d (n + 1) n).hom, fun n => ?_⟩,
      c.order, c.orientation, c.lift, fun n j => (c.differential_spec_iff n _ j).2 ?_⟩, rfl⟩
    · rw [← LinearMap.toMatrix_comp, ← ModuleCat.hom_comp, C.d_comp_d]
      exact map_zero _
    · simp only [LinearMap.toMatrix_apply]
      exact ((c.basis n).sum_repr _).symm

end Choices

/-! ### Complexes of matrices and complexes of modules -/

section Matrices

universe u

variable {R : Type u} [CommRing R] (B : Canon.BasedChainComplex R)

/-- The chain complex of modules given by a based complex of matrices. -/
def chainComplex : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (fun i => ModuleCat.of R (B.Chains i)) (fun i => ModuleCat.ofHom (B.d i))
    fun i => ModuleCat.hom_ext (LinearMap.ext fun y => by
      show B.d i (B.d (i + 1) y) = 0
      simp only [Canon.BasedChainComplex.d, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        B.differential_mul i, Matrix.zero_mulVec])

theorem chainComplex_d (i : ℕ) : (chainComplex B).d (i + 1) i = ModuleCat.ofHom (B.d i) := by
  dsimp only [chainComplex, ChainComplex.of]
  rw [ChainComplex.of_d]

variable {B}

/-- In coordinates a differential is given by its matrix. -/
theorem d_equivFun_symm {C : ChainComplex (ModuleCat.{u} R) ℕ}
    {c : ∀ i, Module.Basis (Fin (B.rank i)) R (C.X i)}
    (hd : ∀ i j, (C.d (i + 1) i).hom (c (i + 1) j) = ∑ k, B.differential i k j • c i k)
    (i : ℕ) (y : B.Chains (i + 1)) :
    (C.d (i + 1) i).hom ((c (i + 1)).equivFun.symm y) = (c i).equivFun.symm (B.d i y) := by
  rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply, map_sum]
  simp only [map_smul, hd, Finset.smul_sum, smul_smul, Canon.BasedChainComplex.d,
    Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

/-- A complex of modules with bases in which the differentials have the matrices of a based
complex is isomorphic to the complex of these matrices. -/
def chainComplexIso {C : ChainComplex (ModuleCat.{u} R) ℕ}
    (c : ∀ i, Module.Basis (Fin (B.rank i)) R (C.X i))
    (hd : ∀ i j, (C.d (i + 1) i).hom (c (i + 1) j) = ∑ k, B.differential i k j • c i k) :
    chainComplex B ≅ C :=
  HomologicalComplex.Hom.isoOfComponents (fun i => (c i).equivFun.symm.toModuleIso) (by
    rintro i j rfl
    rw [chainComplex_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun y => d_equivFun_symm hd j y))

/-- The isomorphism sends the standard basis to the given basis. -/
theorem chainComplexIso_single {C : ChainComplex (ModuleCat.{u} R) ℕ}
    (c : ∀ i, Module.Basis (Fin (B.rank i)) R (C.X i))
    (hd : ∀ i j, (C.d (i + 1) i).hom (c (i + 1) j) = ∑ k, B.differential i k j • c i k)
    (i : ℕ) (j : Fin (B.rank i)) :
    ((chainComplexIso c hd).hom.f i).hom (Pi.single j 1 : B.Chains i) = c i j := by
  show (c i).equivFun.symm (Pi.single j 1) = c i j
  rw [LinearEquiv.symm_apply_eq]
  refine funext fun k => ?_
  rw [Module.Basis.equivFun_self, Pi.single_apply]
  simp only [eq_comm]

end Matrices

/-! ### The isomorphisms -/

section Isomorphisms

universe v

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] {x : X}
  {P : Canon.MaximalAbelianCover X x} (K : Canon.CellularChainComplex P)

/-- **The proof's cellular chain complex is the official one**, the complex `C_*(E)` over `ℤ[H₁(X)]`
of the maximal abelian covering. -/
def complexIso : chainComplex K.complex ≅ coveringCellularChainComplex P.isQuotientCoveringMap :=
  chainComplexIso (choices K).basis (d_basis K)

/-- The isomorphism sends the standard basis to the official basis of the lifted cells. -/
theorem complexIso_single (n : ℕ) (j : Fin (K.complex.rank n)) :
    ((complexIso K).hom.f n).hom (Pi.single j 1 : K.complex.Chains n) =
      (choices K).family.cellularBasis P.isQuotientCoveringMap (choices K).sign n (K.order n j) :=
  (chainComplexIso_single (choices K).basis (d_basis K) n j).trans
    (Module.Basis.reindex_apply _ _ _)

variable {F : Type v} [Field F] (φ : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+* F)

/-- The matrices of the base change are those of the official complex in the official basis. -/
theorem d_twistedBasis (n : ℕ) (j : Fin (K.complex.rank (n + 1))) :
    ((twistedCellularChainComplex P.isQuotientCoveringMap φ).d (n + 1) n).hom
        ((choices K).twistedBasis φ (n + 1) j) =
      ∑ k, (K.complex.baseChange φ).differential n k j • (choices K).twistedBasis φ n k := by
  refine (congrArg _ ((choices K).twistedBasis_eq_mk φ (n + 1) j)).trans
    ((ExtendScalars.map_mk φ _ _).trans
      ((congrArg (ExtendScalars.mk φ) (d_basis K n j)).trans ?_))
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ExtendScalars.mk_smul]
  exact congrArg (φ (K.complex.differential n k j) • ·)
    ((choices K).twistedBasis_eq_mk φ n k).symm

/-- **Extension of scalars**: for every ring homomorphism `φ` from `ℤ[H₁(X)]` to a field `F` the
base change of the proof's complex is the official complex `F ⊗_φ C_*(E)`. -/
def baseChangeIso : chainComplex (K.complex.baseChange φ) ≅
    twistedCellularChainComplex P.isQuotientCoveringMap φ :=
  chainComplexIso (B := K.complex.baseChange φ) ((choices K).twistedBasis φ) (d_twistedBasis K φ)

/-- The isomorphism sends the standard basis to the official basis of the lifted cells. -/
theorem baseChangeIso_single (n : ℕ) (j : Fin (K.complex.rank n)) :
    ((baseChangeIso K φ).hom.f n).hom (Pi.single j 1 : Fin (K.complex.rank n) → F) =
      (choices K).family.twistedCellClass P.isQuotientCoveringMap φ (choices K).sign n
        (K.order n j) :=
  (chainComplexIso_single (B := K.complex.baseChange φ) ((choices K).twistedBasis φ)
    (d_twistedBasis K φ) n j).trans ((choices K).twistedBasis_apply φ n j)

/-- The augmentation: the ring homomorphism from the group ring to the real numbers that sends every
element of the group to `1`. -/
def augmentation (G : Type) [Group G] : MonoidAlgebra ℤ G →+* ℝ :=
  (MonoidAlgebra.lift ℤ ℝ G 1).toRingHom

theorem augmentation_of (G : Type) [Group G] (g : G) :
    augmentation G (MonoidAlgebra.of ℤ G g) = 1 :=
  MonoidAlgebra.lift_of _ _

/-- **The real cellular chain complex of the proof's version is an official twisted complex**:
`ℝ ⊗_φ C_*(E)`, for the maximal abelian covering `E` of `X` and the homomorphism `φ : ℤ[H₁(X)] → ℝ`
that sends every element of `H₁(X)` to `1`. -/
def realComplexIso : chainComplex K.realComplex ≅
    twistedCellularChainComplex P.isQuotientCoveringMap
      (augmentation (Abelianization (FundamentalGroup X x))) :=
  baseChangeIso K (augmentation _)

/-- The basis of the proof's real complex is the official basis: the vectors `1 ⊗ (± ẽ)` of the same
lifted cells, with the same orientations, in the same order. -/
theorem realComplexIso_single (n : ℕ) (j : Fin (K.complex.rank n)) :
    ((realComplexIso K).hom.f n).hom (Pi.single j 1 : Fin (K.complex.rank n) → ℝ) =
      (choices K).family.twistedCellClass P.isQuotientCoveringMap
        (augmentation (Abelianization (FundamentalGroup X x))) (choices K).sign n (K.order n j) :=
  baseChangeIso_single K _ n j

end Isomorphisms

end Published2.Links.Torsion
