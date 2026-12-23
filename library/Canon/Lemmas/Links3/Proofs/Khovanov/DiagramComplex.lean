import Canon.Bridge.Proofs.LinkHomology.CodeChains
import Canon.Khovanov.BigradedCohomology
import Canon.Khovanov.NormalizedComplex

/-!
# The Khovanov complex of a link diagram

Some proofs use the Khovanov complex of a `Canon.LinkDiagram`, an oriented code that need not be
planar. For a planar diagram `D` it is the official Khovanov complex of the code
`Diagram.PD.ofUnoriented` read from `D`, with the orientation `Diagram.PD.ofLinkOrientation`: the
generators are the enhanced states, and `Published3.Links.Khovanov.chainsEquiv` identifies the
chains, sending each generator to its enhanced state up to sign. Under this identification the
gradings, the differentials, the chain groups `C^{i,j}` and the homology groups `H^{i,j}`
correspond.
-/

universe u

noncomputable section

open Canon.LinkHomology KhovanovB Diagram.PD

namespace Published3.Links.Khovanov

variable (R : Type u) [CommRing R] (D : Canon.LinkDiagram) (hD : D.IsPlanar)

/-- The sign between the two cubes of smoothings is `1` or `-1`. -/
theorem cast_stateTwist_mul_self (x : EnhancedState (ofUnoriented D.toUnorientedDiagram hD)) :
    (stateTwist _ hD x : R) * stateTwist _ hD x = 1 := by
  rw [← Int.cast_mul, stateTwist, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, Int.cast_one]

/-- The chains of the planar diagram `D` as chains on the enhanced states of the code read from
`D`: the value at an enhanced state is the value at its generator, times a sign that depends only
on the number of 1-smoothings. -/
def chainsEquiv : (KhovanovGenerator D.toUnorientedDiagram → R) ≃ₗ[R]
    (EnhancedState (ofUnoriented D.toUnorientedDiagram hD) → R) :=
  .ofLinearMap
    { toFun := fun v x => (stateTwist _ hD x : R) * v (generatorEquiv _ hD x)
      map_add' := fun _ _ => funext fun _ => mul_add _ _ _
      map_smul' := fun _ _ => funext fun _ => mul_left_comm _ _ _ }
    { toFun := fun w g => (stateTwist _ hD ((generatorEquiv _ hD).symm g) : R) *
        w ((generatorEquiv _ hD).symm g)
      map_add' := fun _ _ => funext fun _ => mul_add _ _ _
      map_smul' := fun _ _ => funext fun _ => mul_left_comm _ _ _ }
    (LinearMap.ext fun w => funext fun x => by
      simp [← mul_assoc, cast_stateTwist_mul_self])
    (LinearMap.ext fun v => funext fun g => by
      simp [← mul_assoc, cast_stateTwist_mul_self])

/-- The value of the identified chain at an enhanced state. -/
theorem chainsEquiv_apply (v : KhovanovGenerator D.toUnorientedDiagram → R)
    (x : EnhancedState (ofUnoriented D.toUnorientedDiagram hD)) :
    chainsEquiv R D hD v x = (stateTwist _ hD x : R) * v (generatorEquiv _ hD x) :=
  rfl

/-- The identified chain is zero at an enhanced state exactly when the chain is zero at its
generator. -/
theorem chainsEquiv_apply_eq_zero_iff (v : KhovanovGenerator D.toUnorientedDiagram → R)
    (x : EnhancedState (ofUnoriented D.toUnorientedDiagram hD)) :
    chainsEquiv R D hD v x = 0 ↔ v (generatorEquiv _ hD x) = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [chainsEquiv_apply, h, mul_zero]⟩
  rw [← one_mul (v _), ← cast_stateTwist_mul_self R D hD x, mul_assoc, ← chainsEquiv_apply, h,
    mul_zero]

/-- **The differential.** The identification of the chains carries the Khovanov differential of a
planar diagram to the official one. -/
theorem khovanovDifferential_agreement (v : KhovanovGenerator D.toUnorientedDiagram → R) :
    chainsEquiv R D hD (khovanovDifferential R D v) = differential R _ (chainsEquiv R D hD v) := by
  funext y
  rw [chainsEquiv_apply, differential_apply]
  simp only [khovanovDifferential, bracketDifferential, Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, Matrix.of_apply, Finset.mul_sum]
  rw [← Equiv.sum_comp (generatorEquiv _ hD)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h := congrArg (Int.cast (R := R)) (differentialCoeff_generatorEquiv _ hD x y)
  have hc : KhovanovGenerator.differentialCoeff (0 : R) 0 (generatorEquiv _ hD x)
      (generatorEquiv _ hD y) = (KhovanovGenerator.differentialCoeff (0 : ℤ) 0
        (generatorEquiv _ hD x) (generatorEquiv _ hD y) : ℤ) := by
    simp only [KhovanovGenerator.differentialCoeff, Int.cast_sum]
    exact Finset.sum_congr rfl fun a _ => by split <;> simp [cast_edgeCoeff]
  rw [hc, chainsEquiv_apply]
  push_cast at h
  linear_combination v (generatorEquiv _ hD x) * h

/-- **The homological degree** of the generator of an enhanced state is the official one. -/
theorem homologicalDegree_generatorEquiv
    (x : EnhancedState (ofUnoriented D.toUnorientedDiagram hD)) :
    (generatorEquiv _ hD x).homologicalDegree = x.homologicalDegree (ofLinkOrientation D hD) := by
  rw [KhovanovGenerator.homologicalDegree, EnhancedState.homologicalDegree,
    ← card_sign_eq_neg_one_ofLinkOrientation D hD]
  rfl

/-- **The quantum degree** of the generator of an enhanced state is the official one. -/
theorem quantumDegree_generatorEquiv
    (x : EnhancedState (ofUnoriented D.toUnorientedDiagram hD)) :
    (generatorEquiv _ hD x).quantumDegree = x.quantumDegree (ofLinkOrientation D hD) := by
  have hn := card_sign_eq_neg_one_ofLinkOrientation D hD
  have hp := card_sign_eq_one_ofLinkOrientation D hD
  rw [KhovanovGenerator.quantumDegree, bracketDegree_generatorEquiv, EnhancedState.quantumDegree,
    EnhancedState.homologicalDegree, EnhancedState.qDegree, EnhancedState.pDegree,
    EnhancedState.height, ← hn, ← hp]
  ring

/-- A chain is a combination of the basis functions of a set of enhanced states exactly when it
vanishes at all others. -/
theorem mem_span_basisFun_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → R) (s : Set ι) :
    w ∈ Submodule.span R (Pi.basisFun R ι '' s) ↔ ∀ x, w x ≠ 0 → x ∈ s := by
  rw [Module.Basis.mem_span_image]
  exact ⟨fun h x hx => h (by simpa using hx), fun h x hx => h x (by simpa using hx)⟩

/-- **The homological grading.** A chain lies in the official piece of homological degree `i`
exactly when it is a combination of generators of homological degree `i`. -/
theorem homologicalDegree_agreement (v : KhovanovGenerator D.toUnorientedDiagram → R) (i : ℤ) :
    chainsEquiv R D hD v ∈ homologicalGrading R _ (ofLinkOrientation D hD) i ↔
      ∀ g, v g ≠ 0 → g.homologicalDegree = i := by
  classical
  rw [homologicalGrading, mem_span_basisFun_iff, ← (generatorEquiv _ hD).forall_congr_right]
  exact forall_congr' fun x => by
    rw [Ne, chainsEquiv_apply_eq_zero_iff, homologicalDegree_generatorEquiv]
    rfl

/-- **The quantum grading.** A chain lies in the official piece of quantum degree `j` exactly when
it is a combination of generators of quantum degree `j`. -/
theorem quantumDegree_agreement (v : KhovanovGenerator D.toUnorientedDiagram → R) (j : ℤ) :
    chainsEquiv R D hD v ∈ quantumGrading R _ (ofLinkOrientation D hD) j ↔
      ∀ g, v g ≠ 0 → g.quantumDegree = j := by
  classical
  rw [quantumGrading, mem_span_basisFun_iff, ← (generatorEquiv _ hD).forall_congr_right]
  exact forall_congr' fun x => by
    rw [Ne, chainsEquiv_apply_eq_zero_iff, quantumDegree_generatorEquiv]
    rfl

/-- The chain group `C^{i,j}` consists of the chains of the official bracket in the shifted height
and degree. -/
theorem chainsEquiv_mem_bracketPiece_iff (v : KhovanovGenerator D.toUnorientedDiagram → R)
    {i j a b : ℤ} (ha : a = i + D.numNegative) (hb : b = j + 2 * D.numNegative - D.numPositive) :
    chainsEquiv R D hD v ∈ bracketPiece R _ a b ↔ v ∈ khovanovChains R D i j := by
  subst ha hb
  change (∀ x, _ → _) ↔ ∀ g, _ → _
  rw [← (generatorEquiv _ hD).forall_congr_right]
  refine forall_congr' fun x => ?_
  have h : (x.height = i + D.numNegative ∧ x.qDegree = j + 2 * D.numNegative - D.numPositive) ↔
      (generatorEquiv _ hD x).homologicalDegree = i ∧
        (generatorEquiv _ hD x).quantumDegree = j := by
    rw [KhovanovGenerator.quantumDegree, bracketDegree_generatorEquiv,
      KhovanovGenerator.homologicalDegree, show (generatorEquiv _ hD x).bracketHeight = x.height
        from rfl]
    omega
  rw [Ne, chainsEquiv_apply_eq_zero_iff, h]
  exact not_imp_comm

/-- The identification of the chains carries the chain group `C^{i,j}` onto the chains of the
official bracket in the shifted height and degree. -/
theorem map_khovanovChains {i j a b : ℤ} (ha : a = i + D.numNegative)
    (hb : b = j + 2 * D.numNegative - D.numPositive) :
    (khovanovChains R D i j).map (chainsEquiv R D hD).toLinearMap = bracketPiece R _ a b := by
  refine Submodule.ext fun w => ?_
  obtain ⟨v, rfl⟩ := (chainsEquiv R D hD).surjective w
  rw [chainsEquiv_mem_bracketPiece_iff R D hD v ha hb]
  exact (Submodule.mem_map_equiv (e := chainsEquiv R D hD) _).trans
    (by rw [LinearEquiv.symm_apply_apply])

/-- **The chain groups.** The module in place `i` of the official Khovanov complex of quantum
degree `j` is the chain group `C^{i,j}` of the diagram, and its differential is the Khovanov
differential of the diagram. -/
theorem khovanovChains_agreement (j : ℤ) :
    ∃ e : ∀ i, (normalizedComplex R _ (ofLinkOrientation D hD) j).X i ≃ₗ[R]
        khovanovChains R D i j,
      ∀ (i : ℤ) (x : (normalizedComplex R _ (ofLinkOrientation D hD) j).X i),
        (e (i + 1) (((normalizedComplex R _ (ofLinkOrientation D hD) j).d i (i + 1)).hom x) :
          KhovanovGenerator D.toUnorientedDiagram → R) = khovanovDifferential R D (e i x) := by
  have hn := card_sign_eq_neg_one_ofLinkOrientation D hD
  have hp := card_sign_eq_one_ofLinkOrientation D hD
  obtain ⟨e, he, -⟩ := ModuleComplex.exists_ofPieces_equiv
    (differential R (ofUnoriented D.toUnorientedDiagram hD)) _
    (bracketPiece_condition R (ofUnoriented D.toUnorientedDiagram hD).isPlanar _ _).1
    (bracketPiece_condition R (ofUnoriented D.toUnorientedDiagram hD).isPlanar _ _).2
  refine ⟨fun i => (e i).trans ((chainsEquiv R D hD).ofSubmodules _ _
    (map_khovanovChains R D hD (congrArg (fun n : ℕ => i + (n : ℤ)) hn)
      (congrArg₂ (fun n p : ℕ => j + 2 * (n : ℤ) - p) hn hp))).symm, fun i x => ?_⟩
  refine (chainsEquiv R D hD).injective ?_
  rw [khovanovDifferential_agreement]
  exact ((chainsEquiv R D hD).apply_symm_apply _).trans ((he i x).trans
    (congrArg (differential R _) ((chainsEquiv R D hD).apply_symm_apply _).symm))

/-- The identification of the chains carries the cycles of bidegree `(i, j)` onto the cycles of the
official bracket in the shifted height and degree. -/
theorem map_khovanovCycles {i j a b : ℤ} (ha : a = i + D.numNegative)
    (hb : b = j + 2 * D.numNegative - D.numPositive) :
    (khovanovCycles R D i j).map (chainsEquiv R D hD).toLinearMap =
      LinearMap.ker (differential R _) ⊓ bracketPiece R _ a b := by
  refine Submodule.ext fun w => ?_
  obtain ⟨v, rfl⟩ := (chainsEquiv R D hD).surjective w
  refine (Submodule.mem_map_equiv (e := chainsEquiv R D hD) _).trans ?_
  rw [LinearEquiv.symm_apply_apply, khovanovCycles, Submodule.mem_inf, Submodule.mem_inf,
    chainsEquiv_mem_bracketPiece_iff R D hD v ha hb, and_comm, LinearMap.mem_ker, LinearMap.mem_ker,
    ← khovanovDifferential_agreement, LinearEquiv.map_eq_zero_iff]

/-- The homology of the diagram in bidegree `(i, j)` is that of the official bracket in the shifted
height and degree. -/
theorem exists_bracketHomology_equiv {i j a b : ℤ} (ha : a = i + D.numNegative)
    (hb : b = j + 2 * D.numNegative - D.numPositive) :
    ∃ e : khovanovHomology R D i j ≃ₗ[R]
        bracketHomology R (ofUnoriented D.toUnorientedDiagram hD) a b,
      ∀ z : khovanovCycles R D i j, ∃ hz,
        e (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨chainsEquiv R D hD z, hz⟩ := by
  refine ⟨Submodule.Quotient.equiv _ _ ((chainsEquiv R D hD).ofSubmodules _ _
    (map_khovanovCycles R D hD ha hb)) ?_, fun z => ⟨((chainsEquiv R D hD).ofSubmodules _ _
      (map_khovanovCycles R D hD ha hb) z).2, rfl⟩⟩
  refine Submodule.ext fun w => ?_
  obtain ⟨z, rfl⟩ := ((chainsEquiv R D hD).ofSubmodules _ _
    (map_khovanovCycles R D hD ha hb)).surjective w
  refine (Submodule.mem_map_equiv (e := (chainsEquiv R D hD).ofSubmodules _ _
    (map_khovanovCycles R D hD ha hb)) _).trans ?_
  rw [LinearEquiv.symm_apply_apply]
  constructor
  · rintro ⟨v, hv, hvz⟩
    exact ⟨chainsEquiv R D hD v,
      (chainsEquiv_mem_bracketPiece_iff R D hD v (by omega) hb).2 hv,
      (khovanovDifferential_agreement R D hD v).symm.trans (congrArg (chainsEquiv R D hD) hvz)⟩
  · rintro ⟨u, hu, huz⟩
    obtain ⟨v, rfl⟩ := (chainsEquiv R D hD).surjective u
    exact ⟨v, (chainsEquiv_mem_bracketPiece_iff R D hD v (by omega) hb).1 hu,
      (chainsEquiv R D hD).injective ((khovanovDifferential_agreement R D hD v).trans huz)⟩

/-- **Khovanov homology.** The homology groups `H^{i,j}` of the diagram are the official ones: the
class of a cycle goes to the class of the same chain on the enhanced states. -/
theorem khovanovHomology_agreement (i j : ℤ) :
    ∃ e : khovanovHomology R D i j ≃ₗ[R] homology R _ (ofLinkOrientation D hD) i j,
      ∀ z : khovanovCycles R D i j, ∃ hz,
        e (Submodule.Quotient.mk z) = (Submodule.Quotient.mk ⟨chainsEquiv R D hD z, hz⟩ :
          bracketHomology R (ofUnoriented D.toUnorientedDiagram hD) _ _) := by
  have hn := congrArg (Nat.cast (R := ℤ)) (card_sign_eq_neg_one_ofLinkOrientation D hD)
  have hp := congrArg (Nat.cast (R := ℤ)) (card_sign_eq_one_ofLinkOrientation D hD)
  exact exists_bracketHomology_equiv R D hD (by rw [hn]) (by rw [hn, hp]; ring)

end Published3.Links.Khovanov
