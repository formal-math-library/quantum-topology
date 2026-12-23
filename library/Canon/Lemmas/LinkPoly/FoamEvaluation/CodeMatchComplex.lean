/-
Complexes of diagrams with one code, from isomorphisms of the state spaces.
-/
import Canon.LinkPoly.FoamEvaluation.Homology
import Canon.Lemmas.LinkPoly.FoamEvaluation.ChainPartInternal
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeMatchStates

/-!
# Isomorphic complexes

If the state spaces of corresponding resolutions of two uncoloured diagrams with one code are
isomorphic by maps that keep the degrees and commute with the foams of the steps, the complexes
are isomorphic, the signs of the choices correcting those of the steps.

* `GlFoam.DrawnDiagram.CodeMatch.chainEquiv`: the isomorphism of the chains.
* `GlFoam.DrawnDiagram.CodeMatch.gradedHomotopyEquivalent`: the equivalence of the complexes.
-/

open CategoryTheory

/-- Equivalences of the factors along an equivalence of the indices, at corresponding indices. -/
theorem LinearEquiv.piCongrRight_trans_piCongrLeft_apply {R ι ι' : Type*} [Semiring R]
    {M : ι → Type*} {M' : ι' → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommMonoid (M' i)] [∀ i, Module R (M' i)] (e : ι ≃ ι')
    (f : ∀ i, M i ≃ₗ[R] M' (e i)) (x : ∀ i, M i) (i : ι) :
    (LinearEquiv.piCongrRight f ≪≫ₗ LinearEquiv.piCongrLeft R M' e) x (e i) = f i (x i) :=
  Equiv.piCongrLeft_apply_apply M' e (fun i => f i (x i)) i

/-- A commuting square with signs at its corners and on two sides. -/
theorem LinearMap.zsmul_comm_square {R M₁ M₂ M₁' M₂' : Type*} [Semiring R] [AddCommGroup M₁]
    [AddCommGroup M₂] [AddCommGroup M₁'] [AddCommGroup M₂'] [Module R M₁] [Module R M₂]
    [Module R M₁'] [Module R M₂'] {f : M₁ →ₗ[R] M₂} {f' : M₁' →ₗ[R] M₂'} {φ₁ : M₁ →ₗ[R] M₁'}
    {φ₂ : M₂ →ₗ[R] M₂'} (h : f'.comp φ₁ = φ₂.comp f) {s t a a' : ℤ} (ha : a' = s * a * t)
    (hs : s * s = 1) (x : M₁) : (a' • f') (s • φ₁ x) = t • φ₂ ((a • f) x) := by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul, map_zsmul, smul_smul, smul_smul,
    show f' (φ₁ x) = φ₂ (f x) from LinearMap.congr_fun h x, ha]
  congr 1
  linear_combination (a * t) * hs

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace DrawnDiagram

namespace CodeMatch

variable {D D' : DrawnDiagram} (m : CodeMatch D D') (hD : ∀ e, D.colour e = 1)
  (hD' : ∀ e, D'.colour e = 1) {N : ℕ} {k : Type} [CommRing k]
  (φ : ∀ r : D.State, StateSpace N k (D.resolution r) ≃ₗ[SymPoly N k]
    StateSpace N k (D'.resolution (m.stateEquiv hD hD' r)))

/-- The sign of a choice as an automorphism. -/
noncomputable def signEquiv (r : D.State) :
    StateSpace N k (D.resolution r) ≃ₗ[SymPoly N k] StateSpace N k (D.resolution r) :=
  LinearEquiv.ofInvolutive
    ((m.stateSign r : ℤ) • (LinearMap.id : StateSpace N k (D.resolution r) →ₗ[SymPoly N k] _))
    fun x => by
      simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, stateSign_mul_self,
        one_smul]

/-- The corresponding choices of one degree. -/
noncomputable def degreeEquiv (i : ℤ) :
    {r : D.State // D.stateDegree r = i} ≃ {r : D'.State // D'.stateDegree r = i} :=
  (m.stateEquiv hD hD').subtypeEquiv fun r => by rw [m.stateDegree_eq]

/-- The isomorphism of the chains. -/
noncomputable def chainEquiv (i : ℤ) : D.Chain N k i ≃ₗ[SymPoly N k] D'.Chain N k i :=
  (LinearEquiv.piCongrRight fun r : {r : D.State // D.stateDegree r = i} =>
      (m.signEquiv r.1).trans (φ r.1)) ≪≫ₗ
    LinearEquiv.piCongrLeft (SymPoly N k)
      (fun r : {r : D'.State // D'.stateDegree r = i} => StateSpace N k (D'.resolution r.1))
      (m.degreeEquiv hD hD' i)

/-- The isomorphism at corresponding choices. -/
theorem chainEquiv_apply (i : ℤ) (x : D.Chain N k i)
    (r : {r : D.State // D.stateDegree r = i}) :
    m.chainEquiv hD hD' φ i x (m.degreeEquiv hD hD' i r) = m.stateSign r.1 • φ r.1 (x r) :=
  (LinearEquiv.piCongrRight_trans_piCongrLeft_apply (m.degreeEquiv hD hD' i) _ x r).trans
    (map_zsmul (φ r.1).toLinearMap (m.stateSign r.1) (x r))

variable {φ}
  (hstep : ∀ (c : Fin D.numCrossings) (r r' : D.State) (h : D.IsStepAt c r r'),
    (StateSpace.foamMap N k (D'.stepFoam ((m.isStepAt_iff hD hD' c r r').2 h))).comp
        (φ r).toLinearMap =
      (φ r').toLinearMap.comp (StateSpace.foamMap N k (D.stepFoam h)))

include hstep in
/-- Corresponding parts of the differentials. -/
theorem transition_eq (r r' : D.State) (x : StateSpace N k (D.resolution r)) :
    D'.transition N k (m.stateEquiv hD hD' r) (m.stateEquiv hD hD' r') (m.stateSign r • φ r x) =
      m.stateSign r' • φ r' (D.transition N k r r' x) := by
  classical
  rw [transition, transition, LinearMap.sum_apply, LinearMap.sum_apply, map_sum, Finset.smul_sum]
  refine (m.crossing.sum_comp _).symm.trans (Finset.sum_congr rfl fun c _ => ?_)
  by_cases h : D.IsStepAt c r r'
  · rw [dif_pos h, dif_pos ((m.isStepAt_iff hD hD' c r r').2 h)]
    exact LinearMap.zsmul_comm_square (hstep c r r' h) (m.stepSign_eq hD hD' h)
      (m.stateSign_mul_self r) x
  · rw [dif_neg h, dif_neg (fun h' => h ((m.isStepAt_iff hD hD' c r r').1 h'))]
    simp

include hstep in
/-- The isomorphism commutes with the differentials. -/
theorem differential_chainEquiv (i i' : ℤ) (x : D.Chain N k i) :
    D'.differential N k i i' (m.chainEquiv hD hD' φ i x) =
      m.chainEquiv hD hD' φ i' (D.differential N k i i' x) := by
  funext r'
  obtain ⟨r', rfl⟩ := (m.degreeEquiv hD hD' i').surjective r'
  rw [chainEquiv_apply]
  simp only [differential, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, map_sum, Finset.smul_sum]
  rw [← (m.degreeEquiv hD hD' i).sum_comp]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [chainEquiv_apply]
  exact m.transition_eq hD hD' hstep r.1 r'.1 (x r)

variable (hpart : ∀ r j, (StateSpace.part N k (D.resolution r) j).map
    ((φ r).toLinearMap.restrictScalars k) =
      StateSpace.part N k (D'.resolution (m.stateEquiv hD hD' r)) j)

include hpart in
/-- The isomorphism keeps the degrees. -/
theorem map_chainPart (i j : ℤ) :
    (D.chainPart N k i j).map ((m.chainEquiv hD hD' φ i).toLinearMap.restrictScalars k) =
      D'.chainPart N k i j := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx => ?_) fun y hy => ?_
  · refine fun r' _ => ?_
    obtain ⟨r, rfl⟩ := (m.degreeEquiv hD hD' i).surjective r'
    show m.chainEquiv hD hD' φ i x (m.degreeEquiv hD hD' i r) ∈ _
    rw [chainEquiv_apply]
    refine zsmul_mem ?_ _
    show φ r.1 (x r) ∈
      StateSpace.part N k (D'.resolution (m.stateEquiv hD hD' r.1))
        (j - D'.stateShift N (m.stateEquiv hD hD' r.1))
    rw [← hpart, m.stateShift_eq]
    exact Submodule.mem_map_of_mem (f := (φ r.1).toLinearMap.restrictScalars k)
      (hx r (Set.mem_univ _))
  · refine ⟨(m.chainEquiv hD hD' φ i).symm y, fun r _ => ?_,
      (m.chainEquiv hD hD' φ i).apply_symm_apply y⟩
    have h : m.stateSign r.1 • φ r.1 ((m.chainEquiv hD hD' φ i).symm y r) ∈
        StateSpace.part N k (D'.resolution (m.stateEquiv hD hD' r.1))
          (j - D'.stateShift N (m.stateEquiv hD hD' r.1)) := by
      rw [← m.chainEquiv_apply, LinearEquiv.apply_symm_apply]
      exact hy (m.degreeEquiv hD hD' i r) (Set.mem_univ _)
    rw [← hpart, m.stateShift_eq] at h
    obtain ⟨z, hz, hzx⟩ := zsmul_mem h (m.stateSign r.1)
    rw [smul_smul, stateSign_mul_self, one_smul] at hzx
    rwa [← (φ r.1).injective hzx]

set_option maxHeartbeats 400000 in
include hstep hpart in
/-- **Isomorphism.**  The complexes of the two diagrams are equivalent. -/
theorem gradedHomotopyEquivalent : GradedHomotopyEquivalent N k D D' := by
  have hc := fun i i' x => m.differential_chainEquiv hD hD' hstep i i' x
  have hmap := fun i j => m.map_chainPart hD hD' hpart i j
  let iso : (D.complex N k).1 ≅ (D'.complex N k).1 :=
    HomologicalComplex.Hom.isoOfComponents (fun i => (m.chainEquiv hD hD' φ i).toModuleIso)
      fun i j hij => by
        obtain rfl : i + 1 = j := hij
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun x => ?_
        simp only [complex, CochainComplex.of_d]
        exact hc i (i + 1) x
  refine ⟨HomotopyEquiv.ofIso iso, fun i =>
    ⟨fun j => (hmap i j).le, fun j => ?_, fun j => ?_, fun j => ?_⟩⟩
  · rw [← hmap i j, ← Submodule.map_comp]
    refine le_of_eq_of_le ?_ (le_refl (D.chainPart N k i j))
    conv_rhs => rw [← Submodule.map_id (D.chainPart N k i j)]
    congr 1
    exact LinearMap.ext fun x => (m.chainEquiv hD hD' φ i).symm_apply_apply x
  · exact fun _ ⟨x, _, hx⟩ => hx ▸ zero_mem _
  · exact fun _ ⟨x, _, hx⟩ => hx ▸ zero_mem _

end CodeMatch

end DrawnDiagram

end GlFoam
