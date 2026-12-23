/-
The matrices of chain maps on coloured resolutions.
-/
import Canon.Lemmas.FloerLinks.Monochrome.Extension
import Canon.Lemmas.FloerLinks.Sweep.Components
import Canon.Lemmas.FloerLinks.Sweep.StepMatrices

/-!
# Chain maps as matrices

A linear map between the classes of two resolutions is given by its entries at pairs of
colourings over the rational functions of the roots.  So a chain map of diagrams is a matrix on
coloured resolutions that commutes with the sums of the steps, composites become products.

* `FloerLinks.Sweep.mapEntries`: the entries of a map of classes.
* `FloerLinks.Sweep.componentEntries`: the matrix of a chain map.
* `FloerLinks.Sweep.componentEntries_comm`: it commutes with the steps.
* `FloerLinks.Sweep.componentEntries_of_comp`: composites are products.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.FoamBetween FoamCat
open FloerLinks.RootValue FloerLinks.Monochrome

noncomputable section

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' D'' : DrawnDiagram} {r : D.State} {r' : D'.State} {r'' : D''.State}

/-- The entries of a map of classes at pairs of colourings. -/
def mapEntries (φ : StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ]
    StateSpace N ℤ (D'.resolution r')) :
    Matrix {γ // γ ∈ (D.resolution r).colourings N} {γ // γ ∈ (D'.resolution r').colourings N}
      (RatFunInt N) :=
  fun γ γ' => resolutionCoordinates N D' r' (φ.baseChange (RatFunInt N) (colourPoint γ)) γ'.1

/-- **The entries give the map on vectors.** -/
theorem stateVector_map (φ : StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ]
    StateSpace N ℤ (D'.resolution r')) (v : StateSpace N ℤ (D.resolution r))
    (γ' : {γ // γ ∈ (D'.resolution r').colourings N}) :
    stateVector N D' r' (φ v) γ'.1 = ∑ γ, stateVector N D r v γ.1 * mapEntries φ γ γ' := by
  have h := congrArg (fun w => resolutionCoordinates N D' r' (φ.baseChange (RatFunInt N) w) γ'.1)
    (eq_sum_colourPoint ((1 : RatFunInt N) ⊗ₜ[SymPoly N ℤ] v))
  simpa [LinearMap.baseChange_tmul, resolutionCoordinates_tmul, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, mapEntries] using h

/-- **The entries are unique.** -/
theorem mapEntries_eq {φ : StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ]
    StateSpace N ℤ (D'.resolution r')}
    {M : Matrix {γ // γ ∈ (D.resolution r).colourings N}
      {γ // γ ∈ (D'.resolution r').colourings N} (RatFunInt N)}
    (h : ∀ v γ', stateVector N D' r' (φ v) γ'.1 = ∑ γ, stateVector N D r v γ.1 * M γ γ') :
    mapEntries φ = M := by
  classical
  ext γ₀ γ'
  have key : ∀ w : ExtendedState N D r,
      resolutionCoordinates N D' r' (φ.baseChange (RatFunInt N) w) γ'.1 =
        ∑ γ, resolutionCoordinates N D r w γ.1 * M γ γ' := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add u w hu hw =>
      simp only [map_add, Pi.add_apply, hu, hw, add_mul, Finset.sum_add_distrib]
    | tmul a v =>
      simp only [LinearMap.baseChange_tmul, resolutionCoordinates_tmul, Pi.smul_apply,
        smul_eq_mul, h, Finset.mul_sum, mul_assoc]
  refine (key (colourPoint γ₀)).trans ?_
  simp [resolutionCoordinates_colourPoint]

/-- The entries of a composite. -/
theorem mapEntries_comp (φ : StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ]
    StateSpace N ℤ (D'.resolution r')) (ψ : StateSpace N ℤ (D'.resolution r') →ₗ[SymPoly N ℤ]
    StateSpace N ℤ (D''.resolution r'')) :
    mapEntries (ψ.comp φ) = mapEntries φ * mapEntries ψ :=
  mapEntries_eq fun v γ'' => by
    simp only [LinearMap.comp_apply, stateVector_map, Matrix.mul_apply, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

/-- The entries of the zero map. -/
theorem mapEntries_zero :
    mapEntries (0 : StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (D'.resolution r')) = 0 :=
  mapEntries_eq fun v γ' => by simp

/-- The entries of a sum. -/
theorem mapEntries_sum {ι : Type*} (s : Finset ι)
    (φ : ι → StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (D'.resolution r')) :
    mapEntries (∑ i ∈ s, φ i) = ∑ i ∈ s, mapEntries (φ i) :=
  mapEntries_eq fun v γ' => by
    simp only [LinearMap.sum_apply, map_sum, Finset.sum_apply, stateVector_map, Matrix.sum_apply,
      Finset.mul_sum]
    exact Finset.sum_comm

/-- The entries of a multiple by an integer. -/
theorem mapEntries_zsmul (z : ℤ) (φ : StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ]
    StateSpace N ℤ (D'.resolution r')) : mapEntries (z • φ) = z • mapEntries φ :=
  mapEntries_eq fun v γ' => by
    simp only [LinearMap.smul_apply, map_zsmul, Pi.smul_apply, stateVector_map, Matrix.smul_apply,
      zsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ => mul_left_comm _ _ _

open Classical in
/-- The entries of the identity. -/
theorem mapEntries_id :
    mapEntries (LinearMap.id : StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ] _) = 1 :=
  mapEntries_eq fun v γ' => by simp [Matrix.one_apply]

/-- The entries of the map of a foam are those of its colour matrix. -/
theorem mapEntries_foamMap (W : FoamBetween (D.resolution r) (D'.resolution r')) :
    mapEntries (StateSpace.foamMap N ℤ W) = fun γ γ' => colourMatrix N W γ.1 γ'.1 :=
  mapEntries_eq fun v γ' => by
    rw [stateVector_foamMap, Matrix.vecMul, dotProduct,
      ← Finset.sum_subset (Finset.subset_univ ((D.resolution r).colourings N)) fun γ _ hγ => ?_]
    · exact (Finset.sum_coe_sort ((D.resolution r).colourings N)
        fun γ => stateVector N D r v γ * colourMatrix N W γ γ'.1).symm
    · classical
      rw [eq_zero_of_mem_colourLattice (stateVector_mem v) fun h =>
        hγ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩), zero_mul]

/-- The matrix of a chain map on coloured resolutions. -/
def componentEntries {d : ℤ} (f : GradedChainMap N D D' d) :
    Matrix (Coloured N D) (Coloured N D') (RatFunInt N) :=
  fun x y => mapEntries (f.component x.1 y.1) x.2 y.2

/-- An entry that is not zero comes from a component that is not zero. -/
theorem component_ne_zero {d : ℤ} {f : GradedChainMap N D D' d} {x : Coloured N D}
    {y : Coloured N D'} (h : componentEntries f x y ≠ 0) : f.component x.1 y.1 ≠ 0 := fun h0 =>
  h (by rw [componentEntries, h0, mapEntries_zero, Matrix.zero_apply])

/-- A chain map keeps the degree. -/
theorem stateDegree_of_componentEntries {d : ℤ} {f : GradedChainMap N D D' d} {x : Coloured N D}
    {y : Coloured N D'} (h : componentEntries f x y ≠ 0) :
    D'.stateDegree y.1 = D.stateDegree x.1 :=
  by_contra fun hne => component_ne_zero h (component_eq_zero f hne)

/-- The steps between two resolutions are the entries of the part of the differential. -/
theorem sum_stepEntries_apply (x y : Coloured N D) :
    (∑ c, stepEntries N D c) x y = mapEntries (D.transition N ℤ x.1 y.1) x.2 y.2 := by
  classical
  rw [DrawnDiagram.transition, mapEntries_sum, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [stepEntries]
  split_ifs with h
  · rw [mapEntries_zsmul, mapEntries_foamMap]
    exact (zsmul_eq_mul _ _).symm
  · rw [mapEntries_zero, Matrix.zero_apply]

open Classical in
/-- A chain map commutes with the parts of the differentials. -/
theorem sum_transition_component {d : ℤ} (f : GradedChainMap N D D' d) (r : D.State)
    (r'' : D'.State) :
    ∑ r', (D'.transition N ℤ r' r'').comp (f.component r r') =
      ∑ s, (f.component s r'').comp (D.transition N ℤ r s) := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.sum_apply, LinearMap.comp_apply]
  have h := congrFun (LinearMap.congr_fun (f.comm (D.stateDegree r) (D'.stateDegree r''))
    (Pi.single ⟨r, rfl⟩ v)) ⟨r'', rfl⟩
  simp only [LinearMap.comp_apply, DrawnDiagram.differential, LinearMap.pi_apply,
    LinearMap.sum_apply, LinearMap.proj_apply] at h
  refine Eq.trans ?_ (h.trans ?_)
  · rw [← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.filter fun r' => D'.stateDegree r' = D.stateDegree r)) fun r' _ hr' => ?_]
    · refine (Finset.sum_subtype _ (fun r' => by simp) _).trans
        (Finset.sum_congr rfl fun r' _ => ?_)
      rw [component_apply f rfl r'.2]
    · rw [component_eq_zero f fun e => hr' (by simp [e]), LinearMap.zero_apply, map_zero]
  · rw [toFun_apply_eq_sum, ← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.filter fun s => D.stateDegree s = D'.stateDegree r'')) fun s _ hs => ?_]
    · refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_)
        (Finset.sum_subtype _ (fun s => by simp) _).symm
      congr 1
      simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply,
        LinearMap.proj_apply]
      rw [Finset.sum_eq_single ⟨r, rfl⟩ (fun t _ ht => by rw [Pi.single_eq_of_ne ht, map_zero])
        (by simp), Pi.single_eq_same]
    · rw [component_eq_zero f fun e => hs (by simp [e]), LinearMap.zero_apply]

/-- **A chain map commutes with the steps.** -/
theorem componentEntries_comm {d : ℤ} (f : GradedChainMap N D D' d) :
    componentEntries f * ∑ c, stepEntries N D' c =
      (∑ c, stepEntries N D c) * componentEntries f := by
  classical
  ext x z
  have h := congrFun (congrFun (congrArg mapEntries (sum_transition_component f x.1 z.1)) x.2) z.2
  simp only [mapEntries_sum, mapEntries_comp, Matrix.sum_apply, Matrix.mul_apply] at h
  simp only [Matrix.mul_apply, Fintype.sum_sigma, sum_stepEntries_apply]
  exact h

/-- **Composites are products.** -/
theorem componentEntries_of_comp {d d' d'' : ℤ} (f : GradedChainMap N D D' d)
    (g : GradedChainMap N D' D'' d') (h : GradedChainMap N D D'' d'')
    (hh : ∀ i, h.toFun i = (g.toFun i).comp (f.toFun i)) :
    componentEntries h = componentEntries f * componentEntries g := by
  ext x z
  rw [componentEntries, component_of_comp f g h hh, matrixComp, mapEntries_sum, Matrix.sum_apply,
    Matrix.mul_apply, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun r' _ => by rw [mapEntries_comp, Matrix.mul_apply]; rfl

end FloerLinks.Sweep
