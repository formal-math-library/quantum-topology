/-
The cycle at the oriented resolution coloured by one pigment.
-/
import Canon.Lemmas.FloerLinks.Monochrome.Extension
import Canon.Lemmas.FloerLinks.Monochrome.Transport
import Canon.Lemmas.FloerLinks.RootValue.Monochrome
import Canon.FoamCategories.Lasagna.MoveMaps

/-!
# The monochrome cycle and the monochrome functional

For strands of colour one the extended chains of degree zero have for each pigment `a` a cycle,
one at the oriented resolution coloured by `a` and zero at every other coloured resolution, and
the functional reading this coefficient, which kills boundaries.  The two pair to one, so the
value of a chain map at `a`, the functional after the map on the cycle, fixes the scalar of maps
that are known up to scalar and homotopy.

## Main definitions

* `FloerLinks.Monochrome.monochromeCycle`, `FloerLinks.Monochrome.monochromeFunctional`.
* `FloerLinks.Monochrome.monochromeValue`: the value of a map of chains at a pigment.

## Main results

* `FloerLinks.Monochrome.carriesFunctional_of_rootValue`,
  `FloerLinks.Monochrome.carriesVector_of_entries`: the two exact criteria.
* `FloerLinks.Monochrome.scalar_eq_one`: the scalar between two maps with one value is one.
-/

namespace FloerLinks.Monochrome

open GlFoam GlFoam.FoamBetween FoamCat TensorProduct
open FloerLinks.RootValue

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

section Parts

variable {R ι : Type*} (S : Type*) [CommRing R] [CommRing S] [Algebra R S] [DecidableEq ι]
  {φ : ι → Type*} [∀ i, AddCommGroup (φ i)] [∀ i, Module R (φ i)]

/-- An extended vector of a product is the sum of its parts. -/
theorem sum_baseChange_single_proj [Fintype ι] (v : S ⊗[R] (∀ i, φ i)) :
    ∑ i, (LinearMap.single R φ i).baseChange S ((LinearMap.proj i).baseChange S v) = v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add u w hu hw => simp only [map_add, Finset.sum_add_distrib, hu, hw]
  | tmul b x =>
    simp only [LinearMap.baseChange_tmul, ← TensorProduct.tmul_sum, LinearMap.single_apply,
      LinearMap.proj_apply, Finset.univ_sum_single]

/-- The part at the same place of a single extended vector is the vector. -/
theorem baseChange_proj_single_self (i : ι) (w : S ⊗[R] φ i) :
    (LinearMap.proj (R := R) (φ := φ) i).baseChange S
      ((LinearMap.single R φ i).baseChange S w) = w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | tmul b y => simp

/-- The part at another place of a single extended vector is zero. -/
theorem baseChange_proj_single_of_ne {i j : ι} (h : j ≠ i) (w : S ⊗[R] φ i) :
    (LinearMap.proj (R := R) (φ := φ) j).baseChange S
      ((LinearMap.single R φ i).baseChange S w) = 0 := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
  | tmul b y => simp [h]

/-- The part of the image of a single extended vector, read by a functional, when the image of
every vector is read so. -/
theorem liftBaseChange_baseChange_single {κ V W : Type*} {ψ : κ → Type*}
    [∀ j, AddCommGroup (ψ j)] [∀ j, Module R (ψ j)] [AddCommGroup V] [Module R V] [Module S V]
    [IsScalarTower R S V] [AddCommGroup W] [Module R W] [Module S W] [IsScalarTower R S W]
    (f : (∀ i, φ i) →ₗ[R] (∀ j, ψ j)) {i : ι} {j : κ} {α : φ i →ₗ[R] V} {β : ψ j →ₗ[R] W}
    (L : V →ₗ[S] W) (h : ∀ y, β (f (Pi.single i y) j) = L (α y)) (w : S ⊗[R] φ i) :
    β.liftBaseChange S ((LinearMap.proj (R := R) (φ := ψ) j).baseChange S
        (f.baseChange S ((LinearMap.single R φ i).baseChange S w))) =
      L (α.liftBaseChange S w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul b y =>
    simp only [LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul, LinearMap.single_apply,
      LinearMap.proj_apply, h, map_smul]

end Parts

/-- A vector times an integral multiple of a matrix. -/
theorem vecMul_zsmul {m n L : Type*} [Fintype m] [CommRing L] (v : m → L) (z : ℤ)
    (M : Matrix m n L) : Matrix.vecMul v (z • M) = z • Matrix.vecMul v M := by
  funext j
  simp only [Matrix.vecMul, dotProduct, Matrix.smul_apply, Pi.smul_apply, zsmul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

section Coordinates

variable {N : ℕ} {D : DrawnDiagram} {i : ℤ}

/-- The part of an extended chain at one resolution. -/
noncomputable def extendedPart (r : {r : D.State // D.stateDegree r = i}) :
    ExtendedChain (N := N) (RatFunInt N) D i →ₗ[RatFunInt N] ExtendedState N D r.1 :=
  (LinearMap.proj (R := SymPoly N ℤ)
    (φ := fun s : {r : D.State // D.stateDegree r = i} => StateSpace N ℤ (D.resolution s.1))
    r).baseChange _

open Classical in
/-- An extended class at one resolution as an extended chain. -/
noncomputable def extendedSingle (r : {r : D.State // D.stateDegree r = i}) :
    ExtendedState N D r.1 →ₗ[RatFunInt N] ExtendedChain (N := N) (RatFunInt N) D i :=
  (LinearMap.single (SymPoly N ℤ)
    (fun s : {r : D.State // D.stateDegree r = i} => StateSpace N ℤ (D.resolution s.1))
    r).baseChange _

/-- The parts of a multiple of a chain. -/
theorem extendedPart_tmul (r : {r : D.State // D.stateDegree r = i}) (b : RatFunInt N)
    (x : D.Chain N ℤ i) : extendedPart r (b ⊗ₜ x) = b ⊗ₜ x r :=
  rfl

set_option maxHeartbeats 800000 in
/-- The parts determine an extended chain. -/
theorem eq_zero_of_extendedPart {v : ExtendedChain (N := N) (RatFunInt N) D i}
    (h : ∀ r, resolutionCoordinates N D r.1 (extendedPart r v) = 0) : v = 0 := by
  classical
  have h' : ∀ r, extendedPart r v = 0 := fun r =>
    resolutionCoordinates_injective ((h r).trans (map_zero _).symm)
  have key : v = ∑ r, extendedSingle r (extendedPart r v) :=
    (sum_baseChange_single_proj (RatFunInt N) v).symm
  rw [key]
  exact Finset.sum_eq_zero fun r _ => by rw [h' r, map_zero]

end Coordinates

variable {N : ℕ} {X Y : DrawnDiagram}

/-- The oriented resolution among the resolutions of degree zero. -/
noncomputable abbrev orientedIndex (D : DrawnDiagram) : {r : D.State // D.stateDegree r = 0} :=
  ⟨orientedState D, stateDegree_orientedState D⟩

open Classical in
/-- The colouring by one pigment of the oriented resolution of strands of colour one. -/
noncomputable def monochromeColouring (hX : X.IsUncoloured) (a : Fin N) :
    {γ // γ ∈ (X.resolution (orientedState X)).colourings N} :=
  ⟨monochrome a, Finset.mem_filter.2
    ⟨Finset.mem_univ _, isColouring_monochrome (thickness_orientedState hX) a⟩⟩

/-- The extended chain that is one at the oriented resolution coloured by `a`. -/
noncomputable def monochromeCycle (hX : X.IsUncoloured) (a : Fin N) :
    ExtendedChain (N := N) (RatFunInt N) X 0 :=
  extendedSingle (orientedIndex X) (colourPoint (monochromeColouring hX a))

variable (X) in
/-- The coefficient of an extended chain at the oriented resolution coloured by `a`. -/
noncomputable def monochromeFunctional (a : Fin N) :
    ExtendedChain (N := N) (RatFunInt N) X 0 →ₗ[RatFunInt N] RatFunInt N :=
  (rootValue X a).liftBaseChange (RatFunInt N)

/-- The functional on a multiple of a chain. -/
theorem monochromeFunctional_tmul (a : Fin N) (b : RatFunInt N) (x : X.Chain N ℤ 0) :
    monochromeFunctional X a (b ⊗ₜ x) = b * rootValue X a x := by
  rw [monochromeFunctional, LinearMap.liftBaseChange_tmul, smul_eq_mul]

/-- The functional is the coordinate of the part at the oriented resolution. -/
theorem monochromeFunctional_eq (a : Fin N) (v : ExtendedChain (N := N) (RatFunInt N) X 0) :
    monochromeFunctional X a v =
      resolutionCoordinates N X _ (extendedPart (orientedIndex X) v) (monochrome a) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add u w hu hw => simp only [map_add, Pi.add_apply, hu, hw]
  | tmul b x =>
    rw [monochromeFunctional_tmul, extendedPart_tmul, resolutionCoordinates_tmul, rootValue_apply]
    rfl

set_option maxHeartbeats 800000 in
/-- The part at the same resolution of a single class is the class. -/
theorem extendedPart_single_self {D : DrawnDiagram} {i : ℤ}
    (r : {r : D.State // D.stateDegree r = i}) (w : ExtendedState N D r.1) :
    extendedPart r (extendedSingle r w) = w := by
  classical
  unfold extendedPart extendedSingle
  exact baseChange_proj_single_self (R := SymPoly N ℤ)
    (φ := fun s : {r : D.State // D.stateDegree r = i} => StateSpace N ℤ (D.resolution s.1))
    (RatFunInt N) r w

/-- The functional kills boundaries. -/
theorem monochromeFunctional_differential (hX : X.IsUncoloured) (a : Fin N) :
    (monochromeFunctional X a).comp (extendedDifferential (RatFunInt N) X (-1) 0) = 0 := by
  refine LinearMap.ext fun v => ?_
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add u w hu hw => rw [map_add, map_add, hu, hw]
  | tmul b x =>
    rw [LinearMap.comp_apply, extendedDifferential, LinearMap.baseChange_tmul,
      monochromeFunctional_tmul, rootValue_differential hX, mul_zero, LinearMap.zero_apply]

/-- Functional and cycle pair to one. -/
theorem monochromeFunctional_monochromeCycle (hX : X.IsUncoloured) (a : Fin N) :
    monochromeFunctional X a (monochromeCycle hX a) = 1 := by
  rw [monochromeFunctional_eq, monochromeCycle, extendedPart_single_self,
    resolutionCoordinates_colourPoint]
  exact if_pos rfl

set_option maxHeartbeats 800000 in
open Classical in
/-- The coordinates at one resolution of the image of a single class, when those of the image of
every class are its vector times a matrix. -/
theorem resolutionCoordinates_baseChange_single {i i' : ℤ}
    (f : X.Chain N ℤ i →ₗ[SymPoly N ℤ] Y.Chain N ℤ i')
    (r : {r : X.State // X.stateDegree r = i}) (r' : {r : Y.State // Y.stateDegree r = i'})
    (M : Matrix (Fin (X.resolution r.1).numEdges → Finset (Fin N))
      (Fin (Y.resolution r'.1).numEdges → Finset (Fin N)) (RatFunInt N))
    (hM : ∀ y, stateVector N Y r'.1 (f (Pi.single r y) r') =
      Matrix.vecMul (stateVector N X r.1 y) M) (w : ExtendedState N X r.1) :
    resolutionCoordinates N Y r'.1
        (extendedPart r' (f.baseChange (RatFunInt N) (extendedSingle r w))) =
      Matrix.vecMul (resolutionCoordinates N X r.1 w) M :=
  liftBaseChange_baseChange_single (RatFunInt N) f (Matrix.vecMulLinear M) hM w

open Classical in
/-- A vector times a matrix at a colour point is a row of the matrix. -/
theorem vecMul_colourPoint {E : DrawnDiagram} {r : X.State} {r' : E.State}
    (γ : {γ // γ ∈ (X.resolution r).colourings N})
    (M : Matrix (Fin (X.resolution r).numEdges → Finset (Fin N))
      (Fin (E.resolution r').numEdges → Finset (Fin N)) (RatFunInt N))
    (γ' : Fin (E.resolution r').numEdges → Finset (Fin N)) :
    Matrix.vecMul (resolutionCoordinates N X r (colourPoint γ)) M γ' = M γ.1 γ' := by
  rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single γ.1]
  · rw [resolutionCoordinates_colourPoint, if_pos rfl, one_mul]
  · intro γ₁ _ hne
    rw [resolutionCoordinates_colourPoint, if_neg fun h => hne h.symm, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

open Classical in
/-- The transition from the oriented resolution is by a matrix with zero rows at a colouring by one
pigment. -/
theorem exists_matrix_differential (hX : X.IsUncoloured) (a : Fin N)
    (r' : {r : X.State // X.stateDegree r = 1}) :
    ∃ M, (∀ y, stateVector N X r'.1
        (X.differential N ℤ 0 1 (Pi.single (orientedIndex X) y) r') =
        Matrix.vecMul (stateVector N X (orientedState X) y) M) ∧
      ∀ γ', M (monochrome a) γ' = 0 := by
  refine ⟨∑ c : Fin X.numCrossings,
    if h : X.IsStepAt c (orientedState X) r'.1 then
      X.stepSign c (orientedState X) • colourMatrix N (X.stepFoam h) else 0, fun y => ?_,
    fun γ' => ?_⟩
  · have hd : X.differential N ℤ 0 1 (Pi.single (orientedIndex X) y) r' =
        X.transition N ℤ (orientedState X) r'.1 y := by
      rw [DrawnDiagram.differential, LinearMap.pi_apply, LinearMap.sum_apply,
        Finset.sum_eq_single (orientedIndex X)
          (fun r _ hr => by
            rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne hr, map_zero])
          (fun h => absurd (Finset.mem_univ _) h),
        LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same]
    rw [hd, Matrix.vecMul_sum, DrawnDiagram.transition, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : X.IsStepAt c (orientedState X) r'.1
    · rw [dif_pos h, dif_pos h, LinearMap.smul_apply, map_zsmul, stateVector_foamMap]
      exact (vecMul_zsmul _ _ _).symm
    · rw [dif_neg h, dif_neg h, LinearMap.zero_apply, map_zero, Matrix.vecMul_zero]
  · rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    split_ifs with h
    · rw [Matrix.smul_apply, colourMatrix_stepFoam_from_monochrome hX a h γ', zsmul_zero]
    · rfl

set_option maxHeartbeats 800000 in
/-- The cycle is a cycle. -/
theorem extendedDifferential_monochromeCycle (hX : X.IsUncoloured) (a : Fin N) :
    extendedDifferential (RatFunInt N) X 0 1 (monochromeCycle hX a) = 0 := by
  classical
  refine eq_zero_of_extendedPart fun r' => funext fun γ' => ?_
  obtain ⟨M, hM, hM0⟩ := exists_matrix_differential hX a r'
  exact ((congrFun (resolutionCoordinates_baseChange_single (X.differential N ℤ 0 1)
      (orientedIndex X) r' M hM (colourPoint (monochromeColouring hX a))) γ').trans
    (vecMul_colourPoint _ M γ')).trans (hM0 γ')

/-- The exact criterion for carrying the functional. -/
theorem carriesFunctional_of_rootValue (a : Fin N)
    {f : X.Chain N ℤ 0 →ₗ[SymPoly N ℤ] Y.Chain N ℤ 0} {w : RatFunInt N}
    (h : ∀ x, rootValue Y a (f x) = w * rootValue X a x) :
    CarriesFunctional (monochromeFunctional X a) (monochromeFunctional Y a) f w :=
  CarriesFunctional.of_forall fun v => by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add u u' hu hu' => simp only [map_add, hu, hu', mul_add]
    | tmul b x =>
      rw [extendedMap, LinearMap.baseChange_tmul, monochromeFunctional_tmul,
        monochromeFunctional_tmul, h, mul_left_comm]

set_option maxHeartbeats 800000 in
open Classical in
/-- The exact criterion for carrying the cycle: the rows at the monochrome colouring are `w` at
the monochrome colouring of the oriented resolution and zero elsewhere. -/
theorem carriesVector_of_entries (hX : X.IsUncoloured) (hY : Y.IsUncoloured) (a : Fin N)
    {f : X.Chain N ℤ 0 →ₗ[SymPoly N ℤ] Y.Chain N ℤ 0} {w : RatFunInt N}
    (M : ∀ r' : {r : Y.State // Y.stateDegree r = 0},
      Matrix (Fin (X.resolution (orientedState X)).numEdges → Finset (Fin N))
        (Fin (Y.resolution r'.1).numEdges → Finset (Fin N)) (RatFunInt N))
    (hM : ∀ (r' : {r : Y.State // Y.stateDegree r = 0})
      (y : StateSpace N ℤ (X.resolution (orientedIndex X).1)),
      stateVector N Y r'.1 (f (Pi.single (orientedIndex X) y) r') =
      Matrix.vecMul (stateVector N X (orientedIndex X).1 y) (M r'))
    (hrow : ∀ γ', M (orientedIndex Y) (monochrome a) γ' = if monochrome a = γ' then w else 0)
    (hzero : ∀ r' γ', r' ≠ orientedIndex Y → M r' (monochrome a) γ' = 0) :
    CarriesVector (monochromeCycle hX a) (monochromeCycle hY a) f w := by
  refine CarriesVector.of_eq (sub_eq_zero.1 (eq_zero_of_extendedPart fun r' => funext fun γ' => ?_))
  have hf : resolutionCoordinates N Y r'.1
      (extendedPart r' (extendedMap (RatFunInt N) f (monochromeCycle hX a))) γ' =
        M r' (monochrome a) γ' :=
    (congrFun (resolutionCoordinates_baseChange_single f (orientedIndex X) r' (M r') (hM r')
      (colourPoint (monochromeColouring hX a))) γ').trans (vecMul_colourPoint _ _ γ')
  rw [map_sub, map_sub, Pi.sub_apply, hf, map_smul, map_smul, Pi.smul_apply, Pi.zero_apply]
  by_cases hr : r' = orientedIndex Y
  · subst hr
    rw [monochromeCycle, extendedPart_single_self, resolutionCoordinates_colourPoint, hrow,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    exact sub_self _
  · rw [show extendedPart r' (monochromeCycle hY a) = 0 from by
          unfold monochromeCycle extendedPart extendedSingle
          exact baseChange_proj_single_of_ne (R := SymPoly N ℤ)
            (φ := fun s : {r : Y.State // Y.stateDegree r = 0} =>
              StateSpace N ℤ (Y.resolution s.1)) (RatFunInt N) hr _,
      map_zero, Pi.zero_apply, smul_zero, sub_zero]
    exact hzero r' γ' hr

/-- The value of a map of chains at the pigment `a`. -/
noncomputable def monochromeValue (hX : X.IsUncoloured) (a : Fin N)
    (f : X.Chain N ℤ 0 →ₗ[SymPoly N ℤ] Y.Chain N ℤ 0) : RatFunInt N :=
  monochromeFunctional Y a (extendedMap (RatFunInt N) f (monochromeCycle hX a))

/-- The symmetric polynomials lie in the rational functions of the roots. -/
theorem algebraMap_injective :
    Function.Injective (algebraMap (SymPoly N ℤ) (RatFunInt N)) := fun _ _ h =>
  Subtype.ext (IsFractionRing.injective (MvPolynomial (Fin N) ℤ) (RatFunInt N) h)

/-- **The scalar is one.**  Two maps of chains with one value that is not zero, one homotopic to
`s` times the other, have `s = 1`. -/
theorem scalar_eq_one (hX : X.IsUncoloured) (hY : Y.IsUncoloured) (a : Fin N)
    {f g : X.Chain N ℤ 0 →ₗ[SymPoly N ℤ] Y.Chain N ℤ 0} {s : SymPoly N ℤ}
    (h : HomotopicInZero f (s • g))
    (hfg : monochromeValue hX a f = monochromeValue hX a g)
    (hne : monochromeValue hX a g ≠ 0) : s = 1 :=
  eq_one_of_homotopicInZero algebraMap_injective (monochromeFunctional_differential hY a)
    (extendedDifferential_monochromeCycle hX a) h hfg hne

end FloerLinks.Monochrome
