/-
The maps of bimodules of foams are homogeneous.
-/
import Canon.Lemmas.FoamCategories.Comparison.GradedLift
import Canon.Lemmas.FoamCategories.Comparison.LatticeBimodules
import Canon.Lemmas.FoamCategories.SymModel.ModelScaling
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The degree of the maps of foams

The shift of the factorization of a web is minus the cost of its splits.  A foam of degree `d`
between two webs sends the class of a polynomial of degree `j` less the shift to the class of one
of degree `j + d` less the shift: with universal pigments the image holds for every independent
pigments, so also for the multiples of the pigments by squares of powers of two, and a scalar
function that is an eigenvector of all these scalings has one degree.

* `FoamCat.shift_wordWeb`: the shift.
* `FoamCat.exists_homogeneous_foamQuotMap`: the degree of the maps.
* `FoamCat.exists_isLift_isMorphism_foamQuotMap`: they lift to morphisms of their degree.
-/

noncomputable section

namespace FoamCat

open MvPolynomial PresentedBicategory SymModel

variable {n : ℕ} {w w' : List WebStep} {l l' : List ℕ}

/-- The pairs of outgoing labels of a step cost what the step costs. -/
theorem sum_pairProductSum_stepOuts {M : ℕ} {s : WebStep} {L L' : List ℕ}
    (h : s.apply M L = some L') :
    ((stepOuts s L').map fun g => (MarkedWeb.pairProductSum g : ℤ)).sum = stepCost s L := by
  have hsing : ∀ X : List ℕ,
      ((singletons X).map fun g => (MarkedWeb.pairProductSum g : ℤ)).sum = 0 := fun X => by
    induction X with
    | nil => rfl
    | cons a X ih => simpa [singletons, MarkedWeb.pairProductSum] using ih
  cases s with
  | merge p => exact hsing L'
  | split p a =>
    simp only [stepOuts, stepCost]
    induction p generalizing L L' with
    | zero =>
      match L, h with
      | c :: r, h =>
        simp only [WebStep.apply, WebStep.splitLabels] at h
        split_ifs at h with hc
        cases h
        simp [pairAt, MarkedWeb.pairProductSum, singletons, Nat.cast_sub hc.2.le]
        simpa [singletons] using hsing r
      | [], h => simp [WebStep.apply, WebStep.splitLabels] at h
    | succ p ih =>
      match L, h with
      | b :: r, h =>
        simp only [WebStep.apply, WebStep.splitLabels, Option.map_eq_some_iff] at h
        obtain ⟨r', hr, rfl⟩ := h
        rw [pairAt_succ_cons]
        simpa [MarkedWeb.pairProductSum] using ih (L := r) (L' := r') hr
      | [], h => simp [WebStep.apply, WebStep.splitLabels] at h

/-- The cost of a word is the sum of the costs of its steps on their regions. -/
theorem sum_stepCost_regions (w : List WebStep) (l : List ℕ) :
    ((List.finRange w.length).map fun i : Fin w.length =>
      stepCost w[(i : ℕ)] (regionLabels n w l ((i : ℕ) + 1))).sum =
      splitCost n w (some l) := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    show ((List.finRange (w.length + 1)).map _).sum = _
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
    exact congrArg₂ (· + ·) rfl ih

variable (h : wordAct (webAct n) w (some l) = some l')
  (h' : wordAct (webAct n) w' (some l) = some l')

/-- **The shift of the web of a word** is minus the cost of its splits. -/
theorem shift_wordWeb : (wordWeb h).shift = -splitCost n w (some l) := by
  rw [MarkedWeb.shift, neg_inj]
  let f : List (WordSegment n w l l') → ℤ := fun g =>
    MarkedWeb.pairProductSum (g.map (segmentLabel n w l l'))
  show ∑ v : Fin (wordVertices n w l l').length, f (wordVertices n w l l')[(v : ℕ)].1 = _
  rw [Fin.sum_univ_def, show ((List.finRange _).map fun v : Fin (wordVertices n w l l').length =>
      f (wordVertices n w l l')[(v : ℕ)].1) = (wordVertices n w l l').map (f ∘ Prod.fst) from
    List.ext_getElem (by simp) fun i _ _ => by simp]
  have hsing : ∀ X : List (WordSegment n w l l'), ((singletons X).map f).sum = 0 := fun X => by
    induction X with
    | nil => rfl
    | cons a X ih => simpa [singletons, f, MarkedWeb.pairProductSum] using ih
  have hzip : ∀ {X Y : List (List (WordSegment n w l l'))}, X.length = Y.length →
      (X.zip Y).map (f ∘ Prod.fst) = X.map f := fun e => by
    rw [← List.map_map, List.map_fst_zip e.le]
  have hs : (singletons (regionSegments n w l l' (Fin.last w.length))).length =
      (singletons (sourceSegments n w l l')).length := by
    simpa using congrArg List.length (map_sum_sourceMarks (M := n) (w := w) (l := l) (l' := l'))
  have ht : (singletons (targetSegments n w l l')).length =
      (singletons (regionSegments n w l l' 0)).length := by
    simpa using congrArg List.length (map_sum_targetMarks h)
  rw [wordVertices, List.map_append, List.map_append, List.map_flatMap, List.sum_append,
    List.sum_append, hzip ht, hzip hs,
    hsing, hsing, zero_add, add_zero, ← sum_stepCost_regions (n := n) w l]
  rw [List.flatMap_def, List.sum_flatten, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
  show ((List.zip _ _).map (f ∘ Prod.fst)).sum = _
  rw [hzip (length_layer_groups h i), ← sum_pairProductSum_stepOuts (apply_regionLabels h i)]
  show ((stepOuts _ _).map ((fun g : List ℕ => (MarkedWeb.pairProductSum g : ℤ)) ∘
    List.map (segmentLabel n w l l'))).sum = _
  rw [← List.map_map, map_stepOuts, map_regionSegments]
  rfl

variable {k : Type} [Field k] {K K' : Type*} [Field K] [Field K'] [Algebra k K] [Algebra k K']

/-- Homogeneous polynomials at scaled points. -/
theorem aeval_zpow_mul {σ : Type*} (wt : σ → ℤ) {u : K} (hu : u ≠ 0) (a : σ → K)
    {p : MvPolynomial σ k} {j : ℤ} (hp : IsWeightedHomogeneous wt p j) :
    aeval (fun v => u ^ wt v * a v) p = u ^ j * aeval a p := by
  rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [aeval_monomial, aeval_monomial, ← hp (mem_support_iff.1 he), Finsupp.weight_apply]
  have key : ∀ s : Finset σ, ∏ v ∈ s, (u ^ wt v * a v) ^ e v =
      u ^ (∑ v ∈ s, e v • wt v) * ∏ v ∈ s, a v ^ e v := fun s => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons v s hv ih =>
      rw [Finset.prod_cons, Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ hu, mul_pow,
        ← zpow_natCast (u ^ wt v), ← zpow_mul, mul_comm (wt v), nsmul_eq_mul]
      ring
  rw [Finsupp.prod, Finsupp.prod, Finsupp.sum, key]
  ring

variable {x : Fin n → K}

/-- The values of polynomials are natural. -/
theorem map_pathEval (φ : K →ₐ[k] K') (P : MvPolynomial (wordWeb h).Var k)
    (s : disjointStates (n := n) (some l) w) :
    φ (pathEval h x P s) = pathEval h (φ ∘ x) P s := by
  rw [pathEval_apply, pathEval_apply, ← AlgHom.comp_apply, comp_aeval]
  exact congrArg (fun p => aeval p P) (funext fun v => map_elemOn (φ : K →+* K') x _ _)

/-- The vectors of polynomials are natural. -/
theorem mapStates_latticeVector (φ : K →ₐ[k] K') (P : MvPolynomial (wordWeb h).Var k) :
    mapStates (φ : K →+* K') (latticeVector h x P) = latticeVector h (φ ∘ x) P :=
  eq_latticeVector h (φ ∘ x) ((Finsupp.mem_supported' K' _).2 fun s hs => by
    simp [mapStates, (Finsupp.mem_supported' K _).1
      (mem_webLattice.1 (latticeVector_mem h x P)).1 s hs]) fun s => by
    rw [← map_pathEval h φ, ← latticeVector_apply h x P s]
    simp [mapStates]

/-- The values of homogeneous polynomials at scaled pigments. -/
theorem pathEval_scale {u : K} (hu : u ≠ 0) {P : MvPolynomial (wordWeb h).Var k} {j : ℤ}
    (hP : IsWeightedHomogeneous MarkedWeb.varDegree P j)
    (s : disjointStates (n := n) (some l) w) :
    pathEval h (u ^ 2 • x) P s = u ^ j * pathEval h x P s := by
  rw [pathEval_apply, pathEval_apply, ← aeval_zpow_mul MarkedWeb.varDegree hu _ hP]
  refine congrArg (fun p => aeval p P) (funext fun v => ?_)
  simp only [MarkedWeb.colourPoint, MarkedWeb.varDegree, elemOn_smul]
  rw [← pow_mul, ← zpow_natCast u (2 * _)]
  push_cast
  rfl

/-- A combination of scalars by integer powers of the powers of two vanishes only trivially. -/
theorem eq_zero_of_sum_zpow_mul [CharZero K] {T : Finset ℤ} {c : ℤ → K}
    (hc : ∀ r : ℕ, ∑ i ∈ T, ((2 : K) ^ r) ^ i * c i = 0) : ∀ i ∈ T, c i = 0 := by
  have hinj : Function.Injective fun i : ℤ => powersHom K ((2 : K) ^ i) := fun i i' e => by
    have e' : (2 : K) ^ i = (2 : K) ^ i' := (powersHom K).injective e
    have e'' : ((2 : ℚ) ^ i : ℚ) = (2 : ℚ) ^ i' := Rat.cast_injective (α := K) (by
      simpa using e')
    exact zpow_right_injective₀ two_pos (by norm_num) e''
  refine linearIndependent_iff'.1 ((linearIndependent_monoidHom (Multiplicative ℕ) K).comp _ hinj)
    T c (funext fun r => ?_)
  rw [Finset.sum_apply, Pi.zero_apply, ← hc r.toAdd]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, powersHom_apply, Pi.smul_apply, smul_eq_mul]
  rw [← zpow_natCast ((2 : K) ^ i), ← zpow_mul, ← zpow_natCast (2 : K) r.toAdd, ← zpow_mul,
    mul_comm i, mul_comm (c _)]

/-- Multiples of independent pigments by one scalar are independent. -/
theorem algebraicIndependent_smul {y : Fin n → K} (hy : AlgebraicIndependent k y) {a : k}
    (ha : a ≠ 0) : AlgebraicIndependent k fun i => a • y i := by
  rw [algebraicIndependent_iff_injective_aeval] at hy ⊢
  have e : (aeval fun i => a • y i : MvPolynomial (Fin n) k →ₐ[k] K) =
      (aeval y).comp (aeval fun i => a • X i) := algHom_ext fun i => by simp
  rw [e, AlgHom.coe_comp]
  refine hy.comp (Function.LeftInverse.injective (g := aeval fun i => a⁻¹ • X i) fun p => ?_)
  rw [← AlgHom.comp_apply, comp_aeval]
  refine Eq.trans (DFunLike.congr_fun ?_ p) (DFunLike.congr_fun (aeval_X_left (R := k)) p)
  refine congrArg aeval (funext fun i => ?_)
  simp [smul_smul, mul_inv_cancel₀ ha]

/-- Universal pigments map to independent ones. -/
theorem exists_algHom_universal {y : Fin n → K} (hy : AlgebraicIndependent k y) :
    ∃ φ : FractionRing (MvPolynomial (Fin n) k) →ₐ[k] K,
      ⇑φ ∘ (fun i => algebraMap (MvPolynomial (Fin n) k) _ (X i)) = y :=
  have hg : Function.Injective (aeval y : MvPolynomial (Fin n) k →ₐ[k] K) :=
    algebraicIndependent_iff_injective_aeval.1 hy
  ⟨IsFractionRing.liftAlgHom (g := aeval y) hg, funext fun i => by
    rw [Function.comp_apply, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
    exact aeval_X y i⟩

variable [CharZero k]

/-- **Foams of degree `d` give maps of degree `d`.** -/
theorem exists_homogeneous_foamQuotMap {hx : AlgebraicIndependent k x} {hl : l.sum ≤ n} (N : ℕ)
    {m : FoamCell k} {d : ℤ}
    {hm : m ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some l) w w'}
    (hdeg : m ∈ PreCell.homogeneousPart k FoamGen.degree d)
    {P : MvPolynomial (wordWeb h).Var k} {j : ℤ}
    (hP : IsWeightedHomogeneous MarkedWeb.varDegree P (j - (wordWeb h).shift)) :
    ∃ Q : MvPolynomial (wordWeb h').Var k,
      IsWeightedHomogeneous MarkedWeb.varDegree Q (j + d - (wordWeb h').shift) ∧
      foamQuotMap h h' hx hl N m hm (bimoduleClass h N P) = bimoduleClass h' N Q := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let x₀ : Fin n → FractionRing (MvPolynomial (Fin n) k) := fun i =>
    algebraMap (MvPolynomial (Fin n) k) _ (X i)
  have hx₀ : AlgebraicIndependent k x₀ :=
    (algebraicIndependent_X (Fin n) k).map'
      (f := IsScalarTower.toAlgHom k (MvPolynomial (Fin n) k) _)
      (IsFractionRing.injective (MvPolynomial (Fin n) k) _)
  obtain ⟨Q, hQ⟩ := exists_pathEval_eq_modelOp h h' hx₀ hm P
  have hall : ∀ {y : Fin n → K}, AlgebraicIndependent k y →
      ∀ t, pathEval h' y Q t = modelOp y m (latticeVector h y P) t.1 := fun hy t => by
    obtain ⟨φ, rfl⟩ := exists_algHom_universal hy
    rw [← map_pathEval h' φ, hQ, modelOp, modelOp, ← mapStates_latticeVector h φ,
      stateOp_map φ m]
    simp [mapStates, x₀]
  set J : ℤ := j + d - (wordWeb h').shift with hJ
  set z := fun i : ℤ => pathEval h' x (weightedHomogeneousComponent MarkedWeb.varDegree i Q)
  refine ⟨_, weightedHomogeneousComponent_isWeightedHomogeneous J Q, ?_⟩
  rw [foamQuotMap_eq_of h h' N (hall hx)]
  refine mk_eq_mk_of_pathEval_eq h' hx hl N (funext fun t => ?_)
  set T : Finset ℤ := insert J (Q.support.image (Finsupp.weight MarkedWeb.varDegree)) with hT
  have hsum : ∑ i ∈ T, weightedHomogeneousComponent MarkedWeb.varDegree i Q = Q := by
    conv_rhs => rw [← sum_weightedHomogeneousComponent MarkedWeb.varDegree Q]
    refine (finsum_eq_sum_of_support_subset _ fun i hi => ?_).symm
    by_contra hiT
    refine hi (weightedHomogeneousComponent_eq_zero' i Q fun e he he' => hiT ?_)
    exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨e, he, he'⟩)
  have hz : pathEval h' x Q t = ∑ i ∈ T, z i t := by
    conv_lhs => rw [← hsum]
    rw [map_sum, Finset.sum_apply]
  have hscale : ∀ r : ℕ,
      ∑ i ∈ T, ((2 : K) ^ r) ^ i * (z i t - if i = J then pathEval h' x Q t else 0) = 0 := by
    intro r
    have hu : ((2 : K) ^ r) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hy : AlgebraicIndependent k (((2 : K) ^ r) ^ 2 • x) := by
      have e : ((2 : K) ^ r) ^ 2 • x = fun i => (((2 : k) ^ r) ^ 2) • x i := funext fun i => by
        simp [Algebra.smul_def, map_pow, map_ofNat]
      rw [e]
      exact algebraicIndependent_smul hx (pow_ne_zero _ (pow_ne_zero _ two_ne_zero))
    have e := hall hy t
    rw [← hsum, map_sum, Finset.sum_apply] at e
    rw [Finset.sum_congr rfl fun i _ =>
      pathEval_scale h' hu (weightedHomogeneousComponent_isWeightedHomogeneous i Q) t] at e
    simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      show J ∈ T from Finset.mem_insert_self _ _, if_true]
    rw [sub_eq_zero, e, hall hx t, modelOp, modelOp,
      show latticeVector h (((2 : K) ^ r) ^ 2 • x) P =
        ((2 : K) ^ r) ^ (j - (wordWeb h).shift) • latticeVector h x P from
      (eq_latticeVector h _ (Submodule.smul_mem _ _ (mem_webLattice.1
        (latticeVector_mem h x P)).1) fun s => by
        rw [pathEval_scale h hu hP, Finsupp.smul_apply, smul_eq_mul, latticeVector_apply]).symm,
      map_smul, stateOp_scale hu hm hdeg (Finsupp.supported_mono
        (show disjointStates (some l) w ⊆
            {s | IsPathState (succStep webSucc) webOk (some l) w s} from
          fun _ ⟨c, c', hc, hs⟩ => ⟨c, c', hc.1, hs⟩)
        (mem_webLattice.1 (latticeVector_mem h x P)).1),
      smul_smul, Finsupp.smul_apply, smul_eq_mul, ← zpow_add₀ hu, hJ, shift_wordWeb h,
      shift_wordWeb h']
    congr 2
    ring
  have := eq_zero_of_sum_zpow_mul hscale J (Finset.mem_insert_self _ _)
  rw [if_pos rfl, sub_eq_zero] at this
  exact this.symm

/-- **The maps of foams lift to morphisms of their degree.** -/
theorem exists_isLift_isMorphism_foamQuotMap {hx : AlgebraicIndependent k x} {hl : l.sum ≤ n}
    (N : ℕ) {m : FoamCell k} {d : ℤ}
    {hm : m ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some l) w w'}
    (hdeg : m ∈ PreCell.homogeneousPart k FoamGen.degree d) :
    ∃ (f : (wordWeb h).Space k →ₗ[k] (wordWeb h').Space k)
      (F : (wordStabilisation h k N).Space →ₗ[MvPolynomial (Σ b, Fin (endColour l l' b)) k]
        (wordStabilisation h' k N).Space),
      MarkedWeb.IsMorphism N f d ∧
        Koszul.Stabilisation.IsLift (foamQuotMap h h' hx hl N m hm) F ∧ ∀ y, F y = f y :=
  MarkedWeb.exists_isLift_isMorphism (foamQuotMap h h' hx hl N m hm) d fun _ _ hP =>
    exists_homogeneous_foamQuotMap h h' N hdeg hP

end FoamCat

end
