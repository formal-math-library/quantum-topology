/-
The maps of bimodules of webs given by foams.
-/
import Canon.Lemmas.FoamCategories.SymModel.BaseChange
import Canon.Lemmas.FoamCategories.SymModel.EndFunctions
import Canon.Lemmas.FoamCategories.SymModel.LatticeKernel
import Canon.Lemmas.FoamCategories.SymModel.LatticePieces
import Canon.Lemmas.FoamCategories.SymModel.Sound

/-!
# Foams as maps of bimodules

With independent pigments the polynomial functions on the disjointly started paths of a web are
the polynomials in its variables modulo its rows, a module over the ring of the two ends.  A
combination of foams keeps the polynomial functions and the two ends of every path, so it gives
a linear map of these modules.

* `FoamCat.latticeVector`: the member of the lattice of a polynomial.
* `FoamCat.foamQuotMap`: the map of a combination of foams.
* `FoamCat.foamQuotMap_eq_of`: its characterisation by values on paths.
* `FoamCat.foamQuotMap_one`, `FoamCat.foamQuotMap_mul`, `FoamCat.foamQuotMap_add`,
  `FoamCat.foamQuotMap_smul`, `FoamCat.foamQuotMap_eq_zero`: it is a linear functor that kills
  the relations.
-/

noncomputable section

namespace FoamCat

open MvPolynomial PresentedBicategory SymModel

variable {n : ℕ} {w w' w'' : List WebStep} {l l' : List ℕ}
  (h : wordAct (webAct n) w (some l) = some l') (h' : wordAct (webAct n) w' (some l) = some l')
  (h'' : wordAct (webAct n) w'' (some l) = some l')
  {k : Type} [Field k] {K : Type*} [Field K] [Algebra k K] (x : Fin n → K)

/-- The values of the variables of the two ends on a path. -/
def endPoint (s : List (List (Finset (Fin n)))) (v : Σ b, Fin (endColour l l' b)) : K :=
  Sum.elim (fun i : Fin l.length => elemOn x ((s.getLast?.getD []).getD i ∅) ((v.2 : ℕ) + 1))
    (fun i : Fin l'.length => elemOn x ((s.head?.getD []).getD i ∅) ((v.2 : ℕ) + 1)) v.1

/-- A polynomial in the two ends sees only the ends of a path. -/
theorem seesOnlyEnds_aeval_endPoint (r : MvPolynomial (Σ b, Fin (endColour l l' b)) k) :
    SeesOnlyEnds fun s => aeval (endPoint (n := n) x s) r := fun s s' h₁ h₂ => by
  refine congrArg (fun p => aeval p r) (funext fun v => ?_)
  simp only [endPoint, h₁, h₂]

/-- The ring of the ends acts on polynomial functions through the ends. -/
theorem pathEval_boundaryInclusion (r : MvPolynomial (Σ b, Fin (endColour l l' b)) k)
    (s : disjointStates (n := n) (some l) w) :
    pathEval h x ((wordWeb h).boundaryInclusion k r) s = aeval (endPoint x s.1) r := by
  rw [pathEval_apply, MarkedWeb.boundaryInclusion, aeval_rename]
  refine congrArg (fun p => aeval p r) (funext fun v => ?_)
  obtain ⟨c, c', -, hp⟩ := s.2
  have hlen := hp.length_eq
  obtain ⟨i | i, j⟩ := v
  · simp only [Function.comp_apply, MarkedWeb.colourPoint, pathColouring, segmentPlace,
      Sum.elim_inl, endPoint, List.getD_eq_getElem?_getD, List.getLast?_eq_getElem?, hlen,
      Nat.add_sub_cancel]
    rfl
  · simp only [Function.comp_apply, MarkedWeb.colourPoint, pathColouring, segmentPlace,
      Sum.elim_inr, endPoint, List.getD_eq_getElem?_getD, List.head?_eq_getElem?]
    rfl

/-- The values of a polynomial are a polynomial function. -/
theorem pathEval_mem_pathPolynomials (P : MvPolynomial (wordWeb h).Var k) :
    pathEval h x P ∈ pathPolynomials k x (disjointStates (some l) w) :=
  (range_pathEval (k := k) h x).le ⟨P, rfl⟩

/-- The member of the lattice whose coefficients are the values of a polynomial. -/
def latticeVector (P : MvPolynomial (wordWeb h).Var k) :
    List (List (Finset (Fin n))) →₀ K :=
  (exists_mem_webLattice (pathEval_mem_pathPolynomials h x P)).choose

/-- It is a member. -/
theorem latticeVector_mem (P : MvPolynomial (wordWeb h).Var k) :
    latticeVector h x P ∈ webLattice k x (some l) w :=
  (exists_mem_webLattice (pathEval_mem_pathPolynomials h x P)).choose_spec.1

/-- Its coefficients. -/
theorem latticeVector_apply (P : MvPolynomial (wordWeb h).Var k)
    (s : disjointStates (n := n) (some l) w) : latticeVector h x P s.1 = pathEval h x P s :=
  (exists_mem_webLattice (pathEval_mem_pathPolynomials h x P)).choose_spec.2 s

/-- Combinations of disjointly started paths with the same coefficients there are equal. -/
theorem eq_latticeVector {v : List (List (Finset (Fin n))) →₀ K}
    (hv : v ∈ Finsupp.supported K K (disjointStates (some l) w))
    {P : MvPolynomial (wordWeb h).Var k}
    (hP : ∀ s : disjointStates (n := n) (some l) w, v s.1 = pathEval h x P s) :
    v = latticeVector h x P := by
  ext s
  by_cases hs : s ∈ disjointStates (n := n) (some l) w
  · rw [hP ⟨s, hs⟩, latticeVector_apply h x P ⟨s, hs⟩]
  · rw [(Finsupp.mem_supported' K v).1 hv s hs,
      (Finsupp.mem_supported' K _).1 (mem_webLattice.1 (latticeVector_mem h x P)).1 s hs]

/-- The vector of a sum. -/
theorem latticeVector_add (P Q : MvPolynomial (wordWeb h).Var k) :
    latticeVector h x (P + Q) = latticeVector h x P + latticeVector h x Q := by
  refine (eq_latticeVector h x (add_mem (mem_webLattice.1 (latticeVector_mem h x P)).1
    (mem_webLattice.1 (latticeVector_mem h x Q)).1) fun s => ?_).symm
  rw [Finsupp.add_apply, latticeVector_apply, latticeVector_apply, map_add, Pi.add_apply]

/-- The vector of a multiple by a polynomial in the ends. -/
theorem latticeVector_boundaryInclusion_mul (r : MvPolynomial (Σ b, Fin (endColour l l' b)) k)
    (P : MvPolynomial (wordWeb h).Var k) :
    latticeVector h x ((wordWeb h).boundaryInclusion k r * P) =
      scalePaths (fun s => aeval (endPoint x s) r) (latticeVector h x P) := by
  refine (eq_latticeVector h x ((Finsupp.mem_supported' K _).2 fun s hs => ?_) fun s => ?_).symm
  · rw [scalePaths_apply,
      (Finsupp.mem_supported' K _).1 (mem_webLattice.1 (latticeVector_mem h x P)).1 s hs, mul_zero]
  · rw [scalePaths_apply, latticeVector_apply, map_mul, Pi.mul_apply, pathEval_boundaryInclusion]

/-- The operator of a combination of foams over `k` in the colouring model over `K`. -/
def modelOp (m : FoamCell k) :
    (List (List (Finset (Fin n))) →₀ K) →ₗ[K] List (List (Finset (Fin n))) →₀ K :=
  stateOp (foamLoc x) (FreeAlgebra.lift k (FreeAlgebra.ι K) m)

variable [CharZero k] {x} {hx : AlgebraicIndependent k x} {hl : l.sum ≤ n}

/-- The class of a polynomial in the module of a word. -/
def bimoduleClass (N : ℕ) (Q : MvPolynomial (wordWeb h).Var k) : (wordStabilisation h k N).Quot :=
  Submodule.Quotient.mk (show (wordStabilisation h k N).P from Q)

/-- The classes of a sum. -/
theorem bimoduleClass_add (N : ℕ) (Q Q' : MvPolynomial (wordWeb h).Var k) :
    bimoduleClass h N (Q + Q') = bimoduleClass h N Q + bimoduleClass h N Q' :=
  rfl

/-- The classes of a multiple by a polynomial in the ends. -/
theorem bimoduleClass_boundaryInclusion_mul (N : ℕ)
    (r : MvPolynomial (Σ b, Fin (endColour l l' b)) k)
    (Q : MvPolynomial (wordWeb h).Var k) :
    bimoduleClass h N ((wordWeb h).boundaryInclusion k r * Q) = r • bimoduleClass h N Q :=
  rfl

/-- A combination of foams sends the vector of a polynomial to one of the target. -/
theorem exists_pathEval_eq_modelOp (hx : AlgebraicIndependent k x) {m : FoamCell k}
    (hm : m ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some l) w w')
    (P : MvPolynomial (wordWeb h).Var k) :
    ∃ Q : MvPolynomial (wordWeb h').Var k, ∀ t,
      pathEval h' x Q t = modelOp x m (latticeVector h x P) t.1 := by
  have hmem := (mem_webLattice.1
    (stateOp_mem_webLattice hx.injective hm (latticeVector_mem h x P))).2
  rw [← range_pathEval h' x] at hmem
  obtain ⟨Q, hQ⟩ := hmem
  exact ⟨Q, fun t => congrFun hQ t⟩

/-- Classes with the same values are equal. -/
theorem mk_eq_mk_of_pathEval_eq (hx : AlgebraicIndependent k x) (hl : l.sum ≤ n) (N : ℕ)
    {Q Q' : MvPolynomial (wordWeb h').Var k} (e : pathEval h' x Q = pathEval h' x Q') :
    bimoduleClass h' N Q = bimoduleClass h' N Q' := by
  refine (Submodule.Quotient.eq _).2 ((pathEval_eq_zero_iff h' hx hl).1 ?_)
  show pathEval h' x (Q - Q') = 0
  rw [map_sub, e, sub_self]

variable (N : ℕ) {m : FoamCell k}
  (hm : m ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some l) w w')

/-- The class of the image of a sum. -/
theorem bimoduleClass_choose_add (hx : AlgebraicIndependent k x) (hl : l.sum ≤ n)
    (P P' : MvPolynomial (wordWeb h).Var k) :
    bimoduleClass h' N (exists_pathEval_eq_modelOp h h' hx hm (P + P')).choose =
      bimoduleClass h' N (exists_pathEval_eq_modelOp h h' hx hm P).choose +
        bimoduleClass h' N (exists_pathEval_eq_modelOp h h' hx hm P').choose := by
  refine (mk_eq_mk_of_pathEval_eq h' hx hl N (funext fun t => ?_) :
    _ = bimoduleClass h' N ((exists_pathEval_eq_modelOp h h' hx hm P).choose +
      (exists_pathEval_eq_modelOp h h' hx hm P').choose))
  rw [map_add, Pi.add_apply, (exists_pathEval_eq_modelOp h h' hx hm P).choose_spec t,
    (exists_pathEval_eq_modelOp h h' hx hm P').choose_spec t,
    (exists_pathEval_eq_modelOp h h' hx hm (P + P')).choose_spec t, latticeVector_add, map_add,
    Finsupp.add_apply]

/-- The class of the image of a multiple by a polynomial in the ends. -/
theorem bimoduleClass_choose_mul (hx : AlgebraicIndependent k x) (hl : l.sum ≤ n)
    (r : MvPolynomial (Σ b, Fin (endColour l l' b)) k) (P : MvPolynomial (wordWeb h).Var k) :
    bimoduleClass h' N
        (exists_pathEval_eq_modelOp h h' hx hm ((wordWeb h).boundaryInclusion k r * P)).choose =
      r • bimoduleClass h' N (exists_pathEval_eq_modelOp h h' hx hm P).choose := by
  refine (mk_eq_mk_of_pathEval_eq h' hx hl N (funext fun t => ?_) :
    _ = bimoduleClass h' N ((wordWeb h').boundaryInclusion k r *
      (exists_pathEval_eq_modelOp h h' hx hm P).choose))
  rw [(exists_pathEval_eq_modelOp h h' hx hm _).choose_spec t, map_mul, Pi.mul_apply,
    pathEval_boundaryInclusion, (exists_pathEval_eq_modelOp h h' hx hm P).choose_spec t,
    latticeVector_boundaryInclusion_mul, modelOp, stateOp_scalePaths stepsAllowed_disjointOk
      (show KeepsEnds (succStep webSucc) disjointOk FoamGen.reg FoamGen.dom FoamGen.cod
        (foamLoc x) from
        keepsEnds_weightLoc webSucc FoamGen.cod disjointOk FoamGen.reg FoamGen.dom (foamWeight x))
      (seesOnlyEnds_aeval_endPoint x r)
      (BaseChange.map_mem_cells (fun _ => FreeAlgebra.lift_ι_apply _ _) hm)
      (mem_webLattice.1 (latticeVector_mem h x P)).1, scalePaths_apply]

/-- A polynomial in the rows has image of class zero. -/
theorem bimoduleClass_choose_eq_zero (hx : AlgebraicIndependent k x) (hl : l.sum ≤ n)
    {P : MvPolynomial (wordWeb h).Var k}
    (hP : P ∈ Ideal.span (Set.range ((wordWeb h).rowRight k))) :
    bimoduleClass h' N (exists_pathEval_eq_modelOp h h' hx hm P).choose = 0 := by
  refine (mk_eq_mk_of_pathEval_eq h' hx hl N (funext fun t => ?_) :
    _ = bimoduleClass h' N 0)
  have hz : latticeVector h x P = 0 :=
    (eq_latticeVector h x (zero_mem _) fun s => by
      rw [(pathEval_eq_zero_iff h hx hl).2 hP]
      rfl).symm
  rw [(exists_pathEval_eq_modelOp h h' hx hm P).choose_spec t, hz, map_zero, map_zero]
  rfl

/-- The map before passing to the quotient. -/
def foamPolyMap (hx : AlgebraicIndependent k x) (hl : l.sum ≤ n) :
    (wordStabilisation h k N).P →ₗ[MvPolynomial (Σ b, Fin (endColour l l' b)) k]
      (wordStabilisation h' k N).Quot where
  toFun P := bimoduleClass h' N (exists_pathEval_eq_modelOp h h' hx hm P).choose
  map_add' P P' := bimoduleClass_choose_add h h' N hm hx hl P P'
  map_smul' r P := bimoduleClass_choose_mul h h' N hm hx hl r P

/-- **The map of bimodules of a combination of foams.** -/
def foamQuotMap (hx : AlgebraicIndependent k x) (hl : l.sum ≤ n) (N : ℕ) (m : FoamCell k)
    (hm : m ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some l) w w') :
    (wordStabilisation h k N).Quot →ₗ[MvPolynomial (Σ b, Fin (endColour l l' b)) k]
      (wordStabilisation h' k N).Quot :=
  Submodule.liftQ _ (foamPolyMap h h' N hm hx hl) fun _ hP =>
    LinearMap.mem_ker.2 (bimoduleClass_choose_eq_zero h h' N hm hx hl hP)

/-- **The map is given by the values on paths.** -/
theorem foamQuotMap_eq_of (N : ℕ) {m : FoamCell k}
    {hm : m ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some l) w w'}
    {P : MvPolynomial (wordWeb h).Var k} {Q : MvPolynomial (wordWeb h').Var k}
    (hQ : ∀ t, pathEval h' x Q t = modelOp x m (latticeVector h x P) t.1) :
    foamQuotMap h h' hx hl N m hm (bimoduleClass h N P) = bimoduleClass h' N Q :=
  mk_eq_mk_of_pathEval_eq h' hx hl N (funext fun t =>
    ((exists_pathEval_eq_modelOp h h' hx hm P).choose_spec t).trans (hQ t).symm)

/-- Maps that agree on the classes of polynomials are equal. -/
theorem ext_wordClass {N : ℕ} {M : Type*} [AddCommMonoid M]
    [Module (MvPolynomial (Σ b, Fin (endColour l l' b)) k) M]
    {f g : (wordStabilisation h k N).Quot →ₗ[MvPolynomial (Σ b, Fin (endColour l l' b)) k] M}
    (H : ∀ P : MvPolynomial (wordWeb h).Var k, f (bimoduleClass h N P) = g (bimoduleClass h N P)) :
    f = g :=
  LinearMap.ext fun q => Submodule.Quotient.induction_on _ q H

/-- The empty diagram gives the identity. -/
theorem foamQuotMap_one (N : ℕ)
    (hm : (1 : FoamCell k) ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some l) w w) :
    foamQuotMap h h hx hl N 1 hm = LinearMap.id :=
  ext_wordClass h fun P => foamQuotMap_eq_of h h N fun t => by
    rw [modelOp, map_one, stateOp_one, LinearMap.id_apply, latticeVector_apply]

/-- A product of combinations gives the composite, the first factor first. -/
theorem foamQuotMap_mul (N : ℕ) {m m' : FoamCell k}
    {hm : m ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some l) w w'}
    {hm' : m' ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some l) w' w''}
    (hmm : m * m' ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some l) w w'') :
    foamQuotMap h h'' hx hl N (m * m') hmm =
      foamQuotMap h' h'' hx hl N m' hm' ∘ₗ foamQuotMap h h' hx hl N m hm := by
  refine ext_wordClass h fun P => ?_
  obtain ⟨Q, hQ⟩ := exists_pathEval_eq_modelOp h h' hx hm P
  obtain ⟨Q', hQ'⟩ := exists_pathEval_eq_modelOp h' h'' hx hm' Q
  show foamQuotMap h h'' hx hl N (m * m') hmm (bimoduleClass h N P) =
    foamQuotMap h' h'' hx hl N m' hm' (foamQuotMap h h' hx hl N m hm (bimoduleClass h N P))
  rw [foamQuotMap_eq_of h h' N hQ, foamQuotMap_eq_of h' h'' N hQ']
  refine foamQuotMap_eq_of h h'' N fun t => (hQ' t).trans ?_
  have e : latticeVector h' x Q = modelOp x m (latticeVector h x P) :=
    (eq_latticeVector h' x (mem_webLattice.1
      (stateOp_mem_webLattice hx.injective hm (latticeVector_mem h x P))).1
        fun s => (hQ s).symm).symm
  rw [e, modelOp, modelOp, modelOp, map_mul, stateOp_mul, LinearMap.comp_apply]

/-- Sums of combinations give sums. -/
theorem foamQuotMap_add (N : ℕ) {m m' : FoamCell k}
    {hm : m ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some l) w w'}
    {hm' : m' ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some l) w w'}
    (hmm : m + m' ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some l) w w') :
    foamQuotMap h h' hx hl N (m + m') hmm =
      foamQuotMap h h' hx hl N m hm + foamQuotMap h h' hx hl N m' hm' := by
  refine ext_wordClass h fun P => ?_
  obtain ⟨Q, hQ⟩ := exists_pathEval_eq_modelOp h h' hx hm P
  obtain ⟨Q', hQ'⟩ := exists_pathEval_eq_modelOp h h' hx hm' P
  show foamQuotMap h h' hx hl N (m + m') hmm (bimoduleClass h N P) =
    foamQuotMap h h' hx hl N m hm (bimoduleClass h N P) +
      foamQuotMap h h' hx hl N m' hm' (bimoduleClass h N P)
  rw [foamQuotMap_eq_of h h' N hQ, foamQuotMap_eq_of h h' N hQ', ← bimoduleClass_add]
  refine foamQuotMap_eq_of h h' N fun t => ?_
  rw [map_add, Pi.add_apply, hQ, hQ', modelOp, modelOp, modelOp, map_add, map_add,
    LinearMap.add_apply, Finsupp.add_apply]

/-- A multiple of a combination gives the multiple. -/
theorem foamQuotMap_smul (N : ℕ) (a : k) {m : FoamCell k}
    {hm : m ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some l) w w'}
    (ham : a • m ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some l) w w') :
    foamQuotMap h h' hx hl N (a • m) ham =
      (C a : MvPolynomial (Σ b, Fin (endColour l l' b)) k) • foamQuotMap h h' hx hl N m hm := by
  refine ext_wordClass h fun P => ?_
  obtain ⟨Q, hQ⟩ := exists_pathEval_eq_modelOp h h' hx hm P
  show foamQuotMap h h' hx hl N (a • m) ham (bimoduleClass h N P) =
    (C a : MvPolynomial (Σ b, Fin (endColour l l' b)) k) •
      foamQuotMap h h' hx hl N m hm (bimoduleClass h N P)
  rw [foamQuotMap_eq_of h h' N hQ, ← bimoduleClass_boundaryInclusion_mul]
  refine foamQuotMap_eq_of h h' N fun t => ?_
  rw [map_mul, Pi.mul_apply, pathEval_boundaryInclusion, aeval_C, hQ, modelOp, modelOp,
    map_smul, ← algebraMap_smul K a, map_smul, LinearMap.smul_apply, Finsupp.smul_apply,
    smul_eq_mul]

/-- **Consequences of the relations of foams give zero.** -/
theorem foamQuotMap_eq_zero (N : ℕ) {m : FoamCell k}
    {hm : m ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some l) w w'}
    (hi : m ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (foamRel k n) (some l) w w') :
    foamQuotMap h h' hx hl N m hm = 0 :=
  ext_wordClass h fun P => (foamQuotMap_eq_of h h' N (Q := 0) fun t => by
      rw [map_zero, modelOp, SymModel.stateOp_eq_zero_of_mem_ideal hx.injective
        (BaseChange.map_mem_ideal (fun _ => FreeAlgebra.lift_ι_apply _ _) hi)
        (Finsupp.supported_mono (show disjointStates (some l) w ⊆
            {s | IsPathState (succStep webSucc) webOk (some l) w s} from
          fun _ ⟨c, c', hc, hs⟩ => ⟨c, c', hc.1, hs⟩)
          (mem_webLattice.1 (latticeVector_mem h x P)).1)]
      rfl).trans (Submodule.Quotient.mk_zero _)

end FoamCat

end
