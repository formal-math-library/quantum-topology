/-
The integrals over `M(0, 4)` and `M(1, 1)` of the image under an `R`-matrix.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.CutOffs
import Canon.Lemmas.AlgebraicGeometry.Moduli.RMatrixLaws
import Canon.Lemmas.FurtherTheory.GiventalAction.SmallGraphs
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.GraphValues
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Assembly

/-!
# Integrals over `M(0, 4)` and `M(1, 1)`

On the Deligne–Mumford spaces the integral of `RΘ` over a space of dimension one is that over the
smooth curves, where the legs carry `R⁻¹(ψ)`, and the numbers of the graphs with one edge: their
vertices are spheres with three points, on which only constant terms count.

## Main definitions

* `FurtherTheory.NodeValue.nodeValue`: the number of a graph.
* `FurtherTheory.NodeValue.graphZeroFour`: the graphs of type `(0, 4)`.

## Main results

* `FurtherTheory.NodeValue.integral_of_isRMatrixAction`: the integral of `RΘ` in dimension one.
* `FurtherTheory.NodeValue.integral_one_one`: over `M(1, 1)`, with half the loop.
* `FurtherTheory.NodeValue.integral_zero_four`: over `M(0, 4)`, with the three divisors.
-/

open AlgebraicTopology Finset ModuliIntersectionData StableMappingClass StableMappingClass.Moduli
open StableMappingClass.Recon TensorProduct FurtherTheory.GiventalWitness

noncomputable section

namespace FurtherTheory.NodeValue

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {η : LinearMap.BilinForm ℂ V} {M : ModuliIntersectionData.{1}}

/-- The number of a stable graph whose vertices have dimension zero: on every edge the constant
term of the edge series in a basis, on every vertex the integral of `Θ`. -/
def nodeValue (hη : η.Nondegenerate) (R : RMatrix η) {r : ℕ} (b : Module.Basis (Fin r) ℂ V)
    (Θ : M.ClassFamily V) {g n : ℕ} (Γ : StableGraph g n) (v : Fin n → V) : ℂ :=
  ∑ i : Fin Γ.numEdges × Bool → Fin r,
    (∏ e, (b.tensorProduct b).repr (R.edgeCoeff hη 0 0) (i (e, false), i (e, true))) *
      ∏ w, M.integral (Γ.genus w) (Γ.valence w)
        (Θ (Γ.genus w) (Γ.valence w) fun a => Sum.elim v (fun h => b (i h)) (Γ.slot w a))

/-- The term of a graph without edges does not depend on the basis. -/
theorem graphTerm_eq_of_numEdges_eq_zero (hη : η.Nondegenerate) (R : RMatrix η) {r r' : ℕ}
    (b : Module.Basis (Fin r) ℂ V) (b' : Module.Basis (Fin r') ℂ V) (Θ : M.ClassFamily V)
    {g n : ℕ} (Γ : StableGraph g n) (hE : Γ.numEdges = 0) (v : Fin n → V) :
    M.graphTerm hη R b Θ Γ v = M.graphTerm hη R b' Θ Γ v := by
  have : IsEmpty (Fin Γ.numEdges) := hE ▸ Fin.isEmpty'
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_unique, Fintype.sum_unique]
  simp only [Finset.univ_eq_empty, Finset.prod_empty]
  congr! 7 with w
  funext a
  rcases Γ.slot w a with l | p
  exacts [rfl, isEmptyElim p.1]

/-- The integral of a class pushed forward from a graph with an edge, in dimension one. -/
theorem integral_of_isPushforward (hM : M.IsDeligneMumford) (hη : η.Nondegenerate) (R : RMatrix η)
    {r : ℕ} (b : Module.Basis (Fin r) ℂ V) (Θ : M.ClassFamily V) {g n : ℕ} (hd : 3 * g + n = 4)
    (Γ : StableGraph g n) (hE : Γ.numEdges ≠ 0) (v : Fin n → V)
    {β : ComplexCohomology (M.space g n)}
    (hβ : IsPushforward (M.glueGraph Γ) (M.productIntegral Γ.genus Γ.valence) (M.integral g n)
      (M.graphTerm hη R b Θ Γ v) β) :
    M.integral g n β = nodeValue hη R b Θ Γ v := by
  have H := integralFacts_of_isDeligneMumford hM
  obtain ⟨-, h03⟩ := genus_valence_of_edge Γ hd hE
  have h1 := hβ 1
  rw [mul_one, map_one, mul_one] at h1
  rw [h1, graphTerm, map_sum, Fintype.sum_eq_single (fun _ => ⟨0, by omega⟩)]
  · rw [map_sum, nodeValue]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, H.integrates]
    refine congrArg _ (Finset.prod_congr rfl fun w _ => ?_)
    have h0 : R.invCoeff 0 = 1 := by
      simp [RMatrix.invCoeff, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [h0]
  · intro k hk
    obtain ⟨s, hs⟩ := Function.ne_iff.1 hk
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨a, ha⟩ := exists_slot_eq Γ s
    rw [map_smul, H.integrates, Finset.prod_eq_zero (Finset.mem_univ (Γ.slotVertex s)), smul_zero]
    rw [List.prod_eq_zero, mul_zero, map_zero]
    refine List.mem_ofFn.2 ⟨a, hM.psiClass_pow_eq_zero (Γ.two_lt_valence _) a ?_⟩
    have := h03 (Γ.slotVertex s)
    have h2 : (k s : ℕ) ≠ 0 := fun h0 => hs (Fin.ext h0)
    rw [ha]
    omega

/-- **The integral of the image in dimension one**: the smooth curves, where the legs carry
`R⁻¹(ψ)`, and the graphs with one edge. -/
theorem integral_of_isRMatrixAction (hM : M.IsDeligneMumford) {hη : η.Nondegenerate}
    {R : RMatrix η} {r : ℕ} (b : Module.Basis (Fin r) ℂ V) {Θ Ω : M.ClassFamily V} {g n : ℕ}
    (h : 2 < 2 * g + n) (hd : 3 * g + n = 4) (hΩ : M.IsRMatrixAction hη R Θ Ω) (v : Fin n → V) :
    M.integral g n (Ω g n v) =
      M.integral g n (∑ k : Fin n → Fin 2, Θ g n (fun a => R.invCoeff (k a) (v a)) *
        psiProduct M fun a => (k a : ℕ)) +
      ∑ Γ : StableGraph g n, (Γ.weight : ℂ) •
        if Γ.numEdges = 0 then 0 else nodeValue hη R b Θ Γ v := by
  classical
  have H := intersectionFacts_of_isDeligneMumford hM
  obtain ⟨β, hβ, e⟩ := hΩ g n h v r b
  have hs := hβ (smoothGraph g n h)
  rw [graphTerm_eq_of_numEdges_eq_zero hη R b (Module.finBasis ℂ V) Θ _ rfl] at hs
  have e0 := H.eq_of_isPushforward_smoothGraph h v hs
  have hw : (smoothGraph g n h).weight = 1 := by simp [StableGraph.weight, smoothGraph]
  have h2 : 3 * g + n - 2 = 2 := by omega
  rw [h2] at e0
  rw [e, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (smoothGraph g n h)),
    ← Finset.add_sum_erase (a := smoothGraph g n h) _
      (fun Γ : StableGraph g n => (Γ.weight : ℂ) • ite _ _ _) (Finset.mem_univ _),
    if_pos (show (smoothGraph g n h).numEdges = 0 from rfl), smul_zero, zero_add, hw, Rat.cast_one,
    one_smul, e0]
  refine congrArg _ (Finset.sum_congr rfl fun Γ hΓ => ?_)
  have hE : Γ.numEdges ≠ 0 := fun hE => Finset.ne_of_mem_erase hΓ (eq_smoothGraph h Γ hE)
  rw [if_neg hE, map_smul, integral_of_isPushforward hM hη R b Θ hd Γ hE v (hβ Γ)]

/-- **The integral over `M(1, 1)`**: the smooth curves and half the loop. -/
theorem integral_one_one (hM : M.IsDeligneMumford) {hη : η.Nondegenerate} {R : RMatrix η}
    {Θ Ω : M.ClassFamily V} (h : M.IsRMatrixAction hη R Θ Ω) {r : ℕ} (b : Module.Basis (Fin r) ℂ V)
    (u : V) : M.integral 1 1 (Ω 1 1 ![u]) =
      M.integral 1 1 (Θ 1 1 ![u] + Θ 1 1 ![R.invCoeff 1 u] * M.psiClass 0) +
      1 / 2 * ∑ i, ∑ j, (b.tensorProduct b).repr (R.edgeCoeff hη 0 0) (i, j) *
        M.integral 0 3 (Θ 0 3 ![u, b i, b j]) := by
  have hloop : nodeValue hη R b Θ loopGraph ![u] =
      ∑ i, ∑ j, (b.tensorProduct b).repr (R.edgeCoeff hη 0 0) (i, j) *
        M.integral 0 3 (Θ 0 3 ![u, b i, b j]) := by
    rw [nodeValue, ← Fintype.sum_prod_type']
    let e : (Fin 1 × Bool → Fin r) ≃ Fin r × Fin r :=
      ((Equiv.uniqueProd Bool (Fin 1)).arrowCongr (Equiv.refl _)).trans
        (Equiv.boolArrowEquivProd _)
    refine Fintype.sum_equiv e _ _ fun i => ?_
    erw [Fin.prod_univ_one, Fin.prod_univ_one]
    refine congrArg₂ (· * ·) rfl
      (congrArg (fun x => M.integral 0 3 (Θ 0 3 x)) (funext fun a => ?_))
    fin_cases a <;> rfl
  rw [integral_of_isRMatrixAction hM b (by norm_num) (by norm_num) h, sum_one_one,
    if_pos (show torusGraph.numEdges = 0 from rfl),
    if_neg (show loopGraph.numEdges ≠ 0 from one_ne_zero), hloop, zero_add, smul_eq_mul]
  congr 2
  rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp, Fin.sum_univ_two]
  have hc : ∀ x : V, (fun _ : Fin 1 => x) = ![x] := fun x => (Matrix.vec_single_eq_const x).symm
  simp [psiProduct, StableMappingClass.invCoeff_zero R, Equiv.funUnique, hc]

/-- The six ways to put two of four legs on the first vertex. -/
def legSplit : Fin 6 → Fin 4 → Fin 2 :=
  ![![0, 0, 1, 1], ![0, 1, 0, 1], ![0, 1, 1, 0], ![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1]]

/-- The two-vertex graphs of type `(0, 4)`, by the orientation of the edge and the split of the
legs. -/
def splitGraph (o : Bool) (p : Fin 6) : StableGraph 0 4 where
  numVertices := 2
  numEdges := 1
  genus _ := 0
  endVertex _ s := if s = o then 0 else 1
  legVertex := legSplit p
  numVertices_pos := two_pos
  connected v w := by
    fin_cases v <;> fin_cases w <;> first
      | exact .refl _
      | (cases o
         · exact .rel _ _ ⟨0, rfl, rfl⟩
         · exact .symm _ _ (.rel _ _ ⟨0, rfl, rfl⟩))
      | (cases o
         · exact .symm _ _ (.rel _ _ ⟨0, rfl, rfl⟩)
         · exact .rel _ _ ⟨0, rfl, rfl⟩)
  genus_eq := by simp
  stable v := by cases o <;> fin_cases p <;> fin_cases v <;> decide

/-- The graphs of type `(0, 4)`: the smooth one and the twelve numberings of three divisors. -/
def graphZeroFour : Option (Bool × Fin 6) → StableGraph 0 4
  | none => smoothGraph 0 4 (by norm_num)
  | some q => splitGraph q.1 q.2

/-- These are all the graphs of type `(0, 4)`, each once. -/
theorem bijective_graphZeroFour : Function.Bijective graphZeroFour := by
  refine ⟨fun x y h => ?_, fun Γ => ?_⟩
  · rcases x with _ | ⟨o, p⟩ <;> rcases y with _ | ⟨o', p'⟩
    · rfl
    · exact absurd (congrArg StableGraph.numEdges h) (Nat.zero_ne_one)
    · exact absurd (congrArg StableGraph.numEdges h) (Nat.one_ne_zero)
    · have hl : legSplit p = legSplit p' := by
        have := (StableGraph.ext_iff.1 h).2.2.2.2
        exact eq_of_heq this
      have he : ∀ s : Bool, (if s = o then (0 : Fin 2) else 1) = if s = o' then 0 else 1 :=
        congrFun (congrFun (eq_of_heq (StableGraph.ext_iff.1 h).2.2.2.1) (0 : Fin 1))
      have hp : ∀ a c : Fin 6, legSplit a = legSplit c → a = c := by decide
      have ho : o = o' := by
        have := he o
        cases o <;> cases o' <;> simp_all
      rw [hp p p' hl, ho]
  · by_cases hE : Γ.numEdges = 0
    · exact ⟨none, (eq_smoothGraph (by norm_num) Γ hE).symm⟩
    have hb := Γ.bounds
    have hv := Γ.sum_valence
    have hst := fun w => Γ.two_lt_valence w
    obtain ⟨N, E, gen, ends, leg, hN, hc, hge, hs⟩ := Γ
    obtain rfl : E = 1 := by dsimp only at hb hE; omega
    have hN2 : N ≤ 2 := by dsimp only at hb; omega
    obtain rfl : N = 2 := by omega
    have hg : ∀ w, gen w = 0 := by
      rw [Fin.sum_univ_two] at hge
      intro w
      fin_cases w <;> simp <;> omega
    have hne : ends 0 false ≠ ends 0 true := fun he => by
      have : ∀ x y : Fin 2, Relation.EqvGen
          (fun a c => ∃ e, ends e false = a ∧ ends e true = c) x y → x = y := by
        intro x y hxy
        induction hxy with
        | rel a c hac =>
          obtain ⟨e, h1, h2⟩ := hac
          rw [← h1, ← h2, Subsingleton.elim e 0, he]
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
      exact absurd (this 0 1 (hc 0 1)) (by decide)
    have h0 := hs 0
    have h1 := hs 1
    rw [hg] at h0 h1
    have hleg : ∃ p, legSplit p = leg := by
      have hfin : ∀ f : Fin 4 → Fin 2, ((List.finRange 4).filter (f · = 0)).length = 2 →
          ∃ p, legSplit p = f := by decide
      refine hfin leg ?_
      have hE2 : ∀ w : Fin 2, (((List.finRange 1).flatMap fun e => [(e, false), (e, true)]).filter
          fun h => ends h.1 h.2 = w).length = 1 := by
        have hh : ∀ f : Fin 1 → Bool → Fin 2, f 0 false ≠ f 0 true → ∀ w : Fin 2,
            (((List.finRange 1).flatMap fun e => [(e, false), (e, true)]).filter
              fun h => f h.1 h.2 = w).length = 1 := by decide
        exact hh ends hne
      rw [hE2] at h0 h1
      have hL : ∀ f : Fin 4 → Fin 2, ((List.finRange 4).filter (f · = 0)).length +
          ((List.finRange 4).filter (f · = 1)).length = 4 := by decide
      have := hL leg
      omega
    obtain ⟨p, hp⟩ := hleg
    have ho : ∃ o : Bool, ∀ e : Fin 1, ∀ s, ends e s = if s = o then 0 else 1 := by
      have hh : ∀ f : Fin 1 → Bool → Fin 2, f 0 false ≠ f 0 true →
          ∃ o : Bool, ∀ e : Fin 1, ∀ s, f e s = if s = o then 0 else 1 := by decide
      exact hh ends hne
    obtain ⟨o, ho⟩ := ho
    refine ⟨some (o, p), ?_⟩
    ext1
    · rfl
    · rfl
    · exact heq_of_eq (funext fun w => (hg w).symm)
    · exact heq_of_eq (funext fun e => funext fun s => (ho e s).symm)
    · exact heq_of_eq hp

/-- The legs at the first and at the second vertex in the split `p`. -/
def splitLegs : Fin 6 → Fin 2 → Fin 2 → Fin 4 :=
  ![![![0, 1], ![2, 3]], ![![0, 2], ![1, 3]], ![![0, 3], ![1, 2]],
    ![![2, 3], ![0, 1]], ![![1, 3], ![0, 2]], ![![1, 2], ![0, 3]]]

/-- The number of a graph with two spheres. -/
theorem nodeValue_splitGraph (hη : η.Nondegenerate) (R : RMatrix η) {r : ℕ}
    (b : Module.Basis (Fin r) ℂ V) (Θ : M.ClassFamily V) (v : Fin 4 → V) (o : Bool) (p : Fin 6) :
    nodeValue hη R b Θ (splitGraph o p) v = ∑ i : Bool → Fin r,
      (b.tensorProduct b).repr (R.edgeCoeff hη 0 0) (i false, i true) *
        (M.integral 0 3 (Θ 0 3 ![v (splitLegs p 0 0), v (splitLegs p 0 1), b (i o)]) *
          M.integral 0 3 (Θ 0 3 ![v (splitLegs p 1 0), v (splitLegs p 1 1), b (i !o)])) := by
  let e : (Fin 1 × Bool → Fin r) ≃ (Bool → Fin r) :=
    (Equiv.uniqueProd Bool (Fin 1)).arrowCongr (Equiv.refl _)
  refine Fintype.sum_equiv e _ _ fun i => ?_
  erw [Fin.prod_univ_one, Fin.prod_univ_two]
  refine congrArg₂ (· * ·) rfl ?_
  cases o <;> fin_cases p <;>
    exact congrArg₂ (· * ·)
      (congrArg (fun x => M.integral 0 3 (Θ 0 3 x)) (funext fun a => by fin_cases a <;> rfl))
      (congrArg (fun x => M.integral 0 3 (Θ 0 3 x)) (funext fun a => by fin_cases a <;> rfl))

/-- The constant term of the edge series is symmetric. -/
theorem repr_edgeCoeff_comm (hη : η.Nondegenerate) (hs : η.IsSymm) (R : RMatrix η) {r : ℕ}
    (b : Module.Basis (Fin r) ℂ V) (i j : Fin r) :
    (b.tensorProduct b).repr (R.edgeCoeff hη 0 0) (i, j) =
      (b.tensorProduct b).repr (R.edgeCoeff hη 0 0) (j, i) := by
  have key : ∀ t : V ⊗[ℂ] V, (b.tensorProduct b).repr (TensorProduct.comm ℂ V V t) (i, j) =
      (b.tensorProduct b).repr t (j, i) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [mul_comm]
    | add x y hx hy => simp [hx, hy]
  rw [← key, R.comm_edgeCoeff hη hs]

/-- **The integral over `M(0, 4)`**: the smooth curves and the three divisors. -/
theorem integral_zero_four (hM : M.IsDeligneMumford) {hη : η.Nondegenerate} (hs : η.IsSymm)
    {R : RMatrix η} {Θ Ω : M.ClassFamily V} (h : M.IsRMatrixAction hη R Θ Ω) {r : ℕ}
    (b : Module.Basis (Fin r) ℂ V) (v : Fin 4 → V) : M.integral 0 4 (Ω 0 4 v) =
      M.integral 0 4 (∑ k : Fin 4 → Fin 2, Θ 0 4 (fun a => R.invCoeff (k a) (v a)) *
        psiProduct M fun a => (k a : ℕ)) +
      ∑ i, ∑ j, (b.tensorProduct b).repr (R.edgeCoeff hη 0 0) (i, j) *
        (M.integral 0 3 (Θ 0 3 ![v 0, v 1, b i]) * M.integral 0 3 (Θ 0 3 ![v 2, v 3, b j]) +
          M.integral 0 3 (Θ 0 3 ![v 0, v 2, b i]) * M.integral 0 3 (Θ 0 3 ![v 1, v 3, b j]) +
          M.integral 0 3 (Θ 0 3 ![v 0, v 3, b i]) * M.integral 0 3 (Θ 0 3 ![v 1, v 2, b j])) := by
  let A : Fin 4 → Fin 4 → Fin r → ℂ := fun a c i => M.integral 0 3 (Θ 0 3 ![v a, v c, b i])
  let E : Fin r → Fin r → ℂ := fun i j => (b.tensorProduct b).repr (R.edgeCoeff hη 0 0) (i, j)
  have hE : ∀ i j, E i j = E j i := repr_edgeCoeff_comm hη hs R b
  have hsum : ∀ (o : Bool) (a c d e : Fin 4),
      ∑ i : Bool → Fin r, E (i false) (i true) * (A a c (i o) * A d e (i !o)) =
        ∑ i, ∑ j, E i j * (A a c i * A d e j) := fun o a c d e => by
    rw [← Fintype.sum_prod_type']
    cases o
    · exact Fintype.sum_equiv (Equiv.boolArrowEquivProd _) _ _ fun i => rfl
    · exact Fintype.sum_equiv ((Equiv.boolArrowEquivProd _).trans (Equiv.prodComm _ _)) _ _
        fun i => congrArg (· * _) (hE _ _)
  have hswap : ∀ a c d e : Fin 4, ∑ i, ∑ j, E i j * (A d e i * A a c j) =
      ∑ i, ∑ j, E i j * (A a c i * A d e j) := fun a c d e => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hE, mul_comm (A d e j)]
  rw [integral_of_isRMatrixAction hM b (by norm_num) (by norm_num) h,
    ← Fintype.sum_bijective graphZeroFour bijective_graphZeroFour _ _ (fun _ => rfl),
    Fintype.sum_option, if_pos (show (graphZeroFour none).numEdges = 0 from rfl), smul_zero,
    zero_add]
  refine congrArg _ ?_
  calc _ = ∑ q : Bool × Fin 6, 1 / 4 * ∑ i, ∑ j, E i j *
        (A (splitLegs q.2 0 0) (splitLegs q.2 0 1) i *
          A (splitLegs q.2 1 0) (splitLegs q.2 1 1) j) := by
        refine Finset.sum_congr rfl fun ⟨o, p⟩ _ => ?_
        rw [if_neg (show (graphZeroFour (some (o, p))).numEdges ≠ 0 from one_ne_zero),
          show (graphZeroFour (some (o, p))).weight = 1 / 4 by
            norm_num [graphZeroFour, StableGraph.weight, splitGraph], graphZeroFour,
          nodeValue_splitGraph, ← hsum o]
        norm_num
        rfl
    _ = ∑ i, ∑ j, E i j * (A 0 1 i * A 2 3 j) + ∑ i, ∑ j, E i j * (A 0 2 i * A 1 3 j) +
          ∑ i, ∑ j, E i j * (A 0 3 i * A 1 2 j) := by
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_six, splitLegs,
          Matrix.cons_val]
        rw [hswap 0 1 2 3, hswap 0 2 1 3, hswap 0 3 1 2]
        ring
    _ = _ := by
        simp only [← Finset.sum_add_distrib, ← mul_add]
        rfl

end FurtherTheory.NodeValue

end
