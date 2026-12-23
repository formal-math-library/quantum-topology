/-
The generators of the affine nodes as a representation of the affine Drinfeld–Jimbo relations.
-/
import Canon.Lemmas.GarsideBaxter.Loop.AffineDatum
import Canon.Lemmas.GarsideBaxter.Loop.Lift
import Canon.Lemmas.GarsideBaxter.Loop.Swap
import Canon.Lemmas.GarsideBaxter.Transfer.NodeDegree
import Canon.Lemmas.GarsideBaxter.Transfer.WordScale

/-!
# The affine generators in the loop algebra

For a pair `e_0`, `f_0` of the node `0` the `e_o`, `f_o` and the monomials `k^μ` satisfy the
relations of the affine datum other than the Serre relations as soon as `e_0` commutes with the
`f_i` and `f_0` with the `e_i`.  If in addition the radical of the form on words gives exactly the
relations between the `e_o` and the exchange of the halves carries `f_o` to multiples of `e_o`,
then only zero among the combinations of nonzero degree of monomials in the `f_o` commutes with
all `e_o`.

## Main declarations

* `GarsideBaxter.Transfer.nodeLattice`, `GarsideBaxter.Transfer.isPreRep_node`.
* `GarsideBaxter.Transfer.IsNodeSystem`, `IsNodeSystem.eval_nodeF_eq_zero`.
* `GarsideBaxter.Transfer.IsNodeSystem.eq_zero_of_commute`: the kernel lemma.
-/

open QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open GarsideBaxter.Borel (loopK)
open GarsideBaxter.Loop (affineDatum swap)

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- The root of a node is not zero. -/
theorem affineRoot_ne_zero (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (o : Option I) :
    Loop.affineRoot C o ≠ 0 := by
  cases o with
  | none =>
    exact neg_ne_zero.2 (CartanDatum.ne_zero_of_mem_roots (hC.isGreatest_highestRoot hind).1)
  | some i => exact Pi.single_ne_zero_iff.2 one_ne_zero

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable)

/-- The root lattice of the finite datum as a lattice for the affine datum. -/
noncomputable def nodeLattice : LatticeDatum (affineDatum hC hind) (I → ℤ) :=
  LatticeDatum.mk (Loop.affineRoot C)
    (fun j => AddMonoidHom.mk' (fun μ => C.form μ (C.toWeight (Loop.affineRoot C j)))
      fun μ ν => C.form_add_left μ ν _)
    fun a b => by
      rw [AddMonoidHom.mk'_apply,
        ← Loop.affineDatum_pairing (hC := hC) (hind := hind)]
      rfl

/-- The roots of the lattice datum. -/
@[simp]
theorem root_nodeLattice : (nodeLattice hC hind).root = Loop.affineRoot C :=
  rfl

variable {hC hind} {e₀ : borel C q} {f₀ : QuantumLoop C q}

/-- The generators `e_o`, `f_o`, `k^μ` satisfy the relations of the affine datum other than the
Serre relations. -/
theorem isPreRep_node (hq : ¬ IsOfFinOrder q) (hp : IsNodeZeroPair C q e₀ f₀)
    (he : ∀ i, Commute (e₀ : QuantumLoop C q) (toLoop C q (x C q (-1) i 0)))
    (hf : ∀ i, Commute f₀ (toLoop C q (x C q 1 i 0))) :
    Triangular.IsPreRep (Words.preDatum q (nodeLattice hC hind))
      (fun o => (nodeE C q e₀ o : QuantumLoop C q)) (nodeF C q f₀)
      fun μ => (torus C q μ : QuantumLoop C q) where
  g_zero := by rw [torus_zero, OneMemClass.coe_one]
  g_add μ ν := by rw [← torus_mul_torus, Subalgebra.coe_mul]
  g_e μ o := torus_mul_of_mem (nodeE_mem_adWeight hp o) μ
  g_f μ o := by
    rw [torus_mul_of_mem (nodeF_mem_adWeight hp o) μ, pairQ_neg_right, ← pairQ_neg_left]
    rfl
  e_f o := by
    have hK : ∀ s : ℤˣ, (torus C q ((s : ℤ) • Loop.affineRoot C o) : QuantumLoop C q) =
        (nodeK C q s o : QuantumLoop C q) := fun s => by rw [nodeK_eq_torus]
    have h1 := hK 1
    have h2 := hK (-1)
    simp only [Units.val_one, one_smul, Units.val_neg, neg_smul] at h1 h2
    change _ = _ + Words.cst q (affineDatum hC hind) o •
      ((torus C q (Loop.affineRoot C o) : QuantumLoop C q) - torus C q (-Loop.affineRoot C o))
    rw [h1, h2]
    refine sub_eq_iff_eq_add'.1 ?_
    cases o with
    | none =>
      obtain ⟨l, j, -, -, -, h⟩ := isNodeZeroPair_iff.1 hp
      have hd : (C.rootNorm C.highestRoot / 2 : ℤ) =
          ((affineDatum hC hind).d none : ℕ) := by
        rw [Loop.rootNorm_highestRoot hC hind, Int.mul_ediv_cancel_left _ two_ne_zero]
        rfl
      have hne : ((q ^ (affineDatum hC hind).d none : ℂˣ) : ℂ) -
          ((q ^ (affineDatum hC hind).d none)⁻¹ : ℂˣ) ≠ 0 := by
        rw [Units.val_inv_eq_inv_val]
        refine sub_inv_ne_zero_of_not_isOfFinOrder fun h0 => hq (h0.of_pow ?_)
        exact ((affineDatum hC hind).d_pos none).ne'
      rw [hd, zpow_natCast] at h
      rw [nodeE, nodeF, Words.cst, ← inv_smul_smul₀ hne (_ - _), h]
      rfl
    | some i =>
      simp only [nodeE, nodeF, QuantumAffine.Borel.e, Words.cst]
      rw [Loop.toLoop_x_commutator, add_zero, phi_zero, phi_zero]
      rfl
  e_f_ne a b hab := by
    cases a with
    | none =>
      cases b with
      | none => exact absurd rfl hab
      | some j => exact he j
    | some i =>
      cases b with
      | none => exact (hf i).symm
      | some j =>
        simp only [nodeE, nodeF, QuantumAffine.Borel.e]
        rw [← map_mul, ← map_mul, x_mul_x_of_ne fun h => hab (congrArg some h)]

variable (hC hind) (e₀ f₀) in
/-- What the construction of the R-matrix uses about the generators of the affine nodes. -/
structure IsNodeSystem : Prop where
  /-- The relations other than the Serre relations. -/
  isPreRep : Triangular.IsPreRep (Words.preDatum q (nodeLattice hC hind))
    (fun o => (nodeE C q e₀ o : QuantumLoop C q)) (nodeF C q f₀)
    fun μ => (torus C q μ : QuantumLoop C q)
  /-- A relation between normal words in the `e_o` lies componentwise in the radical. -/
  mem_radical : ∀ x : (I → ℤ) →₀ List (Option I) →₀ ℂ,
    Presentation.normalEval (fun o => (nodeE C q e₀ o : QuantumLoop C q))
        (fun μ => (torus C q μ : QuantumLoop C q)) x = 0 →
      ∀ μ, x μ ∈ Words.radical q (affineDatum hC hind)
  /-- The radical evaluates to zero at the `e_o`. -/
  eval_nodeE : ∀ s ∈ Words.radical q (affineDatum hC hind),
    Words.eval (fun o => (nodeE C q e₀ o : QuantumLoop C q)) s = 0
  /-- The exchange of the halves carries `f_o` to a multiple of `e_o`. -/
  exists_swap : ∃ c : Option I → ℂˣ, ∀ o,
    swap C q (nodeF C q f₀ o) = (c o : ℂ) • (nodeE C q e₀ o : QuantumLoop C q)

namespace IsNodeSystem

/-- The radical evaluates to zero at the `f_o`. -/
theorem eval_nodeF_eq_zero (hN : IsNodeSystem hC hind e₀ f₀) {s : List (Option I) →₀ ℂ}
    (hs : s ∈ Words.radical q (affineDatum hC hind)) : Words.eval (nodeF C q f₀) s = 0 := by
  obtain ⟨c, hc⟩ := hN.exists_swap
  refine (Function.LeftInverse.injective (f := swap C q) Loop.swap_swap) ?_
  rw [Words.map_eval, map_zero]
  simp only [hc]
  rw [eval_smul_letters]
  exact hN.eval_nodeE _ (scaleWord_mem_radical _ hs)

/-- The exchange of the halves turns a combination of monomials of degree `ν` in the `f_o` into
the value at the `e_o` of a combination of words of weight `ν`. -/
theorem exists_eval_eq_swap (hN : IsNodeSystem hC hind e₀ f₀) {ν : Multiset (Option I)}
    {y : QuantumLoop C q} (hy : y ∈ Submodule.span ℂ
      {a | ∃ l : List (Option I), (l : Multiset (Option I)) = ν ∧
        a = (l.map (nodeF C q f₀)).prod}) :
    ∃ x ∈ Words.wt ℂ ν,
      Words.eval (fun o => (nodeE C q e₀ o : QuantumLoop C q)) x = swap C q y := by
  obtain ⟨c, hc⟩ := hN.exists_swap
  have hle : Submodule.span ℂ {a | ∃ l : List (Option I), (l : Multiset (Option I)) = ν ∧
        a = (l.map (nodeF C q f₀)).prod} ≤
      ((Words.wt ℂ ν).map (Words.eval fun o => (nodeE C q e₀ o : QuantumLoop C q))).comap
        (swap C q).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, rfl, rfl⟩
    refine ⟨scaleWord (fun o => (c o : ℂ)) (Finsupp.single l 1), ?_, ?_⟩
    · rw [scaleWord_single]
      exact Words.single_mem_wt _ _
    · rw [← eval_smul_letters, Words.eval_single, one_smul, AlgHom.toLinearMap_apply,
        map_list_prod, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun o _ => (hc o).symm)
  exact hle hy

/-- **Kernel lemma**: a combination of monomials of nonzero degree in the `f_o` that commutes
with every `e_o` vanishes. -/
theorem eq_zero_of_commute (hN : IsNodeSystem hC hind e₀ f₀) (hq : ¬ IsOfFinOrder q)
    {ν : Multiset (Option I)} (hν : ν ≠ 0) {y : QuantumLoop C q} (hy : y ∈ Submodule.span ℂ
      {a | ∃ l : List (Option I), (l : Multiset (Option I)) = ν ∧
        a = (l.map (nodeF C q f₀)).prod})
    (hcomm : ∀ o, Commute (nodeE C q e₀ o : QuantumLoop C q) y) : y = 0 := by
  obtain ⟨x, hx, hxy⟩ := hN.exists_eval_eq_swap hy
  obtain ⟨c, hc⟩ := hN.exists_swap
  set D := affineDatum hC hind
  set E := fun o => (nodeE C q e₀ o : QuantumLoop C q) with hE
  set g := fun μ => (torus C q μ : QuantumLoop C q) with hg
  have hcommF : ∀ o, Commute (Words.eval E x) (nodeF C q f₀ o) := by
    intro o
    have he : swap C q (nodeE C q e₀ o : QuantumLoop C q) =
        ((c o : ℂ))⁻¹ • nodeF C q f₀ o := by
      rw [eq_inv_smul_iff₀ (c o).ne_zero, ← map_smul, ← hc o, Loop.swap_swap]
    have h := ((hcomm o).symm.map (swap C q)).smul_right (c o : ℂ)
    rwa [he, smul_smul, mul_inv_cancel₀ (c o).ne_zero, one_smul, ← hxy] at h
  have hder : ∀ o, Words.derL q D o x ∈ Words.radical q D := by
    intro o
    by_cases ho : o ∈ ν
    · obtain ⟨ν', rfl⟩ := Multiset.exists_cons_of_mem ho
      have hz := Words.eval_e_mul_f hN.isPreRep o x
      rw [(hcommF o).eq, sub_self, root_nodeLattice] at hz
      have hcst : Words.cst q D o ≠ 0 := by
        refine inv_ne_zero (sub_ne_zero.2 fun h => ?_)
        have h2 : q ^ (D.d o + D.d o) = 1 := by
          rw [pow_add, mul_eq_one_iff_eq_inv, Units.ext_iff]
          exact h
        exact hq (isOfFinOrder_iff_pow_eq_one.2
          ⟨_, Nat.add_pos_left (D.d_pos o) _, h2⟩)
      have hmove := Words.g_mul_eval_e_of_mem_wt hN.isPreRep (-Loop.affineRoot C o)
        (Words.derL_mem_wt q D hx)
      set a : ℂˣ := q ^ (ν'.map fun j => (nodeLattice hC hind).pairing j (-Loop.affineRoot C o)).sum
      replace hz := (smul_eq_zero.1 hz.symm).resolve_left hcst
      simp only [← hE] at hz hmove
      rw [hmove] at hz
      have hne : Loop.affineRoot C o ≠ -Loop.affineRoot C o := fun h =>
        affineRoot_ne_zero hC hind o <|
        funext fun i => by
          have := congrFun h i
          simp only [Pi.neg_apply] at this
          simp only [Pi.zero_apply]
          omega
      have hrel := hN.mem_radical
        (Finsupp.single (Loop.affineRoot C o) (Words.derR q D o x) +
          Finsupp.single (-Loop.affineRoot C o) (-(a : ℂ) • Words.derL q D o x))
        (by simp only [← hE, ← hg]
            rw [map_add, Presentation.normalEval_single, Presentation.normalEval_single, map_smul,
              neg_smul, neg_mul, smul_mul_assoc, ← sub_eq_add_neg]
            exact hz) (-Loop.affineRoot C o)
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm,
        zero_add] at hrel
      exact (Submodule.smul_mem_iff _ (neg_ne_zero.2 a.ne_zero)).1 hrel
    · rw [Words.derL_eq_zero_of_notMem q D hx ho]
      exact zero_mem _
  have hrad := Words.mem_radical_of_derL_eq_zero q D (Words.apply_nil_of_mem_wt hx hν) hder
  have := hN.eval_nodeE _ hrad
  rw [hxy, ← map_zero (swap C q)] at this
  exact (Function.LeftInverse.injective (f := swap C q) Loop.swap_swap) this

end IsNodeSystem

end GarsideBaxter.Transfer
