/-
The bracket of a graph clasper and the bracket of the Y-graphs into which fission splits it.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Realisation.Linked
import Canon.Lemmas.FiniteTypeFoundations.Associator.GroupLike
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.CutLinking
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.FissionBeside
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.LinkedComponents
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.LinkedValue
import Canon.Models.FurtherTheorems.LMOFunctor.FamilyBracket

/-!
# The bracket of a clasper and of its fission

A diagram without struts is realised by graph claspers and by families of Y-graphs.  Modulo the next
term of the Y-filtration the two kinds of realisations have the same bracket, up to a sign for each
vertex and each component: the cores of the leaves into which an edge is cut have the linking number
of the standard Hopf link.

## Main results

* `FurtherTheorems.LMOFunctor.IsClasperBracket.sub_smul_mem_yFiltration`
* `FiniteTypeFoundations.IsFissionFamily.sub_smul_mem_yFiltration`
-/

open Clasper FiniteTypeFoundations FurtherTheorems.ClasperComponents

noncomputable section

namespace FurtherTheorems.LMOFunctor

variable {g f n m : ℕ} {M₀ : LagrangianClass g f} {M : Cobordism g f} {P : M.InteriorPiece}
  {D : Jacobi.Diagram (Fin n) (Fin m)} {col : Fin m → Fin g ⊕ Fin f}

/-- **Fission keeps the bracket up to a sign.**  The bracket of a topological realisation `C` of a
diagram and that of Y-graphs `S` which realise the diagram agree modulo the next term of the
Y-filtration, up to a sign for each vertex of the diagram and each component of `C`. -/
theorem IsClasperBracket.sub_smul_mem_yFiltration
    {C : GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    {S : Fin n → GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    {x y : yGraphClass M₀ →₀ ℚ} (hx : IsClasperBracket M₀ P C x) (hy : IsSurgeryBracket M₀ P S y)
    (hC : IsTopologicalRealisation D col P C) (hS : IsRealisation D col P S) (c : yGraphClass M₀)
    (hM : Quot.mk _ M = c.1.1) :
    x - (-1 : ℚ) ^ (n + Nat.card (ConnectedComponents C.carrier)) • y ∈ yFiltration M₀ (n + 1) := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_isAssociator_isGroupLike_rat
  obtain ⟨w, hw⟩ := NonAssocWord.exists_length_eq g
  obtain ⟨v, hv⟩ := NonAssocWord.exists_length_eq f
  obtain ⟨-, huni, -, hgraded⟩ := isDegreeLE_iff_exists_linearMap_lmo_graded Φ hΦ hΦ' w v hw hv M₀
  choose z hz huz using fun c => huni c
  obtain ⟨-, hker, -⟩ := hgraded z hz n
  obtain ⟨σ, hval⟩ := exists_value_of_isLeafBracket
  obtain ⟨K, τ', σ', φ, B, hK⟩ := Cutting.exists_isEdgeSplit
  obtain ⟨S', ends', χ', leafAt', leg', x', hS', hx', hxS'⟩ := exists_isLinkedFamily
    (fun _ _ _ _ hc ha hχ hκ => exists_isFissionBeside_isCutAtlas hc ha hχ hκ hK) hC c hM
  obtain rfl := eq_of_isClasperBracket hx hx'
  obtain ⟨ends, χ, leafAt, leg, h⟩ := exists_isLinkedFamily_of_isRealisation hS
  obtain ⟨N, hN, hNlag⟩ := c.1.2
  replace hNlag := hNlag.of_equivalent (Cobordism.equivalent_of_mk_eq (hN.trans hM.symm))
  have hD := (DiagramSpace.isSubstantial_univ_iff D col).2 h.legsOnVertices
  set q := n + Nat.card (ConnectedComponents C.carrier)
  have hmem : ∀ {T : Fin n → GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
      {u : yGraphClass M₀ →₀ ℚ}, IsSurgeryBracket M₀ P T u → u ∈ yFiltration M₀ n := fun hu => by
    cases n with
    | zero => exact Submodule.mem_top
    | succ i => exact Submodule.subset_span ⟨c, M, hM, P, _, hu⟩
  have hsub := (hker _ (Submodule.sub_mem _ (hmem hxS') (hmem hy))).1 (by
    have hx' := hS'.isLeafBracket (linksWith_cutLoop hK) hxS'
    rw [map_sub, hval hΦ hΦ' hw hv hz hD h.legsOnVertices hNlag hx',
      hval hΦ hΦ' hw hv hz hD h.legsOnVertices hNlag (h.isLeafBracket linksWith_hopfPoint hy),
      sub_self])
  have hq : (-1 : ℚ) ^ q * (-1) ^ q = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  simpa only [smul_sub, smul_smul, hq, one_smul] using Submodule.smul_mem _ ((-1 : ℚ) ^ q) hsub

/-- **The Y-graphs of a fission family have the bracket of the clasper**, up to a sign for each node
and each component, modulo the next term of the Y-filtration. -/
theorem _root_.FiniteTypeFoundations.IsFissionFamily.sub_smul_mem_yFiltration
    {C : GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    {node : Fin n ≃ Fin C.numNodes}
    {ends : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes × Fin 3 ≃ Fin C.numEdges × Bool}
    {χ : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes → ℝ × ℂ → P.space.carrier}
    {S : Fin n → GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    (hS : IsFissionFamily C node ends (fun _ => false) χ S)
    (hC : IsRealisationAtlas D col P C node ends χ) {x y : yGraphClass M₀ →₀ ℚ}
    (hx : IsClasperBracket M₀ P C x) (hy : IsSurgeryBracket M₀ P S y) (c : yGraphClass M₀)
    (hM : Quot.mk _ M = c.1.1) :
    x - (-1 : ℚ) ^ (n + Nat.card (ConnectedComponents C.carrier)) • y ∈ yFiltration M₀ (n + 1) :=
  hx.sub_smul_mem_yFiltration hy ⟨_, _, _, hC⟩ ⟨_, _, _, _, hC, hS⟩ c hM

end FurtherTheorems.LMOFunctor

end
