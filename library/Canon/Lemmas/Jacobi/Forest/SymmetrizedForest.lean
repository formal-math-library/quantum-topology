/-
The symmetrisation of rooted forests.
-/
import Canon.Lemmas.Algebra.Lie.FreeElimination
import Canon.Lemmas.Jacobi.DiffOpLink
import Canon.Lemmas.Jacobi.Forest.PBWFiltration
import Canon.Lemmas.Jacobi.Forest.RootedForest
import Canon.Lemmas.Jacobi.SymmetrizationLegCount
import Canon.Lemmas.Jacobi.TreeOfWord
import Canon.Lemmas.Jacobi.Wheeling.StrutGlue

/-!
# The symmetrisation of rooted forests

A rooted tree with its root on a strand is a Lie polynomial in the struts from the strand to the
leaves. So the symmetrisation at a site carries a forest with its roots there to the average, over
all orders of its trees, of the products of these Lie polynomials, and a power of rooted trees to
the power of their Lie polynomial.

## Main results

* `Jacobi.symmetrization_forest`: the average.
* `Jacobi.symmetrization_pow`: powers.
-/

noncomputable section

/-- The products of a tuple in all orders, added up. -/
theorem List.sum_map_prod_permutations_ofFn {A : Type*} [Semiring A] {n : ℕ} (u : Fin n → A) :
    ((List.ofFn u).permutations.map List.prod).sum =
      ∑ σ : Equiv.Perm (Fin n), (List.ofFn fun i => u (σ i)).prod := by
  rw [List.ofFn_eq_map, ← List.map_permutations, List.map_map,
    List.sum_map_permutations_eq_sum_equiv (List.nodup_finRange n) List.mem_finRange
      List.length_finRange]
  refine Finset.sum_congr rfl fun σ _ => congrArg List.prod ?_
  rw [List.map_ofFn]
  rfl

namespace Jacobi

open Diagram TangleDiagram

namespace TangleDiagram

variable {S : Type}

/-- A tree with one leg at a site is a rooted forest there. -/
theorem IsTree.isRootedForest {D : TangleDiagram S} (hD : D.IsTree) {z : S} {r : D.L}
    (hr : D.legs z = [r]) : D.IsRootedForest z := by
  have h := hD.isRootedForest_rootAt r
  have e : ∀ l, l ∈ (D.rootAt r).legs none ↔ l ∈ D.legs z := fun l => by rw [hr]; rfl
  exact ⟨hD.2, fun l hl a ha haz => h.notMem_of_sees l ((e l).2 hl) a ha ((e a).2 haz),
    fun l => (h.mem_or_sees l).imp (e l).1 fun ⟨a, ha, hs⟩ => ⟨a, (e a).1 ha, hs⟩⟩

/-- Two rooted forests side by side form a rooted forest. -/
theorem IsRootedForest.stack {X Y : TangleDiagram S} {z : S} (hX : X.IsRootedForest z)
    (hY : Y.IsRootedForest z) : (X.stack Y).IsRootedForest z := by
  have hi := isReadingMap_sum_inl X.graph Y.graph
  have hj := isReadingMap_sum_inr X.graph Y.graph
  refine ⟨not_hasCycle_stack hX.1 hY.1, ?_, ?_⟩
  · rintro (r | r) hr l hl hlz
    · obtain ⟨a, rfl, ha⟩ := (hi.sees_iff (Sum.inr r) l).1 hl
      exact hX.notMem_of_sees r ((inl_mem_stack_legs X Y z r).1 hr) a ha
        ((inl_mem_stack_legs X Y z a).1 hlz)
    · obtain ⟨a, rfl, ha⟩ := (hj.sees_iff (Sum.inr r) l).1 hl
      exact hY.notMem_of_sees r ((inr_mem_stack_legs X Y z r).1 hr) a ha
        ((inr_mem_stack_legs X Y z a).1 hlz)
  · rintro (l | l)
    · exact (hX.mem_or_sees l).imp (inl_mem_stack_legs X Y z l).2 fun ⟨r, hr, hs⟩ =>
        ⟨Sum.inl r, (inl_mem_stack_legs X Y z r).2 hr, (hi.sees_iff (Sum.inr r) _).2 ⟨l, rfl, hs⟩⟩
    · exact (hY.mem_or_sees l).imp (inr_mem_stack_legs X Y z l).2 fun ⟨r, hr, hs⟩ =>
        ⟨Sum.inr r, (inr_mem_stack_legs X Y z r).2 hr, (hj.sees_iff (Sum.inr r) _).2 ⟨l, rfl, hs⟩⟩

end TangleDiagram

variable {S : Type} [DecidableEq S] {ι : Type*} (c : ι → S)

/-- The tree of a bracketing pattern is a tree, its legs other than the root carry the colours of
letters, and the Lie word of these letters read from the root is the monomial of the pattern. -/
theorem RootedDiagram.exists_word_ofMagma (k : Type*) [CommRing k] (m : FreeMagma ι) :
    (ofMagma c m).diagram.IsTree ∧ ∃ col : (ofMagma c m).diagram.L → ι,
      (∀ l ≠ (ofMagma c m).root, l ∈ (ofMagma c m).diagram.legs (some (c (col l)))) ∧
      (ofMagma c m).diagram.graph.word k col (Sum.inr (ofMagma c m).root) =
        FreeLieAlgebra.monomial k ι m := by
  induction m using FreeMagma.rec with
  | of i =>
    have hp : (leaf (c i)).diagram.graph.pair (Sum.inr (leaf (c i)).root) =
        Sum.inr (Sum.inr 0) := rfl
    refine ⟨⟨connected_of_linked (Sum.inr (Sum.inl 0)) ?_, not_hasCycle_of_isEmpty (V := Empty) _⟩,
      fun _ => i, fun l hl => ?_, ?_⟩
    · rintro (v | l | l)
      · exact v.elim
      · obtain rfl : l = (0 : Fin 1) := Subsingleton.elim _ _
        exact Linked.refl _ _
      · obtain rfl : l = (0 : Fin 1) := Subsingleton.elim _ _
        exact Linked.symm (Relation.ReflTransGen.single ⟨Sum.inr (Sum.inl 0), rfl, rfl⟩)
    · have hr : (leaf (c i)).diagram.legs (some (c i)) = (List.finRange 1).map Sum.inr :=
        struts_legs_right none (some (c i)) (Option.some_ne_none _).symm 1
      rcases l with l | l
      · exact absurd (congrArg Sum.inl (Subsingleton.elim l 0)) hl
      · exact hr.symm ▸ List.mem_map_of_mem (List.mem_finRange l)
    · exact (word_of_pair_eq_inr _ _ hp).trans (FreeLieAlgebra.monomial_of ..).symm
  | mul a b iha ihb =>
    obtain ⟨hA, colA, hcA, hwA⟩ := iha
    obtain ⟨hB, colB, hcB, hwB⟩ := ihb
    obtain ⟨hne, hT⟩ := isTree_fuse_stack hA hB (ofMagma c a).root (ofMagma c b).root
    have hs := not_hasCycle_stack hA.2 hB.2
    refine ⟨hT, fun l => Sum.elim colA colB l.1, ?_, ?_⟩
    · rintro ⟨l, hl⟩ hr
      refine (mem_fuse_legs _ Sum.inl_ne_inr _ _).mpr ?_
      rcases l with l | l
      · exact List.mem_append_left _ (List.mem_map_of_mem (hcA l fun e => hr (by simp [e]; rfl)))
      · exact List.mem_append_right _ (List.mem_map_of_mem (hcB l fun e => hl (by rw [e])))
    · refine (word_fuse_leg _ Sum.inl_ne_inr k hs hne (Sum.elim colA colB) _ fun _ => rfl).trans
        (congrArg₂ (⁅·, ·⁆) ?_ ?_)
      · exact ((isReadingMap_sum_inl _ _).word hs k (Sum.elim colA colB) (Sum.inr _)).trans hwA
      · exact ((isReadingMap_sum_inr _ _).word hs k (Sum.elim colA colB) (Sum.inr _)).trans hwB

open RootedDiagram TangleSpace

/-- The trees of a list of bracketing patterns side by side, with their roots at the site `z`. -/
def forest (z : S) (ms : List (FreeMagma ι)) : TangleDiagram S :=
  ms.foldr (fun m F => ((ofMagma c m).place z).stack F) (empty S)

variable {z : S}

/-- The forest of a list of patterns is a rooted forest, and the words read from its roots are the
monomials of the patterns. -/
theorem exists_word_forest (k : Type*) [CommRing k] (hzc : ∀ i, c i ≠ z) (ms : List (FreeMagma ι)) :
    (forest c z ms).IsRootedForest z ∧ ∃ col : (forest c z ms).L → ι,
      (∀ l, l ∉ (forest c z ms).legs z → l ∈ (forest c z ms).legs (c (col l))) ∧
      ((forest c z ms).legs z).map (fun r => (forest c z ms).graph.word k col (Sum.inr r)) =
        ms.map (FreeLieAlgebra.monomial k ι) := by
  induction ms with
  | nil =>
    exact ⟨⟨not_hasCycle_of_isEmpty (V := Empty) _, fun r => r.elim, fun r => r.elim⟩,
      fun l => l.elim, fun l => l.elim, rfl⟩
  | cons m ms ih =>
    obtain ⟨hF, col, hc, hw⟩ := ih
    obtain ⟨hT, colT, hcT, hwT⟩ := exists_word_ofMagma c k m
    have hz := place_legs_self (ofMagma c m) (ofMagma_legs_some_eq_nil c hzc m)
    have hs := (IsTree.isRootedForest (D := (ofMagma c m).place z) hT hz).stack hF
    have hr := hs.acyclic
    have hl : (forest c z (m :: ms)).legs z =
        Sum.inl (ofMagma c m).root :: ((forest c z ms).legs z).map Sum.inr := by
      change (((ofMagma c m).place z).legs z).map Sum.inl ++ _ = _
      rw [hz]
      rfl
    refine ⟨hs, Sum.elim colT col, ?_, ?_⟩
    · rintro (l | l) h
      · refine (inl_mem_stack_legs _ _ _ l).2 ?_
        rw [place_legs_of_ne _ (hzc _)]
        exact hcT l fun e => h (hl ▸ e ▸ List.mem_cons_self)
      · exact (inr_mem_stack_legs _ _ _ l).2
          (hc l fun h' => h ((inr_mem_stack_legs _ _ _ l).2 h'))
    · refine (congrArg (List.map _) hl).trans (congrArg₂ List.cons ?_
        ((List.map_map ..).trans ((List.map_congr_left fun r _ => ?_).trans hw)))
      · exact ((isReadingMap_sum_inl _ _).word hr k (Sum.elim colT col) (Sum.inr _)).trans hwT
      · exact (isReadingMap_sum_inr _ _).word hr k (Sum.elim colT col) (Sum.inr r)

variable {k : Type*} [Field k] [CharZero k] {κ κ' : S → SiteKind}
  [Fact (∀ t, κ' t = SiteKind.interval ∨ κ' t = SiteKind.asterisk)]
  (h : ∀ s ∈ [z], κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
  (hκ : ∀ t, t ∉ [z] → κ' t = κ t) (hc : ∀ i, κ' (c i) = SiteKind.asterisk) (hzc : ∀ i, z ≠ c i)

include hc in
omit [CharZero k] in
/-- A rooted forest with its roots on the strand in a given order is the product of its Lie words
in this order. -/
theorem of_setLegs_forest (hz : κ' z = SiteKind.interval) {F : TangleDiagram S}
    (hF : F.IsRootedForest z) {col : F.L → ι}
    (hcol : ∀ l, l ∉ F.legs z → l ∈ F.legs (c (col l))) {p : List F.L} (hp : p.Perm (F.legs z)) :
    of k κ' (F.setLegs z p) = (p.map fun r =>
      strutLie k κ' c z hzc (F.graph.word k col (Sum.inr r))).prod := by
  have hl : (F.setLegs z p).legs z = p :=
    (Function.update_self ..).trans (F.reorder_of_perm hp)
  have hmem : ∀ l, l ∈ (F.setLegs z p).legs z ↔ l ∈ F.legs z := fun l => by
    rw [hl]; exact hp.mem_iff
  have hF' : (F.setLegs z p).IsRootedForest z :=
    ⟨hF.1, fun r hr l hs hl => hF.2 r ((hmem r).1 hr) l hs ((hmem l).1 hl),
      fun l => (hF.3 l).imp (hmem l).2 fun ⟨r, hr, hs⟩ => ⟨r, (hmem r).2 hr, hs⟩⟩
  refine (of_eq_prod_strutLie c hz hc hzc _ hF' col fun l h => ?_).trans ?_
  · have e : (F.setLegs z p).legs (c (col l)) = F.legs (c (col l)) :=
      Function.update_of_ne (hzc _).symm _ _
    exact e.symm ▸ hcol l fun h' => h ((hmem l).2 h')
  · exact congrArg (fun q : List F.L => (q.map fun r =>
      strutLie k κ' c z hzc (F.graph.word k col (Sum.inr r))).prod) hl

include hc in
/-- **The symmetrisation of a forest** is the average, over all orders of its trees, of the products
of the Lie monomials of the trees at the struts. -/
theorem symmetrization_forest (ms : List (FreeMagma ι)) :
    symmetrization k [z] κ κ' (List.nodup_singleton z) h hκ (of k κ (forest c z ms)) =
      (ms.length.factorial : k)⁻¹ • ((ms.map fun m =>
        strutLie k κ' c z hzc (FreeLieAlgebra.monomial k ι m)).permutations.map List.prod).sum := by
  obtain ⟨hF, col, hcol, hw⟩ := exists_word_forest c k (fun i => (hzc i).symm) ms
  have hn : ((forest c z ms).legs z).length = ms.length := by
    simpa using congrArg List.length hw
  have hg : ms.map (fun m => strutLie k κ' c z hzc (FreeLieAlgebra.monomial k ι m)) =
      ((forest c z ms).legs z).map fun r => strutLie k κ' c z hzc
        ((forest c z ms).graph.word k col (Sum.inr r)) := by
    have := congrArg (List.map (strutLie k κ' c z hzc)) hw
    rwa [List.map_map, List.map_map, eq_comm] at this
  rw [symmetrization_of, TangleDiagram.reorderings_cons, TangleDiagram.reorderings_nil,
    List.flatMap_singleton, List.map_singleton, List.prod_singleton, TangleDiagram.numLegs, hn, hg,
    List.map_map, ← List.map_permutations, List.map_map]
  refine congrArg (fun l : List _ => _ • l.sum) (List.map_congr_left fun p hp => ?_)
  exact of_setLegs_forest c hc hzc (h z (List.mem_singleton_self z)).2 hF hcol
    (List.mem_permutations.1 hp)

variable [hfree : Fact (∀ t, κ t = SiteKind.interval ∨ κ t = SiteKind.asterisk)]

include hc in
/-- **The symmetrisation of a power of rooted trees**: if the symmetrisation of `x` is a Lie
polynomial in the struts, then that of a power of `x` is the power of this polynomial. -/
theorem symmetrization_pow {x : TangleSpace k κ} {w : FreeLieAlgebra k ι}
    (hx : symmetrization k [z] κ κ' (List.nodup_singleton z) h hκ x = strutLie k κ' c z hzc w)
    (n : ℕ) :
    symmetrization k [z] κ κ' (List.nodup_singleton z) h hκ (x ^ n) =
      strutLie k κ' c z hzc w ^ n := by
  have hno : ∀ t, κ t ≠ SiteKind.circledAsterisk := fun t => by
    rcases hfree.out t with e | e <;> simp [e]
  set χ := symmetrization k [z] κ κ' (List.nodup_singleton z) h hκ with hχ
  let E := symmetrizationEquiv k [z] κ κ' (List.nodup_singleton z) h hκ hno
  let T : FreeLieAlgebra k ι →ₗ[k] TangleSpace k κ := E.symm.toLinearMap ∘ₗ strutLie k κ' c z hzc
  have hT : ∀ m, T (FreeLieAlgebra.monomial k ι m) = of k κ ((ofMagma c m).place z) := fun m => by
    refine symmetrizationEquiv_symm_apply_eq (List.nodup_singleton z) h hκ hno ?_
    rw [symmetrization_of_of_numLegs_le_one _ _ _ _ _ _ _ _ fun s hs => ?_]
    · exact of_place_ofMagma κ' c (h z (List.mem_singleton_self z)).2 hc hzc m
    · rw [List.mem_singleton.1 hs, TangleDiagram.numLegs,
        place_legs_self _ (ofMagma_legs_some_eq_nil c (fun i => (hzc i).symm) m)]
      exact le_rfl
  have hF : ∀ ms : List (FreeMagma ι), (ms.map fun m => T (FreeLieAlgebra.monomial k ι m)).prod =
      of k κ (forest c z ms) := fun ms => by
    induction ms with
    | nil => rfl
    | cons m ms ih => rw [List.map_cons, List.prod_cons, ih, hT, of_mul_of]; rfl
  -- both sides are values of multilinear maps, which agree on the monomials
  have key : χ.compMultilinearMap
      ((MultilinearMap.mkPiAlgebraFin k n (TangleSpace k κ)).compLinearMap fun _ => T) =
      (n.factorial : k)⁻¹ • ∑ σ : Equiv.Perm (Fin n),
        ((MultilinearMap.mkPiAlgebraFin k n (TangleSpace k κ')).compLinearMap
          fun _ => strutLie k κ' c z hzc).domDomCongr σ := by
    have hs : ⊤ ≤ Submodule.span k (Set.range (FreeLieAlgebra.monomial k ι)) := fun a _ =>
      FreeLieAlgebra.mem_span_range_monomial a
    refine Module.Basis.ext_multilinear (fun _ => Module.Basis.ofSpan hs) fun v => ?_
    have hv : ∀ i, ∃ m, FreeLieAlgebra.monomial k ι m = Module.Basis.ofSpan hs (v i) := fun i =>
      Module.Basis.ofSpan_subset hs (Set.mem_range_self _)
    choose m hm using hv
    have e1 := hF (List.ofFn m)
    have e2 := symmetrization_forest (k := k) c h hκ hc hzc (List.ofFn m)
    rw [List.map_ofFn] at e1
    rw [← e1, List.map_ofFn, List.length_ofFn, List.sum_map_prod_permutations_ofFn] at e2
    simp only [← hm]
    refine e2.trans (congrArg _ ?_)
    rw [sum_apply]
    rfl
  have hxw : x = T w := (E.symm_apply_eq.2 hx.symm).symm
  have e := DFunLike.congr_fun key fun _ => w
  have hn : (n.factorial : k) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  rw [hxw, ← MultilinearMap.mkPiAlgebraFin_apply_const (R := k)]
  refine e.trans ?_
  rw [smul_apply, sum_apply]
  simp only [MultilinearMap.domDomCongr_apply, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply_const, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    inv_mul_cancel₀ hn, one_smul]

end Jacobi

end
