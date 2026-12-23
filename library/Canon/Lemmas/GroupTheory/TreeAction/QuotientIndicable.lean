/-
Locally indicable one-relator quotients of groups acting on trees.
-/
import Canon.Lemmas.GroupTheory.TreeAction.Extend
import Canon.Lemmas.GroupTheory.TreeAction.OneRelator
import Canon.Lemmas.GroupTheory.TreeAction.Root
import Canon.Lemmas.GroupTheory.TreeSpelling.Quotient

/-!
# Locally indicable one-relator quotients of groups acting on trees

A group acts on a tree, freely on the edges, with locally indicable stabilisers of the vertices.
If `w` fixes no vertex and is no proper power then the quotient by its normal closure is locally
indicable.  The same holds for the image of a subgroup that keeps a part of the tree, as in
`TreeAction.normalClosure_inf_le`, in each quotient of the group by `w`.

So such an element is no proper power if the image has no torsion.

## Main results

* `TreeAction.IsFreeOnEdges.isLocallyIndicable_quotient`
* `TreeAction.isLocallyIndicable_map_of_invariant`
* `TreeAction.exponent_le_one_of_invariant`

This file contains lemmas and auxiliary definitions only.
-/

open MulAction TreeSpelling

universe u v

namespace TreeAction

/-- **One-relator quotients over trees.** An element that moves every vertex and is no proper power
gives a locally indicable quotient. -/
theorem IsFreeOnEdges.isLocallyIndicable_quotient {G : Type u} [Group G] {V : Type v}
    [MulAction G V] {T : SimpleGraph V} (hT : IsFreeOnEdges G T)
    (hloc : ∀ x : V, IsLocallyIndicable (stabilizer G x)) {w : G} (hw : ∀ x : V, w • x ≠ x)
    (hroot : ∀ (r : G) (k : ℕ), w = r ^ k → k ≤ 1) :
    IsLocallyIndicable (G ⧸ Subgroup.normalClosure ({w} : Set G)) := by
  obtain ⟨x⟩ := hT.isTree.connected.nonempty
  obtain ⟨E, _, ⟨F⟩⟩ :=
    exists_freeTree T hT.isTree hT.adj hT.smul_ne_of_smul_eq hT.eq_one_of_smul_eq
  obtain ⟨A⟩ := F.exists_axis hw x
  obtain ⟨r, B, k, hk, hrk, -, hB⟩ := A.exists_primitive
  obtain rfl : k = 1 := le_antisymm (hroot r k hrk) hk
  obtain rfl : w = r := hrk.trans (pow_one r)
  exact B.isLocallyIndicable_quotient hB hloc

variable {P : Type u} [Group P] {V : Type v} [MulAction P V] {T : SimpleGraph V} {G : Subgroup P}
  {W : Set V}

/-- The action of a subgroup on a part that it keeps. -/
@[reducible] def invariantAction (hGW : ∀ g ∈ G, ∀ x ∈ W, g • x ∈ W) : MulAction G W where
  smul g x := ⟨(g : P) • (x : V), hGW _ g.2 _ x.2⟩
  one_smul x := Subtype.ext (one_smul P (x : V))
  mul_smul g h x := Subtype.ext (mul_smul (g : P) (h : P) (x : V))

/-- A connected part that a subgroup keeps is a tree of the subgroup with free edges, its
stabilisers are the old ones, and an element of the subgroup that moves the part generates the
kernel of each map killing it with kernel in its normal closure. -/
theorem isFreeOnEdges_and_ker_of_invariant (hT : IsFreeOnEdges P T)
    (hGW : ∀ g ∈ G, ∀ x ∈ W, g • x ∈ W) (hne : W.Nonempty) (hWc : (T.induce W).Preconnected)
    (hmove : ∀ ⦃x y⦄, T.Adj x y → ∃ p : P, p • x ∈ W ∧ p • y ∈ W)
    (hW : ∀ ⦃x y⦄, T.Adj x y → x ∈ W → y ∈ W → ∀ p : P, p • x ∈ W → p • y ∈ W → p ∈ G)
    (hloc : ∀ x ∈ W, IsLocallyIndicable (stabilizer G x)) {w : G}
    (hw : ∀ x ∈ W, w • x ≠ x) {Q : Type*} [Group Q] (π : P →* Q) (hπw : π w = 1)
    (hker : π.ker ≤ Subgroup.normalClosure {(w : P)}) :
    letI := invariantAction hGW
    IsFreeOnEdges G (T.induce W) ∧ (∀ x : W, IsLocallyIndicable (stabilizer G x)) ∧
      (∀ x : W, w • x ≠ x) ∧ (π.subgroupMap G).ker = Subgroup.normalClosure {w} := by
  let := invariantAction hGW
  have hTW : IsFreeOnEdges G (T.induce W) :=
    ⟨⟨{ preconnected := hWc, nonempty := hne.to_subtype }, hT.isTree.isAcyclic.induce W⟩,
      fun g x y h => hT.adj (g : P) h,
      fun g x y h hg => Subtype.ext <| hT.eq_one (g := (g : P)) (show T.Adj (x : V) y from h)
        (congrArg (Sym2.map (Subtype.val : W → V)) hg)⟩
  have hlocW : ∀ x : W, IsLocallyIndicable (stabilizer G x) := fun x => by
    rw [show stabilizer G x = stabilizer G (x : V) from Subgroup.ext fun g => Subtype.ext_iff]
    exact hloc x x.2
  have hwW : ∀ x : W, w • x ≠ x := fun x h => hw x x.2 (congrArg Subtype.val h)
  refine ⟨hTW, hlocW, hwW, le_antisymm (fun g hg => ?_) (Subgroup.normalClosure_le_normal
    (Set.singleton_subset_iff.2 (MonoidHom.mem_ker.2 (Subtype.ext hπw))))⟩
  refine normalClosure_inf_le G W hT.isTree hT.adj hGW hne hWc hmove hW {w}
    (fun x hx g hgx hg => Subgroup.mem_bot.1
      ((hTW.stabilizer_inf_normalClosure hlocW hwW ⟨x, hx⟩).le ⟨Subtype.ext hgx, hg⟩)) ?_
  rw [Set.image_singleton]
  exact hker (congrArg Subtype.val (MonoidHom.mem_ker.1 hg))

/-- **The image of a subgroup that keeps a part of the tree.** If the kernel of a map is in the
normal closure of an element `w` of the subgroup, and contains `w`, then the image of the subgroup
is locally indicable, when `w` moves the part and is no proper power in the subgroup. -/
theorem isLocallyIndicable_map_of_invariant (hT : IsFreeOnEdges P T)
    (hGW : ∀ g ∈ G, ∀ x ∈ W, g • x ∈ W) (hne : W.Nonempty) (hWc : (T.induce W).Preconnected)
    (hmove : ∀ ⦃x y⦄, T.Adj x y → ∃ p : P, p • x ∈ W ∧ p • y ∈ W)
    (hW : ∀ ⦃x y⦄, T.Adj x y → x ∈ W → y ∈ W → ∀ p : P, p • x ∈ W → p • y ∈ W → p ∈ G)
    (hloc : ∀ x ∈ W, IsLocallyIndicable (stabilizer G x)) {w : G}
    (hw : ∀ x ∈ W, w • x ≠ x) (hroot : ∀ (r : G) (k : ℕ), w = r ^ k → k ≤ 1)
    {Q : Type*} [Group Q] (π : P →* Q) (hπw : π w = 1)
    (hker : π.ker ≤ Subgroup.normalClosure {(w : P)}) : IsLocallyIndicable ↥(G.map π) := by
  let := invariantAction hGW
  obtain ⟨hTW, hlocW, hwW, hφ⟩ := isFreeOnEdges_and_ker_of_invariant hT hGW hne hWc hmove hW hloc
    hw π hπw hker
  let e : G ⧸ Subgroup.normalClosure {w} ≃* G.map π :=
    (QuotientGroup.quotientMulEquivOfEq hφ.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ (π.subgroupMap_surjective G))
  exact (hTW.isLocallyIndicable_quotient hlocW hwW hroot).of_injective e.symm.toMonoidHom
    e.symm.injective

/-- **No proper power from an image without torsion.** If the image of the subgroup has no torsion
then `w` is no proper power in the subgroup. -/
theorem exponent_le_one_of_invariant (hT : IsFreeOnEdges P T)
    (hGW : ∀ g ∈ G, ∀ x ∈ W, g • x ∈ W) (hne : W.Nonempty) (hWc : (T.induce W).Preconnected)
    (hmove : ∀ ⦃x y⦄, T.Adj x y → ∃ p : P, p • x ∈ W ∧ p • y ∈ W)
    (hW : ∀ ⦃x y⦄, T.Adj x y → x ∈ W → y ∈ W → ∀ p : P, p • x ∈ W → p • y ∈ W → p ∈ G)
    (hloc : ∀ x ∈ W, IsLocallyIndicable (stabilizer G x)) {w : G}
    (hw : ∀ x ∈ W, w • x ≠ x) {Q : Type*} [Group Q] (π : P →* Q) (hπw : π w = 1)
    (hker : π.ker ≤ Subgroup.normalClosure {(w : P)})
    (htf : ∀ q ∈ G.map π, IsOfFinOrder q → q = 1) (r : G) (k : ℕ) (hwr : w = r ^ k) : k ≤ 1 := by
  let := invariantAction hGW
  obtain ⟨hTW, hlocW, hwW, hφ⟩ := isFreeOnEdges_and_ker_of_invariant hT hGW hne hWc hmove hW hloc
    hw π hπw hker
  exact hTW.exponent_le_one hlocW hwW (π.subgroupMap G) hφ
    (fun g hg => Subtype.ext (htf _ (π.subgroupMap G g).2 ((G.map π).subtype.isOfFinOrder hg)))
    r k hwr

end TreeAction
