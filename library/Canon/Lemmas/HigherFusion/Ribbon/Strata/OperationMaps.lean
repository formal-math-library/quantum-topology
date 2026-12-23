import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Canon.Lemmas.HigherFusion.Ribbon.Clock
import Canon.Lemmas.HigherFusion.Ribbon.Strata.Identities
import Canon.Lemmas.HigherFusion.Ribbon.Strata.Nerve
import Canon.Lemmas.HigherFusion.Ribbon.Strata.Straighten

/-!
# Natural operations act on the spaces of bundles over the simplex

A natural operation on families of bundles over the `n`-simplex that keeps the fibres maps the
simplicial set of these families to itself.

## Main definitions

* `HigherFusion.Region.Operation.map`: the map of an operation.

## Main results

* `HigherFusion.Region.Operation.IsHomotopic.mk_map_eq`: homotopic operations act by homotopic maps.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherBord

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (simplex)

variable {O : SSet.{0}} {V : O ⟶ regions} {n : ℕ} {L L' : SimplexCategoryᵒᵖ}

/-- A bundle with labels of its fibres, as a chain of no isomorphisms. -/
def LabelledChain.single (l : Fin (n + 1) → O.obj L) (b : SimplexBundle (simplex L.unop.len) n)
    (h : ∀ j, b.fibre j = V.app L (l j)) : LabelledChain V 0 n L where
  label _ := l
  chain := b.idChain 0
  fibre _ := h

/-- Chains of no isomorphisms are rigid. -/
theorem LabelledChain.isRigid_single (l : Fin (n + 1) → O.obj L)
    (b : SimplexBundle (simplex L.unop.len) n) (h : ∀ j, b.fibre j = V.app L (l j)) :
    (single l b h).IsRigid :=
  ⟨fun _ _ => rfl, b.isRigid_idChain 0⟩

variable (V) in
/-- The map of an operation. -/
def Operation.map {N : SimplexCategoryᵒᵖ} (T : Operation N.unop.len) :
    ((rigidBundles V).obj N).obj (op ⦋0⦌) ⟶ ((rigidBundles V).obj N).obj (op ⦋0⦌) where
  app L := TypeCat.ofHom fun c => ⟨.single (c.1.label 0) (T.obj (c.1.chain.bundle 0)) fun j =>
    (congrFun (T.fibre _) j).trans (c.1.fibre 0 j), LabelledChain.isRigid_single _ _ _⟩
  naturality L L' α := by
    ext c : 3
    exact Subtype.ext (LabelledChain.ext rfl
      (congrArg (SimplexBundle.idChain · 0) (T.pull _ _ _).symm))

namespace Operation

variable {N : SimplexCategoryᵒᵖ}

variable (V N) in
/-- The identity acts by the identity. -/
theorem map_id : (id N.unop.len).map V = 𝟙 _ := by
  ext L c : 5
  have h0 : ∀ a : Fin (0 + 1), a = 0 := fun a => Fin.ext (Nat.lt_one_iff.1 a.2)
  exact Subtype.ext (LabelledChain.ext (funext fun a => congrArg c.1.label (h0 a).symm)
    c.1.chain.eq_idChain.symm)

/-- The part of the way at the time given by a simplex of the interval. -/
def clockProgress (β : (Δ[1] : SSet.{0}).obj L) : Progress (simplex L.unop.len) where
  time := clock β
  isSmooth := contDiff_clock β
  mem s := ⟨clock_nonneg β s, clock_le_one β s⟩

/-- The part of the way is natural. -/
theorem clockProgress_map (α : L ⟶ L') (β : (Δ[1] : SSet.{0}).obj L) :
    clockProgress ((Δ[1] : SSet.{0}).map α β) =
      (clockProgress β).pull (simplexMap α.unop.toOrderHom) (isSmooth_simplexMap _) :=
  Progress.ext (funext fun s => clock_map α.unop.toOrderHom β s)

/-- **Homotopic operations act by homotopic maps.** -/
theorem IsHomotopic.mk_map_eq {S T : Operation N.unop.len} (h : IsHomotopic S T) :
    HomotopyClass.mk (S.map V) = HomotopyClass.mk (T.map V) := by
  induction h with
  | rel S T h =>
    obtain ⟨H⟩ := h
    refine HomotopyClass.mk_eq_of_homotopy (homotopyOfEnds {
      app L := TypeCat.ofHom fun z => ⟨.single (z.1.1.label 0)
        (H.obj (clockProgress z.2) (z.1.1.chain.bundle 0)) fun j =>
          (congrFun (H.fibre _ _) j).trans (z.1.1.fibre 0 j), LabelledChain.isRigid_single _ _ _⟩
      naturality L L' α := ?_ } ?_ ?_)
    · ext z : 3
      exact Subtype.ext (LabelledChain.ext rfl (congrArg (SimplexBundle.idChain · 0)
        ((congrArg (H.obj · _) (clockProgress_map α z.2)).trans (H.pull _ _ _ _).symm)))
    · ext L c : 5
      exact Subtype.ext (LabelledChain.ext rfl (congrArg (SimplexBundle.idChain · 0)
        (H.zero _ _ fun s => clock_const_zero s)))
    · ext L c : 5
      exact Subtype.ext (LabelledChain.ext rfl (congrArg (SimplexBundle.idChain · 0)
        (H.one _ _ fun s => clock_const_one s)))
  | refl S => rfl
  | symm S T _ h => exact h.symm
  | trans S T U _ _ h h' => exact h.trans h'

end Operation

end HigherFusion.Region

end
