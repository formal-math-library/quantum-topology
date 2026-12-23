import Canon.Lemmas.HigherFusion.Ribbon.Strata.CornerChain
import Canon.Lemmas.HigherFusion.Ribbon.Strata.FromChains
import Canon.Lemmas.HigherFusion.Ribbon.Strata.OperationMaps

/-!
# Bundles over the simplex are chains of framed maps

The solidly framed constructible bundles over the `n`-simplex whose fibres are stratified spaces of
cells form a simplicial set that is weakly equivalent to that of the chains of `n` framed maps of
cells.  The inverse takes the link maps of consecutive strata at the vertices.

## Main definitions

* `HigherFusion.rigidToThin`: the inverse.

## Main results

* `HigherFusion.isWeakEquivalence_thinToRigid`
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

open Region

open ParameterSpace (simplex)

variable {P : ParameterSpace} {n p q : ℕ}

/-- A framed map, between regions that equal the given ones. -/
def Region.Map.ofEq {R R' K K' : Region P} (f : Map R K) (hR : R = R') (hK : K = K') : Map R' K' :=
  ⟨f.U, f.ψ, f.frame, hR ▸ hK ▸ f.isFramedMap⟩

/-- The chain of the framed maps of a bundle whose fibres are the stratified spaces of cells. -/
def bundleArrows (l : Fin (n + 1) → SimplexCell q) (b : SimplexBundle (simplex q) n)
    (h : ∀ j, b.fibre j = Cell.region (l j).cell) : ComposableArrows (RegionCell Cell.region q) n :=
  .mkOfObjOfMapSucc l fun i => (b.corners i).ofEq (h i.succ) (h i.castSucc)

/-- The bundle of this chain is the one to which the bundle slides. -/
theorem chainBundle_bundleArrows (l : Fin (n + 1) → SimplexCell q) (b : SimplexBundle (simplex q) n)
    (h : ∀ j, b.fibre j = Cell.region (l j).cell) :
    chainBundle (bundleArrows l b h) = (Operation.straighten n).obj b := by
  have key : ∀ {D : Fin (n + 1) → Region (simplex q)} (hD : b.fibre = D)
      {f : ∀ i j : Fin (n + 1), i ≤ j → Map (D j) (D i)} {hid hcomp}, (∀ i : Fin n,
        f i.castSucc i.succ i.castSucc_le_succ =
          (b.corners i).ofEq (congrFun hD i.succ) (congrFun hD i.castSucc)) →
        .ofMaps D f hid hcomp = (Operation.straighten n).obj b := by
    rintro _ rfl f hid hcomp hf
    exact (b.straighten_eq_ofMaps hf).symm
  exact key (funext h) fun i => ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ i i.2

/-- The chain of the bundle of a chain of framed maps. -/
theorem bundleArrows_chainBundle (x : ComposableArrows (RegionCell Cell.region q) n) :
    bundleArrows x.obj (chainBundle x) (fun _ => rfl) = x := by
  refine ComposableArrows.ext (fun _ => rfl) fun i hi =>
    (conj_eqToHom_iff_heq _ _ rfl rfl).2 <| heq_of_eq <|
      (ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ i hi).trans ?_
  have h : (chainBundle x).corners ⟨i, hi⟩ = x.map' i (i + 1) := SimplexBundle.corners_ofMaps _
  exact h

/-- The chain of a bundle is natural in the parameters. -/
theorem bundleArrows_restrict (l : Fin (n + 1) → SimplexCell q) (b : SimplexBundle (simplex q) n)
    (h : ∀ j, b.fibre j = Cell.region (l j).cell) (α : Fin (p + 1) →o Fin (q + 1)) :
    bundleArrows (fun j => (l j).restrict α) (b.pull (simplexMap α) (isSmooth_simplexMap α))
      (fun j => congrArg (fun R => R.pull (simplexMap α)) (h j)) =
        bundleArrows l b h ⋙ RegionCell.restrict (fun _ _ _ => rfl) α := by
  refine ComposableArrows.ext (fun _ => rfl) fun i hi =>
    (conj_eqToHom_iff_heq _ _ rfl rfl).2 <| heq_of_eq <|
      (ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ i hi).trans ?_
  have h₁ := b.pull_corners (simplexMap α) (isSmooth_simplexMap α) ⟨i, hi⟩
  have h₂ := ComposableArrows.mkOfObjOfMapSucc_map_succ (C := RegionCell Cell.region q) l
    (fun i => (b.corners i).ofEq (h i.succ) (h i.castSucc)) i hi
  refine Eq.trans ?_ (congrArg (RegionCell.restrict (fun _ _ _ => rfl) α).map h₂.symm)
  exact Map.ext (congrArg Map.U h₁.symm :) (congrArg Map.ψ h₁.symm :) (congrArg Map.frame h₁.symm :)

/-- The chains of framed maps of the bundles over the `n`-simplex. -/
def rigidToThin (N : SimplexCategoryᵒᵖ) :
    ((rigidBundles cellRegions).obj N).obj (op ⦋0⦌) ⟶ (levelNerve thinCells).obj N where
  app L := TypeCat.ofHom fun c => bundleArrows (c.1.label 0) (c.1.chain.bundle 0) (c.1.fibre 0)
  naturality L L' α := by
    ext c : 3
    exact bundleArrows_restrict (c.1.label 0) (c.1.chain.bundle 0) (c.1.fibre 0) α.unop.toOrderHom

/-- **Bundles over the `n`-simplex are chains of `n` framed maps**, up to weak equivalence. -/
theorem isWeakEquivalence_thinToRigid (N : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (thinToRigid.app N) := by
  refine isWeakEquivalence_of_homotopyInverse _ (rigidToThin N) ?_ ?_
  · refine congrArg HomotopyClass.mk ?_
    ext L x : 5
    exact bundleArrows_chainBundle x
  · have e : rigidToThin N ≫ thinToRigid.app N = (Operation.straighten _).map cellRegions := by
      ext L c : 5
      exact Subtype.ext (LabelledChain.ext rfl (congrArg (SimplexBundle.idChain · 0)
        (chainBundle_bundleArrows (c.1.label 0) (c.1.chain.bundle 0) (c.1.fibre 0))))
    rw [e, ← (Operation.isHomotopic_straighten _).mk_map_eq, Operation.map_id]
    rfl

end HigherFusion

end
