/-
The action of the chains of a simplicial group on a complex that is made from complexes of regions.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.Augmentation
import Canon.Lemmas.FurtherProofs.BlobAction.ModelTotal
import Canon.Lemmas.FurtherProofs.BlobAction.ModuleTransfer
import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# Actions from complexes of regions

Let `G` be a simplicial group, for example of families of homeomorphisms of a space, and `B` a
functor on a preorder of regions of the space, with a largest region, whose values are complexes.
The vertices of `G` act on regions and on the values of `B`.  Assume that the value at the largest
region is the homotopy colimit of the values at the proper regions, and that for a quotient `L` of
`B` with equivalent values, families of homeomorphisms supported in a region do not act on the value
at the region.  Then the chains of `G` act on the value at the largest region.

## Main definitions

* `FurtherProofs.BlobAction.ActionData`: these assumptions.
* `FurtherProofs.BlobAction.ActionData.IsAction`: the actions of the chains of `G`.

## Main results

* `FurtherProofs.BlobAction.ActionData.exists_isAction`: there is an action with given values on
  the vertices.
* `FurtherProofs.BlobAction.ActionData.IsAction.exists_aInfinityModule`: it is the first operation
  of an A∞ module.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open scoped MonObj
open FieldTheoryResults.BlobAction StatementNotions.ChainPairing StatementNotions.SimplicialMonoid
open _root_.BlobAction (restrictLeft)

universe v w

noncomputable section

namespace FurtherProofs.BlobAction

/-- A square that commutes up to homotopy after restriction along a homotopy equivalence. -/
theorem homotopy_of_zigzag {R : Type*} [Ring R] {H B Z H' B' Z' : ChainComplex (ModuleCat R) ℕ}
    {a : H ⟶ B} (ha : ∃ e : HomotopyEquiv H B, e.hom = a) {ψ : B ⟶ Z} {s : H ⟶ Z} {a' : H' ⟶ B'}
    {ψ' : B' ⟶ Z'} {s' : H' ⟶ Z'} {h : H ⟶ H'} {b : B ⟶ B'} {z : Z ⟶ Z'}
    (hs : Nonempty (Homotopy (a ≫ ψ) s)) (hs' : Nonempty (Homotopy (a' ≫ ψ') s'))
    (hb : Nonempty (Homotopy (a ≫ b) (h ≫ a'))) (hz : Nonempty (Homotopy (s ≫ z) (h ≫ s'))) :
    Nonempty (Homotopy (b ≫ ψ') (ψ ≫ z)) := by
  obtain ⟨e, rfl⟩ := ha
  let Q := HomotopyCategory.quotient (ModuleCat R) (ComplexShape.down ℕ)
  have hs := HomotopyCategory.eq_of_homotopy _ _ hs.some
  have hs' := HomotopyCategory.eq_of_homotopy _ _ hs'.some
  have hb := HomotopyCategory.eq_of_homotopy _ _ hb.some
  have hz := HomotopyCategory.eq_of_homotopy _ _ hz.some
  refine ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩
  have : IsIso (Q.map e.hom) := (HomotopyCategory.isoOfHomotopyEquiv e).isIso_hom
  rw [← cancel_epi (Q.map e.hom)]
  simp only [Functor.map_comp] at hs hs' hb hz ⊢
  rw [← Category.assoc, hb, Category.assoc, hs', ← hz, ← hs, Category.assoc]

/-- Complexes of regions of a space, with an action of the vertices of a simplicial group, from
which the chains of the simplicial group get an action. -/
structure ActionData (k : Type (max v w)) [CommRing k] (G : SimplicialObject GrpCat.{v}) where
  /-- The regions. -/
  Region : Type v
  [preorder : Preorder Region]
  /-- The largest region. -/
  top : Region
  le_top : ∀ a, a ≤ top
  /-- The proper regions. -/
  proper : Set Region
  /-- The action of the vertices on regions. -/
  move : G _⦋0⦌ →* (Region ≃o Region)
  move_mem : ∀ g, ∀ a ∈ proper, move g a ∈ proper
  /-- The complexes of the regions. -/
  B : Coefficients.{max v w, v, w} k Region
  /-- The action of the vertices on these complexes. -/
  actB : B.Action move
  /-- The quotients of these complexes. -/
  L : Coefficients.{max v w, v, w} k Region
  /-- The action on the quotients, with the supports of the simplices. -/
  actL : RegionAction move L
  supp_top : ∀ n, actL.supp n top = ⊤
  /-- The quotient map. -/
  quot : CoefficientsHom B L OrderHom.id
  quot_push : ∀ (i : ℕ) {g a b} (h : move g a ≤ b) (x : B.X i a),
    quot.valueMap i b (actB.push i h x) = actL.push i h (quot.valueMap i a x)
  isRetractionAt : ∀ a ∈ proper, quot.IsRetractionAt a
  /-- The value at the largest region is the homotopy colimit of the values at the proper ones. -/
  contractsBelow : ContractsBelow (B.resolution proper) top ⊤
  /-- Families of homeomorphisms do not matter up to homotopy. -/
  homotopy_rest : ∀ q : ℕ, Nonempty (Homotopy ((actL.strictModel proper le_top supp_top).map
    (SimplexCategory.const ⦋q⦌ ⦋q⦌ 0).op) (𝟙 _))

namespace ActionData

variable {k : Type (max v w)} [CommRing k] {G : SimplicialObject GrpCat.{v}}
  (D : ActionData.{v, w} k G)

instance : Preorder D.Region := D.preorder

/-- The complex on which the chains of the simplicial group act. -/
abbrev complex : ChainComplex (ModuleCat.{max v w} k) ℕ := D.B.complex D.top

/-- The action of a vertex. -/
def value (g : G _⦋0⦌) : D.complex ⟶ D.complex := (D.actB.hom g).complexMap (D.le_top _)

/-- The strict module. -/
abbrev model : ChainComplex (ModuleCat.{max v w} k) ℕ :=
  total (D.actL.strictModel D.proper D.le_top D.supp_top)

/-- The action on the strict module. -/
abbrev modelAct : ((chainAlgebra.{v, w} k).obj (G ⋙ forget₂ GrpCat MonCat)).X ⊗ D.model ⟶ D.model :=
  (D.actL.strictAction D.proper D.le_top D.supp_top).total

/-- The quotient map on homotopy colimits. -/
def quotMap : D.B.hocolim D.proper D.top ⟶ D.L.hocolim D.proper D.top :=
  D.quot.hocolim (fun _ h => h) le_rfl

/-- The map from the homotopy colimit over the proper regions to the strict module. -/
def toModel : D.B.hocolim D.proper D.top ⟶ D.model :=
  D.quotMap ≫ D.actL.restTotal D.proper D.le_top D.supp_top

theorem exists_homotopyEquiv_augmentation :
    ∃ e : HomotopyEquiv (D.B.hocolim D.proper D.top) D.complex,
      e.hom = D.B.augmentation D.proper D.top :=
  BlobAction.exists_homotopyEquiv_augmentation D.B D.contractsBelow

/-- A map to the strict module that is compatible with the maps from the homotopy colimit. -/
def IsComparison (ψ : D.complex ⟶ D.model) : Prop :=
  Nonempty (Homotopy (D.B.augmentation D.proper D.top ≫ ψ) D.toModel)

theorem exists_isComparison : ∃ ψ : HomotopyEquiv D.complex D.model, D.IsComparison ψ.hom := by
  obtain ⟨e₁, he₁⟩ := D.exists_homotopyEquiv_augmentation
  obtain ⟨e₂, he₂⟩ := D.quot.exists_homotopyEquiv_of_isRetractionAt (V := D.top)
    fun q hq _ => D.isRetractionAt q hq
  obtain ⟨e₃, he₃⟩ := D.actL.exists_homotopyEquiv_total D.move_mem D.le_top D.supp_top
    D.homotopy_rest
  refine ⟨e₁.symm.trans (e₂.trans e₃), ⟨(Homotopy.ofEq ?_).trans
    ((e₁.homotopyHomInvId.compRight (e₂.hom ≫ e₃.hom)).trans (Homotopy.ofEq ?_))⟩⟩
  · rw [← he₁]
    exact (Category.assoc _ _ _).symm
  · rw [he₂, he₃, Category.id_comp]
    rfl

/-- A vertex acts on the strict module as on the complex, up to homotopy. -/
theorem IsComparison.homotopy_value {ψ : D.complex ⟶ D.model} (hψ : D.IsComparison ψ)
    (g : G _⦋0⦌) : Nonempty (Homotopy (D.value g ≫ ψ) (ψ ≫ restrictLeft D.modelAct
      (simplexChain k (K := simplices.{v, w}.obj (G ⋙ forget₂ GrpCat MonCat)) ⟨g⟩))) := by
  refine homotopy_of_zigzag D.exists_homotopyEquiv_augmentation hψ hψ
    (h := D.actB.hocolim D.move_mem D.le_top g) ⟨Homotopy.ofEq
      ((D.actB.hom g).augmentation_complexMap (D.move_mem g) (D.le_top _))⟩ ?_
  obtain ⟨h₁⟩ := D.actL.homotopy_restTotal_vertex D.move_mem D.le_top D.supp_top g
  obtain ⟨h₂⟩ := D.quot.homotopy_comp_of_le (D.actL.hom g) (D.actB.hom g) D.quot (fun _ h => h)
    (D.move_mem g) (D.move_mem g) (fun _ h => h) (fun _ => le_rfl) (fun i a x =>
      (D.L.res_self i _ _).trans (D.quot_push i le_rfl x).symm) (V := D.top) (V' := D.top) le_rfl
    (D.le_top _) (D.le_top _) le_rfl
  exact ⟨(Homotopy.ofEq (Category.assoc _ _ _)).trans ((h₁.symm.compLeft _).trans
    ((Homotopy.ofEq (Category.assoc _ _ _).symm).trans ((h₂.compRight _).trans
      (Homotopy.ofEq (Category.assoc _ _ _)))))⟩

variable {C : ChainComplex (ModuleCat.{max v w} k) ℕ}

/-- Actions of the chains of the simplicial group that come from the strict module. -/
def IsAction (φ : C ⟶ D.complex)
    (e : ((chainAlgebra.{v, w} k).obj (G ⋙ forget₂ GrpCat MonCat)).X ⊗ C ⟶ C) : Prop :=
  ∃ (ψ : D.complex ⟶ D.model) (χ : HomotopyEquiv C D.model), D.IsComparison ψ ∧
    Nonempty (Homotopy χ.hom (φ ≫ ψ)) ∧
    Nonempty (Homotopy e (transferredAction D.modelAct χ.hom χ.inv))

/-- **The action**, with given values on the vertices. -/
theorem exists_isAction (φ : HomotopyEquiv C D.complex) (F : G _⦋0⦌ → (C ⟶ C))
    (hF : ∀ g, Nonempty (Homotopy (F g ≫ φ.hom) (φ.hom ≫ D.value g))) :
    ∃ e, D.IsAction φ.hom e ∧ ∀ g, restrictLeft e
      (simplexChain k (K := simplices.{v, w}.obj (G ⋙ forget₂ GrpCat MonCat)) ⟨g⟩) = F g := by
  obtain ⟨ψ, hψ⟩ := D.exists_isComparison
  let : MonObj ((simplices.{v, w}.obj (G ⋙ forget₂ GrpCat MonCat)).chainComplex
    (ModuleCat.of k k)) := ((chainAlgebra.{v, w} k).obj (G ⋙ forget₂ GrpCat MonCat)).mon
  obtain ⟨e, he, hv, -⟩ := _root_.BlobAction.exists_action_of_homotopyEquiv
    (K := simplices.{v, w}.obj (G ⋙ forget₂ GrpCat MonCat)) D.modelAct
    (D.actL.strictAction D.proper D.le_top D.supp_top).total_assoc (φ.trans ψ)
    (fun g => F g.down) fun g => ⟨(Homotopy.ofEq (Category.assoc _ _ _).symm).trans
      (((hF g.down).some.compRight ψ.hom).trans ((Homotopy.ofEq (Category.assoc _ _ _)).trans
        (((hψ.homotopy_value D g.down).some.compLeft φ.hom).trans
          (Homotopy.ofEq (Category.assoc _ _ _).symm))))⟩
  exact ⟨e, ⟨ψ.hom, φ.trans ψ, hψ, ⟨Homotopy.refl _⟩, he⟩, fun g => hv ⟨g⟩⟩

variable {D} in
/-- An action is associative up to homotopy and the first operation of an A∞ module. -/
theorem IsAction.exists_aInfinityModule {φ : C ⟶ D.complex}
    {e : ((chainAlgebra.{v, w} k).obj (G ⋙ forget₂ GrpCat MonCat)).X ⊗ C ⟶ C}
    (h : D.IsAction φ e) :
    Nonempty (Homotopy (μ ▷ C ≫ e) ((α_ _ _ _).hom ≫ _ ◁ e ≫ e)) ∧
      ∃ m : ChainFactorization.AInfinityModule
        ((chainAlgebra.{v, w} k).obj (G ⋙ forget₂ GrpCat MonCat)) C, ∀ p q a b,
          m.op 1 ![DirectSum.lof k ℕ _ p a] (DirectSum.lof k ℕ (fun l => C.X l) q b) =
            DirectSum.lof k ℕ (fun l => C.X l) (p + q) (pairing e rfl a b) := by
  obtain ⟨ψ, χ, -, -, ⟨he⟩⟩ := h
  exact _root_.BlobAction.exists_aInfinityModule_of_homotopy_transferredAction D.modelAct
    (D.actL.strictAction D.proper D.le_top D.supp_top).total_assoc χ.homotopyInvHomId e he

end ActionData

end FurtherProofs.BlobAction

end
