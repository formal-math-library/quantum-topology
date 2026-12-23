/-
Objects that absorb the fermion centralize the Drinfeld centre.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.CentralizesOdd
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.CentralizesRetract
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.MarkedCentre
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.AbsorbedTrivialisation
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.OddMark
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.TransparentMark

/-!
# Objects that absorb the fermion

Let `σ` be a simple 1-morphism from the odd object to a simple half-braided object `n` of the marked
objects. If `σ` absorbs the fermion in the centre, then the odd object is covered by the fermion and
the identity along `σ`, and both commute with the trivialisations by which the odd object
centralizes the Drinfeld centre. So `n` centralizes it too.

* `FurtherProofs.EmergentFermions.squareComm_doubleSquare_of_cover`
* `FurtherProofs.EmergentFermions.IsMarkedCentre.centralizes_of_absorbs`
-/

universe w₁ w₂ w v₁ v₂ v u₁ u₂ u

open CategoryTheory Bicategory Limits HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

section Cover

variable {M : Type u} [Bicategory.{w, v} M] {C : MonoidalBicategory M} {k : Type*} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]

/-- 2-cells commute with the double half-braidings at a 1-morphism of the centre if they do so at
1-morphisms of the centre that cover it. -/
theorem squareComm_doubleSquare_of_cover (hC : C.IsLinear k) {X Y : HalfBraided C} {f : X ⟶ Y}
    {J : Type*} {s : Finset J} {g : J → (X ⟶ Y)} (i : ∀ j, g j ⟶ f)
    (p : ∀ j, TwoHalfBraiding.Hom.hom f ⟶ TwoHalfBraiding.Hom.hom (g j))
    (h : ∑ j ∈ s, p j ≫ (i j).1 = 𝟙 _) {W : HalfBraided C}
    {t : X.braiding.app W.obj ≫ W.braiding.app X.obj ⟶ 𝟙 _}
    {t' : Y.braiding.app W.obj ≫ W.braiding.app Y.obj ⟶ 𝟙 _}
    (hg : ∀ j, SquareComm (doubleSquare (g j) W) (idNat _) t t') :
    SquareComm (doubleSquare f W) (idNat _) t t' := by
  have := hC.toLocallyLinear
  refine squareComm_of_cover (k := k) (s := s) (r := fun j => rightMap₂ (i j).1 W.obj)
    (t := fun j => rightMap₂ (i j).1 W.obj) (j := fun j => rightMap₂ (p j) W.obj) ?_
    (fun j => (braidingAt C W.obj ≫ braidingBack W).naturality_naturality (i j))
    (fun j => LegsComm.idNat _) hg
  let F := tensorRightBy C.toTensorAssociator W.obj
  change ∑ j ∈ s, F.map₂ (p j) ≫ F.map₂ (i j).1 = 𝟙 _
  simp only [← PrelaxFunctor.map₂_comp]
  exact (rightMap₂_sum hC s _ _).symm.trans ((congrArg F.map₂ h).trans (F.map₂_id _))

end Cover

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear ℂ (a ⟶ b)]
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {D : Type u₂} [Bicategory.{w₂, v₂} D] {MD : MonoidalBicategory D}
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear ℂ (a ⟶ b)]
  {K : CentralHomomorphism Br MD} {Γ : Type} [Group Γ] {R : Γ → D}
  {p : ∀ a b, MD.tensorObj (R a) (R b) ⟶ R (a * b)} {U : CentreUnit MD}
  {s : (unitBraided U).obj ⟶ (unitBraided U).obj} {μ : s ≫ s ≅ 𝟙 (unitBraided U).obj}
  {m : ∀ z, (marked μ).Mark (K.obj z)}

/-- The identity and the fermion are the only simple endomorphisms of the odd object. -/
theorem IsMarkedCentre.iso_of_simple_odd (h : IsMarkedCentre K p μ m)
    {S : (oddBraided μ h.isFusion.isLinear).obj ⟶ (oddBraided μ h.isFusion.isLinear).obj}
    (hS : Simple S) : Nonempty (S ≅ 𝟙 _) ∨
      Nonempty (S ≅ TwoHalfBraiding.Hom.hom (oddMarkHom μ h.isFusion.isLinear h.endSwap)) :=
  (h.iso_of_simple _ ((simple_marked_iff h.isFusion S).1 hS)).imp
    (fun ⟨i⟩ => ⟨Restriction.iso i⟩) fun ⟨i⟩ => ⟨Restriction.iso i⟩

/-- **What absorbs the fermion centralizes.** -/
theorem IsMarkedCentre.centralizes_of_absorbs (h : IsMarkedCentre K p μ m)
    (h₀ : Centralizes K (unitBraided U)) {n : HalfBraided (marked μ).monoidal}
    (hn : Simple (𝟙 n.obj)) (σ : oddBraided μ h.isFusion.isLinear ⟶ n)
    (hσ : Simple (TwoHalfBraiding.Hom.hom σ))
    (e : Nonempty (oddMarkHom μ h.isFusion.isLinear h.endSwap ≫ σ ≅ σ)) :
    Centralizes h.lifts.central n := by
  obtain ⟨e⟩ := e
  obtain ⟨t, ht, hT⟩ := h₀
  obtain ⟨r, rfl, -, N, g, v, q, hg, hq⟩ := exists_cover_of_absorbs h.isFusionTwoCategory_marked hn
    (fun _ => h.iso_of_simple_odd) σ hσ e
  refine Centralizes.of_point r (t := fun y => Restriction.iso (t y))
    (fun g => Restriction.Cell.ext (ht g)) (fun y z => ?_) fun y =>
      squareComm_doubleSquare_of_cover (s := Finset.univ) h.isFusionTwoCategory_marked.isLinear v q
        hq fun j => ?_
  · obtain ⟨T, h₁, h₂⟩ := hT y z
    exact ⟨Restriction.iso T, Restriction.Cell.ext h₁, Restriction.Cell.ext h₂⟩
  let W : HalfBraided (marked μ).monoidal :=
    ⟨h.lifts.central.obj y, h.lifts.central.halfBraiding y⟩
  obtain hj | hj := hg j <;> rw [hj]
  · exact Pseudofunctor.StrongTrans.commutes_id (θ := braidingAt _ W.obj ≫ braidingBack W)
      (θ' := 𝟙 _) (a := oddBraided μ h.isFusion.isLinear) (Restriction.iso (t y)).hom
  · obtain ⟨E, hE⟩ := (K.halfBraiding y).isEquivalence MD.tensorUnit.unit
    exact Restriction.Cell.ext ((h.isMarkOf y).squareComm_idNat
      (show Bicategory.IsEquivalence ((K.halfBraiding y).braid.app _) from
        hE ▸ ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩) (t y))

end FurtherProofs.EmergentFermions
