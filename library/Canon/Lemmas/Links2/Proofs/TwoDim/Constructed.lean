import Canon.Bordism.TwoDim.FrobeniusTheory
import Canon.Lemmas.Links2.Proofs.Bordism.Theory
import Canon.Lemmas.Links2.Proofs.TwoDim.StateSum

/-!
# The theory constructed from a commutative Frobenius algebra

The proofs say when isomorphisms of the spaces of a two-dimensional theory with the labelled tensors
of a commutative Frobenius algebra make it the theory constructed from this algebra: every bordism
acts by the operator of a Morse function. The official library has the state sum theory of the
algebra, which is determined up to isomorphism by its value on the circle. The two notions agree.

## Main results

* `Published2.Links.TwoDim.isConstructedFrom_iff`: the isomorphisms that make a theory the theory
  constructed from `C` are the isomorphisms with the official state sum theory of `C`.
* `Published2.Links.TwoDim.exists_isConstructedFrom_iff_hasCircleAlgebra`: a theory is constructed
  from `C` exactly if its value on the circle is `C`.
* `Published2.Links.TwoDim.exists_isConstructedFrom_iff`: a theory is constructed from `C` exactly
  if it is isomorphic to the official theory of `C`.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct
open scoped ModuleCat.MonModuleEquivalenceAlgebra
open Canon (Bord)
open Canon.TQFT (labelledTensor)
open BordismB (genusData stateSumFunctor stateSumTensorEquiv stateSumTQFT)
open BordismB.ClosedOrientedManifold (ofOther)

noncomputable section

universe u

namespace Published2.Links.TwoDim

open Bordism

attribute [local instance] commRingFrobenius coalgebraFrobenius frobeniusAlgebraFrobenius
  moduleFiniteFrobenius moduleProjectiveFrobenius

variable {k : Type u} [CommRing k] {F : Canon.TQFT k 1} {C : Canon.CommFrobeniusAlgebra k}
  {ψ : ∀ X, F.toFunctor.obj X ≃ₗ[k] labelledTensor k C.obj.X X.manifold.carrier}

/-- A theory constructed from `C` acts by the official state sums. -/
theorem map_eq_stateSumAction (h : Canon.TQFT.IsConstructedFrom F C ψ) {X Y : Bord 1} (f : X ⟶ Y)
    (a : F.toFunctor.obj X) :
    ψ Y (F.toFunctor.map f a) = stateSumAction C X Y f (ψ X a) := by
  obtain ⟨W, rfl⟩ := Bord.homMk_surjective f
  obtain ⟨g, U, hU, he⟩ := h.2 X Y W
  rw [he, (isLabelledAction_stateSumAction C).eq_of_isMorseOperator hU]

/-- A theory is constructed from `C` by isomorphisms with labelled tensors exactly if these respect
disjoint unions and carry the maps of the theory to the official state sums. -/
theorem isConstructedFrom_iff_stateSumAction : Canon.TQFT.IsConstructedFrom F C ψ ↔
    (∀ (X Y : Bord 1) (a : F.toFunctor.obj X) (b : F.toFunctor.obj Y),
      ψ (X ⊗ Y) (μ F.toFunctor X Y (a ⊗ₜ b)) =
        labelledTensor.sumEquiv k C.obj.X X.manifold.carrier Y.manifold.carrier (ψ X a ⊗ₜ ψ Y b)) ∧
    ∀ (X Y : Bord 1) (f : X ⟶ Y) (a : F.toFunctor.obj X),
      ψ Y (F.toFunctor.map f a) = stateSumAction C X Y f (ψ X a) := by
  refine ⟨fun h => ⟨h.1.1.tensor, fun X Y => map_eq_stateSumAction h⟩, fun ⟨h₁, h₂⟩ => ?_⟩
  refine ⟨⟨fun X Y Z φ hφ a b => ?_, fun X Y W f U hU a => ?_⟩, fun X Y W => ?_⟩
  · rw [h₂, (isLabelledAction_stateSumAction C).map_ofDiffeomorph, h₁]
  · rw [h₂, (isLabelledAction_stateSumAction C).eq_of_isMorseOperator hU]
  · obtain ⟨f, U, hU⟩ := exists_isMorseOperator C W
    exact ⟨f, U, hU, fun a => by
      rw [h₂, (isLabelledAction_stateSumAction C).eq_of_isMorseOperator hU]⟩

/-- The state sum of a class which the official category regards as a given one. -/
theorem stateSumHom_ofOfficialHom {M N : BordismB.ClosedOrientedManifold 1} (f : M ⟶ N) :
    stateSumHom C (ofOfficialHom f) = ((stateSumFunctor genusData k C.obj.X).map f).hom :=
  congrArg (fun f => ((stateSumFunctor genusData k C.obj.X).map f).hom)
    (officialHom_ofOfficialHom f)

/-- The identification of the two empty manifolds acts as the identity. -/
theorem stateSumHom_ε (x : ⨂[k] _ : ConnectedComponents (𝟙_ (Bord 1)).manifold.carrier, C.obj.X) :
    stateSumHom C (ε (ofOfficialFunctor 1)) x = x := by
  have h : officialHom (ε (ofOfficialFunctor 1)) =
      𝟙 (BordismB.ClosedOrientedManifold.empty 1) := map_ε_ofOfficialFunctor
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((congrArg (stateSumFunctor genusData k C.obj.X).map h).trans
      ((stateSumFunctor genusData k C.obj.X).map_id _))) x

/-- The identification of the two disjoint unions acts as the identity. -/
theorem stateSumHom_μ (M N : BordismB.ClosedOrientedManifold 1)
    (x : ⨂[k] _ : ConnectedComponents (M.carrier ⊕ N.carrier), C.obj.X) :
    stateSumHom C (μ (ofOfficialFunctor 1) M N) x = x := by
  have h : officialHom (μ (ofOfficialFunctor 1) M N) = BordismB.Hom.ofDiffeo
      (sumRefl M.toOther N.toOther).symm (preserves_sumRefl M.toOther N.toOther).diffeomorph_symm :=
    map_μ_ofOfficialFunctor M N
  refine (LinearMap.congr_fun
    ((congrArg (fun f => ((stateSumFunctor genusData k C.obj.X).map f).hom) h).trans
      (BordismB.stateSumMap_ofDiffeo genusData k C.obj.X _ _)) x).trans ?_
  exact reindex_eq_self (X := M.carrier ⊕ N.carrier) (sumRefl M.toOther N.toOther).symm.toHomeomorph
    (fun _ => rfl) x

variable (ψ) in
/-- The isomorphism of the official space of a closed manifold with the tensors over its components
that belongs to an isomorphism with the labelled tensors. -/
def toStateSum (M : BordismB.ClosedOrientedManifold 1) :
    (officialTheory F).obj M ≃ₗ[k] ⨂[k] _ : ConnectedComponents M.carrier, C.obj.X :=
  (ψ (Bord.mk M.toOther)).trans (labelledEquiv k C.obj.X M.toOther.carrier).symm

/-- The map of a morphism, read in the tensors over the components. -/
theorem symm_map_eq (h : Canon.TQFT.IsConstructedFrom F C ψ) {X Y : Bord 1} (f : X ⟶ Y)
    (a : F.toFunctor.obj X) :
    (labelledEquiv k C.obj.X Y.manifold.carrier).symm (ψ Y (F.toFunctor.map f a)) =
      stateSumHom C f ((labelledEquiv k C.obj.X X.manifold.carrier).symm (ψ X a)) := by
  rw [map_eq_stateSumAction h, LinearEquiv.symm_apply_eq]
  rfl

/-- The maps of the theory are the official state sums. -/
theorem toStateSum_map (h : Canon.TQFT.IsConstructedFrom F C ψ)
    {M N : BordismB.ClosedOrientedManifold 1} (f : M ⟶ N) (a : (officialTheory F).obj M) :
    toStateSum ψ N ((officialTheory F).map f a) =
      ((stateSumFunctor genusData k C.obj.X).map f).hom (toStateSum ψ M a) :=
  (symm_map_eq h (ofOfficialHom f) a).trans
    (LinearMap.congr_fun (stateSumHom_ofOfficialHom f) (toStateSum ψ M a))

/-- The unit of the theory is the unit of the state sum theory. -/
theorem toStateSum_ε (h : Canon.TQFT.IsConstructedFrom F C ψ) (r : k) :
    toStateSum ψ (𝟙_ (BordismB.ClosedOrientedManifold 1)) (ε (officialTheory F).toFunctor r) =
      BordismB.stateSumUnitEquiv k C.obj.X r := by
  refine (symm_map_eq h (ε (ofOfficialFunctor 1)) (ε F.toFunctor r)).trans
    ((stateSumHom_ε _).trans ?_)
  exact (congrArg (labelledEquiv k C.obj.X (Canon.ClosedOrientedManifold.empty 1).carrier).symm
    (h.1.1.unit r)).trans ((LinearEquiv.symm_apply_eq _).2 ((LinearEquiv.symm_apply_eq _).2
      ((emptyEquiv_eq C _).trans
        (LinearEquiv.symm_apply_apply (BordismB.stateSumUnitEquiv k C.obj.X) r)).symm))

/-- Disjoint unions go to tensor products as in the state sum theory. -/
theorem toStateSum_μ (h : Canon.TQFT.IsConstructedFrom F C ψ)
    (M N : BordismB.ClosedOrientedManifold 1) (a : (officialTheory F).obj M)
    (b : (officialTheory F).obj N) :
    toStateSum ψ (M ⊗ N) (μ (officialTheory F).toFunctor M N (a ⊗ₜ b)) =
      stateSumTensorEquiv k C.obj.X M N (toStateSum ψ M a ⊗ₜ toStateSum ψ N b) := by
  refine (symm_map_eq h (μ (ofOfficialFunctor 1) M N) (μ F.toFunctor _ _ (a ⊗ₜ b))).trans
    ((stateSumHom_μ M N _).trans ?_)
  exact (congrArg (labelledEquiv k C.obj.X (M.carrier ⊕ N.carrier)).symm
    (h.1.1.tensor (Bord.mk M.toOther) (Bord.mk N.toOther) a b)).trans
      ((LinearEquiv.symm_apply_eq _).2 ((congrArg₂ (fun x y => labelledTensor.sumEquiv k C.obj.X
        M.carrier N.carrier (x ⊗ₜ y)) (LinearEquiv.apply_symm_apply _ _).symm
          (LinearEquiv.apply_symm_apply _ _).symm).trans
            (sumEquiv_eq C (Bord.mk M.toOther) (Bord.mk N.toOther) _ _)))

/-- **A theory constructed from `C`** is the official state sum theory of `C`. -/
def isoStateSum (h : Canon.TQFT.IsConstructedFrom F C ψ) :
    officialTheory F ≅ stateSumTQFT genusData k C.obj.X :=
  InducedCategory.isoMk (LaxMonoidalFunctor.isoOfComponents (fun M => (toStateSum ψ M).toModuleIso)
    (fun f => ModuleCat.hom_ext (LinearMap.ext fun a => toStateSum_map h f a))
    (ModuleCat.hom_ext (LinearMap.ext fun r => toStateSum_ε h r))
    fun M N => ModuleCat.hom_ext (TensorProduct.ext' fun a b => toStateSum_μ h M N a b))

/-- The isomorphism at one closed manifold of an isomorphism of theories. -/
def isoAt {Z Z' : BordismB.TQFT 1 (ModuleCat.{u} k)} (i : Z ≅ Z')
    (M : BordismB.ClosedOrientedManifold 1) : Z.obj M ≃ₗ[k] Z'.obj M :=
  .ofLinearMap (i.hom.hom.hom.app M).hom (i.inv.hom.hom.app M).hom
    (congrArg (fun f : Z' ⟶ Z' => (f.hom.hom.app M).hom) i.inv_hom_id)
    (congrArg (fun f : Z ⟶ Z => (f.hom.hom.app M).hom) i.hom_inv_id)

/-- The isomorphisms with labelled tensors that belong to an isomorphism with the state sum
theory. -/
def ofIsoStateSum (i : officialTheory F ≅ stateSumTQFT genusData k C.obj.X) (X : Bord 1) :
    F.toFunctor.obj X ≃ₗ[k] labelledTensor k C.obj.X X.manifold.carrier :=
  (isoAt i (ofOther X.manifold)).trans (labelledEquiv k C.obj.X X.manifold.carrier)

/-- An isomorphism of theories respects the map of a morphism of the proofs. -/
theorem isoAt_map (i : officialTheory F ≅ stateSumTQFT genusData k C.obj.X) {X Y : Bord 1}
    (f : X ⟶ Y) (a : F.toFunctor.obj X) :
    isoAt i (ofOther Y.manifold) (F.toFunctor.map f a) =
      stateSumHom C f (isoAt i (ofOther X.manifold) a) := by
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (i.hom.hom.hom.naturality (officialHom f))) a
  refine Eq.trans ?_ h
  exact congrArg (fun g => isoAt i (ofOther Y.manifold) (F.toFunctor.map g a))
    (ofOfficialHom_officialHom f).symm

/-- An isomorphism of theories respects disjoint unions. -/
theorem isoAt_μ (i : officialTheory F ≅ stateSumTQFT genusData k C.obj.X) (X Y : Bord 1)
    (a : F.toFunctor.obj X) (b : F.toFunctor.obj Y) :
    isoAt i (ofOther (X ⊗ Y).manifold) (μ F.toFunctor X Y (a ⊗ₜ b)) =
      stateSumTensorEquiv k C.obj.X (ofOther X.manifold) (ofOther Y.manifold)
        (isoAt i (ofOther X.manifold) a ⊗ₜ isoAt i (ofOther Y.manifold) b) := by
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (i.hom.hom.isMonoidal.tensor (ofOther X.manifold) (ofOther Y.manifold))) (a ⊗ₜ b)
  refine Eq.trans ?_ h
  have h' := isoAt_map i (μ (ofOfficialFunctor 1) (ofOther X.manifold) (ofOther Y.manifold))
    (μ F.toFunctor X Y (a ⊗ₜ b))
  exact (h'.trans (stateSumHom_μ _ _ _)).symm

/-- **The official state sum theory of `C`** is constructed from `C`, and so is every theory
isomorphic to it. -/
theorem isConstructedFrom_ofIsoStateSum
    (i : officialTheory F ≅ stateSumTQFT genusData k C.obj.X) :
    Canon.TQFT.IsConstructedFrom F C (ofIsoStateSum i) := by
  refine isConstructedFrom_iff_stateSumAction.2 ⟨fun X Y a b => ?_, fun X Y f a => ?_⟩
  · exact (congrArg (labelledEquiv k C.obj.X (X ⊗ Y).manifold.carrier) (isoAt_μ i X Y a b)).trans
      (sumEquiv_eq C X Y _ _).symm
  · exact (congrArg (labelledEquiv k C.obj.X Y.manifold.carrier) (isoAt_map i f a)).trans
      (stateSumAction_labelledEquiv C f _).symm

/-- **The theory constructed from a commutative Frobenius algebra `C`.** The isomorphisms `ψ` of the
spaces of a theory with the labelled tensors of `C` make it the theory constructed from `C`, by
decomposing bordisms, exactly if they come from an isomorphism with the official state sum
theory. -/
theorem isConstructedFrom_iff : Canon.TQFT.IsConstructedFrom F C ψ ↔
    ∃ i : officialTheory F ≅ stateSumTQFT genusData k C.obj.X, ofIsoStateSum i = ψ := by
  refine ⟨fun h => ⟨isoStateSum h, funext fun X => LinearEquiv.ext fun a => ?_⟩, ?_⟩
  · exact LinearEquiv.apply_symm_apply (labelledEquiv k C.obj.X X.manifold.carrier) (ψ X a)
  · rintro ⟨i, rfl⟩
    exact isConstructedFrom_ofIsoStateSum i

variable (F C) in
/-- A theory is constructed from a commutative Frobenius algebra `C` exactly if its official value
on the circle is `C`, with the multiplication, the unit and the counit. -/
theorem exists_isConstructedFrom_iff_hasCircleAlgebra : (∃ ψ, Canon.TQFT.IsConstructedFrom F C ψ) ↔
    (officialTheory F).HasCircleAlgebra C.obj.X (Coalgebra.counit : C.obj.X →ₗ[k] k) := by
  obtain ⟨φ, hφ⟩ := BordismB.exists_isHom_stateSumTQFT genusData k C.obj.X
  have h₁ : ∀ x y, φ ((stateSumTQFT genusData k C.obj.X).circleMul (x ⊗ₜ y)) = φ x * φ y :=
    fun x y => LinearMap.congr_fun hφ.map_mul (x ⊗ₜ y)
  have h₂ : φ ((stateSumTQFT genusData k C.obj.X).circleUnit 1) = 1 :=
    (LinearMap.congr_fun hφ.map_unit 1).trans (map_one (algebraMap k C.obj.X))
  have h₃ : ∀ x, (stateSumTQFT genusData k C.obj.X).circleCounit x = Coalgebra.counit (φ x) :=
    fun x => (LinearMap.congr_fun hφ.map_counit x).symm
  constructor
  · rintro ⟨ψ, h⟩
    exact BordismB.TQFT.exists_linearEquiv_algebra_of_iso (isoStateSum h) φ h₁ h₂ h₃
  · rintro ⟨φ', h₁', h₂', h₃'⟩
    obtain ⟨i⟩ := BordismB.TQFT.nonempty_iso_of_linearEquiv_algebra φ' h₁' h₂' h₃' φ h₁ h₂ h₃
    exact ⟨_, isConstructedFrom_ofIsoStateSum i⟩

variable (F C) in
/-- A theory is constructed from a commutative Frobenius algebra `C` exactly if it is the official
theory of `C`, up to isomorphism of theories. -/
theorem exists_isConstructedFrom_iff : (∃ ψ, Canon.TQFT.IsConstructedFrom F C ψ) ↔
    Nonempty (officialTheory F ≅ BordismB.TQFT.ofFrobenius k C.obj.X Coalgebra.counit
      FrobeniusAlgebra.bijective_mul_compr₂_counit) := by
  obtain ⟨φ, h₁, h₂, h₃⟩ := Classical.choose_spec (BordismB.TQFT.exists_hasCircleAlgebra k C.obj.X
    Coalgebra.counit FrobeniusAlgebra.bijective_mul_compr₂_counit)
  rw [exists_isConstructedFrom_iff_hasCircleAlgebra]
  constructor
  · rintro ⟨φ', h₁', h₂', h₃'⟩
    exact BordismB.TQFT.nonempty_iso_of_linearEquiv_algebra φ' h₁' h₂' h₃' φ h₁ h₂ h₃
  · rintro ⟨i⟩
    exact BordismB.TQFT.exists_linearEquiv_algebra_of_iso i φ h₁ h₂ h₃

end Published2.Links.TwoDim
