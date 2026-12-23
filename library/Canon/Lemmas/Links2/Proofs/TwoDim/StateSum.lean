import Canon.Lemmas.Bordism.Genus
import Canon.Lemmas.Links2.Proofs.TwoDim.FrobeniusInstances
import Canon.Lemmas.Links2.Proofs.TwoDim.Hom
import Canon.Lemmas.Links2.Proofs.TwoDim.LabelledAction
import Canon.Lemmas.Links2.Proofs.TwoDim.LabelledTensor

/-!
# The state sum of a bordism is its Morse operator

The official theory of a commutative Frobenius algebra sends a bordism to a state sum, which sees
only the components of the bordism, their boundary circles and their genera. The proofs cut a
bordism with a Morse function and compose the structure maps of the algebra. Both give the same map:
the state sums respect composites, diffeomorphisms and disjoint unions, and they are the structure
maps on the pairs of pants and on the discs.

## Main results

* `Published2.Links.TwoDim.stateSumAction`: the state sum of a bordism of the proofs, as a map of
  labelled tensors.
* `Published2.Links.TwoDim.isLabelledAction_stateSumAction`: it is the action of bordisms that the
  structure maps of the algebra prescribe.
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff TensorProduct MonObj ComonObj
open scoped ModuleCat.MonModuleEquivalenceAlgebra
open Canon (Bord)
open Canon.TQFT (labelledTensor)
open BordismB (genusData stateSumMap stateSumFunctor stateSumTensorEquiv)
open BordismB.ClosedOrientedManifold (ofOther)

noncomputable section

universe u

namespace Published2.Links.TwoDim

open Bordism

attribute [local instance] commRingFrobenius coalgebraFrobenius frobeniusAlgebraFrobenius
  moduleFiniteFrobenius moduleProjectiveFrobenius

variable {k : Type u} [CommRing k] (C : Canon.CommFrobeniusAlgebra k)

/-- The official state sum of a bordism of the proofs. -/
def stateSumHom {A B : Bord 1} (f : A ⟶ B) :
    (⨂[k] _ : ConnectedComponents A.manifold.carrier, C.obj.X) →ₗ[k]
      ⨂[k] _ : ConnectedComponents B.manifold.carrier, C.obj.X :=
  ((stateSumFunctor genusData k C.obj.X).map (officialHom f)).hom

/-- The official state sum of a bordism, as a map of labelled tensors. -/
def stateSumAction (A B : Bord 1) (f : A ⟶ B) : labelledTensor k C.obj.X A.manifold.carrier →ₗ[k]
    labelledTensor k C.obj.X B.manifold.carrier :=
  (labelledEquiv k C.obj.X B.manifold.carrier).toLinearMap ∘ₗ stateSumHom C f ∘ₗ
    (labelledEquiv k C.obj.X A.manifold.carrier).symm.toLinearMap

/-- The action on the labelled tensor of a tensor. -/
theorem stateSumAction_labelledEquiv {A B : Bord 1} (f : A ⟶ B)
    (x : ⨂[k] _ : ConnectedComponents A.manifold.carrier, C.obj.X) :
    stateSumAction C A B f (labelledEquiv k C.obj.X A.manifold.carrier x) =
      labelledEquiv k C.obj.X B.manifold.carrier (stateSumHom C f x) := by
  simp [stateSumAction]

/-- The state sum of a composite is the composite of the state sums. -/
theorem stateSumHom_comp {A B D : Bord 1} (f : A ⟶ B) (g : B ⟶ D) :
    stateSumHom C (f ≫ g) = stateSumHom C g ∘ₗ stateSumHom C f :=
  congrArg ModuleCat.Hom.hom ((congrArg (stateSumFunctor genusData k C.obj.X).map
    (officialHom_comp f g)).trans ((stateSumFunctor genusData k C.obj.X).map_comp _ _))

/-- The identity acts as the identity. -/
theorem stateSumHom_id (A : Bord 1) : stateSumHom C (𝟙 A) = LinearMap.id :=
  congrArg ModuleCat.Hom.hom ((congrArg (stateSumFunctor genusData k C.obj.X).map
    (officialHom_id A)).trans ((stateSumFunctor genusData k C.obj.X).map_id _))

/-- A diffeomorphism acts through its bijection of the components. -/
theorem stateSumHom_ofDiffeomorph {A B : Bord 1}
    (σ : A.manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ B.manifold.carrier)
    (hσ : Canon.IsOrientationPreserving A.manifold.orientation B.manifold.orientation σ) :
    stateSumHom C (Bord.ofDiffeomorph σ hσ) = (PiTensorProduct.reindex k
      (fun _ => (C.obj.X : Type u)) σ.toHomeomorph.connectedComponentsEquiv).toLinearMap :=
  (congrArg (fun f => ((stateSumFunctor genusData k C.obj.X).map f).hom)
    (officialHom_ofDiffeomorph σ hσ)).trans (BordismB.stateSumMap_ofDiffeo genusData k C.obj.X _ _)

/-- A diffeomorphism acts in the official state sum through its bijection of the components. -/
theorem map_ofDiffeo_eq {M N : BordismB.ClosedOrientedManifold 1}
    (σ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier) (hσ : M.orientation.Preserves N.orientation σ)
    (e : ConnectedComponents M.carrier ≃ ConnectedComponents N.carrier)
    (he : ∀ x, e (ConnectedComponents.mk x) = ConnectedComponents.mk (σ x)) :
    ((stateSumFunctor genusData k C.obj.X).map (BordismB.Hom.ofDiffeo σ hσ)).hom =
      (PiTensorProduct.reindex k (fun _ => (C.obj.X : Type u)) e).toLinearMap := by
  obtain rfl : e = σ.toHomeomorph.connectedComponentsEquiv := Equiv.ext fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact he x
  exact BordismB.stateSumMap_ofDiffeo genusData k C.obj.X σ hσ

/-- The state sum of a disjoint union is the tensor product of the state sums. -/
theorem stateSumHom_sumHom {X Y X' Y' : Bord 1} (f : X ⟶ Y) (g : X' ⟶ Y')
    (x : ⨂[k] _ : ConnectedComponents X.manifold.carrier, C.obj.X)
    (y : ⨂[k] _ : ConnectedComponents X'.manifold.carrier, C.obj.X) :
    stateSumHom C (Bord.sumHom f g)
        (stateSumTensorEquiv k C.obj.X (ofOther X.manifold) (ofOther X'.manifold) (x ⊗ₜ y)) =
      stateSumTensorEquiv k C.obj.X (ofOther Y.manifold) (ofOther Y'.manifold)
        (stateSumHom C f x ⊗ₜ stateSumHom C g y) := by
  let F := stateSumFunctor genusData k C.obj.X
  have hid : ∀ (M M' : Bord 1) z, (F.map (BordismB.Hom.ofDiffeo (sumRefl M.manifold M'.manifold)
      (preserves_sumRefl M.manifold M'.manifold))).hom z = z := fun M M' z => by
    refine (LinearMap.congr_fun (map_ofDiffeo_eq C (sumRefl M.manifold M'.manifold)
      (preserves_sumRefl _ _) (Equiv.refl _) fun _ => rfl) z).trans ?_
    exact LinearEquiv.congr_fun (PiTensorProduct.reindex_refl (R := k)
      (s := fun _ : ConnectedComponents (M.manifold.carrier ⊕ M'.manifold.carrier) =>
        (C.obj.X : Type u))) z
  have h : F.map ((officialHom f).tensor (officialHom g)) ≫
      F.map (BordismB.Hom.ofDiffeo (sumRefl Y.manifold Y'.manifold) (preserves_sumRefl _ _)) =
      F.map (BordismB.Hom.ofDiffeo (sumRefl X.manifold X'.manifold) (preserves_sumRefl _ _)) ≫
        F.map (officialHom (Bord.sumHom f g)) := by
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg F.map (officialHom_sumHom f g)
  have h' := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h)
    (stateSumTensorEquiv k C.obj.X (ofOther X.manifold) (ofOther X'.manifold) (x ⊗ₜ y))
  obtain ⟨W, rfl⟩ := Bord.homMk_surjective f
  obtain ⟨W', rfl⟩ := Bord.homMk_surjective g
  have h₁ := LinearMap.congr_fun (BordismB.stateSumMap_sum genusData k C.obj.X (official W)
    (official W')) (x ⊗ₜ y)
  exact ((congrArg (stateSumHom C (Bord.sumHom (Bord.homMk W) (Bord.homMk W')))
    (hid X X' _)).symm.trans (h'.symm.trans (hid Y Y' _))).trans h₁

/-- A bordism of the proofs which is an official bordism with renamed ends has the same state
sum. -/
theorem stateSumHom_eq {A B : Bord 1} {M N : BordismB.ClosedOrientedManifold 1} (φ : A ⟶ B)
    (W : BordismB M N) {f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (ofOther A.manifold).carrier}
    (hf : M.orientation.Preserves (ofOther A.manifold).orientation f)
    {g : N.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (ofOther B.manifold).carrier}
    (hg : N.orientation.Preserves (ofOther B.manifold).orientation g)
    (h : (BordismB.ClosedOrientedManifold.isoOfDiffeo f hf).hom ≫ (toOfficial 1).map φ =
      BordismB.Hom.mk W ≫ (BordismB.ClosedOrientedManifold.isoOfDiffeo g hg).hom)
    (x : ⨂[k] _ : ConnectedComponents M.carrier, C.obj.X) :
    stateSumHom C φ (PiTensorProduct.reindex k (fun _ => (C.obj.X : Type u))
        f.toHomeomorph.connectedComponentsEquiv x) =
      PiTensorProduct.reindex k (fun _ => (C.obj.X : Type u))
        g.toHomeomorph.connectedComponentsEquiv (stateSumMap genusData k C.obj.X W x) := by
  let F := stateSumFunctor genusData k C.obj.X
  have h' := (F.map_comp _ _).symm.trans ((congrArg F.map h).trans (F.map_comp _ _))
  have h₁ := LinearMap.congr_fun (BordismB.stateSumMap_ofDiffeo genusData k C.obj.X f hf) x
  have h₂ := LinearMap.congr_fun (BordismB.stateSumMap_ofDiffeo genusData k C.obj.X g hg)
    (stateSumMap genusData k C.obj.X W x)
  exact (congrArg (stateSumHom C φ) h₁).symm.trans
    ((LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h') x).trans h₂)

/-- A homeomorphism which fixes the points does not change the tensors over the components. -/
theorem reindex_eq_self {V X : Type*} [AddCommGroup V] [Module k V] [TopologicalSpace X]
    (d : X ≃ₜ X) (hd : ∀ x, d x = x) (x : ⨂[k] _ : ConnectedComponents X, V) :
    PiTensorProduct.reindex k (fun _ => V) d.connectedComponentsEquiv x = x := by
  have h : d.connectedComponentsEquiv = Equiv.refl _ := Equiv.ext fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact congrArg ConnectedComponents.mk (hd x)
  rw [h, PiTensorProduct.reindex_refl]
  rfl

/-- The pair of pants of the proofs from two circles to one has the official state sum. -/
theorem stateSumHom_pantsMulHom (x : ⨂[k] _ : ConnectedComponents (Circle ⊕ Circle), C.obj.X) :
    stateSumHom C Canon.TQFT.pantsMulHom x = stateSumMap genusData k C.obj.X BordismB.pants x :=
  (congrArg (stateSumHom C Canon.TQFT.pantsMulHom)
    (reindex_eq_self (X := Circle ⊕ Circle) circlesRefl.toHomeomorph (fun _ => rfl) x)).symm.trans
  ((stateSumHom_eq C Canon.TQFT.pantsMulHom BordismB.pants preserves_circlesRefl
    preserves_circleRefl ((congrArg (· ≫ (toOfficial 1).map Canon.TQFT.pantsMulHom)
      circleIso_tensor_comp_μ).symm.trans
        ((Category.assoc _ _ _).trans circleIso_comp_map_pantsMulHom)) x).trans
    (reindex_eq_self (X := Circle) circleRefl.toHomeomorph (fun _ => rfl) _))

/-- The pair of pants of the proofs from one circle to two has the official state sum. -/
theorem stateSumHom_pantsComulHom (x : ⨂[k] _ : ConnectedComponents Circle, C.obj.X) :
    stateSumHom C Canon.TQFT.pantsComulHom x =
      stateSumMap genusData k C.obj.X BordismB.copants x :=
  (congrArg (stateSumHom C Canon.TQFT.pantsComulHom)
    (reindex_eq_self (X := Circle) circleRefl.toHomeomorph (fun _ => rfl) x)).symm.trans
  ((stateSumHom_eq C Canon.TQFT.pantsComulHom BordismB.copants preserves_circleRefl
    preserves_circlesRefl (circleIso_comp_map_pantsComulHom.trans
      (congrArg (BordismB.Hom.mk BordismB.copants ≫ ·) circleIso_tensor_comp_μ)) x).trans
    (reindex_eq_self (X := Circle ⊕ Circle) circlesRefl.toHomeomorph (fun _ => rfl) _))

/-- The disc of the proofs out of the circle has the official state sum. -/
theorem stateSumHom_discToHom (x : ⨂[k] _ : ConnectedComponents Circle, C.obj.X) :
    stateSumHom C Canon.TQFT.discToHom x = stateSumMap genusData k C.obj.X BordismB.cap x :=
  (congrArg (stateSumHom C Canon.TQFT.discToHom)
    (reindex_eq_self (X := Circle) circleRefl.toHomeomorph (fun _ => rfl) x)).symm.trans
  ((stateSumHom_eq C Canon.TQFT.discToHom BordismB.cap preserves_circleRefl
    preserves_emptyRefl circleIso_comp_map_discToHom x).trans
    (reindex_eq_self (X := (BordismB.ClosedOrientedManifold.empty 1).carrier)
      emptyRefl.toHomeomorph (fun _ => rfl) _))

/-- The disc of the proofs into the circle has the official state sum. -/
theorem stateSumHom_discFromHom (x : ⨂[k] _ : ConnectedComponents
    (BordismB.ClosedOrientedManifold.empty 1).carrier, C.obj.X) :
    stateSumHom C Canon.TQFT.discFromHom x = stateSumMap genusData k C.obj.X BordismB.disc x :=
  (congrArg (stateSumHom C Canon.TQFT.discFromHom)
    (reindex_eq_self (X := (BordismB.ClosedOrientedManifold.empty 1).carrier)
      emptyRefl.toHomeomorph (fun _ => rfl) x)).symm.trans
  ((stateSumHom_eq C Canon.TQFT.discFromHom BordismB.disc preserves_emptyRefl
    preserves_circleRefl ε_comp_map_discFromHom x).trans
    (reindex_eq_self (X := Circle) circleRefl.toHomeomorph (fun _ => rfl) _))

/-- Juxtaposition of labelled tensors, read over the components. -/
theorem sumEquiv_eq (X Y : Bord 1) (x : ⨂[k] _ : ConnectedComponents X.manifold.carrier, C.obj.X)
    (y : ⨂[k] _ : ConnectedComponents Y.manifold.carrier, C.obj.X) :
    labelledTensor.sumEquiv k C.obj.X X.manifold.carrier Y.manifold.carrier
        (labelledEquiv k C.obj.X X.manifold.carrier x ⊗ₜ
          labelledEquiv k C.obj.X Y.manifold.carrier y) =
      labelledEquiv k C.obj.X (X ⊗ Y).manifold.carrier
        (stateSumTensorEquiv k C.obj.X (ofOther X.manifold) (ofOther Y.manifold) (x ⊗ₜ y)) :=
  sumEquiv_labelledEquiv x y

/-- Juxtaposition of labelled tensors, read over the components, for sums of pure tensors. -/
theorem sumEquiv_map (X Y : Bord 1) (z : (⨂[k] _ : ConnectedComponents X.manifold.carrier, C.obj.X)
      ⊗[k] (⨂[k] _ : ConnectedComponents Y.manifold.carrier, C.obj.X)) :
    labelledTensor.sumEquiv k C.obj.X X.manifold.carrier Y.manifold.carrier (TensorProduct.map
        (labelledEquiv k C.obj.X X.manifold.carrier).toLinearMap
        (labelledEquiv k C.obj.X Y.manifold.carrier).toLinearMap z) =
      labelledEquiv k C.obj.X (X ⊗ Y).manifold.carrier
        (stateSumTensorEquiv k C.obj.X (ofOther X.manifold) (ofOther Y.manifold) z) := by
  exact sumEquiv_map_labelledEquiv z

/-- The labelled tensors of the circle are the algebra. -/
theorem connectedEquiv_eq (x : ⨂[k] _ : ConnectedComponents Circle, C.obj.X) :
    labelledTensor.connectedEquiv k C.obj.X Circle (labelledEquiv k C.obj.X Circle x) =
      BordismB.stateSumCircleEquiv k C.obj.X x :=
  connectedEquiv_labelledEquiv x _

/-- The labelled tensors of the empty manifold are the scalars. -/
theorem emptyEquiv_eq
    (x : ⨂[k] _ : ConnectedComponents (Canon.ClosedOrientedManifold.empty 1).carrier, C.obj.X) :
    labelledTensor.emptyEquiv k C.obj.X (Canon.ClosedOrientedManifold.empty 1).carrier
        (labelledEquiv k C.obj.X (Canon.ClosedOrientedManifold.empty 1).carrier x) =
      (BordismB.stateSumUnitEquiv k C.obj.X).symm x :=
  have : IsEmpty (ConnectedComponents (Canon.ClosedOrientedManifold.empty 1).carrier) :=
    BordismB.isEmpty_connectedComponents_empty
  emptyEquiv_labelledEquiv x

/-- The official state sums act on the labelled tensors of a commutative Frobenius algebra as its
structure maps prescribe. -/
theorem isLabelledAction_stateSumAction : IsLabelledAction C (stateSumAction C) where
  map_comp f g := LinearMap.ext fun v => by
    obtain ⟨x, rfl⟩ := (labelledEquiv k C.obj.X _).surjective v
    rw [LinearMap.comp_apply]
    simp only [stateSumAction_labelledEquiv, stateSumHom_comp, LinearMap.comp_apply]
  map_ofDiffeomorph σ hσ := LinearMap.ext fun v => by
    obtain ⟨x, rfl⟩ := (labelledEquiv k C.obj.X _).surjective v
    rw [stateSumAction_labelledEquiv, stateSumHom_ofDiffeomorph, mapHomeomorph_labelledEquiv]
    rfl
  map_whiskerLeft R A B f x a := by
    obtain ⟨x, rfl⟩ := (labelledEquiv k C.obj.X _).surjective x
    obtain ⟨a, rfl⟩ := (labelledEquiv k C.obj.X _).surjective a
    have h := stateSumHom_sumHom C (𝟙 R) f x a
    rw [stateSumHom_id, LinearMap.id_apply] at h
    rw [stateSumAction_labelledEquiv]
    exact (congrArg (stateSumAction C (R ⊗ A) (R ⊗ B) (R ◁ f)) (sumEquiv_eq C R A x a)).trans
      ((stateSumAction_labelledEquiv C (R ◁ f) _).trans
        ((congrArg (labelledEquiv k C.obj.X (R ⊗ B).manifold.carrier) h).trans
          (sumEquiv_eq C R B x (stateSumHom C f a)).symm))
  map_pantsMul x y := by
    obtain ⟨x, rfl⟩ := (labelledEquiv k C.obj.X _).surjective x
    obtain ⟨y, rfl⟩ := (labelledEquiv k C.obj.X _).surjective y
    have h := LinearMap.congr_fun (BordismB.stateSumCircleEquiv_comp_stateSumMap_pants genusData k
      C.obj.X) (x ⊗ₜ y)
    rw [connectedEquiv_eq, connectedEquiv_eq]
    refine Eq.trans ?_ h
    refine (congrArg (labelledTensor.connectedEquiv k C.obj.X Circle) ((congrArg (stateSumAction C
      (Canon.Bord.circle ⊗ Canon.Bord.circle) Canon.Bord.circle Canon.TQFT.pantsMulHom)
        (sumEquiv_eq C Canon.Bord.circle Canon.Bord.circle x y)).trans
          ((stateSumAction_labelledEquiv C Canon.TQFT.pantsMulHom _).trans
            (congrArg (labelledEquiv k C.obj.X Circle) (stateSumHom_pantsMulHom C _))))).trans ?_
    exact connectedEquiv_eq C _
  map_pantsComul x := by
    obtain ⟨x, rfl⟩ := (labelledEquiv k C.obj.X _).surjective x
    let z := (stateSumTensorEquiv k C.obj.X BordismB.circle BordismB.circle).symm
      (stateSumMap genusData k C.obj.X BordismB.copants x)
    have h : Δ[C.obj.X].hom (BordismB.stateSumCircleEquiv k C.obj.X x) =
        TensorProduct.map (BordismB.stateSumCircleEquiv k C.obj.X).toLinearMap
          (BordismB.stateSumCircleEquiv k C.obj.X).toLinearMap z :=
      LinearMap.congr_fun (BordismB.comul_comp_stateSumCircleEquiv genusData k C.obj.X) x
    have hc : (labelledTensor.connectedEquiv k C.obj.X Circle).symm.toLinearMap ∘ₗ
        (BordismB.stateSumCircleEquiv k C.obj.X).toLinearMap =
          (labelledEquiv k C.obj.X Circle).toLinearMap := LinearMap.ext fun y =>
      (LinearEquiv.symm_apply_eq _).2 (connectedEquiv_eq C y).symm
    rw [connectedEquiv_eq, h, ← LinearMap.comp_apply, ← TensorProduct.map_comp, hc]
    exact (stateSumAction_labelledEquiv C Canon.TQFT.pantsComulHom x).trans
      ((congrArg (labelledEquiv k C.obj.X (Circle ⊕ Circle)) ((stateSumHom_pantsComulHom C x).trans
        (LinearEquiv.apply_symm_apply
          (stateSumTensorEquiv k C.obj.X BordismB.circle BordismB.circle) _).symm)).trans
            (sumEquiv_map C Canon.Bord.circle Canon.Bord.circle z).symm)
  map_discFrom x := by
    obtain ⟨x, rfl⟩ := (labelledEquiv k C.obj.X _).surjective x
    obtain ⟨r, rfl⟩ := (BordismB.stateSumUnitEquiv k C.obj.X).surjective x
    refine Eq.trans ?_ ((LinearMap.congr_fun
      (BordismB.stateSumCircleEquiv_comp_stateSumMap_disc genusData k C.obj.X) r).trans
        (congrArg η[C.obj.X].hom ((emptyEquiv_eq C _).trans
          (LinearEquiv.symm_apply_apply (BordismB.stateSumUnitEquiv k C.obj.X) r)).symm))
    refine (congrArg (labelledTensor.connectedEquiv k C.obj.X Circle)
      ((stateSumAction_labelledEquiv C Canon.TQFT.discFromHom _).trans
        (congrArg (labelledEquiv k C.obj.X Circle) (stateSumHom_discFromHom C _)))).trans ?_
    exact connectedEquiv_eq C _
  map_discTo x := by
    obtain ⟨x, rfl⟩ := (labelledEquiv k C.obj.X _).surjective x
    rw [connectedEquiv_eq]
    refine Eq.trans ?_ (LinearMap.congr_fun
      (BordismB.counit_comp_stateSumCircleEquiv genusData k C.obj.X) x).symm
    refine (congrArg (labelledTensor.emptyEquiv k C.obj.X
      (Canon.ClosedOrientedManifold.empty 1).carrier)
        ((stateSumAction_labelledEquiv C Canon.TQFT.discToHom x).trans (congrArg
          (labelledEquiv k C.obj.X (Canon.ClosedOrientedManifold.empty 1).carrier)
            (stateSumHom_discToHom C x)))).trans ?_
    exact emptyEquiv_eq C _

end Published2.Links.TwoDim
