import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.Legs

/-!
# The cones of equivariant families

Let `D` be an equivariant family over a free model of the fibre functors of `E`. The coherent
sections of `D` over the orbits of the parity, the family of coherent sections over the positive
slices, and the base changes of the one to the members of the other are a cone. It is functorial
in `D`.

## Main definitions

* `orbitSectionsMap hD hD' α`: the morphism of coherent sections over the orbits;
* `coneFunctor s`: the functor to cones.

## Main results

* `isWeakEquivalence_of_orbitValue`: a strict functor over `E` to coherent sections is a weak
  equivalence if its values are base changes.
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

open CoherentSections PositiveSlice

variable {k : Type u} [Field k] {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E] {P : FreeModel k E}
  {D D' D'' : P.Obj ⥤ SuperMultifusion k}
    (hD : ∀ p, D.map (P.parity.app p) = SuperMultifusion.parityAction.app (D.obj p))
    (hD' : ∀ p, D'.map (P.parity.app p) = SuperMultifusion.parityAction.app (D'.obj p))
    (hD'' : ∀ p, D''.map (P.parity.app p) = SuperMultifusion.parityAction.app (D''.obj p))

/-- The restrictions of a morphism of families. -/
theorem restrictFamily_naturality (α : D ⟶ D') {p q : P.Obj} (u : p ⟶ q) :
    (restrictFamily P D).map u ≫ (restrictOver (P.fiber.obj q).functor).map (α.app q).1 =
      (restrictOver (P.fiber.obj p).functor).map (α.app p).1 ≫ (restrictFamily P D').map u := by
  let R := restrictOver (k := k) (ι := Fin 1) (P.fiber.obj p).functor
  have h₁ := (restrictAlong.map (P.fiber.map u)).naturality (α.app q).1
  have h₂ := (R.map_comp (D.map u).1 (α.app q).1).symm.trans
    ((congrArg (fun Φ => R.map (Subtype.val Φ)) (α.naturality u)).trans
      (R.map_comp (α.app p).1 (D'.map u).1))
  refine (Category.assoc _ _ _).trans ((congrArg (R.map (D.map u).1 ≫ ·) h₁.symm).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans (Category.assoc _ _ _))

/-- The morphism of families over the orbits. -/
def orbitHom (α : D ⟶ D') : orbitFamily P D hD ⟶ orbitFamily P D' hD' where
  app p := (restrictOver (P.fiber.obj p.as).functor).map (α.app p.as).1
  naturality p q u := by
    obtain ⟨u, rfl⟩ := (Orbits.proj P.parity).map_surjective (X := p.as) (Y := q.as) u
    exact restrictFamily_naturality α u

variable [Finite (ConnectedComponents (Orbits P.parity))]

/-- Coherent sections over the orbits are functorial in the family. -/
def orbitSectionsMap (α : D ⟶ D') : orbitSections P D hD ⟶ orbitSections P D' hD' :=
  overMap (F := orbitFamily P D hD) (G := orbitFamily P D' hD') (faithful_orbitFamily P D hD)
    (faithful_orbitFamily P D' hD') (𝟭 _) (orbitHom hD hD' α)

theorem orbitSectionsMap_value (α : D ⟶ D') (p : P.Obj) :
    orbitSectionsMap hD hD' α ≫ orbitValue P D' hD' p =
      orbitValue P D hD p ≫ restrictHom (P.fiber.obj p).functor (α.app p).1 :=
  overMap_value (F := orbitFamily P D hD) (G := orbitFamily P D' hD') (faithful_orbitFamily P D hD)
    (faithful_orbitFamily P D' hD') (𝟭 _) (orbitHom hD hD' α) ((Orbits.proj P.parity).obj p)

theorem orbitSectionsMap_id : orbitSectionsMap hD hD (𝟙 D) = 𝟙 (orbitSections P D hD) := by
  refine Eq.trans ?_ (overMap_id (F := orbitFamily P D hD) (faithful_orbitFamily P D hD))
  refine congrArg (overMap (F := orbitFamily P D hD) (G := orbitFamily P D hD)
    (faithful_orbitFamily P D hD) (faithful_orbitFamily P D hD) (𝟭 _)) ?_
  exact NatTrans.ext (funext fun p => (restrictOver (P.fiber.obj p.as).functor).map_id _)

theorem orbitSectionsMap_comp (α : D ⟶ D') (β : D' ⟶ D'') : orbitSectionsMap hD hD'' (α ≫ β) =
    orbitSectionsMap hD hD' α ≫ orbitSectionsMap hD' hD'' β := by
  refine Eq.trans ?_ (overMap_comp (F := orbitFamily P D hD) (G := orbitFamily P D' hD')
    (H := orbitFamily P D'' hD'') (faithful_orbitFamily P D hD) (faithful_orbitFamily P D' hD')
    (faithful_orbitFamily P D'' hD'') (𝟭 _) (orbitHom hD hD' α) (𝟭 _)
    (orbitHom hD' hD'' β)).symm
  refine congrArg (overMap (F := orbitFamily P D hD) (G := orbitFamily P D'' hD'')
    (faithful_orbitFamily P D hD) (faithful_orbitFamily P D'' hD'') (𝟭 _)) ?_
  refine NatTrans.ext (funext fun p => ?_)
  exact ((restrictOver (P.fiber.obj p.as).functor).map_comp (α.app p.as).1 (β.app p.as).1).trans
    (Category.id_comp _).symm

theorem orbitLeg_comp (s : Sign P.parity) {F F' : EquivariantFunctor P.parity
    (SuperMultifusion.parityAction (k := k))} (φ : F ⟶ F') (p : P.Obj) :
    orbitLeg P F.obj F.property s p ≫ restrictHom (P.fiber.obj p).functor
      (((rectify s).map φ).hom.app p).1 =
        orbitSectionsMap F.property F'.property φ.hom ≫ orbitLeg P F'.obj F'.property s p := by
  have := finite_connectedComponents (contracts_positiveSlice_id s p)
  refine (overRestrict_map (t := (P.fiber.obj p).functor) (F := sliceFamily P F.obj s p)
    (G := sliceFamily P F'.obj s p) (faithful_orbitFamily P F.obj F.property)
    (fun u => faithful_centred (source s (𝟭 P.Obj) p ⋙ F.obj) u)
    (fun u => faithful_centred (source s (𝟭 P.Obj) p ⋙ F'.obj) u) _
    (sliceHom P F.obj F.property s p) (𝟭 _) (Functor.whiskerRight
      (Functor.whiskerLeft (source s (𝟭 P.Obj) p) φ.hom)
        (underlyingCentral k (SuperVec k).1))).trans ?_
  refine Eq.trans ?_ (map_overRestrict (t := (P.fiber.obj p).functor)
    (F := sliceFamily P F'.obj s p) (H := orbitFamily P F'.obj F'.property)
    (faithful_orbitFamily P F'.obj F'.property)
    (fun u => faithful_centred (source s (𝟭 P.Obj) p ⋙ F'.obj) u)
    (faithful_orbitFamily P F.obj F.property) (𝟭 _) (orbitHom F.property F'.property φ.hom) _
    (sliceHom P F'.obj F'.property s p)).symm
  refine congrArg (· ≫ restrictedMap _ _) ?_
  refine congrArg (overMap _ _ _) (NatTrans.ext (funext fun x => ?_))
  refine (Category.id_comp _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  exact ((restrictAlong.map (Groupoid.inv (P.fiber.map x.hom))).naturality
    (φ.hom.app x.right).1).symm

variable [Finite (ConnectedComponents P.Obj)] [IsMultifusion k E] [IsAlgClosed k] [CharZero k]

/-- A strict functor over `E` to coherent sections whose values are base changes is a weak
equivalence. -/
theorem isWeakEquivalence_of_orbitValue {X : CentralCat.{u, u} k (Fin 1) E}
    (hX : X.toGrayCat.IsMultifusion) (Φ : X ⟶ orbitSections P D hD)
    (h : ∀ p, IsBaseChange (t := (P.fiber.obj p).functor) (Y := (D.obj p).toCentralCat)
      (Φ ≫ orbitValue P D hD p)) : LinearGrayCat.Functor.IsWeakEquivalence Φ.functor := by
  refine isWeakEquivalence_of_isBaseChange hX (isMultifusion_orbitSections P D hD) Φ fun t => ?_
  obtain ⟨a, -⟩ := P.contracts t
  exact ⟨D.obj a.left, _, (isBaseChange_orbitValue P D hD a.left).change a.hom.iso,
    (congrArg (fun Ψ => IsBaseChange (t := t.functor) (Y := (D.obj a.left).toCentralCat) Ψ)
      (Category.assoc _ _ _)).mp ((h a.left).change a.hom.iso)⟩

/-- The cones of equivariant families. -/
noncomputable def coneFunctor (s : Sign P.parity) : EquivariantFunctor P.parity
    (SuperMultifusion.parityAction (k := k)) ⥤ BaseChangeCone P where
  obj F :=
    { source := orbitCentred P F.obj F.property
      target := ((rectify s).obj F).obj
      map_parity := ((rectify s).obj F).property
      leg := orbitLeg P F.obj F.property s
      leg_map := orbitLeg_map P F.obj F.property s
      isBaseChange := isBaseChange_orbitLeg P F.obj F.property s }
  map {F F'} φ :=
    { source := ⟨orbitSectionsMap F.property F'.property φ.hom,
        isWeakEquivalence_of_orbitValue F'.property
          (isMultifusion_orbitSections P F.obj F.property) _ fun p =>
            (orbitSectionsMap_value F.property F'.property φ.hom p).symm ▸
              (isBaseChange_orbitValue P F.obj F.property p).comp (φ.hom.app p).2⟩
      target := ((rectify s).map φ).hom
      leg_comp := orbitLeg_comp s φ }
  map_id F := BaseChangeCone.Hom.ext (Subtype.ext (orbitSectionsMap_id F.property))
    (congrArg (fun α : (rectify s).obj F ⟶ (rectify s).obj F => α.hom) ((rectify s).map_id F))
  map_comp {F F' F''} φ ψ := BaseChangeCone.Hom.ext (Subtype.ext
      (orbitSectionsMap_comp F.property F'.property F''.property φ.hom ψ.hom))
    (congrArg (fun α : (rectify s).obj F ⟶ (rectify s).obj F'' => α.hom)
      ((rectify s).map_comp φ ψ))

end FurtherProofs.MultifusionClassification
