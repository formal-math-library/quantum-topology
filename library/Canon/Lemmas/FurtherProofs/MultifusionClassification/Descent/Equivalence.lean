import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.LegMaps
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Zigzag

/-!
# Descent

A multifusion 2-category with centre `E` is determined by its base changes along the fibre functors
of `E`: cones of base changes are equivalent to equivariant families. The inverse maps a family to
its coherent sections over the orbits of the parity.

## Main result

* `isWeakEquivalence_targetFunctor`: the functor from cones to families is an equivalence of nerves.
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion TensorCat HigherCat

namespace FurtherProofs.MultifusionClassification

open CoherentSections PositiveSlice

variable {k : Type u} [Field k] {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E]

section

variable {P : FreeModel k E}

/-- The base changes of a cone as a cone over the orbits. -/
def orbitCone (C : BaseChangeCone P) :
    (Functor.const (Orbits P.parity)).obj C.source.toCentralCat ⟶
      orbitFamily P C.target C.map_parity where
  app p := C.leg p.as
  naturality p q u := by
    obtain ⟨u, rfl⟩ := (Orbits.proj P.parity).map_surjective (X := p.as) (Y := q.as) u
    exact (Category.id_comp _).trans (C.leg_map u).symm

theorem leg_comp_inv (C : BaseChangeCone P) {p q : P.Obj} (f : p ⟶ q) : C.leg q ≫
    (restrictAlong.map (Groupoid.inv (P.fiber.map f))).app (C.target.obj q).toCentralCat =
      C.leg p ≫ (restrictOver (P.fiber.obj p).functor).map (C.target.map f).1 := by
  refine (congrArg (· ≫ _) (C.leg_map f).symm).trans ((Category.assoc _ _ _).trans
    (congrArg (C.leg p ≫ ·) ?_))
  refine (restrictFamily_map_comp C.target f (Groupoid.inv (P.fiber.map f))).trans ?_
  have h : P.fiber.map f ≫ Groupoid.inv (P.fiber.map f) = 𝟙 _ := by simp
  rw [h, restrictAlong.map_id]
  exact Category.id_comp _

variable [Finite (ConnectedComponents (Orbits P.parity))]

theorem overConst_orbitCone (C : BaseChangeCone P) (s : Sign P.parity) (p : P.Obj) :
    C.leg p ≫ restrictHom (P.fiber.obj p).functor (centredConst (contracts_positiveSlice_id s p)
        (sliceCone s (p := 𝟭 P.Obj) C.target p)).1 =
      overConst (F := orbitFamily P C.target C.map_parity)
        (faithful_orbitFamily P C.target C.map_parity) (orbitCone C) ≫
          orbitLeg P C.target C.map_parity s p := by
  have := finite_connectedComponents (contracts_positiveSlice_id s p)
  exact (overConst_overRestrict (t := (P.fiber.obj p).functor) (F := sliceFamily P C.target s p)
    (H := orbitFamily P C.target C.map_parity) (faithful_orbitFamily P C.target C.map_parity)
    (fun u => faithful_centred (source s (𝟭 P.Obj) p ⋙ C.target) u) (orbitCone C)
    (Y := (C.target.obj p).toCentralCat) _ (sliceHom P C.target C.map_parity s p)
    (Functor.whiskerRight (sliceCone s (p := 𝟭 P.Obj) C.target p)
      (underlyingCentral k (SuperVec k).1)) (C.leg p) fun x => leg_comp_inv C x.hom).symm

theorem comp_orbitCone {C C' : BaseChangeCone P} (f : C ⟶ C') :
    f.source.1 ≫ overConst (F := orbitFamily P C'.target C'.map_parity)
        (faithful_orbitFamily P C'.target C'.map_parity) (orbitCone C') =
      overConst (F := orbitFamily P C.target C.map_parity)
        (faithful_orbitFamily P C.target C.map_parity) (orbitCone C) ≫
          orbitSectionsMap C.map_parity C'.map_parity f.target := by
  refine (comp_overConst (F := orbitFamily P C'.target C'.map_parity)
    (faithful_orbitFamily P C'.target C'.map_parity) f.source.1 (orbitCone C')).trans
      (Eq.trans ?_ (overConst_map (F := orbitFamily P C.target C.map_parity)
        (G := orbitFamily P C'.target C'.map_parity)
        (faithful_orbitFamily P C.target C.map_parity)
        (faithful_orbitFamily P C'.target C'.map_parity) (orbitCone C) (𝟭 _)
          (orbitHom C.map_parity C'.map_parity f.target)).symm)
  refine congrArg (overConst (F := orbitFamily P C'.target C'.map_parity)
    (faithful_orbitFamily P C'.target C'.map_parity)) (NatTrans.ext (funext fun p => ?_))
  exact (f.leg_comp p.as).symm

variable [Finite (ConnectedComponents P.Obj)] [IsMultifusion k E] [IsAlgClosed k] [CharZero k]

/-- The source of a cone maps to the coherent sections over the orbits. -/
noncomputable def sourceUnit (C : BaseChangeCone P) :
    C.source ⟶ orbitCentred P C.target C.map_parity :=
  ⟨overConst (F := orbitFamily P C.target C.map_parity)
    (faithful_orbitFamily P C.target C.map_parity) (orbitCone C),
    isWeakEquivalence_of_orbitValue C.map_parity C.source.isMultifusion _ fun p =>
      (overConst_value (F := orbitFamily P C.target C.map_parity)
        (faithful_orbitFamily P C.target C.map_parity) (orbitCone C)
          ((Orbits.proj P.parity).obj p)).symm ▸ C.isBaseChange p⟩

/-- Every cone maps to the cone of its family. -/
noncomputable def coneUnit (s : Sign P.parity) : 𝟭 (BaseChangeCone P) ⟶
    BaseChangeCone.targetFunctor P ⋙ AsSmall.down ⋙ coneFunctor s where
  app C :=
    { source := sourceUnit C
      target := ((rectifyUnit s).app ⟨C.target, C.map_parity⟩).hom
      leg_comp := overConst_orbitCone C s }
  naturality C C' f := BaseChangeCone.Hom.ext (Subtype.ext (comp_orbitCone f))
    (congrArg (fun α : (⟨C.target, C.map_parity⟩ : EquivariantFunctor P.parity
        (SuperMultifusion.parityAction (k := k))) ⟶
          (rectify s).obj ⟨C'.target, C'.map_parity⟩ => α.hom)
      ((rectifyUnit s).naturality (X := ⟨C.target, C.map_parity⟩)
        (Y := ⟨C'.target, C'.map_parity⟩) (ObjectProperty.homMk f.target)))

/-- Every family maps to the family of its cone. -/
noncomputable def familyUnit (s : Sign P.parity) : 𝟭 (AsSmall.{u + 1} (EquivariantFunctor P.parity
    (SuperMultifusion.parityAction (k := k)))) ⟶
      (AsSmall.down ⋙ coneFunctor s) ⋙ BaseChangeCone.targetFunctor P where
  app X := ⟨(rectifyUnit s).app (AsSmall.down.obj X)⟩
  naturality _ _ f := congrArg ULift.up ((rectifyUnit s).naturality (AsSmall.down.map f))

end

variable [IsAlgClosed k] [CharZero k] [IsMultifusion k E]

/-- **Descent**: cones of base changes are equivalent to equivariant families. -/
theorem isWeakEquivalence_targetFunctor (P : FreeModel k E) :
    IsWeakEquivalence (nerveMap (BaseChangeCone.targetFunctor P)) := by
  obtain ⟨s⟩ := nonempty_sign (τ := P.parity) fun _ _ f => P.comp_parity_ne f
  have := P.finite_connectedComponents
  have := finite_connectedComponents_orbits P.parity
  exact isWeakEquivalence_nerveMap_of_zigzag _ (AsSmall.down ⋙ coneFunctor s)
    (.single (.inr ⟨coneUnit s⟩)) (.single (.inr ⟨familyUnit s⟩))

end FurtherProofs.MultifusionClassification
