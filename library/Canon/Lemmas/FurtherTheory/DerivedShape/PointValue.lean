import Canon.Lemmas.HigherCat.CechLocalShape

/-!
# The value at an object of a local weak equivalence

Evaluation of simplicial diagrams at an object `i` has a simplicial right adjoint, which sends a
Kan complex to an injectively fibrant diagram. So evaluation at `i` inverts every weak equivalence
that is local for maps that it inverts. On cartesian spaces the value at the point is such a
functor for the augmentations of the Čech nerves of good open covers, as every point lies in a
member of the cover. It is right adjoint to the constant presheaves.

## Main results

* `FurtherTheory.isWeakEquivalence_app_of_local`.
* `FurtherTheory.isWeakEquivalence_app_point_of_cech`.
* `FurtherTheory.constAdjEvaluation`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits SimplicialPresheaf HigherCat

noncomputable section

namespace FurtherTheory

variable {J : Type u} [SmallCategory J] (i : J)

/-- The diagram `j ↦ ∏_{j ⟶ i} W` of the powers of a simplicial set `W`. -/
def powers (W : SSet.{u}) : J ⥤ SSet.{u} where
  obj j :=
    { obj := fun k => (j ⟶ i) → W.obj k
      map := fun θ => ↾fun x f => W.map θ (x f) }
  map g := { app := fun k => ↾fun x f => x (g ≫ f) }

/-- The factor of the power at `i` that belongs to the identity. -/
def powersEval (W : SSet.{u}) : (powers i W).obj i ⟶ W where
  app k := ↾fun x => x (𝟙 i)

variable {i}

/-- The map to the powers of `W` given by a map from the value at `i` to `W`. -/
def toPowers {A : J ⥤ SSet.{u}} {W : SSet.{u}} (v : A.obj i ⟶ W) : A ⟶ powers i W where
  app j :=
    { app := fun k => ↾fun a f => v.app k ((A.map f).app k a)
      naturality := fun k l θ => by
        ext a
        refine funext fun f => ?_
        change v.app l ((A.map f).app l ((A.obj j).map θ a)) =
          W.map θ (v.app k ((A.map f).app k a))
        rw [NatTrans.naturality_apply, NatTrans.naturality_apply] }
  naturality j j' g := by
    ext k a
    refine funext fun f => ?_
    change v.app k ((A.map f).app k ((A.map g).app k a)) = v.app k ((A.map (g ≫ f)).app k a)
    rw [A.map_comp]
    rfl

/-- A map from the value at `i` is recovered from the map to the powers. -/
theorem toPowers_app_comp {A : J ⥤ SSet.{u}} {W : SSet.{u}} (v : A.obj i ⟶ W) :
    (toPowers v).app i ≫ powersEval i W = v := by
  ext k a
  change v.app k ((A.map (𝟙 i)).app k a) = v.app k a
  rw [A.map_id]
  rfl

/-- The map to the powers is natural in the diagram. -/
theorem comp_toPowers {A B : J ⥤ SSet.{u}} {W : SSet.{u}} (s : A ⟶ B) (v : B.obj i ⟶ W) :
    s ≫ toPowers v = toPowers (s.app i ≫ v) := by
  ext j k a
  refine funext fun f => ?_
  exact congrArg (v.app k)
    (congrArg (fun ψ : A.obj j ⟶ B.obj i => ψ.app k a) (s.naturality f)).symm

/-- A map to the powers is recovered from its value at `i`. -/
theorem toPowers_comp_eval {A : J ⥤ SSet.{u}} {W : SSet.{u}} (β : A ⟶ powers i W) :
    toPowers (β.app i ≫ powersEval i W) = β := by
  ext j k a
  refine funext fun f => ?_
  refine (congrFun (congrArg (fun ψ : A.obj j ⟶ (powers i W).obj i => ψ.app k a)
    (β.naturality f)) (𝟙 i)).trans ?_
  exact congrArg ((β.app j).app k a) (Category.comp_id f)

/-- The powers of a Kan complex are injectively fibrant. -/
theorem injectiveFibrations_powers (W : SSet.{u}) [SSet.KanComplex W] :
    injectiveFibrations J (terminal.from (powers i W)) := by
  intro A B s hs
  obtain ⟨hmono, hwe⟩ := hs
  refine ⟨fun {a b} sq => ?_⟩
  have : Mono (s.app i) := hmono i
  obtain ⟨c, hc⟩ := IsWeakEquivalence.exists_extension
    ((SimplicialPresheaf.weakEquivalences_iff_isWeakEquivalence _).1 (hwe i))
    (a.app i ≫ powersEval i W)
  exact ⟨⟨⟨toPowers c, by rw [comp_toPowers, hc, toPowers_comp_eval], terminal.hom_ext _ _⟩⟩⟩

/-- The mapping space to the powers of `W` is the function complex of maps from the value at `i`
to `W`. -/
def mappingSpaceToValue (A : J ⥤ SSet.{u}) (W : SSet.{u}) :
    mappingSpace A (powers i W) ⟶ (A.obj i).functorHom W :=
  Enriched.FunctorCategory.enrichedHomπ SSet.{u} A (powers i W) i ≫
    eHomWhiskerLeft SSet.{u} (A.obj i) (powersEval i W)

/-- The cotensor of the powers of `W` consists of the powers of the function complex. -/
theorem isIso_toPowers_cotensor (X W : SSet.{u}) :
    IsIso (toPowers (A := SSet.MappingSpace.cotensor X (powers i W))
      (eHomWhiskerLeft SSet.{u} X (powersEval i W))) := by
  have : ∀ j k, IsIso (((toPowers (A := SSet.MappingSpace.cotensor X (powers i W))
      (eHomWhiskerLeft SSet.{u} X (powersEval i W))).app j).app k) := fun j k => by
    rw [isIso_iff_bijective]
    refine ⟨fun Φ Φ' h => Functor.HomObj.ext (funext fun c => funext fun u => ?_), fun F => ?_⟩
    · ext x
      refine funext fun f => ?_
      have h₁ := congrArg (fun F : X.HomObj W _ => F.app c u x) (congrFun h f)
      change Φ.app c u x (f ≫ 𝟙 i) = Φ'.app c u x (f ≫ 𝟙 i) at h₁
      rwa [Category.comp_id] at h₁
    · refine ⟨
        { app := fun c u => ↾fun x f => (F f).app c u x
          naturality := fun {c c'} θ u => ?_ }, ?_⟩
      · ext x
        exact funext fun f => ConcreteCategory.congr_hom ((F f).naturality θ u) x
      · refine funext fun f => Functor.HomObj.ext (funext fun c => funext fun u => ?_)
        ext x
        exact congrArg (fun g => (F g).app c u x) (Category.comp_id f)
  have : ∀ j, IsIso ((toPowers (A := SSet.MappingSpace.cotensor X (powers i W))
      (eHomWhiskerLeft SSet.{u} X (powersEval i W))).app j) :=
    fun j => NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- The comparison of mapping spaces is an isomorphism. -/
theorem isIso_mappingSpaceToValue (A : J ⥤ SSet.{u}) (W : SSet.{u}) :
    IsIso (mappingSpaceToValue (i := i) A W) := by
  rw [isIso_iff_yoneda_map_bijective]
  intro X
  have hκ := isIso_toPowers_cotensor (i := i) X W
  let κ := toPowers (A := SSet.MappingSpace.cotensor X (powers i W))
    (eHomWhiskerLeft SSet.{u} X (powersEval i W))
  let e : (X ⟶ mappingSpace A (powers i W)) ≃ (X ⟶ (A.obj i).functorHom W) :=
    (SSet.MappingSpace.curryEquiv X A (powers i W)).trans
      (((Iso.refl A).homCongr (asIso κ)).trans
        ((Equiv.mk (fun β : A ⟶ powers i (X.functorHom W) => β.app i ≫ powersEval i _) toPowers
          toPowers_comp_eval toPowers_app_comp).trans
            (SSet.MappingSpace.flipEquiv _ W X).symm))
  refine (congrArg Function.Bijective (funext fun m => ?_)).mp e.bijective
  apply (SSet.MappingSpace.flipEquiv _ W X).injective
  refine ((SSet.MappingSpace.flipEquiv _ W X).apply_symm_apply _).trans ?_
  change ((𝟙 A ≫ SSet.MappingSpace.curryEquiv X A (powers i W) m ≫ κ).app i) ≫
    powersEval i _ = SSet.MappingSpace.flipEquiv _ W X (m ≫ _ ≫ _)
  rw [Category.id_comp, ← Category.assoc m, SSet.MappingSpace.flipEquiv_comp_eHomWhiskerLeft,
    NatTrans.comp_app, Category.assoc, toPowers_app_comp]
  rfl

/-- The comparison turns restriction along a map of diagrams into restriction along its value at
`i`. -/
theorem mappingSpacePrecomp_comp_toValue {A B : J ⥤ SSet.{u}} (s : A ⟶ B) (W : SSet.{u}) :
    mappingSpacePrecomp s (powers i W) ≫ mappingSpaceToValue A W =
      mappingSpaceToValue B W ≫ eHomWhiskerRight SSet.{u} (s.app i) W := by
  rw [mappingSpaceToValue, ← Category.assoc, SSet.MappingSpace.mappingSpacePrecomp_π,
    Category.assoc]
  exact (congrArg (_ ≫ ·) (eHom_whisker_exchange SSet.{u} _ _).symm).trans
    (Category.assoc _ _ _).symm

/-- **Evaluation at `i` inverts the weak equivalences that are local for maps that it inverts.** -/
theorem isWeakEquivalence_app_of_local {S : MorphismProperty (J ⥤ SSet.{u})}
    (hS : ∀ ⦃A B : J ⥤ SSet.{u}⦄ (s : A ⟶ B), S s → IsWeakEquivalence (s.app i))
    {A B : J ⥤ SSet.{u}} {φ : A ⟶ B} (hφ : localWeakEquivalences S φ) :
    IsWeakEquivalence (φ.app i) := by
  have hiso := fun (A : J ⥤ SSet.{u}) (W : SSet.{u}) =>
    have := isIso_mappingSpaceToValue (i := i) A W
    isWeakEquivalence_of_isIso (mappingSpaceToValue (i := i) A W)
  refine isWeakEquivalence_of_pre_app fun W _ => ?_
  have h := (SimplicialPresheaf.weakEquivalences_iff_isWeakEquivalence _).1
    (hφ (powers i W) ⟨injectiveFibrations_powers W, fun A B s hs => by
      refine (SimplicialPresheaf.weakEquivalences_iff_isWeakEquivalence _).2 ?_
      refine IsWeakEquivalence.of_comp_right (hiso A W) ?_
      rw [mappingSpacePrecomp_comp_toValue, ← pre_app_eq_eHomWhiskerRight]
      exact (hiso B W).comp ((hS s hs).pre_app W)⟩)
  rw [pre_app_eq_eHomWhiskerRight]
  refine IsWeakEquivalence.of_comp_left (hiso B W) ?_
  exact (congrArg IsWeakEquivalence (mappingSpacePrecomp_comp_toValue φ W)).mp (h.comp (hiso A W))

/-- At an object over which every map lifts to a member of the family, the augmentation of the Čech
nerve is a weak equivalence. -/
theorem isWeakEquivalence_cechNerveAugmentation_app {C : Type u} [SmallCategory C] {I : Type u}
    {U : I → C} {V : C} (f : ∀ i, U i ⟶ V) (W : C) (hW : ∀ g : W ⟶ V, ∃ i h, h ≫ f i = g) :
    IsWeakEquivalence ((Presheaf.cechNerveAugmentation f).app (op W)) := by
  let T : Sieve V :=
    { arrows := fun _ g => ∃ i h, h ≫ f i = g
      downward_closed := fun {Y Z g} ⟨i, h, e⟩ k => ⟨i, k ≫ h, by rw [Category.assoc, e]⟩ }
  have hT : ∀ ⦃W : C⦄ (g : W ⟶ V), T g ↔ ∃ i h, h ≫ f i = g := fun _ _ => Iff.rfl
  have : IsIso ((Functor.whiskerRight T.functorInclusion discrete).app (op W)) := by
    have : IsIso (T.functorInclusion.app (op W)) := by
      rw [isIso_iff_bijective]
      exact ⟨Subtype.val_injective, fun g => ⟨⟨g, hW g⟩, rfl⟩⟩
    exact inferInstanceAs (IsIso (discrete.map (T.functorInclusion.app (op W))))
  exact (cechNerve.isWeakEquivalence_toSieve_app f T hT (op W)).comp
    (isWeakEquivalence_of_isIso ((Functor.whiskerRight T.functorInclusion discrete).app (op W)))

/-- **The value at the point inverts the Čech-local weak equivalences.** -/
theorem isWeakEquivalence_app_point_of_cech {G : SSet.{0}} [MonObj G]
    {F F' : CartesianSpaceᵒᵖ ⥤ Mod SSet.{0} G} {φ : F ⟶ F'}
    (hφ : CartesianSpace.cechWeakEquivalences G φ) :
    IsEquivariantWeakEquivalence (φ.app (op (ExtendedSimplex.cartesianSpace 0))) := by
  refine isWeakEquivalence_app_of_local (i := op (ExtendedSimplex.cartesianSpace 0)) ?_ hφ
  rintro _ _ _ ⟨V, R, hemb, hcov, -⟩
  refine isWeakEquivalence_cechNerveAugmentation_app _ _ fun g => ?_
  obtain ⟨B, ψ, hψ, hx⟩ := hcov (g ⟨0, trivial⟩)
  obtain ⟨h, e⟩ := CartesianSpace.exists_lift_of_range_subset ψ (hemb ψ hψ).1 (hemb ψ hψ).2 g (by
    rintro _ ⟨x, rfl⟩
    rwa [Subsingleton.elim x ⟨0, trivial⟩])
  exact ⟨⟨⟨B, ψ⟩, hψ⟩, h, e⟩

/-- For an initial object `i` of `J` the value at `i` is right adjoint to the constant diagrams. -/
def constAdjEvaluation {J : Type*} [Category* J] {i : J} (hi : IsInitial i) (D : Type*)
    [Category* D] : (Functor.const J : D ⥤ J ⥤ D) ⊣ (evaluation J D).obj i :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun K F =>
        { toFun := fun α => α.app i
          invFun := fun a =>
            { app := fun j => a ≫ F.map (hi.to j)
              naturality := fun j j' g => by
                change 𝟙 K ≫ _ = _
                rw [Category.id_comp, Category.assoc, ← F.map_comp, hi.hom_ext (hi.to j ≫ g) _] }
          left_inv := fun α => by
            ext j
            exact (α.naturality (hi.to j)).symm.trans (Category.id_comp _)
          right_inv := fun a => by
            change a ≫ F.map (hi.to i) = a
            rw [hi.hom_ext (hi.to i) (𝟙 i), F.map_id]
            exact Category.comp_id a }
      homEquiv_naturality_left_symm := fun f g => by
        ext j
        exact Category.assoc _ _ _
      homEquiv_naturality_right := fun f g => rfl }

/-- The point is initial in the opposite of the category of cartesian spaces. -/
def isInitialPoint : IsInitial (op (ExtendedSimplex.cartesianSpace 0) : CartesianSpaceᵒᵖ) :=
  initialOpOfTerminal <| IsTerminal.ofUniqueHom (fun _ => ⟨fun _ => ⟨0, trivial⟩, contMDiff_const⟩)
    fun _ _ => ContMDiffMap.ext fun _ => Subtype.ext (Subsingleton.elim _ _)

section RightAdjoint

variable (G : SSet.{0}) [MonObj G]

/-- The functor that sends a simplicial set with an action to the constant presheaf on cartesian
spaces has a right adjoint. -/
theorem isLeftAdjoint_const :
    (Functor.const CartesianSpaceᵒᵖ : Mod SSet.{0} G ⥤ _).IsLeftAdjoint :=
  (constAdjEvaluation isInitialPoint (Mod SSet.{0} G)).isLeftAdjoint

/-- The right adjoint of the constant presheaves inverts the Čech-local weak equivalences. -/
theorem isInvertedBy_rightAdjoint_const
    [(Functor.const CartesianSpaceᵒᵖ : Mod SSet.{0} G ⥤ _).IsLeftAdjoint] :
    (CartesianSpace.cechWeakEquivalences G).IsInvertedBy
      ((Functor.const CartesianSpaceᵒᵖ : Mod SSet.{0} G ⥤ _).rightAdjoint ⋙
        (MorphismProperty.inverseImage (fun _ _ f => HigherCat.IsWeakEquivalence f)
          (Mod.forget G)).Q) := fun F F' φ hφ => by
  let V : MorphismProperty (Mod SSet.{0} G) :=
    MorphismProperty.inverseImage (fun _ _ f => HigherCat.IsWeakEquivalence f) (Mod.forget G)
  let u := (Adjunction.ofIsLeftAdjoint
    (Functor.const CartesianSpaceᵒᵖ : Mod SSet.{0} G ⥤ _)).rightAdjointUniq
      (constAdjEvaluation isInitialPoint (Mod SSet.{0} G))
  have : IsIso (V.Q.map (((evaluation CartesianSpaceᵒᵖ (Mod SSet.{0} G)).obj
      (op (ExtendedSimplex.cartesianSpace 0))).map φ)) :=
    Localization.inverts V.Q V _ (isWeakEquivalence_app_point_of_cech hφ)
  exact (NatIso.isIso_map_iff (Functor.isoWhiskerRight u V.Q) φ).2 this

end RightAdjoint

end FurtherTheory
