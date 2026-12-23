/-
The relative product of the coevaluation and the evaluation is the cocentre.
-/
import Canon.Lemmas.FurtherProofs.TVRT.Cocentre.AdjointRotation
import Canon.Lemmas.FurtherProofs.TVRT.Cocentre.CircleFactor
import Canon.Lemmas.FieldTheoryResults.Spherical.Functionals

/-!
# The cocentre as a relative Deligne product

Let `C` be a multifusion category and `Q` a relative Deligne product, over `C ⊠ Cᴹᵒᵖ`, of the
coevaluation and the evaluation of the duality of `C` with `Cᴹᵒᵖ`. The functor `c ↦ 𝟙 ⊠ c` from `C`
to `Q` has a left adjoint `F`, and its rotation makes each `F q` an object of `C` with a twisted
half-braiding. Since the functors `Hom (q, -)` on `Q` are the functionals on `C` with a rotation,
this is an equivalence.

* `FurtherProofs.TVRT.exists_equivalence_cocentre`: the equivalence.
-/

namespace FurtherProofs.TVRT

open CategoryTheory Limits MonoidalCategory TensorCat Pivotal
open DrinfeldCocenter (ofRigid forget halfBraiding)

section Values

variable (k : Type) [Field k] {M : Type 1} [Category.{0} M] [Preadditive M] [Linear k M]
  [IsLocallyFinite k M]

/-- The functor `Hom (x, -)` to finite dimensional vector spaces. -/
noncomputable def homFunctional (x : M) : M ⥤ FGModuleCat.{0} k :=
  ObjectProperty.lift _ ((linearCoyoneda k M).obj (Opposite.op x)) fun y =>
    IsLocallyFinite.finite_hom (k := k) x y

/-- The functor `Hom (x, -)` on a semisimple category is right exact and linear. -/
theorem isRightExactLinear_homFunctional [IsSemisimple M] (x : M) :
    IsRightExactLinear k (homFunctional k x) := by
  have h₁ : (homFunctional k x).Additive := ⟨fun {y y' f g} => by
    apply ObjectProperty.hom_ext
    exact ((linearCoyoneda k M).obj (Opposite.op x)).map_add⟩
  have h₂ : (homFunctional k x).Linear k := ⟨fun {y y'} f r => by
    apply ObjectProperty.hom_ext
    exact ModuleCat.hom_ext (LinearMap.ext fun a : x ⟶ y => Linear.comp_smul _ _ _ a r f)⟩
  have : IsLocallyFinite k (FGModuleCat.{0} k) :=
    (FinTensorCat.vect k).isFiniteAbelian.toIsLocallyFinite
  exact ⟨h₁, h₂, preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k _⟩

/-- Finite dimensional vector spaces form an abelian category. -/
theorem abelian_fgModuleCat : ∃ a : Abelian (FGModuleCat.{0} k),
    a.toPreadditive = (inferInstance : Preadditive (FGModuleCat.{0} k)) :=
  (FinTensorCat.vect k).isFiniteAbelian.abelian

end Values

section Linear

variable {k : Type*} [Semiring k] {M : Type*} [Category M] [Preadditive M] [Linear k M]
  [MonoidalCategory M] [MonoidalPreadditive M] {x : M} (r : HomRotation x) (u y : M)

/-- A rotation of the morphisms out of an object is additive. -/
theorem HomRotation.map_add [HasBinaryBiproducts M] (a b : x ⟶ u ⊗ y) :
    r.equiv u y (a + b) = r.equiv u y a + r.equiv u y b := by
  let s : x ⟶ u ⊗ (y ⊞ y) := a ≫ u ◁ biprod.inl + b ≫ u ◁ biprod.inr
  have h₁ : s ≫ u ◁ biprod.fst = a := by
    simp [s, ← MonoidalCategory.whiskerLeft_comp]
  have h₂ : s ≫ u ◁ biprod.snd = b := by
    simp [s, ← MonoidalCategory.whiskerLeft_comp]
  have h₃ : a + b = s ≫ u ◁ (biprod.fst + biprod.snd) := by
    rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add, h₁, h₂]
  rw [h₃, r.natural_right, MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add,
    ← r.natural_right, ← r.natural_right, h₁, h₂]

/-- A rotation of the morphisms out of an object is linear. -/
theorem HomRotation.map_smul [MonoidalLinear k M] (c : k) (a : x ⟶ u ⊗ y) :
    r.equiv u y (c • a) = c • r.equiv u y a := by
  have h : c • a = a ≫ u ◁ (c • 𝟙 y) := by
    rw [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.comp_smul,
      Category.comp_id]
  rw [h, r.natural_right, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.comp_smul,
    Category.comp_id]

end Linear

section Functional

variable {k : Type} [Field k] {M : Type 1} [Category.{0} M] [Preadditive M] [Linear k M]
  [IsLocallyFinite k M] [MonoidalCategory M] [MonoidalPreadditive M] [MonoidalLinear k M]
  [HasBinaryBiproducts M] {x : M} (r : HomRotation x)

variable (k) in
/-- A rotation of the morphisms out of an object is a rotation of the functor `Hom (x, -)`. -/
noncomputable def HomRotation.functional : Rotation (homFunctional k x) where
  iso u y :=
    let e : (x ⟶ u ⊗ y) ≃ₗ[k] (x ⟶ y ⊗ u) :=
      { r.equiv u y with
        map_add' := r.map_add u y
        map_smul' := r.map_smul u y }
    { hom := ObjectProperty.homMk (ModuleCat.ofHom e.toLinearMap)
      inv := ObjectProperty.homMk (ModuleCat.ofHom e.symm.toLinearMap)
      hom_inv_id := by
        apply ObjectProperty.hom_ext
        exact ModuleCat.hom_ext (LinearMap.ext fun a => e.symm_apply_apply a)
      inv_hom_id := by
        apply ObjectProperty.hom_ext
        exact ModuleCat.hom_ext (LinearMap.ext fun a => e.apply_symm_apply a) }
  natural {u u' y y'} f g := by
    apply ObjectProperty.hom_ext
    refine ModuleCat.hom_ext (LinearMap.ext fun a : x ⟶ u ⊗ y => ?_)
    change r.equiv u' y' (a ≫ (f ⊗ₘ g)) = r.equiv u y a ≫ (g ⊗ₘ f)
    rw [MonoidalCategory.tensorHom_def, ← Category.assoc, r.natural_right, r.natural_left,
      MonoidalCategory.tensorHom_def', Category.assoc]
  tensor u v y := by
    apply ObjectProperty.hom_ext
    exact ModuleCat.hom_ext (LinearMap.ext fun a : x ⟶ (u ⊗ v) ⊗ y => r.tensor u v y a)

end Functional

variable {k : Type} [Field k] {C E : FinTensorCat.{0, 0, 1} k} (P : FinTensorCat.Product C C.mop E)
  {Q : Type 1} [Category.{0} Q] [Preadditive Q] [Linear k Q] [IsFiniteAbelian k Q] [IsSemisimple Q]
  (T : BalancedFunctor k E.carrier P.swap.coevaluation.carrier P.evaluation.carrier Q)

omit [IsFiniteAbelian k Q] [IsSemisimple Q] in
/-- Transformations of right exact linear functors on a relative Deligne product of the coevaluation
and the evaluation are equal as soon as they agree at the objects `𝟙 ⊠ c`. -/
theorem natTrans_ext_circleFunctor (hT : IsRelativeDeligneProduct k T) {L : Type 1}
    [Category.{0} L] [Preadditive L] [Linear k L]
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) {G G' : Q ⥤ L}
    (hG : IsRightExactLinear k G) (hG' : IsRightExactLinear k G') {s s' : G ⟶ G'}
    (h : ∀ c : C.carrier, s.app ((circleFunctor P T).obj c) = s'.app ((circleFunctor P T).obj c)) :
    s = s' :=
  hT.natTrans_ext hL hG hG' fun m n => by
    let i := circleIso P T m n
    change s.app ((T.functor.obj ((toCoevaluation P).obj m)).obj ((toEvaluation P).obj n)) =
      s'.app ((T.functor.obj ((toCoevaluation P).obj m)).obj ((toEvaluation P).obj n))
    rw [← cancel_mono (G'.map i.hom), ← s.naturality, ← s'.naturality, h]

section Adjoint

variable {F : Q ⥤ C.carrier} (adj : F ⊣ circleFunctor P T)

/-- Precomposition with a morphism, on the functors `Hom (x, -)`. -/
noncomputable def precomp {q q' : Q} (f : q ⟶ q') : homFunctional k q' ⟶ homFunctional k q where
  app y := ObjectProperty.homMk (ModuleCat.ofHom (Linear.leftComp k y f))
  naturality y y' g := by
    apply ObjectProperty.hom_ext
    exact ModuleCat.hom_ext (LinearMap.ext fun a : q' ⟶ y => (Category.assoc f a g).symm)

include adj in
/-- The left adjoint of the functor `c ↦ 𝟙 ⊠ c` is faithful. -/
theorem faithful_leftAdjoint (hT : IsRelativeDeligneProduct k T) : F.Faithful where
  map_injective {q q'} f f' h := by
    have hL := abelian_fgModuleCat k
    have key : precomp (k := k) f = precomp f' := by
      refine natTrans_ext_circleFunctor P T hT hL (isRightExactLinear_homFunctional k q')
        (isRightExactLinear_homFunctional k q) fun c => ?_
      apply ObjectProperty.hom_ext
      refine ModuleCat.hom_ext (LinearMap.ext fun a : q' ⟶ (circleFunctor P T).obj c => ?_)
      change f ≫ a = f' ≫ a
      apply (adj.homEquiv q c).symm.injective
      rw [adj.homEquiv_naturality_left_symm, adj.homEquiv_naturality_left_symm, h]
    have h' := congrArg (fun s : homFunctional k q' ⟶ homFunctional k q =>
      (s.app q').hom.hom (𝟙 q')) key
    change f ≫ 𝟙 q' = f' ≫ 𝟙 q' at h'
    rwa [Category.comp_id, Category.comp_id] at h'

/-- The bijections of the adjunction are linear. -/
noncomputable def homLinear (q : Q) (c : C.carrier) :
    (F.obj q ⟶ c) ≃ₗ[k] (q ⟶ (circleFunctor P T).obj c) where
  __ := adj.homEquiv q c
  map_add' f g := by
    have := (isRightExactLinear_circleFunctor P T).1
    change adj.homEquiv q c (f + g) = adj.homEquiv q c f + adj.homEquiv q c g
    simp only [adj.homEquiv_unit, Functor.map_add, Preadditive.comp_add]
  map_smul' r f := by
    have := (isRightExactLinear_circleFunctor P T).1
    have := (isRightExactLinear_circleFunctor P T).2.1
    change adj.homEquiv q c (r • f) = r • adj.homEquiv q c f
    simp only [adj.homEquiv_unit, Functor.map_smul, Linear.comp_smul]

/-- A morphism between values of the left adjoint that commutes with the rotations comes from a
morphism. -/
theorem exists_map_eq (hT : IsRelativeDeligneProduct k T) {q q' : Q} (g : F.obj q ⟶ F.obj q')
    (hg : HomRotation.IsHom ((circleRotation P T).homRotation adj q)
      ((circleRotation P T).homRotation adj q') g) : ∃ f : q ⟶ q', F.map f = g := by
  let t : circleFunctor P T ⋙ homFunctional k q' ⟶ circleFunctor P T ⋙ homFunctional k q :=
    { app := fun c => ObjectProperty.homMk (ModuleCat.ofHom ((homLinear P T adj q c).toLinearMap ∘ₗ
        Linear.leftComp k c g ∘ₗ (homLinear P T adj q' c).symm.toLinearMap))
      naturality := fun c c' a => by
        apply ObjectProperty.hom_ext
        refine ModuleCat.hom_ext (LinearMap.ext fun z : q' ⟶ (circleFunctor P T).obj c => ?_)
        change adj.homEquiv q c' (g ≫ (adj.homEquiv q' c').symm (z ≫ (circleFunctor P T).map a)) =
          adj.homEquiv q c (g ≫ (adj.homEquiv q' c).symm z) ≫ (circleFunctor P T).map a
        rw [adj.homEquiv_naturality_right_symm, ← adj.homEquiv_naturality_right, Category.assoc] }
  obtain ⟨s, hs⟩ := exists_circleNatTrans P T hT (abelian_fgModuleCat k)
    (isRightExactLinear_homFunctional k q') (isRightExactLinear_homFunctional k q) t fun u y => by
      apply ObjectProperty.hom_ext
      refine ModuleCat.hom_ext (LinearMap.ext fun z : q' ⟶ (circleFunctor P T).obj (u ⊗ y) => ?_)
      obtain ⟨a, rfl⟩ := (adj.homEquiv q' (u ⊗ y)).surjective z
      change adj.homEquiv q (y ⊗ u) (g ≫ (adj.homEquiv q' (y ⊗ u)).symm
          (adj.homEquiv q' (u ⊗ y) a ≫ ((circleRotation P T).iso u y).hom)) =
        adj.homEquiv q (u ⊗ y) (g ≫ (adj.homEquiv q' (u ⊗ y)).symm (adj.homEquiv q' (u ⊗ y) a)) ≫
          ((circleRotation P T).iso u y).hom
      rw [Equiv.symm_apply_apply, ← Rotation.homEquiv_homRotation, ← Rotation.homEquiv_homRotation,
        Equiv.symm_apply_apply, hg]
  let f : q ⟶ q' := (s.app q').hom.hom (𝟙 q')
  have hf : ∀ {y : Q} (z : q' ⟶ y), (s.app y).hom.hom z = f ≫ z := fun {y} z => by
    have h := congrArg (fun t => t.hom.hom (𝟙 q')) (s.naturality z)
    change (s.app y).hom.hom (𝟙 q' ≫ z) = (s.app q').hom.hom (𝟙 q') ≫ z at h
    rwa [Category.id_comp] at h
  refine ⟨f, ?_⟩
  have h := congrArg (fun t => t.hom.hom (adj.homEquiv q' (F.obj q') (𝟙 _))) (hs (F.obj q'))
  change (s.app _).hom.hom (adj.homEquiv q' (F.obj q') (𝟙 _)) =
    adj.homEquiv q (F.obj q') (g ≫ (adj.homEquiv q' (F.obj q')).symm
      (adj.homEquiv q' (F.obj q') (𝟙 _))) at h
  rw [hf, Equiv.symm_apply_apply, ← adj.homEquiv_naturality_left] at h
  simpa using (adj.homEquiv q (F.obj q')).injective h

/-- Every object with a rotation of the morphisms out of it is a value of the left adjoint,
compatibly with the rotations. -/
theorem exists_iso_leftAdjoint (hT : IsRelativeDeligneProduct k T) [IsMultifusion k C.carrier]
    {x : C.carrier} (r : HomRotation x) :
    ∃ (q : Q) (i : x ≅ F.obj q),
      HomRotation.IsHom r ((circleRotation P T).homRotation adj q) i.hom := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C.carrier)
  have := IsMultitensor.monoidalLinear (k := k) (C := C.carrier)
  have := IsLocallyFinite.hasFiniteBiproducts k C.carrier
  have : HasBinaryBiproducts C.carrier := hasBinaryBiproducts_of_finite_biproducts _
  obtain ⟨G, hG, e, he⟩ := exists_circleFactor P T hT (abelian_fgModuleCat k)
    (isRightExactLinear_homFunctional k x) (r.functional k)
  obtain ⟨q, v, hv⟩ := FieldTheoryResults.Spherical.exists_corepresenting hG
  -- the bijections `Hom (F q, c) ≃ Hom (x, c)`
  let β : ∀ c : C.carrier, (F.obj q ⟶ c) → (x ⟶ c) := fun c a =>
    (e.hom.app c).hom.hom ((G.map (adj.homEquiv q c a)).hom.hom v)
  have hβ : ∀ {c c' : C.carrier} (a : F.obj q ⟶ c) (f : c ⟶ c'), β c' (a ≫ f) = β c a ≫ f := by
    intro c c' a f
    have h := congrArg (fun t => t.hom.hom ((G.map (adj.homEquiv q c a)).hom.hom v))
      (e.hom.naturality f)
    change (e.hom.app c').hom.hom ((G.map (adj.homEquiv q c' (a ≫ f))).hom.hom v) = _
    rw [adj.homEquiv_naturality_right, G.map_comp]
    exact h
  have hbij : ∀ c : C.carrier, Function.Bijective (β c) := by
    intro c
    have h₁ : Function.Bijective (e.hom.app c).hom.hom :=
      (FGModuleCat.isoToLinearEquiv (e.app c)).bijective
    exact h₁.comp ((hv _).comp (adj.homEquiv q c).bijective)
  have hr : ∀ (u y : C.carrier) (a : F.obj q ⟶ u ⊗ y),
      β (y ⊗ u) (((circleRotation P T).homRotation adj q).equiv u y a) =
        r.equiv u y (β (u ⊗ y) a) := by
    intro u y a
    have h := congrArg (fun t => t.hom.hom ((G.map (adj.homEquiv q (u ⊗ y) a)).hom.hom v)) (he u y)
    change (e.hom.app (y ⊗ u)).hom.hom ((G.map (adj.homEquiv q (y ⊗ u) _)).hom.hom v) = _
    rw [Rotation.homEquiv_homRotation, G.map_comp]
    exact h
  obtain ⟨j, hj⟩ := (hbij x).2 (𝟙 x)
  let i : x ⟶ F.obj q := β (F.obj q) (𝟙 _)
  have hi : ∀ {c : C.carrier} (a : F.obj q ⟶ c), β c a = i ≫ a := fun {c} a => by
    rw [← hβ, Category.id_comp]
  refine ⟨q, ⟨i, j, ?_, ?_⟩, fun u y a => ?_⟩
  · rw [← hi, hj]
  · apply (hbij (F.obj q)).1
    rw [hi, ← Category.assoc, ← hi, hj, Category.id_comp]
  · change r.equiv u y (i ≫ a) = i ≫ _
    rw [← hi, ← hi, hr]

end Adjoint

/-- **The relative Deligne product of the coevaluation and the evaluation is the cocentre.** For a
multifusion category `C`, a finite semisimple relative Deligne product of the coevaluation and the
evaluation of `C` over `C ⊠ Cᵒᵖ` is the category of objects of `C` with a twisted half-braiding. -/
theorem exists_equivalence_cocentre (hT : IsRelativeDeligneProduct k T)
    [IsMultifusion k C.carrier] [RigidCategory C.carrier] :
    ∃ e : Q ≌ (ofRigid C.carrier : Type 1), ∃ _ : (e.functor ⋙ forget C.carrier).Additive,
      (e.functor ⋙ forget C.carrier).Linear k := by
  obtain ⟨F, ⟨adj⟩, hF⟩ := IsFiniteAbelian.exists_leftAdjoint_of_isSemisimple (k := k)
    (isRightExactLinear_circleFunctor P T)
  let ρ := circleRotation P T
  let Θ : Q ⥤ ofRigid C.carrier := ρ.cocentreFunctor adj
  have hF' := faithful_leftAdjoint P T adj hT
  have : Θ.Faithful := ⟨fun {q q'} f f' h => F.map_injective (congrArg (forget C.carrier).map h)⟩
  have : Θ.Full := ⟨fun {q q'} g => by
    obtain ⟨f, hf⟩ := exists_map_eq P T adj hT ((forget C.carrier).map g)
      (HomRotation.isHom_of_comm fun U => FieldTheoryResults.TVRT.cocentre_comm g U)
    exact ⟨f, FieldTheoryResults.TVRT.cocentre_hom_ext hf⟩⟩
  have : Θ.EssSurj := ⟨fun X => by
    obtain ⟨q, i, hi⟩ := exists_iso_leftAdjoint P T adj hT (HomRotation.ofCocentre X)
    refine ⟨q, ⟨(FieldTheoryResults.TVRT.cocentreIsoMk (X := X) (Y := Θ.obj q) i fun U => ?_).symm⟩⟩
    have h := hi.twist U (Uᘁ : C.carrier) ((Uᘁ : C.carrier)ᘁ : C.carrier)
    rw [HomRotation.ofCocentre_twist] at h
    exact h⟩
  have : Θ.IsEquivalence := {}
  exact ⟨Θ.asEquivalence, hF.1, hF.2.1⟩

end FurtherProofs.TVRT
