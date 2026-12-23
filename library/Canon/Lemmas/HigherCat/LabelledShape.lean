import Canon.HigherCat.AlgGamma
import Canon.Lemmas.HigherCat.DeltaPowerPush
import Canon.Lemmas.InfinityCat.LabelledPushforward

/-!
# The algebras of pushforwards in the powers of the families with labelled equalities

A family of numbers indexed by the pairs of a point of `⟨k⟩` and a cell of `I` is pushed
forward along every map `⟨k⟩ ⟶ ⟨p⟩` and every morphism to `I`.  This gives a map from the
nerve of the category of such families to the maps from the nerve of the opposite of `Δⁿ_{/I}`
to the `k`-th power, natural in the labels, in `I` and in `⟨k⟩`.

## Main definitions and results

* `InfinityCat.LabFam.shapePairing`: the pushforwards, as a map of two variables.
* `InfinityCat.LabFam.shapeAlg`: the map to the algebras in the power.
* `InfinityCat.LabFam.shapePairing_init`: at the identities it is the family.
* `InfinityCat.LabFam.shapePairing_mapLab`, `InfinityCat.LabFam.shapePairing_over`,
  `InfinityCat.LabFam.shapePairing_gamma`: naturality.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace LabFam

variable {A B : Type} [AddCommMonoid A] [AddCommMonoid B]

/-! ### Pushforwards along a diagram -/

section Lift

variable {J : Type} [Category.{0} J] {N : ℕ} (Φ : J ⥤ FinPtd.{0})
  (c : (Functor.const J).obj (FinPtd.of N) ⟶ Φ)

/-- The morphisms from the families to their pushforwards along a diagram. -/
def toLiftTransformation :
    CategoryTheory.Prod.snd J (Fibre A N) ⋙ fibreIncl N ⟶ liftFunctor Φ c where
  app p := toLift Φ c p.1 p.2
  naturality _ _ f := (toLift_comp_liftMap Φ c f).symm

/-- The pushforwards along a diagram are related by morphisms onto pushforwards. -/
theorem isPushHom_liftFunctor {a b : J} (u : a ⟶ b) (x : Fibre A N) :
    IsPushHom ((liftFunctor Φ c).map (CategoryTheory.Prod.mkHom u (𝟙 x))) := by
  refine ⟨fun i => ?_, congrArg Hom.lab (Category.id_comp (toLift Φ c b x))⟩
  refine (congrFun (SumFam.push_bind (c.app a) (Φ.map u) x.mem) i).symm.trans ?_
  exact congrArg (fun α => SumFam.push α x.mem i)
    ((c.naturality u).symm.trans (Category.id_comp _))

/-- At an index whose pointed map is the identity, the pushforward is the family itself. -/
theorem sectR_liftFunctor {i : J} (hi : Φ.obj i = FinPtd.of N)
    (hc : HEq (c.app i) (some : Fin N → Option (Fin N))) :
    CategoryTheory.Prod.sectR i (Fibre A N) ⋙ liftFunctor Φ c = fibreIncl N := by
  refine functor_ext_of_pushTransformations
    (P := fibreIncl N)
    (Functor.whiskerLeft (CategoryTheory.Prod.sectR i _) (toLiftTransformation Φ c))
    (𝟙 (fibreIncl N)) (fun _ => ⟨fun _ => rfl, rfl⟩) (fun _ => IsPushHom.id _) ?_ (fun _ => hc)
  rw [fibreIncl_comp_index, ← hi]
  exact CategoryTheory.Functor.ext (fun _ => rfl) fun x y f =>
    (Φ.map_id i).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Pushing a family forward and then along a diagram is pushing it along the composite. -/
theorem liftFunctor_reindex {J' : Type} [Category.{0} J'] (F : J' ⥤ J) {N' : ℕ}
    (α : FinPtd.of.{0} N' ⟶ FinPtd.of N) (Φ' : J' ⥤ FinPtd.{0})
    (c' : (Functor.const J').obj (FinPtd.of N') ⟶ Φ') (hΦ : F ⋙ Φ = Φ')
    (hc : ∀ j, HEq (c'.app j) (α ≫ c.app (F.obj j))) :
    F.prod (pushFunctor α) ⋙ liftFunctor (A := A) Φ c = liftFunctor Φ' c' := by
  subst hΦ
  exact functor_ext_of_pushTransformations
    (P := CategoryTheory.Prod.snd J' (Fibre A N') ⋙ fibreIncl N')
    (Functor.whiskerLeft (CategoryTheory.Prod.snd J' (Fibre A N')) (pushTransformation α) ≫
      Functor.whiskerLeft (F.prod (pushFunctor α)) (toLiftTransformation Φ c))
    (toLiftTransformation _ c')
    (fun _ => IsPushHom.comp ⟨fun _ => rfl, rfl⟩ ⟨fun _ => rfl, rfl⟩)
    (fun _ => ⟨fun _ => rfl, rfl⟩) rfl fun p => (hc p.1).symm

/-- A map of labels carries pushforwards to pushforwards. -/
theorem liftFunctor_mapLab (φ : A →+ B) :
    (𝟭 J).prod (mapFibre φ N) ⋙ liftFunctor Φ c = liftFunctor Φ c ⋙ mapLab φ :=
  functor_ext_of_pushTransformations
    (P := CategoryTheory.Prod.snd J (Fibre A N) ⋙ fibreIncl N ⋙ mapLab φ)
    (Functor.whiskerLeft ((𝟭 J).prod (mapFibre φ N)) (toLiftTransformation Φ c))
    (Functor.whiskerRight (toLiftTransformation Φ c) (mapLab φ))
    (fun _ => ⟨fun _ => rfl, rfl⟩) (fun _ => IsPushHom.mapLab ⟨fun _ => rfl, rfl⟩ φ) rfl
    fun _ => HEq.rfl

end Lift

/-! ### The diagram of a shape -/

section Shape

open PropFam (underInit underInitHom underInitHom_comp)

variable (n : ℕ) (k : HigherCat.SegalGamma) (I : Fin n → SimplexCategory)

/-- The number of pairs of a point of `⟨k⟩` and a cell of `I`. -/
abbrev shapeCard : ℕ := ((cutSmash n (FinPtd.ofGamma.{0}.obj k)).obj (op (DeltaN.of I))).card

/-- The indices: a pointed set under `⟨k⟩` and an object over `I`. -/
abbrev ShapeIndex : Type :=
  Under (FinPtd.ofGamma.{0}.obj k) × (Over (DeltaN.of.{0} I))ᵒᵖ

/-- The pointed sets of pairs at the indices. -/
abbrev shapeBase : ShapeIndex n k I ⥤ FinPtd.{0} :=
  (Under.forget (FinPtd.ofGamma.{0}.obj k)).prod
    ((Over.forget (DeltaN.of.{0} I)).op ⋙ DeltaN.cut.{0} n) ⋙ FinPtd.smash

/-- The pointed maps to the pairs at an index. -/
def shapePoint : (Functor.const (ShapeIndex n k I)).obj (FinPtd.of.{0} (shapeCard n k I)) ⟶
    shapeBase n k I where
  app a := FinPtd.smash.map
    (CategoryTheory.Prod.mkHom a.1.hom ((DeltaN.cut.{0} n).map a.2.unop.hom.op))
  naturality a b f := by
    refine (Category.id_comp _).trans (Eq.trans ?_ (FinPtd.smash.map_comp _ _))
    refine congrArg FinPtd.smash.map (Prod.ext (Under.w f.1).symm ?_)
    change (DeltaN.cut.{0} n).map b.2.unop.hom.op =
      (DeltaN.cut.{0} n).map a.2.unop.hom.op ≫ (DeltaN.cut.{0} n).map f.2.unop.left.op
    rw [← Functor.map_comp, ← op_comp, Over.w]

/-- The index of the two identities. -/
abbrev shapeInit : ShapeIndex n k I := (underInit k, op (Over.mk (𝟙 (DeltaN.of.{0} I))))

/-- The maps from the index of the two identities. -/
def shapeInitHom (a : ShapeIndex n k I) : shapeInit n k I ⟶ a :=
  CategoryTheory.Prod.mkHom (underInitHom k a.1)
    (Over.homMk a.2.unop.hom : a.2.unop ⟶ Over.mk (𝟙 (DeltaN.of.{0} I))).op

/-- The maps from the index of the two identities are compatible with all maps. -/
theorem shapeInitHom_comp {a b : ShapeIndex n k I} (f : a ⟶ b) :
    shapeInitHom n k I a ≫ f = shapeInitHom n k I b := by
  refine Prod.ext (underInitHom_comp k f.1) (Quiver.Hom.unop_inj ?_)
  ext : 1
  exact Over.w f.2.unop

/-- At the two identities the pointed map is the identity. -/
theorem shapePoint_init :
    (shapePoint n k I).app (shapeInit n k I) = 𝟙 (FinPtd.of.{0} (shapeCard n k I)) := by
  change FinPtd.smash.map (CategoryTheory.Prod.mkHom (𝟙 _) ((DeltaN.cut.{0} n).map (𝟙 _))) = _
  rw [CategoryTheory.Functor.map_id]
  exact FinPtd.smash.map_id _

/-- A family at the two identities, pushed forward along a map of `⟨k⟩` and a morphism to
`I`. -/
def shapeFunctor : Under (FinPtd.ofGamma.{0}.obj k) ×
    ((Over (DeltaN.of.{0} I))ᵒᵖ × Fibre A (shapeCard n k I)) ⥤ LabFam A :=
  prod.inverseAssociator _ _ _ ⋙ liftFunctor (shapeBase n k I) (shapePoint n k I)

variable (A) in
/-- The pushforwards, as a map of two variables. -/
def shapePairing : gammaUnder.{0}.obj (op k) ⊗
    (NDelta.over.{0} I ⊗ nerve (Fibre A (shapeCard n k I))) ⟶ nerve (LabFam A) :=
  gammaUnder.{0}.obj (op k) ◁ nerveProd _ _ ≫
    nerveProd (Under (FinPtd.ofGamma.{0}.obj k))
      ((Over (DeltaN.of.{0} I))ᵒᵖ × Fibre A (shapeCard n k I)) ≫
    nerveMap (shapeFunctor n k I)

/-- The pushforwards lie over the base of the power. -/
theorem shapePairing_comp : shapePairing A n k I ≫ proj A =
    gammaUnder.{0}.obj (op k) ◁ (fst _ _ ≫ NDelta.overProj I) ≫ gammaBase.{0} n k := by
  ext Δ σ
  rfl

variable (A) in
/-- The pushforwards, as a map to the ambient simplicial set of the power. -/
noncomputable def shapeAmbient : NDelta.over.{0} I ⊗ nerve (Fibre A (shapeCard n k I)) ⟶
    (ihom (gammaUnder.{0}.obj (op k))).obj (nerve (LabFam A)) ⊗ NDelta.{0} n :=
  lift (MonoidalClosed.curry (shapePairing A n k I)) (fst _ _ ≫ NDelta.overProj I)

/-- The pushforwards are simplices of the power. -/
theorem range_shapeAmbient_le :
    Subcomplex.range (shapeAmbient A n k I) ≤ deltaPower (proj A) n k := by
  rintro Δ _ ⟨z, rfl⟩
  refine ⟨?_, ?_⟩
  · have e : MonoidalClosed.curry (shapePairing A n k I) ≫
        (ihom (gammaUnder.{0}.obj (op k))).map (proj A) =
        (fst _ _ ≫ NDelta.overProj I) ≫ MonoidalClosed.curry (gammaBase.{0} n k) := by
      rw [← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left,
        shapePairing_comp]
    exact congrArg (fun φ : NDelta.over.{0} I ⊗ nerve (Fibre A (shapeCard n k I)) ⟶ _ =>
      φ.app Δ z) e
  · have hg : Subcomplex.range (MonoidalClosed.curry (shapePairing A n k I)) ≤
        fullSubcomplex ((ihom (gammaUnder.{0}.obj (op k))).obj (nerve (LabFam A)))
          {x | ∀ e : (gammaUnder.{0}.obj (op k)) _⦋1⦌,
            IsCoCartesianEdge (proj A) (((homVertexEquiv _ _).symm x).app _ e)} :=
      range_le_fullSubcomplex _ fun y e => by
        rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry]
        obtain ⟨a, x⟩ := y
        obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective a
        obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective x
        obtain ⟨u, v, f, rfl⟩ := ComposableArrows.mk₁_surjective e
        have h : (lift (𝟙 (gammaUnder.{0}.obj (op k)))
            (SSet.const ((ComposableArrows.mk₀ a, ComposableArrows.mk₀ x) :
              (NDelta.over.{0} I ⊗ nerve (Fibre A (shapeCard n k I))) _⦋0⦌)) ≫
              shapePairing A n k I).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
            ComposableArrows.mk₁ ((liftFunctor (shapeBase n k I) (shapePoint n k I)).map
              (CategoryTheory.Prod.mkHom
                (CategoryTheory.Prod.mkHom f (𝟙 a) : (u, a) ⟶ (v, a)) (𝟙 x))) := by
          refine (congrArg ((nerveMap (shapeFunctor n k I)).app (op ⦋1⦌)) ?_).trans
            (nerveMap_app_mk₁ _ (CategoryTheory.Prod.mkHom f (𝟙 (a, x))))
          exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
        have hp := isPushHom_liftFunctor (A := A) (shapeBase n k I) (shapePoint n k I)
          (CategoryTheory.Prod.mkHom f (𝟙 a) : (u, a) ⟶ (v, a)) x
        exact h.symm ▸ isCoCartesianEdge_mk₁ _ hp.1 hp.2
    exact hg Δ ⟨z, rfl⟩

variable (A) in
/-- The map from the families at the two identities to the maps from the objects over `I` to
the power. -/
noncomputable def shapeAlg : nerve (Fibre A (shapeCard n k I)) ⟶
    (ihom (NDelta.over.{0} I)).obj (deltaPower (proj A) n k : SSet.{0}) :=
  MonoidalClosed.curry (Subcomplex.lift (shapeAmbient A n k I) (range_shapeAmbient_le n k I))

/-- The algebra followed by the inclusion of the power. -/
theorem shapeAlg_ι :
    shapeAlg A n k I ≫ (ihom (NDelta.over.{0} I)).map (deltaPower (proj A) n k).ι =
      MonoidalClosed.curry (shapeAmbient A n k I) := by
  rw [shapeAlg, ← MonoidalClosed.curry_natural_right, Subcomplex.lift_ι]

/-- At the two identities the pushforward is the family. -/
theorem shapePairing_init :
    lift (SSet.const (nerveEquiv.symm (underInit k) : (gammaUnder.{0}.obj (op k)) _⦋0⦌))
      (lift (SSet.const (nerveEquiv.symm (op (Over.mk (𝟙 (DeltaN.of.{0} I)))) :
        (NDelta.over.{0} I) _⦋0⦌)) (𝟙 _)) ≫ shapePairing A n k I =
      nerveMap (fibreIncl (shapeCard n k I)) := by
  rw [← sectR_liftFunctor (A := A) (shapeBase n k I) (shapePoint n k I)
    (i := shapeInit n k I) rfl (heq_of_eq (shapePoint_init n k I))]
  ext Δ σ
  rfl

/-! ### Naturality -/

/-- A map of labels carries the pushforwards to the pushforwards. -/
theorem shapePairing_mapLab (φ : A →+ B) :
    gammaUnder.{0}.obj (op k) ◁ (NDelta.over.{0} I ◁ nerveMap (mapFibre φ (shapeCard n k I))) ≫
      shapePairing B n k I = shapePairing A n k I ≫ nerveMap (mapLab φ) := by
  have h : (𝟭 (Under (FinPtd.ofGamma.{0}.obj k))).prod
      ((𝟭 (Over (DeltaN.of.{0} I))ᵒᵖ).prod (mapFibre φ (shapeCard n k I))) ⋙
        shapeFunctor (A := B) n k I = shapeFunctor (A := A) n k I ⋙ mapLab φ :=
    congrArg (prod.inverseAssociator _ _ _ ⋙ ·)
      (liftFunctor_mapLab (shapeBase n k I) (shapePoint n k I) φ)
  have h' := congrArg (fun F => gammaUnder.{0}.obj (op k) ◁
    nerveProd (Over (DeltaN.of.{0} I))ᵒᵖ (Fibre A (shapeCard n k I)) ≫
    nerveProd (Under (FinPtd.ofGamma.{0}.obj k)) _ ≫ nerveMap F) h
  refine Eq.trans ?_ (h'.trans ?_)
  · ext Δ σ
    rfl
  · ext Δ σ
    rfl

variable {I} in
/-- Restricting along a morphism of shapes pushes the families forward along its cut. -/
theorem shapePairing_over {I' : Fin n → SimplexCategory} (g : DeltaN.of.{0} I' ⟶ DeltaN.of I) :
    gammaUnder.{0}.obj (op k) ◁ (NDelta.over.{0} I' ◁
      nerveMap (pushFunctor ((cutSmash n (FinPtd.ofGamma.{0}.obj k)).map g.op))) ≫
        shapePairing A n k I' =
      gammaUnder.{0}.obj (op k) ◁ (nerveMap (Over.map g).op ▷ _) ≫ shapePairing A n k I := by
  let F := (𝟭 (Under (FinPtd.ofGamma.{0}.obj k))).prod (Over.map g).op
  let c' : (Functor.const (ShapeIndex n k I')).obj (FinPtd.of.{0} (shapeCard n k I)) ⟶
      shapeBase n k I' := Functor.whiskerLeft F (shapePoint n k I)
  have h1 : F.prod (𝟭 (Fibre A (shapeCard n k I))) ⋙
      liftFunctor (shapeBase n k I) (shapePoint n k I) = liftFunctor (shapeBase n k I') c' := rfl
  have h2 := liftFunctor_reindex (A := A) (shapeBase n k I') (shapePoint n k I') (𝟭 _)
    (N' := shapeCard n k I) ((cutSmash n (FinPtd.ofGamma.{0}.obj k)).map g.op) (shapeBase n k I') c'
    rfl fun j => heq_of_eq (by
      change FinPtd.smash.map
          (CategoryTheory.Prod.mkHom j.1.hom ((DeltaN.cut.{0} n).map (j.2.unop.hom ≫ g).op)) =
        FinPtd.smash.map (CategoryTheory.Prod.mkHom (𝟙 _) ((DeltaN.cut.{0} n).map g.op)) ≫
          FinPtd.smash.map (CategoryTheory.Prod.mkHom j.1.hom
            ((DeltaN.cut.{0} n).map j.2.unop.hom.op))
      rw [← FinPtd.smash.map_comp, op_comp, Functor.map_comp]
      exact congrArg FinPtd.smash.map (Prod.ext (Category.id_comp _).symm rfl))
  have h' := congrArg (fun F => gammaUnder.{0}.obj (op k) ◁
    nerveProd (Over (DeltaN.of.{0} I'))ᵒᵖ (Fibre A (shapeCard n k I)) ≫
    nerveProd (Under (FinPtd.ofGamma.{0}.obj k)) _ ≫
      nerveMap (prod.inverseAssociator _ _ _ ⋙ F)) (h2.trans h1.symm)
  refine Eq.trans ?_ (h'.trans ?_)
  · ext Δ σ
    rfl
  · ext Δ σ
    rfl

/-- The maps of `Γ` push the families forward. -/
theorem shapePairing_gamma {k' : HigherCat.SegalGamma} (f : k ⟶ k') :
    gammaUnder.{0}.obj (op k') ◁ (NDelta.over.{0} I ◁
      nerveMap (pushFunctor (((Functor.curry.obj FinPtd.smash.{0}).map
        (FinPtd.ofGamma.{0}.map f)).app ((DeltaN.cut.{0} n).obj (op (DeltaN.of I)))))) ≫
        shapePairing A n k' I =
      gammaUnder.{0}.map f.op ▷ _ ≫ shapePairing A n k I := by
  let F := (Under.map (FinPtd.ofGamma.{0}.map f)).prod (𝟭 (Over (DeltaN.of.{0} I))ᵒᵖ)
  let c' : (Functor.const (ShapeIndex n k' I)).obj (FinPtd.of.{0} (shapeCard n k I)) ⟶
      shapeBase n k' I := Functor.whiskerLeft F (shapePoint n k I)
  have h1 : F.prod (𝟭 (Fibre A (shapeCard n k I))) ⋙
      liftFunctor (shapeBase n k I) (shapePoint n k I) = liftFunctor (shapeBase n k' I) c' := rfl
  have h2 := liftFunctor_reindex (A := A) (shapeBase n k' I) (shapePoint n k' I) (𝟭 _)
    (N' := shapeCard n k I) (((Functor.curry.obj FinPtd.smash.{0}).map
      (FinPtd.ofGamma.{0}.map f)).app ((DeltaN.cut.{0} n).obj (op (DeltaN.of I))))
    (shapeBase n k' I) c' rfl fun j => heq_of_eq (by
      refine Eq.trans ?_ (FinPtd.smash.map_comp _ _)
      exact congrArg FinPtd.smash.map (Prod.ext rfl (Category.id_comp _).symm))
  have h' := congrArg (fun F => gammaUnder.{0}.obj (op k') ◁
    nerveProd (Over (DeltaN.of.{0} I))ᵒᵖ (Fibre A (shapeCard n k I)) ≫
    nerveProd (Under (FinPtd.ofGamma.{0}.obj k')) _ ≫
      nerveMap (prod.inverseAssociator _ _ _ ⋙ F)) (h2.trans h1.symm)
  refine Eq.trans ?_ (h'.trans ?_)
  · ext Δ σ
    rfl
  · ext Δ σ
    rfl

end Shape

end LabFam

end InfinityCat
