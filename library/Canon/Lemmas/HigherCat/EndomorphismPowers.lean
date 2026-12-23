import Canon.Lemmas.HigherCat.DeltaPowerPush
import Canon.Lemmas.HigherCat.LabelledPowers
import Canon.Lemmas.InfinityCat.EndomorphismFamilies

/-!
# The powers of the families of endomorphisms of a unit object

With no tensor products used, the `m`-th power of the families of endomorphisms with values in
a monoid `A` without nonzero invertible elements is the nerve of the category with one object
and the endomorphisms of the family at the identity of `⟨m⟩`: a section made of coCartesian
edges has no endomorphisms, and a map of sections is determined by its value there.

## Main results

* `InfinityCat.EndFam.powerIso`
* `InfinityCat.EndFam.deltaPowerPush_fromPower`
* `InfinityCat.EndFam.fibre_iso_eq_eqToHom`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open PropFam (underInit underInitHom underInitHom_comp underInitVertex deltaPowerEval
  deltaPowerEval_comp)

namespace EndFam

variable {A B : Type} [AddCommMonoid A] [AddCommMonoid B]

section Functors

variable {U J : Type} [Category.{0} U] [Category.{0} J]

/-- A diagram of families indexed by a product, all of whose maps out of an index with a map
to every other have no endomorphisms, is determined by its pointed maps and by its restriction
to that index. -/
theorem functor_ext_of_lab_eq_zero {i : U} (t : ∀ a, i ⟶ a)
    (ht : ∀ {a b : U} (u : a ⟶ b), t a ≫ u = t b) {F G : U × J ⥤ EndFam A}
    (hidx : F ⋙ index A = G ⋙ index A)
    (hF : ∀ a j, (F.map (CategoryTheory.Prod.mkHom (t a) (𝟙 j))).lab = 0)
    (hG : ∀ a j, (G.map (CategoryTheory.Prod.mkHom (t a) (𝟙 j))).lab = 0)
    (hi : CategoryTheory.Prod.sectR i J ⋙ F = CategoryTheory.Prod.sectR i J ⋙ G) : F = G := by
  have hobj : ∀ x, F.obj x = G.obj x := fun x =>
    EndFam.ext (congrArg ULift.down (Functor.congr_obj hidx x))
  have key : ∀ {X Y X' Y' : EndFam A}, X = X' → Y = Y' → ∀ {f : X ⟶ Y} {g : X' ⟶ Y'},
      HEq f.map g.map → HEq f.lab g.lab → HEq f g := by
    intro X Y X' Y' hX hY f g h h'
    subst hX hY
    exact heq_of_eq (hom_ext (eq_of_heq h) (eq_of_heq h'))
  refine CategoryTheory.Functor.hext hobj ?_
  rintro ⟨a, j⟩ ⟨b, j'⟩ w
  refine key (hobj _) (hobj _)
    (congr_arg_heq (fun K : U × J ⥤ FinPtd.{0} => K.map w) hidx) ?_
  have sq : ∀ K : U × J ⥤ EndFam A,
      (∀ a j, (K.map (CategoryTheory.Prod.mkHom (t a) (𝟙 j))).lab = 0) →
      (K.map w).lab = SumFam.push (K.map (CategoryTheory.Prod.mkHom (t b) (𝟙 j'))).map
        (K.map (CategoryTheory.Prod.mkHom (𝟙 i) w.2)).lab := fun K hK => by
    have h : K.map (CategoryTheory.Prod.mkHom (t a) (𝟙 j)) ≫ K.map w =
        K.map (CategoryTheory.Prod.mkHom (𝟙 i) w.2) ≫
          K.map (CategoryTheory.Prod.mkHom (t b) (𝟙 j')) := by
      rw [← K.map_comp, ← K.map_comp]
      exact congrArg K.map (Prod.ext ((ht w.1).trans (Category.id_comp _).symm)
        ((Category.id_comp _).trans (Category.comp_id _).symm))
    refine ((lab_comp_of_eq_zero _ (hK a j) _).symm.trans (congrArg Hom.lab h)).trans ?_
    change _ + _ = _
    rw [hK b j', zero_add]
  rw [sq F hF, sq G hG]
  have pushKey : ∀ {c c' d d' : ℕ}, c = c' → d = d' → ∀ {α : Fin c → Option (Fin d)}
      {α' : Fin c' → Option (Fin d')} {x : Fin c → A} {x' : Fin c' → A},
      HEq α α' → HEq x x' → HEq (SumFam.push α x) (SumFam.push α' x') := by
    intro c c' d d' hc hd α α' x x' h h'
    subst hc hd
    rw [eq_of_heq h, eq_of_heq h']
  exact pushKey (congrArg EndFam.card (hobj (i, j'))) (congrArg EndFam.card (hobj (b, j')))
    (congr_arg_heq (fun K : U × J ⥤ FinPtd.{0} =>
      K.map (CategoryTheory.Prod.mkHom (t b) (𝟙 j'))) hidx)
    (congr_arg_heq (fun K : J ⥤ EndFam A => (K.map w.2).lab) hi)

/-- Two maps of two variables to the families, the first variable running through a category
with an object with a map to every other, made of coCartesian edges along these maps at each
vertex of the second variable, are equal if they agree at that object. -/
theorem tensor_hom_ext_of_isCoCartesianEdge (hA : ∀ a b : A, a + b = 0 → a = 0) {i : U}
    (t : ∀ a, i ⟶ a) (ht : ∀ {a b : U} (u : a ⟶ b), t a ≫ u = t b)
    {Z : SSet.{0}} {f g : nerve U ⊗ Z ⟶ nerve (EndFam A)} (hfg : f ≫ proj A = g ≫ proj A)
    (hf : ∀ (z : Z _⦋0⦌) a, IsCoCartesianEdge (proj A)
      ((CartesianMonoidalCategory.lift (𝟙 _) (SSet.const z) ≫ f).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (t a))))
    (hg : ∀ (z : Z _⦋0⦌) a, IsCoCartesianEdge (proj A)
      ((CartesianMonoidalCategory.lift (𝟙 _) (SSet.const z) ≫ g).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (t a))))
    (h₀ : CartesianMonoidalCategory.lift
        (SSet.const (nerveEquiv.symm i : (nerve U) _⦋0⦌)) (𝟙 Z) ≫ f =
      CartesianMonoidalCategory.lift
        (SSet.const (nerveEquiv.symm i : (nerve U) _⦋0⦌)) (𝟙 Z) ≫ g) :
    f = g := by
  refine nerve_hom_ext_of_edges ?_
  rintro ⟨s, w⟩
  obtain ⟨a, b, u, rfl⟩ := ComposableArrows.mk₁_surjective s
  let J := ULift.{0} (Fin 2)
  let k : nerve J ⟶ Z := (stdSimplex.isoNerve.{0} 1).inv ≫ SSet.yonedaEquiv.symm w
  let r : nerve (U × J) ⟶ nerve U ⊗ Z :=
    CartesianMonoidalCategory.lift (nerveMap (CategoryTheory.Prod.fst _ _))
      (nerveMap (CategoryTheory.Prod.snd _ _) ≫ k)
  have hr : r.app (op ⦋1⦌) (ComposableArrows.mk₁ (CategoryTheory.Prod.mkHom
      (X₁ := a) (X₂ := b) (Y₁ := (⟨0⟩ : J)) (Y₂ := (⟨1⟩ : J)) u (homOfLE (Fin.zero_le 1)))) =
      (ComposableArrows.mk₁ u, w) := by
    refine Prod.ext (nerveMap_app_mk₁ _ _) ?_
    change (SSet.yonedaEquiv.symm w).app _ _ = w
    refine (congrArg ((SSet.yonedaEquiv.symm w).app (op ⦋1⦌)) ?_).trans
      (SSet.yonedaEquiv.apply_symm_apply w)
    refine stdSimplex.ext _ _ fun i => ?_
    fin_cases i <;> rfl
  suffices h : r ≫ f = r ≫ g from ((congrArg (f.app (op ⦋1⦌)) hr).symm.trans
    (congrArg (fun φ : nerve (U × J) ⟶ nerve (EndFam A) =>
      φ.app (op ⦋1⦌) _) h)).trans (congrArg (g.app (op ⦋1⦌)) hr)
  rw [← nerveMap_functorOfNerveMap (r ≫ f), ← nerveMap_functorOfNerveMap (r ≫ g)]
  refine congrArg nerveMap ?_
  have hpush : ∀ φ : nerve U ⊗ Z ⟶ nerve (EndFam A),
      (∀ (z : Z _⦋0⦌) c, IsCoCartesianEdge (proj A)
        ((CartesianMonoidalCategory.lift (𝟙 _) (SSet.const z) ≫ φ).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (t c)))) →
      ∀ (c : U) (j : J),
        ((functorOfNerveMap (r ≫ φ)).map (CategoryTheory.Prod.mkHom (t c) (𝟙 j))).lab = 0 := by
    intro φ hφ c j
    refine lab_eq_zero_of_isCoCartesianEdge hA _ ?_
    rw [← nerveMap_app_mk₁, nerveMap_functorOfNerveMap]
    have h1 : r.app (op ⦋1⦌) (ComposableArrows.mk₁ (CategoryTheory.Prod.mkHom (t c) (𝟙 j))) =
        (CartesianMonoidalCategory.lift (𝟙 (nerve U))
          (SSet.const (k.app (op ⦋0⦌) (ComposableArrows.mk₀ j)))).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (t c)) := by
      refine Prod.ext (nerveMap_app_mk₁ _ _) ?_
      refine Eq.trans ?_ (NatTrans.naturality_apply k
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (ComposableArrows.mk₀ j))
      exact congrArg (k.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
    exact (congrArg (φ.app (op ⦋1⦌)) h1).symm ▸ hφ _ _
  refine functor_ext_of_lab_eq_zero t ht ?_ (hpush f hf) (hpush g hg) ?_
  · apply eq_of_nerveMap_eq
    rw [nerveMap_comp', nerveMap_comp', nerveMap_functorOfNerveMap, nerveMap_functorOfNerveMap,
      Category.assoc, Category.assoc]
    exact congrArg (r ≫ ·) hfg
  · apply eq_of_nerveMap_eq
    rw [nerveMap_comp', nerveMap_comp', nerveMap_functorOfNerveMap, nerveMap_functorOfNerveMap]
    have hs : nerveMap (CategoryTheory.Prod.sectR i J) ≫ r =
        k ≫ CartesianMonoidalCategory.lift
          (SSet.const (nerveEquiv.symm i : (nerve U) _⦋0⦌)) (𝟙 Z) := by
      apply CartesianMonoidalCategory.hom_ext <;> ext d σ <;> rfl
    rw [← Category.assoc, ← Category.assoc, hs]
    exact (Category.assoc _ _ _).trans
      ((congrArg (k ≫ ·) h₀).trans (Category.assoc _ _ _).symm)

end Functors

/-! ### The power -/

section Power

variable (A) (m : HigherCat.SegalGamma)

/-- The functor sending an index and endomorphisms of the family at the identity of `⟨m⟩` to
the index with their pushforwards. -/
def powerFunctor : Under (FinPtd.ofGamma.{0}.obj m) × Fibre A (LabFam.powerCard m) ⥤ EndFam A where
  obj p := ⟨((gammaBaseFunctor m).obj p.1).card⟩
  map {_ q} uf := ⟨(gammaBaseFunctor m).map uf.1, SumFam.push ((LabFam.powerPoint m).app q.1) uf.2⟩
  map_id p := hom_ext ((gammaBaseFunctor m).map_id p.1) (LabFam.push_zero _)
  map_comp {p q r} f g := hom_ext ((gammaBaseFunctor m).map_comp f.1 g.1) (by
    change SumFam.push ((LabFam.powerPoint m).app r.1) ((show Fin (LabFam.powerCard m) → A from g.2) + (show Fin (LabFam.powerCard m) → A from f.2)) =
      SumFam.push ((LabFam.powerPoint m).app r.1) (show Fin (LabFam.powerCard m) → A from g.2) +
        SumFam.push ((gammaBaseFunctor m).map g.1)
          (SumFam.push ((LabFam.powerPoint m).app q.1) (show Fin (LabFam.powerCard m) → A from f.2))
    rw [LabFam.push_add, ← SumFam.push_bind]
    exact congrArg (fun α => _ + SumFam.push α (show Fin (LabFam.powerCard m) → A from f.2))
      (((LabFam.powerPoint m).naturality g.1).symm.trans (Category.id_comp _)).symm)

/-- The pairing of an index and endomorphisms at the identity of `⟨m⟩`. -/
def powerPairing : gammaUnder.{0}.obj (op m) ⊗ nerve (Fibre A (LabFam.powerCard m)) ⟶
    nerve (EndFam A) :=
  nerveProd (Under (FinPtd.ofGamma.{0}.obj m)) (Fibre A (LabFam.powerCard m)) ≫
    nerveMap (powerFunctor A m)

/-- The map from the nerve of the endomorphisms at the identity of `⟨m⟩` to the power. -/
noncomputable def toPower :
    nerve (Fibre A (LabFam.powerCard m)) ⟶ (deltaPower (proj A) 0 m : SSet.{0}) :=
  Subcomplex.lift (CartesianMonoidalCategory.lift (MonoidalClosed.curry (powerPairing A m))
      (SSet.const (NDelta.pt.{0} fun k : Fin 0 => k.elim0)))
    (range_lift_le_deltaPower_zero m (proj A) _ _
      (by rw [MonoidalClosed.uncurry_curry]; rfl)
      (fun z e => by
        obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective z
        obtain ⟨a, b, u, rfl⟩ := ComposableArrows.mk₁_surjective e
        rw [MonoidalClosed.uncurry_curry]
        have h : (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (ComposableArrows.mk₀ x)) ≫
            powerPairing A m).app (op ⦋1⦌) (ComposableArrows.mk₁ u) =
            ComposableArrows.mk₁ ((powerFunctor A m).map
              (CategoryTheory.Prod.mkHom u (𝟙 x))) := by
          refine (congrArg ((nerveMap (powerFunctor A m)).app (op ⦋1⦌)) ?_).trans
            (nerveMap_app_mk₁ _ _)
          exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
        exact h.symm ▸ isCoCartesianEdge_mk₁ _ (LabFam.push_zero _)))

/-- The map from the power to the endomorphisms at the identity of `⟨m⟩`. -/
noncomputable def fromPower :
    (deltaPower (proj A) 0 m : SSet.{0}) ⟶ nerve (Fibre A (LabFam.powerCard m)) :=
  Subcomplex.lift (deltaPowerEval m) (range_le_fibre (proj A) _ _ (deltaPowerEval_comp m _)) ≫
    (fibreIso (LabFam.powerCard m)).inv

variable {A}

/-- The value at the identity of `⟨m⟩`. -/
@[reassoc]
theorem fromPower_fibreIncl :
    fromPower A m ≫ nerveMap (fibreIncl (LabFam.powerCard m)) = deltaPowerEval m := by
  refine (congrArg (fromPower A m ≫ ·) (fibreIso_hom_ι (LabFam.powerCard m)).symm).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (Subcomplex.lift _ _ ≫ ·)
    (Iso.inv_hom_id_assoc _ _)).trans (Subcomplex.lift_ι _ _))

/-- The pairing at the identity of `⟨m⟩` is the inclusion. -/
theorem lift_const_powerPairing :
    CartesianMonoidalCategory.lift (SSet.const (underInitVertex.{0} m)) (𝟙 _) ≫
      powerPairing A m = nerveMap (fibreIncl (LabFam.powerCard m)) := by
  have h : CartesianMonoidalCategory.lift (SSet.const (underInitVertex.{0} m))
      (𝟙 (nerve (Fibre A (LabFam.powerCard m)))) ≫
      nerveProd (Under (FinPtd.ofGamma.{0}.obj m)) (Fibre A (LabFam.powerCard m)) =
      nerveMap (Functor.prod' ((Functor.const _).obj (underInit m)) (𝟭 _)) := by
    ext d σ
    rfl
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap _) h).trans
    ((nerveMap_comp' _ _).symm.trans (congrArg nerveMap ?_)))
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun x y f => heq_of_eq (hom_ext
    ((gammaBaseFunctor m).map_id _) ?_)
  have hid : (LabFam.powerPoint m).app (underInit m) = some :=
    (congrArg (gammaBaseFunctor m).map
      (show underInitHom m (underInit m) = 𝟙 _ from rfl)).trans ((gammaBaseFunctor m).map_id _)
  exact (congrArg (fun α => SumFam.push α (f : Fin _ → A)) hid).trans (SumFam.push_some _)

/-- The value of the section of endomorphisms is their value. -/
theorem toPower_fromPower : toPower A m ≫ fromPower A m = 𝟙 _ := by
  have hmono : Mono (nerveMap (fibreIncl (A := A) (LabFam.powerCard m))) := by
    rw [← fibreIso_hom_ι]
    infer_instance
  rw [← cancel_mono (nerveMap (fibreIncl (A := A) (LabFam.powerCard m))), Category.assoc,
    fromPower_fibreIncl, Category.id_comp, ← lift_const_powerPairing m, deltaPowerEval,
    toPower, Subcomplex.lift_ι_assoc, lift_fst_assoc, ← HigherCat.lift_const_comp_uncurry,
    MonoidalClosed.uncurry_curry]

/-- A section is the one of its value at the identity of `⟨m⟩`. -/
theorem fromPower_toPower (hA : ∀ a b : A, a + b = 0 → a = 0) :
    fromPower A m ≫ toPower A m = 𝟙 _ := by
  apply deltaPower_zero_hom_ext m (proj A)
  rw [Category.assoc, toPower, Subcomplex.lift_ι_assoc, lift_fst, Category.id_comp]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  have hV := uncurry_comp_deltaPower_zero m (proj A) (𝟙 _)
  rw [Category.id_comp] at hV
  have hto : MonoidalClosed.uncurry (toPower A m ≫ (deltaPower (proj A) 0 m).ι ≫ fst _ _) =
      powerPairing A m := by
    rw [toPower, Subcomplex.lift_ι_assoc, lift_fst, MonoidalClosed.uncurry_curry]
  refine tensor_hom_ext_of_isCoCartesianEdge hA (underInitHom m)
    (fun u => underInitHom_comp m u) ?_ (fun z a => ?_) (fun z a => ?_) ?_
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ hV.symm)
    exact whiskerLeft_fst_assoc (gammaUnder.{0}.obj (op m)) (fromPower A m) (gammaBaseMap m)
  · have h := isCoCartesianEdge_deltaPower_zero m (proj A) (toPower A m)
      ((fromPower A m).app _ z) (ComposableArrows.mk₁ (underInitHom m a))
    rw [hto] at h
    have hl : CartesianMonoidalCategory.lift (𝟙 (gammaUnder.{0}.obj (op m))) (SSet.const z) ≫
        (gammaUnder.{0}.obj (op m) ◁ fromPower A m) =
        CartesianMonoidalCategory.lift (𝟙 _) (SSet.const ((fromPower A m).app _ z)) := by
      rw [lift_whiskerLeft, const_comp]
    exact (congrArg (fun φ => (φ ≫ powerPairing A m).app (op ⦋1⦌) _) hl).symm ▸ h
  · have h := isCoCartesianEdge_deltaPower_zero m (proj A) (𝟙 _) z
      (ComposableArrows.mk₁ (underInitHom m a))
    rwa [Category.id_comp] at h
  · refine Eq.trans ?_ (PropFam.deltaPowerEval_eq m (proj A))
    rw [← fromPower_fibreIncl, ← lift_const_powerPairing m]
    ext Δ z
    rfl

/-- With no tensor products used, the `m`-th power is the nerve of the endomorphisms at the
identity of `⟨m⟩`. -/
noncomputable def powerIso (hA : ∀ a b : A, a + b = 0 → a = 0) :
    (deltaPower (proj A) 0 m : SSet.{0}) ≅ nerve (Fibre A (LabFam.powerCard m)) where
  hom := fromPower A m
  inv := toPower A m
  hom_inv_id := fromPower_toPower m hA
  inv_hom_id := toPower_fromPower m

end Power

/-! ### Maps of monoids -/

/-- A map of monoids on the endomorphisms of a family. -/
def mapFibre (φ : A →+ B) (n : ℕ) : Fibre A n ⥤ Fibre B n where
  obj _ := ⟨⟩
  map f := fun b => φ (f b)
  map_id _ := funext fun _ => φ.map_zero
  map_comp f g := funext fun b => φ.map_add (g b) (f b)

/-- Evaluation at the identity of `⟨m⟩` commutes with a map of monoids. -/
theorem deltaPowerPush_fromPower (φ : A →+ B) (m : HigherCat.SegalGamma)
    (hA : ∀ a b : A, a + b = 0 → a = 0) :
    deltaPowerPush (q := proj A) (r := proj B) (F := nerveMap (mapLab φ)) rfl
        (isCoCartesianEdge_mapLab φ hA) 0 m ≫ fromPower B m =
      fromPower A m ≫ nerveMap (mapFibre φ (LabFam.powerCard m)) := by
  have hmono : Mono (nerveMap (fibreIncl (A := B) (LabFam.powerCard m))) := by
    rw [← fibreIso_hom_ι]
    infer_instance
  rw [← cancel_mono (nerveMap (fibreIncl (A := B) (LabFam.powerCard m))), Category.assoc,
    fromPower_fibreIncl, Category.assoc]
  have h : nerveMap (mapFibre φ (LabFam.powerCard m)) ≫
      nerveMap (fibreIncl (LabFam.powerCard m)) =
      nerveMap (fibreIncl (LabFam.powerCard m)) ≫ nerveMap (mapLab φ) := rfl
  rw [h, fromPower_fibreIncl_assoc, PropFam.deltaPowerEval, PropFam.deltaPowerEval]
  refine (deltaPowerPush_ι_assoc _ _ 0 m _).trans ?_
  rw [whiskerRight_fst_assoc, ihom_map_comp_evAt, Category.assoc, Category.assoc]

/-- If no element but `0` has a negative, an isomorphism of a family is an identity. -/
theorem fibre_iso_eq_eqToHom (hA : ∀ a b : A, a + b = 0 → a = 0) {n : ℕ} (x y : Fibre A n)
    (f : x ⟶ y) (hf : IsIso f) : ∃ h : x = y, f = eqToHom h := by
  refine ⟨Subsingleton.elim _ _, ?_⟩
  obtain rfl : x = y := Subsingleton.elim _ _
  funext b
  exact hA _ _ (congrFun (IsIso.inv_hom_id f :) b)

end EndFam

end InfinityCat
