import Canon.Lemmas.HigherCat.DeltaPowerLift
import Canon.Lemmas.InfinityCat.LabelledFamiliesMonoidal
import Canon.Lemmas.InfinityCat.NerveColimit

/-!
# The powers of the families with labelled equalities

With no tensor products used, the `m`-th power of the families with labels in a monoid `A`
without nonzero invertible elements is the nerve of a category: a section over the pointed
finite sets under `⟨m⟩` made of coCartesian edges is the section of pushforwards of its family
at the identity of `⟨m⟩`, and a map between two sections is determined by its value there.

## Main results

* `InfinityCat.nerve_hom_ext_of_edges`: a map to a nerve is determined by its edges.
* `InfinityCat.LabFam.functor_ext_of_isPushHom`: a diagram of families under an initial
  index, all of whose maps out of it are pushforwards, is determined at that index.
* `InfinityCat.LabFam.powerIso`: the `m`-th power, with no tensor products used, is the nerve
  of the category of families at the identity of `⟨m⟩`.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- A map to the nerve of a category is determined by its values on edges. -/
theorem nerve_hom_ext_of_edges {Z : SSet.{0}} {D : Type} [Category.{0} D]
    {f g : Z ⟶ nerve D} (h : ∀ e : Z _⦋1⦌, f.app _ e = g.app _ e) : f = g := by
  have h₀ : ∀ x : Z _⦋0⦌, f.app _ x = g.app _ x := fun x => by
    rw [← δ_comp_σ_self_apply (i := (0 : Fin 1)) x]
    exact (δ_naturality_apply f _ _).trans ((congrArg _ (h _)).trans
      (δ_naturality_apply g _ _).symm)
  ext Δ z
  induction Δ using Opposite.rec with | _ Δ => ?_
  induction Δ using SimplexCategory.rec with | _ m => ?_
  apply (StrictSegal.ofIsStrictSegal (nerve D)).spineInjective
  refine (spine_map_app f z).symm.trans (Eq.trans ?_ (spine_map_app g z))
  exact Path.ext (funext fun i => h₀ _) (funext fun i => h _)

/-- A functor is determined by its map of nerves. -/
theorem eq_of_nerveMap_eq {C D : Type} [Category.{0} C] [Category.{0} D] {F G : C ⥤ D}
    (h : nerveMap F = nerveMap G) : F = G := by
  refine CategoryTheory.Functor.ext
    (fun x => congrArg (fun φ : nerve C ⟶ nerve D =>
      (φ.app (op ⦋0⦌) (ComposableArrows.mk₀ x) : ComposableArrows D 0).obj 0) h) fun x y f => ?_
  have h1 := congrArg (fun φ : nerve C ⟶ nerve D => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) h
  obtain ⟨h₁, h₂, hf⟩ := (mk₁_eq_mk₁_iff _ _).1
    ((nerveMap_app_mk₁ F f).symm.trans (h1.trans (nerveMap_app_mk₁ G f)))
  exact hf

namespace LabFam

variable {A : Type} [AddCommMonoid A]

/-- A morphism without labels onto the pushforward of its source. -/
def IsPushHom {X Y : LabFam A} (f : X ⟶ Y) : Prop :=
  (∀ b, SumFam.push f.map X.mem b = Y.mem b) ∧ f.lab = 0

/-- Two morphisms onto pushforwards with the same source and the same pointed map are
equal. -/
theorem IsPushHom.eq_and_heq {X X' Y Y' : LabFam A} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (hf : IsPushHom f) (hf' : IsPushHom f') (hX : X = X') (hY : Y.card = Y'.card)
    (hmap : HEq f.map f'.map) : Y = Y' ∧ HEq f f' := by
  subst hX
  obtain ⟨n, y⟩ := Y
  obtain ⟨n', y'⟩ := Y'
  change n = n' at hY
  subst hY
  have hm : f.map = f'.map := eq_of_heq hmap
  obtain rfl : y = y' := funext fun b => (hf.1 b).symm.trans (hm ▸ hf'.1 b)
  exact ⟨rfl, heq_of_eq (hom_ext hm (hf.2.trans hf'.2.symm))⟩

/-- The fourth side of a commutative square whose first side is onto a pushforward is
determined by its pointed map and the other three sides. -/
theorem IsPushHom.square_heq {X X' Y Y' W W' Z Z' : LabFam A} {f : X ⟶ Y} {h : Y ⟶ Z}
    {p : X ⟶ W} {q : W ⟶ Z} {f' : X' ⟶ Y'} {h' : Y' ⟶ Z'} {p' : X' ⟶ W'} {q' : W' ⟶ Z'}
    (hf : IsPushHom f) (hX : X = X') (hY : Y = Y') (hW : W = W') (hZ : Z = Z')
    (hff : HEq f f') (hpp : HEq p p') (hqq : HEq q q') (sq : f ≫ h = p ≫ q)
    (sq' : f' ≫ h' = p' ≫ q') (hmap : HEq h.map h'.map) : HEq h h' := by
  subst hX hY hW hZ
  obtain rfl := eq_of_heq hff
  obtain rfl := eq_of_heq hpp
  obtain rfl := eq_of_heq hqq
  exact heq_of_eq (eq_of_comp_eq f hf.1 hf.2 (eq_of_heq hmap) (sq.trans sq'.symm))

/-- A diagram of families indexed by a product, all of whose maps out of an index with a
map to every other, compatible with all maps, are onto pushforwards, is determined by its
pointed sets and by its restriction to that index. -/
theorem functor_ext_of_isPushHom {U J : Type} [Category.{0} U] [Category.{0} J] {i : U}
    (t : ∀ a, i ⟶ a) (ht : ∀ {a b : U} (u : a ⟶ b), t a ≫ u = t b)
    {F G : U × J ⥤ LabFam A} (hidx : F ⋙ index A = G ⋙ index A)
    (hF : ∀ a j, IsPushHom (F.map (CategoryTheory.Prod.mkHom (t a) (𝟙 j))))
    (hG : ∀ a j, IsPushHom (G.map (CategoryTheory.Prod.mkHom (t a) (𝟙 j))))
    (hi : CategoryTheory.Prod.sectR i J ⋙ F = CategoryTheory.Prod.sectR i J ⋙ G) : F = G := by
  have hobj : ∀ x, F.obj x = G.obj x ∧
      HEq (F.map (CategoryTheory.Prod.mkHom (t x.1) (𝟙 x.2)))
        (G.map (CategoryTheory.Prod.mkHom (t x.1) (𝟙 x.2))) := fun x =>
    (hF x.1 x.2).eq_and_heq (hG x.1 x.2) (Functor.congr_obj hi x.2)
      (congrArg ULift.down (Functor.congr_obj hidx x))
      (congr_arg_heq (fun K : U × J ⥤ FinPtd.{0} =>
        K.map (CategoryTheory.Prod.mkHom (t x.1) (𝟙 x.2))) hidx)
  refine CategoryTheory.Functor.hext (fun x => (hobj x).1) ?_
  rintro ⟨a, j⟩ ⟨b, j'⟩ w
  have sq : ∀ K : U × J ⥤ LabFam A,
      K.map (CategoryTheory.Prod.mkHom (t a) (𝟙 j)) ≫ K.map w =
        K.map (CategoryTheory.Prod.mkHom (𝟙 i) w.2) ≫
          K.map (CategoryTheory.Prod.mkHom (t b) (𝟙 j')) := fun K => by
    rw [← K.map_comp, ← K.map_comp]
    exact congrArg K.map (Prod.ext ((ht w.1).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  exact (hF a j).square_heq (Functor.congr_obj hi j) (hobj (a, j)).1 (Functor.congr_obj hi j')
    (hobj (b, j')).1 (hobj (a, j)).2 (congr_arg_heq (fun K : J ⥤ LabFam A => K.map w.2) hi)
    (hobj (b, j')).2 (sq F) (sq G)
    (congr_arg_heq (fun K : U × J ⥤ FinPtd.{0} => K.map w) hidx)

/-- Two maps of two variables to the families, the first variable running through a category
with an object with a map to every other, made of coCartesian edges along these maps at each
vertex of the second variable, are equal if they agree at that object. -/
theorem tensor_hom_ext_of_isCoCartesianEdge (hA : ∀ a b : A, a + b = 0 → a = 0) {U : Type}
    [Category.{0} U] {i : U} (t : ∀ a, i ⟶ a) (ht : ∀ {a b : U} (u : a ⟶ b), t a ≫ u = t b)
    {Z : SSet.{0}} {f g : nerve U ⊗ Z ⟶ nerve (LabFam A)} (hfg : f ≫ proj A = g ≫ proj A)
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
    (congrArg (fun φ : nerve (U × J) ⟶ nerve (LabFam A) =>
      φ.app (op ⦋1⦌) _) h)).trans (congrArg (g.app (op ⦋1⦌)) hr)
  rw [← nerveMap_functorOfNerveMap (r ≫ f), ← nerveMap_functorOfNerveMap (r ≫ g)]
  refine congrArg nerveMap ?_
  have hpush : ∀ φ : nerve U ⊗ Z ⟶ nerve (LabFam A),
      (∀ (z : Z _⦋0⦌) c, IsCoCartesianEdge (proj A)
        ((CartesianMonoidalCategory.lift (𝟙 _) (SSet.const z) ≫ φ).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (t c)))) →
      ∀ (c : U) (j : J),
        IsPushHom ((functorOfNerveMap (r ≫ φ)).map (CategoryTheory.Prod.mkHom (t c) (𝟙 j))) := by
    intro φ hφ c j
    refine of_isCoCartesianEdge hA _ ?_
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
  refine functor_ext_of_isPushHom t ht ?_ (hpush f hf) (hpush g hg) ?_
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

/-! ### The power -/

section Power

open PropFam (underInit underInitHom underInitHom_comp underInitVertex deltaPowerEval
  deltaPowerEval_comp)

variable (A) (m : HigherCat.SegalGamma)

/-- The number of members of a family at the identity of `⟨m⟩`. -/
abbrev powerCard : ℕ := ((gammaBaseFunctor.{0} m).obj (underInit m)).card

/-- The pointed maps out of the identity of `⟨m⟩`, in the base of the power. -/
def powerPoint : (Functor.const (Under (FinPtd.ofGamma.{0}.obj m))).obj
    (FinPtd.of.{0} (powerCard m)) ⟶ gammaBaseFunctor m where
  app a := (gammaBaseFunctor m).map (underInitHom m a)
  naturality a b u := by
    exact (Category.id_comp _).trans
      ((congrArg _ (underInitHom_comp m u).symm).trans (Functor.map_comp _ _ _))

/-- The section of the pushforwards of each family at the identity of `⟨m⟩`. -/
def powerPairing : gammaUnder.{0}.obj (op m) ⊗ nerve (Fibre A (powerCard m)) ⟶
    nerve (LabFam A) :=
  nerveProd (Under (FinPtd.ofGamma.{0}.obj m)) (Fibre A (powerCard m)) ≫
    nerveMap (liftFunctor (gammaBaseFunctor m) (powerPoint m))

/-- The sections of pushforwards lie over the base of the power. -/
theorem powerPairing_comp : powerPairing A m ≫ proj A = fst _ _ ≫ gammaBaseMap m :=
  rfl

variable {A}

/-- The pushforwards of a family are related by morphisms onto pushforwards. -/
theorem isPushHom_liftFunctor_map {a b : Under (FinPtd.ofGamma.{0}.obj m)} (u : a ⟶ b)
    (x : Fibre A (powerCard m)) :
    IsPushHom ((liftFunctor (A := A) (gammaBaseFunctor m) (powerPoint m)).map
      (CategoryTheory.Prod.mkHom u (𝟙 x))) := by
  refine ⟨fun c => ?_, ?_⟩
  · refine (congrFun (SumFam.push_bind ((powerPoint m).app a) ((gammaBaseFunctor m).map u)
      x.mem) c).symm.trans ?_
    have h : (fun i => ((powerPoint m).app a i).bind ((gammaBaseFunctor m).map u)) =
        (powerPoint m).app b :=
      ((powerPoint m).naturality u).symm.trans (Category.id_comp _)
    exact congrArg (fun α => SumFam.push α x.mem c) h
  · exact congrArg Hom.lab (Category.id_comp (toLift (gammaBaseFunctor m) (powerPoint m) b x))

variable (A) in
/-- The map from the nerve of the category of families at the identity of `⟨m⟩` to the `m`-th
power: a family goes to the section of its pushforwards. -/
noncomputable def toPower :
    nerve (Fibre A (powerCard m)) ⟶ (deltaPower (proj A) 0 m : SSet.{0}) :=
  Subcomplex.lift (CartesianMonoidalCategory.lift (MonoidalClosed.curry (powerPairing A m))
      (SSet.const (NDelta.pt.{0} fun k : Fin 0 => k.elim0)))
    (range_lift_le_deltaPower_zero m (proj A) _ _
      (by rw [MonoidalClosed.uncurry_curry]; exact powerPairing_comp A m)
      (fun z e => by
        obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective z
        obtain ⟨a, b, u, rfl⟩ := ComposableArrows.mk₁_surjective e
        rw [MonoidalClosed.uncurry_curry]
        have h : (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (ComposableArrows.mk₀ x)) ≫
            powerPairing A m).app (op ⦋1⦌) (ComposableArrows.mk₁ u) =
            ComposableArrows.mk₁ ((liftFunctor (gammaBaseFunctor m) (powerPoint m)).map
              (CategoryTheory.Prod.mkHom u (𝟙 x))) := by
          refine (congrArg ((nerveMap (liftFunctor _ _)).app (op ⦋1⦌)) ?_).trans
            (nerveMap_app_mk₁ _ _)
          exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
        exact h.symm ▸ isCoCartesianEdge_mk₁ _ (isPushHom_liftFunctor_map m u x).1
          (isPushHom_liftFunctor_map m u x).2))

/-- The first component of the map to the power is the section of pushforwards. -/
theorem toPower_ι_fst :
    toPower A m ≫ (deltaPower (proj A) 0 m).ι ≫ fst _ _ =
      MonoidalClosed.curry (powerPairing A m) := by
  rw [toPower, Subcomplex.lift_ι_assoc, lift_fst]

/-- The map from the power to the nerve of the category of families at the identity of `⟨m⟩`:
a section goes to its value there. -/
noncomputable def fromPower :
    (deltaPower (proj A) 0 m : SSet.{0}) ⟶ nerve (Fibre A (powerCard m)) :=
  Subcomplex.lift (deltaPowerEval m) (range_le_fibre (proj A) _ _ (deltaPowerEval_comp m _)) ≫
    (fibreIso (powerCard m)).inv

/-- The value at the identity of `⟨m⟩` of the family of a section. -/
@[reassoc]
theorem fromPower_fibreIncl :
    fromPower (A := A) m ≫ nerveMap (fibreIncl (powerCard m)) = deltaPowerEval m := by
  refine (congrArg (fromPower m ≫ ·) (fibreIso_hom_ι (powerCard m)).symm).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (Subcomplex.lift _ _ ≫ ·)
    (Iso.inv_hom_id_assoc _ _)).trans (Subcomplex.lift_ι _ _))

/-- The family at the identity of `⟨m⟩` of the section of a family is the family. -/
theorem lift_const_powerPairing :
    CartesianMonoidalCategory.lift (SSet.const (underInitVertex.{0} m)) (𝟙 _) ≫
      powerPairing A m = nerveMap (fibreIncl (powerCard m)) := by
  have h : CartesianMonoidalCategory.lift (SSet.const (underInitVertex.{0} m))
      (𝟙 (nerve (Fibre A (powerCard m)))) ≫
      nerveProd (Under (FinPtd.ofGamma.{0}.obj m)) (Fibre A (powerCard m)) =
      nerveMap (Functor.prod' ((Functor.const _).obj (underInit m)) (𝟭 _)) := by
    ext d σ
    rfl
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap _) h).trans
    ((nerveMap_comp' _ _).symm.trans (congrArg nerveMap ?_)))
  have hid : (powerPoint m).app (underInit m) = (some : Fin (powerCard m) → _) :=
    (congrArg (gammaBaseFunctor m).map
      (under_init_hom_ext (underInitHom m (underInit m)) (𝟙 _))).trans
      ((gammaBaseFunctor m).map_id _)
  have hobj : ∀ x : Fibre A (powerCard m), _ ∧ _ := fun x =>
    IsPushHom.eq_and_heq (f := toLift (gammaBaseFunctor m) (powerPoint m) (underInit m) x)
      (f' := 𝟙 (⟨powerCard m, x.mem⟩ : LabFam A)) ⟨fun _ => rfl, rfl⟩
      ⟨fun b => congrFun (SumFam.push_some x.mem) b, rfl⟩ rfl rfl (heq_of_eq hid)
  refine CategoryTheory.Functor.hext (fun x => (hobj x).1) fun x y f => ?_
  refine IsPushHom.square_heq (f := toLift (gammaBaseFunctor m) (powerPoint m) (underInit m) x)
    (f' := 𝟙 (⟨powerCard m, x.mem⟩ : LabFam A)) (p := f.1) (p' := f.1)
    ⟨fun _ => rfl, rfl⟩ rfl (hobj x).1 rfl (hobj y).1 (hobj x).2 HEq.rfl (hobj y).2
    (toLift_comp_liftMap _ _ ((Functor.prod' ((Functor.const _).obj (underInit m)) (𝟭 _)).map f))
    ((Category.id_comp _).trans (Category.comp_id _).symm) (heq_of_eq ?_)
  exact ((gammaBaseFunctor m).map_id _).trans f.2.symm

/-- Two maps of two variables over the base of the power, made of coCartesian edges at each
vertex of the second variable, are equal if they agree at the identity of `⟨m⟩`. -/
theorem under_tensor_hom_ext (hA : ∀ a b : A, a + b = 0 → a = 0) {Z : SSet.{0}}
    {f g : gammaUnder.{0}.obj (op m) ⊗ Z ⟶ nerve (LabFam A)}
    (hfg : f ≫ proj A = g ≫ proj A)
    (hf : ∀ (z : Z _⦋0⦌) e, IsCoCartesianEdge (proj A)
      ((CartesianMonoidalCategory.lift (𝟙 _) (SSet.const z) ≫ f).app (op ⦋1⦌) e))
    (hg : ∀ (z : Z _⦋0⦌) e, IsCoCartesianEdge (proj A)
      ((CartesianMonoidalCategory.lift (𝟙 _) (SSet.const z) ≫ g).app (op ⦋1⦌) e))
    (h₀ : CartesianMonoidalCategory.lift (SSet.const (underInitVertex.{0} m)) (𝟙 Z) ≫ f =
      CartesianMonoidalCategory.lift (SSet.const (underInitVertex.{0} m)) (𝟙 Z) ≫ g) :
    f = g :=
  tensor_hom_ext_of_isCoCartesianEdge hA (underInitHom m) (fun u => underInitHom_comp m u) hfg
    (fun z _ => hf z _) (fun z _ => hg z _) h₀

/-- The family at the identity of `⟨m⟩` of the section of a family is the family. -/
theorem toPower_fromPower : toPower A m ≫ fromPower m = 𝟙 _ := by
  have hmono : Mono (nerveMap (fibreIncl (A := A) (powerCard m))) := by
    rw [← fibreIso_hom_ι]
    infer_instance
  rw [← cancel_mono (nerveMap (fibreIncl (A := A) (powerCard m))), Category.assoc,
    fromPower_fibreIncl, Category.id_comp, ← lift_const_powerPairing m, deltaPowerEval,
    ← Category.assoc, ← Category.assoc, Category.assoc (toPower A m), toPower_ι_fst,
    ← HigherCat.lift_const_comp_uncurry, MonoidalClosed.uncurry_curry]

/-- A section is the section of pushforwards of its family at the identity of `⟨m⟩`. -/
theorem fromPower_toPower (hA : ∀ a b : A, a + b = 0 → a = 0) :
    fromPower m ≫ toPower A m = 𝟙 _ := by
  apply deltaPower_zero_hom_ext m (proj A)
  rw [Category.assoc, toPower_ι_fst, Category.id_comp]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  have hV := uncurry_comp_deltaPower_zero m (proj A) (𝟙 _)
  rw [Category.id_comp] at hV
  refine under_tensor_hom_ext m hA ?_ (fun z e => ?_) (fun z e => ?_) ?_
  · rw [Category.assoc, powerPairing_comp, whiskerLeft_fst_assoc, hV]
  · have h := isCoCartesianEdge_deltaPower_zero m (proj A) (toPower A m)
      ((fromPower m).app _ z) e
    rw [toPower_ι_fst, MonoidalClosed.uncurry_curry] at h
    have hl : CartesianMonoidalCategory.lift (𝟙 (gammaUnder.{0}.obj (op m))) (SSet.const z) ≫
        (gammaUnder.{0}.obj (op m) ◁ fromPower (A := A) m) =
        CartesianMonoidalCategory.lift (𝟙 _) (SSet.const ((fromPower m).app _ z)) := by
      rw [lift_whiskerLeft, const_comp]
    rw [← Category.assoc, hl]
    exact h
  · have h := isCoCartesianEdge_deltaPower_zero m (proj A) (𝟙 _) z e
    rwa [Category.id_comp] at h
  · rw [← PropFam.deltaPowerEval_eq, ← fromPower_fibreIncl, ← lift_const_powerPairing m,
      ← Category.assoc, ← Category.assoc, lift_whiskerLeft, comp_lift, comp_const,
      Category.id_comp, Category.comp_id]

/-- With no tensor products used, the `m`-th power of the families is the nerve of the category
of families at the identity of `⟨m⟩`. -/
noncomputable def powerIso (hA : ∀ a b : A, a + b = 0 → a = 0) :
    (deltaPower (proj A) 0 m : SSet.{0}) ≅ nerve (Fibre A (powerCard m)) where
  hom := fromPower m
  inv := toPower A m
  hom_inv_id := fromPower_toPower m hA
  inv_hom_id := toPower_fromPower m

end Power

end LabFam

end InfinityCat
