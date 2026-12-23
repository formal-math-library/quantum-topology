import Canon.Lemmas.InfinityCat.DiagramRectification.OverPoints
import Canon.Lemmas.InfinityCat.LeftStraighten.CanonicalSystem

/-!
# Sections of diagrams against points over objects

For a diagram `F` on `I` the sections of `F` form a simplicial set over the nerve of `I`, with
fibre `F a` over `a`.  A point of `X` over a chain gives a compatible system of points with
morphisms to the objects of the chain, which is a map from `X` to the sections of its diagram of
points; a section with a morphism to `a` pushes its top value to a simplex of `F a`.

## Main definitions and results

* `InfinityCat.DiagramRectification.valueToFibre`: the value is the fibre of the sections.
* `InfinityCat.DiagramRectification.sectionsUnit`: `X` to the sections of its points.
* `InfinityCat.DiagramRectification.topValueMap`: points of the sections to the values.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits
open InfinityFoundations
open InfinityCat.LeftStraighten

noncomputable section

namespace InfinityCat.DiagramRectification

variable {I : Type u} [SmallCategory I] (F : I ⥤ SSet.{u})

/-- The sections of a diagram over the nerve of its index category. -/
abbrev sectionsOver : Over (nerve I : SSet.{u}) :=
  diagramObj (𝟙 (nerve I : SSet.{u})) F

/-! ### The fibres -/

/-- A simplex of a value, as a section over the constant chain. -/
def valueSection (a : I) : F.obj a ⟶ (sectionsOver F).left where
  app d := ↾fun y =>
    ⟨(nerve I).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (nerveEquiv.symm a),
      { val := fun k θ => (F.obj a).map θ.op y
        compat := fun k j φ θ => by
          change (F.map (𝟙 a)).app (op j) _ = _
          rw [F.map_id]
          exact Functor.map_comp_apply (F.obj a) θ.op φ.op y }⟩
  naturality d d' θ := ConcreteCategory.hom_ext _ _ fun y => by
    refine Family.ofChains_total_ext rfl (ChainSection.ext (funext fun k => funext fun φ => ?_))
    exact (Functor.map_comp_apply (F.obj a) θ φ.op y).symm

/-- A value lies over its object. -/
theorem valueSection_hom (a : I) :
    valueSection F a ≫ (sectionsOver F).hom = SSet.const (nerveEquiv.symm a) :=
  rfl

/-- A value, as the fibre of the sections over its object. -/
def valueToFibre (a : I) :
    F.obj a ⟶ pullback (sectionsOver F).hom
      (SSet.const (nerveEquiv.symm a) : (Δ[0] : SSet.{u}) ⟶ nerve I) :=
  pullback.lift (valueSection F a) (stdSimplex.isTerminalObj₀.from _)
    ((valueSection_hom F a).trans (comp_const _ _).symm)

variable {F} in
/-- Maps of diagrams act on fibres by their components. -/
theorem valueToFibre_naturality {G : I ⥤ SSet.{u}} (φ : F ⟶ G) (a : I) :
    valueToFibre F a ≫ pullbackFibreMap (diagramObjMap (𝟙 (nerve I : SSet.{u})) φ).left
        (Over.w _) _ = φ.app a ≫ valueToFibre G a := by
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, pullbackFibreMap_fst, Category.assoc, valueToFibre, valueToFibre,
    pullback.lift_fst_assoc, pullback.lift_fst]
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_
  refine Family.ofChains_total_ext rfl (ChainSection.ext (funext fun k => funext fun θ => ?_))
  exact NatTrans.naturality_apply (φ.app a) θ.op y

variable {F}

/-- The top simplex of a section over objects over `a`, pushed to `a`. -/
def topValue {a : I} {k : SimplexCategory} (c : ComposableArrows (Over a) k.len)
    (v : ChainSection ((c ⋙ Over.forget a) ⋙ F)) : (F.obj a).obj (op k) :=
  (F.map (c.obj (Fin.last k.len)).hom).app (op k) (v.val k (𝟙 k))

/-- The top simplex restricts. -/
theorem topValue_comap {a : I} {k l : SimplexCategory} (θ : l ⟶ k)
    (c : ComposableArrows (Over a) k.len) (v : ChainSection ((c ⋙ Over.forget a) ⋙ F)) :
    topValue (c.whiskerLeft θ.toOrderHom.monotone.functor) (ChainSection.comap θ v) =
      (F.obj a).map θ.op (topValue c v) := by
  refine Eq.trans ?_ (NatTrans.naturality_apply (F.map (c.obj (Fin.last k.len)).hom) θ.op _)
  refine Eq.trans ?_ (congrArg ((F.map (c.obj (Fin.last k.len)).hom).app (op l))
    (v.compat k l θ (𝟙 k)))
  have key : ∀ {ψ ψ' : l ⟶ k} (_ : ψ = ψ'),
      (F.map (c.obj (ψ.toOrderHom (Fin.last l.len))).hom).app (op l) (v.val l ψ) =
        (F.map (c.obj (ψ'.toOrderHom (Fin.last l.len))).hom).app (op l) (v.val l ψ') := by
    rintro ψ _ rfl
    rfl
  refine Eq.trans (key ((Category.id_comp θ).trans (Category.comp_id θ).symm)) ?_
  have hw := Over.w (c.map (homOfLE ((𝟙 k : k ⟶ k).toOrderHom.monotone (Fin.le_last
    (θ.toOrderHom (Fin.last l.len))))))
  exact ((congrArg (fun g => (F.map g).app (op l) (v.val l (θ ≫ 𝟙 k))) hw.symm).trans
    ((ConcreteCategory.congr_hom (congr_app (F.map_comp _ _) (op l)) _).trans rfl))

/-- The chains of the two members of a point of the sections over `a` agree. -/
theorem chain_eq {a : I} {d : SimplexCategoryᵒᵖ}
    (p : ((overPoints (sectionsOver F)).obj a).obj d) :
    (p.1.1.1 : ComposableArrows I d.unop.len) =
      (p.1.2 : ComposableArrows (Over a) d.unop.len) ⋙ Over.forget a :=
  p.2

variable (F)

/-- The top simplex, as a map out of the points of the sections over `a`. -/
def topValueMapApp (a : I) : (overPoints (sectionsOver F)).obj a ⟶ F.obj a where
  app d := ↾fun p => topValue (k := d.unop) p.1.2
    (ChainSection.push (eqToHom (congrArg (· ⋙ F) (chain_eq p))) p.1.1.2)
  naturality d d' θ := ConcreteCategory.hom_ext _ _ fun p => by
    refine Eq.trans ?_ (topValue_comap θ.unop _ _)
    refine congrArg (topValue (k := d'.unop) _) ?_
    refine (ChainSection.push_eqToHom_trans _ _ _).trans ?_
    exact (ChainSection.comap_push_eqToHom θ.unop (congrArg (· ⋙ F) (chain_eq p)) _).symm

/-- The top simplices, naturally in the object. -/
def topValueMap : overPoints (sectionsOver F) ⟶ F where
  app a := topValueMapApp F a
  naturality a b g := SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun p => by
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (congr_app (F.map_comp _ g) d) _)
    rfl

variable {F} in
/-- The top simplices are natural in the diagram. -/
theorem topValueMap_naturality {G : I ⥤ SSet.{u}} (φ : F ⟶ G) :
    overPointsNat (diagramObjMap (𝟙 (nerve I : SSet.{u})) φ) ≫ topValueMap G =
      topValueMap F ≫ φ := by
  refine NatTrans.ext <| funext fun a => SSet.hom_ext fun d =>
    ConcreteCategory.hom_ext _ _ fun p => ?_
  have key : ∀ {m : ℕ} {s t : ComposableArrows I m} (e : s = t) (v : ChainSection (s ⋙ F)),
      ChainSection.push (eqToHom (congrArg (· ⋙ G) e))
          (ChainSection.push (Functor.whiskerLeft s φ) v) =
        ChainSection.push (Functor.whiskerLeft t φ)
          (ChainSection.push (eqToHom (congrArg (· ⋙ F) e)) v) := by
    rintro m s _ rfl v
    rfl
  refine (congrArg (topValue (k := d.unop) p.1.2) (key (chain_eq p) p.1.1.2)).trans ?_
  exact (ConcreteCategory.congr_hom (congr_app (φ.naturality _) d) _).symm

/-- A value pushed from the fibre is unchanged. -/
theorem valueToFibre_topValueMap (a : I) :
    valueToFibre F a ≫ fibreIncl (sectionsOver F) a ≫ (topValueMap F).app a = 𝟙 (F.obj a) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_
  have hfst := ConcreteCategory.congr_hom (congr_app
    (pullback.lift_fst (valueSection F a) (stdSimplex.isTerminalObj₀.from _)
      ((valueSection_hom F a).trans (comp_const _ _).symm)) d) y
  have key : ∀ (p q : ((overPoints (sectionsOver F)).obj a).obj d), p = q →
      ((topValueMap F).app a).app d p = ((topValueMap F).app a).app d q := fun _ _ h =>
    congrArg _ h
  refine (key _ ⟨((valueSection F a).app d y,
    (SSet.const (overTop a) : F.obj a ⟶ _).app d y), rfl⟩ ?_).trans ?_
  · exact overPoints_ext hfst rfl
  · change (F.map (𝟙 a)).app d ((F.obj a).map (𝟙 d.unop).op y) = y
    rw [F.map_id, op_id, Functor.map_id_apply]
    rfl

/-- A section over a constant chain is determined by its top simplex. -/
theorem exists_valueSection_eq (a : I) {d : SimplexCategoryᵒᵖ}
    (p : (sectionsOver F).left.obj d)
    (hp : p.1 = (nerve I).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (nerveEquiv.symm a)) :
    ∃ y, (valueSection F a).app d y = p := by
  obtain ⟨s, v⟩ := p
  obtain rfl := hp
  refine ⟨v.val d.unop (𝟙 _), Family.ofChains_total_ext rfl
    (ChainSection.ext (funext fun k => funext fun θ => ?_))⟩
  refine (v.compat d.unop k θ (𝟙 _)).symm.trans ?_
  refine Eq.trans ?_ (v.val_congr (Category.comp_id θ) (𝟙 (F.obj a)) (eqToHom_refl _ rfl).symm)
  change (F.map (𝟙 a)).app (op k) _ = _
  rw [F.map_id]
  rfl

/-- The value is the fibre. -/
theorem isIso_valueToFibre (a : I) : IsIso (valueToFibre F a) := by
  have : ∀ d, IsIso ((valueToFibre F a).app d) := fun d => by
    refine (isIso_iff_bijective _).2 ⟨fun y y' h => ?_, fun q => ?_⟩
    · have h₁ := ConcreteCategory.congr_hom (congr_app (valueToFibre_topValueMap F a) d) y
      have h₂ := ConcreteCategory.congr_hom (congr_app (valueToFibre_topValueMap F a) d) y'
      exact h₁.symm.trans ((congrArg
        ((fibreIncl (sectionsOver F) a ≫ (topValueMap F).app a).app d) h).trans h₂)
    · have hq : (sectionsOver F).hom.app d ((pullback.fst (sectionsOver F).hom
            (SSet.const (nerveEquiv.symm a) : (Δ[0] : SSet.{u}) ⟶ nerve I)).app d q) =
          (nerve I).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (nerveEquiv.symm a) :=
        ConcreteCategory.congr_hom (congr_app (pullback.condition (f := (sectionsOver F).hom)
          (g := (SSet.const (nerveEquiv.symm a) : (Δ[0] : SSet.{u}) ⟶ nerve I))) d) q
      obtain ⟨y, hy⟩ := exists_valueSection_eq F a _ hq
      refine ⟨y, ?_⟩
      have : Mono (SSet.const (nerveEquiv.symm a) : (Δ[0] : SSet.{u}) ⟶ nerve I) :=
        SSet.mono_const_point _
      have hi : Function.Injective ((pullback.fst (sectionsOver F).hom
          (SSet.const (nerveEquiv.symm a) : (Δ[0] : SSet.{u}) ⟶ nerve I)).app d) :=
        (mono_iff_injective _).1 inferInstance
      refine hi (Eq.trans ?_ hy)
      exact ConcreteCategory.congr_hom (congr_app (pullback.lift_fst (valueSection F a)
        (stdSimplex.isTerminalObj₀.from _)
        ((valueSection_hom F a).trans (comp_const _ _).symm)) d) y
  exact NatIso.isIso_of_isIso_app _

/-- **The top simplices are weak equivalences** for a diagram whose sections are a left
fibration. -/
theorem isWeakEquivalence_topValueMap (hF : SSet.leftFibrations (sectionsOver F).hom) (a : I) :
    HigherCat.IsWeakEquivalence ((topValueMap F).app a) := by
  have := isIso_valueToFibre F a
  refine ((HigherCat.isWeakEquivalence_of_isIso (valueToFibre F a)).comp
    (isWeakEquivalence_fibreIncl a hF)).of_comp_left ?_
  rw [Category.assoc, valueToFibre_topValueMap]
  exact HigherCat.isWeakEquivalence_id _

/-! ### The unit -/

/-- A chain, as objects over its last one. -/
def topChain {k : SimplexCategory} (s : ComposableArrows I k.len) :
    ComposableArrows (Over (s.obj (Fin.last k.len))) k.len where
  obj i := Over.mk (s.map (homOfLE (Fin.le_last i)))
  map {i j} h := Over.homMk (s.map h) (by
    change s.map h ≫ s.map _ = s.map _
    rw [← s.map_comp]
    rfl)
  map_id i := Over.OverMorphism.ext (s.map_id i)
  map_comp f g := Over.OverMorphism.ext (s.map_comp f g)

/-- Chains over an object are equal when their chains and morphisms to it are. -/
theorem over_chain_ext {b : I} {k : SimplexCategory} {c c' : ComposableArrows (Over b) k.len}
    (hleft : ∀ i, (c.obj i).left = (c'.obj i).left)
    (hhom : ∀ i, (c.obj i).hom = eqToHom (hleft i) ≫ (c'.obj i).hom)
    (hmap : ∀ i j (h : i ⟶ j), (c.map h).left =
      eqToHom (hleft i) ≫ (c'.map h).left ≫ eqToHom (hleft j).symm) : c = c' := by
  have hobj : ∀ i, c.obj i = c'.obj i := fun i => by
    have key : ∀ {P Q : Over b} (e : P.left = Q.left), P.hom = eqToHom e ≫ Q.hom → P = Q := by
      rintro ⟨x, ⟨⟩, f⟩ ⟨y, ⟨⟩, g⟩ (e : x = y) h
      subst e
      exact congrArg _ (h.trans (Category.id_comp g))
    exact key (hleft i) (hhom i)
  refine CategoryTheory.Functor.ext hobj fun i j h => Over.OverMorphism.ext ?_
  simp only [Over.comp_left, Over.eqToHom_left]
  exact hmap i j h

variable (X : Over (nerve I : SSet.{u}))

/-- The points of a simplex over the objects of its chain. -/
def unitSection {k : SimplexCategory} (x : X.left.obj (op k)) (s : ComposableArrows I k.len)
    (hs : X.hom.app (op k) x = s) : ChainSection (s ⋙ overPoints X) where
  val l θ := ⟨(X.left.map θ.op x, topChain (s.whiskerLeft θ.toOrderHom.monotone.functor)), by
    change X.hom.app (op l) (X.left.map θ.op x) =
      s.whiskerLeft θ.toOrderHom.monotone.functor
    rw [NatTrans.naturality_apply, hs]
    rfl⟩
  compat l j φ θ := by
    refine overPoints_ext ?_ ?_
    · exact Functor.map_comp_apply X.left θ.op φ.op x
    refine over_chain_ext (fun i => rfl) (fun i => ?_) fun i i' h => ?_
    · refine Eq.trans ?_ (Category.id_comp _).symm
      exact (s.map_comp _ _).symm
    · refine Eq.trans ?_ (Category.id_comp _).symm
      exact (Category.comp_id _).symm

/-- The points of equal chains agree. -/
theorem push_unitSection {k : SimplexCategory} (x : X.left.obj (op k))
    {s s' : ComposableArrows I k.len} (e : s = s') (hs : X.hom.app (op k) x = s)
    (hs' : X.hom.app (op k) x = s') :
    ChainSection.push (eqToHom (congrArg (· ⋙ overPoints X) e)) (unitSection X x s hs) =
      unitSection X x s' hs' := by
  subst e
  rfl

/-- The points of a restricted simplex are the restricted points. -/
theorem comap_unitSection {k l : SimplexCategory} (θ : l ⟶ k) (x : X.left.obj (op k))
    (s : ComposableArrows I k.len) (hs : X.hom.app (op k) x = s)
    (hs' : X.hom.app (op l) (X.left.map θ.op x) = s.whiskerLeft θ.toOrderHom.monotone.functor) :
    ChainSection.comap θ (unitSection X x s hs) =
      unitSection X (X.left.map θ.op x) (s.whiskerLeft θ.toOrderHom.monotone.functor) hs' := by
  refine ChainSection.ext (funext fun j => funext fun φ => ?_)
  refine overPoints_ext ?_ ?_
  · exact Functor.map_comp_apply X.left θ.op φ.op x
  · rfl

/-- A map over the nerve to the sections of its points. -/
def sectionsUnit : X ⟶ sectionsOver (overPoints X) :=
  Over.homMk
    { app := fun d => ↾fun x =>
        ⟨X.hom.app d x, unitSection X (k := d.unop) x (X.hom.app d x) rfl⟩
      naturality := fun d d' θ => ConcreteCategory.hom_ext _ _ fun x => by
        have hx : X.hom.app d' (X.left.map θ x) =
            (X.hom.app d x : ComposableArrows I d.unop.len).whiskerLeft
              θ.unop.toOrderHom.monotone.functor :=
          NatTrans.naturality_apply X.hom θ x
        refine Family.ofChains_total_ext hx ?_
        refine (push_unitSection X (k := d'.unop) (X.left.map θ x) hx rfl hx).trans ?_
        refine Eq.trans ?_ (congrArg (ChainSection.push _)
          (comap_unitSection X θ.unop x (X.hom.app d x) rfl hx).symm)
        exact (push_unitSection X (k := d'.unop) (X.left.map θ x) rfl hx hx).symm }
    rfl

variable {X} in
/-- The unit is natural. -/
theorem sectionsUnit_naturality {Y : Over (nerve I : SSet.{u})} (f : X ⟶ Y) :
    f ≫ sectionsUnit Y =
      sectionsUnit X ≫ diagramObjMap (𝟙 (nerve I : SSet.{u})) (overPointsNat f) := by
  refine Over.OverMorphism.ext (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  have hw : Y.hom.app d (f.left.app d x) = X.hom.app d x :=
    ConcreteCategory.congr_hom (congr_app (Over.w f) d) x
  refine Family.ofChains_total_ext hw ?_
  refine (push_unitSection Y (k := d.unop) _ hw rfl hw).trans ?_
  refine ChainSection.ext (funext fun l => funext fun θ => ?_)
  refine overPoints_ext ?_ ?_
  · exact (NatTrans.naturality_apply f.left θ.op x).symm
  · rfl

/-- Over an object the unit is the inclusion of the fibre. -/
theorem pullbackFibreMap_sectionsUnit (a : I) :
    pullbackFibreMap (sectionsUnit X).left (Over.w (sectionsUnit X))
        (SSet.const (nerveEquiv.symm a) : (Δ[0] : SSet.{u}) ⟶ nerve I) =
      fibreIncl X a ≫ valueToFibre (overPoints X) a := by
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [pullbackFibreMap_fst, Category.assoc, valueToFibre, pullback.lift_fst]
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun q => ?_
  have hq : X.hom.app d ((pullback.fst X.hom _).app d q) =
      (nerve I).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (nerveEquiv.symm a) :=
    ConcreteCategory.congr_hom (congr_app (pullback.condition (f := X.hom)
      (g := (SSet.const (nerveEquiv.symm a) : (Δ[0] : SSet.{u}) ⟶ nerve I))) d) q
  refine Family.ofChains_total_ext hq ?_
  refine (push_unitSection X (k := d.unop) _ hq rfl hq).trans ?_
  refine ChainSection.ext (funext fun l => funext fun θ => ?_)
  refine overPoints_ext ?_ ?_ <;> rfl

end InfinityCat.DiagramRectification

end
