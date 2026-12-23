import Canon.Lemmas.InfinityCat.MonotoneNerve
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.OrderedElements
import Canon.Lemmas.InfinityCat.OrderedElementsLift

/-!
# Families of partial orders, in the homotopy 2-category

For a functor `F` from a category to partial orders, maps of simplicial sets into a fibre of the
ordered elements of `F` are determined by their vertices, so the homotopy 2-category has at most
one transformation between two such maps; over a thin category this holds for maps into the nerve
of all ordered elements.  A fibre is isomorphic to the nerve of the partial order, adjunctions
between fibres are Galois connections, and a transformation into a fibre is invertible exactly when
its ends agree on vertices.

## Main results

* `InfinityCat.OrderedElements.hom_ext_nerve`
* `InfinityCat.OrderedElements.isIso_iff_fibreElement`
* `InfinityCat.OrderedElements.galoisConnection_of_adjunction`
* `InfinityCat.OrderedElements.adjunctionOfGaloisConnection`
* `InfinityCat.OrderedElements.elementMap_of_isAssociatedFunctor`
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace OrderedElements

attribute [local instance] TwoCells.homCategoryQCat

/-- Maps into the nerve of a thin category agree as soon as they agree on vertices. -/
theorem hom_ext_nerve {K : SSet.{max u v}} {E : Type u} [Category.{v} E] [Quiver.IsThin E]
    {f g : K ⟶ nerve E} (h : ∀ k, f.app (op ⦋0⦌) k = g.app (op ⦋0⦌) k) : f = g := by
  refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun σ => ?_)
  refine CategoryTheory.Functor.ext (C := Fin (Δ.unop.len + 1)) (D := E) (fun i => ?_)
    fun i j φ => Subsingleton.elim _ _
  let v : ⦋0⦌ ⟶ Δ.unop := SimplexCategory.const ⦋0⦌ Δ.unop i
  have hv := h (K.map v.op σ)
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at hv
  exact congrArg (fun x : ComposableArrows E 0 => x.obj 0) hv

variable {B : Type} [Category.{0} B] (F : B ⥤ PartOrd.{0})

instance isThin [Quiver.IsThin B] : Quiver.IsThin (OrderedElements F) :=
  fun x y => ⟨fun f g => Subtype.ext (Subsingleton.elim f.1 g.1)⟩

/-- The nerve of the ordered elements, as a quasicategory. -/
def totalNerve : SSet.QCat.{0} :=
  ⟨nerve (OrderedElements F), inferInstance⟩

/-- The fibre over an object, as a quasicategory. -/
noncomputable def orderedFibre (b : B) : SSet.QCat.{0} :=
  ⟨(fibre (nerveMap (π F)) (nerveEquiv.symm b) : SSet.{0}),
    @quasicategory_fibre _ _ _ (isCoCartesianFibration_nerveMap_π F).1 _⟩

variable {F}

/-- Maps into a fibre agree as soon as they agree on vertices. -/
theorem hom_ext_fibre {b : B} {K : SSet.{0}}
    {f g : K ⟶ (fibre (nerveMap (π F)) (nerveEquiv.symm b) : SSet.{0})}
    (h : ∀ k, f.app (op ⦋0⦌) k = g.app (op ⦋0⦌) k) : f = g :=
  (cancel_mono (fibre (nerveMap (π F)) (nerveEquiv.symm b)).ι).1
    (nerve_hom_ext F
      (have e := fun φ => (Category.assoc φ _ _).trans
        ((congrArg (φ ≫ ·) (fibre_ι_comp (nerveMap (π F)) (nerveEquiv.symm b))).trans
          (comp_const φ _))
       (e f).trans (e g).symm)
      fun k => congrArg Subtype.val (h k))

/-- The two ends determine a homotopy of maps into the nerve of the ordered elements over a thin
category. -/
theorem homotopy_ext [Quiver.IsThin B] {K : SSet.{0}} {h h' : K ⊗ Δ[1] ⟶ nerve (OrderedElements F)}
    (h₀ : ι₀ ≫ h = ι₀ ≫ h') (h₁ : ι₁ ≫ h = ι₁ ≫ h') : h = h' := by
  refine hom_ext_nerve ?_
  rintro ⟨k, t⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  fin_cases i
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋0⦌)) k
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) k

/-- There is at most one transformation between maps into the nerve of the ordered elements over a
thin category. -/
theorem subsingleton_hom_totalNerve [Quiver.IsThin B] {C : SSet.QCat.{0}} (f g : C ⟶ totalNerve F) :
    Subsingleton (f ⟶ g) := ⟨fun m m' => by
  obtain ⟨h, h₀, h₁, rfl⟩ := TwoCells.exists_twoCell_eq m
  obtain ⟨h', h₀', h₁', rfl⟩ := TwoCells.exists_twoCell_eq m'
  obtain rfl : h = h' := homotopy_ext (h₀.trans h₀'.symm) (h₁.trans h₁'.symm)
  rfl⟩

/-- There is at most one transformation between maps into a fibre. -/
theorem subsingleton_hom_orderedFibre {C : SSet.QCat.{0}} {b : B} (f g : C ⟶ orderedFibre F b) :
    Subsingleton (f ⟶ g) := ⟨fun m m' => by
  obtain ⟨h, h₀, h₁, rfl⟩ := TwoCells.exists_twoCell_eq m
  obtain ⟨h', h₀', h₁', rfl⟩ := TwoCells.exists_twoCell_eq m'
  obtain rfl : h = h' := hom_ext_fibre fun ⟨k, t⟩ => by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (h₀.trans h₀'.symm) (op ⦋0⦌)) k
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (h₁.trans h₁'.symm) (op ⦋0⦌)) k
  rfl⟩

/-- The vertex of a fibre given by an element over it. -/
noncomputable def fibrePoint (b : B) (x : F.obj b) : (orderedFibre F b).obj _⦋0⦌ :=
  (toFibre F b).app (op ⦋0⦌) (nerveEquiv.symm ⟨x⟩)

/-- The element of a vertex of a fibre. -/
noncomputable def fibreElement {b : B} (k : (orderedFibre F b).obj _⦋0⦌) : F.obj b :=
  (nerveEquiv (show (nerve (Fibre F b)) _⦋0⦌ from (fibreIso F b).inv.app (op ⦋0⦌) k)).val

/-- The element of the vertex of an element. -/
theorem fibreElement_fibrePoint {b : B} (x : F.obj b) : fibreElement (fibrePoint b x) = x := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (fibreIso F b).hom_inv_id (op ⦋0⦌))
    (nerveEquiv.symm (⟨x⟩ : Fibre F b))
  exact (congrArg (fun y : (nerve (Fibre F b)) _⦋0⦌ => (nerveEquiv y).val) h).trans
    (congrArg Fibre.val (nerveEquiv.apply_symm_apply (⟨x⟩ : Fibre F b)))

/-- Every vertex of a fibre is the vertex of its element. -/
theorem fibrePoint_fibreElement {b : B} (k : (orderedFibre F b).obj _⦋0⦌) :
    fibrePoint b (fibreElement k) = k := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (fibreIso F b).inv_hom_id (op ⦋0⦌)) k
  refine Eq.trans (congrArg ((toFibre F b).app (op ⦋0⦌)) ?_) h
  exact nerveEquiv.symm_apply_apply (show (nerve (Fibre F b)) _⦋0⦌ from
    (fibreIso F b).inv.app (op ⦋0⦌) k)

/-- The functor from the nerve of the partial order at `b` to the fibre over `b`. -/
noncomputable def fromNerve (b : B) : nerveQCat (F.obj b) ⟶ orderedFibre F b :=
  ObjectProperty.homMk (nerveMap
    { obj := fun x => (⟨x⟩ : Fibre F b)
      map := fun {x y} h => (PLift.up (leOfHom h) : (⟨x⟩ : Fibre F b) ⟶ ⟨y⟩) } ≫ toFibre F b)

/-- The functor from the fibre over `b` to the nerve of the partial order at `b`. -/
noncomputable def toNerve (b : B) : orderedFibre F b ⟶ nerveQCat (F.obj b) :=
  ObjectProperty.homMk ((fibreIso F b).inv ≫ nerveMap
    { obj := fun x : Fibre F b => x.val
      map := fun h => homOfLE h.down })

/-- The value of a functor between fibres on the element of a vertex. -/
noncomputable def elementMap {a b : B} (f : orderedFibre F a ⟶ orderedFibre F b) (x : F.obj a) :
    F.obj b :=
  fibreElement (f.hom.app (op ⦋0⦌) (fibrePoint a x))

/-- A functor between fibres on a vertex, through elements. -/
theorem app_eq_fibrePoint {a b : B} (f : orderedFibre F a ⟶ orderedFibre F b)
    (k : (orderedFibre F a).obj _⦋0⦌) :
    f.hom.app (op ⦋0⦌) k = fibrePoint b (elementMap f (fibreElement k)) := by
  rw [elementMap, fibrePoint_fibreElement, fibrePoint_fibreElement]

/-- The element map of a composite. -/
theorem elementMap_comp {a b c : B} (f : orderedFibre F a ⟶ orderedFibre F b)
    (g : orderedFibre F b ⟶ orderedFibre F c) (x : F.obj a) :
    elementMap (f ≫ g) x = elementMap g (elementMap f x) := by
  unfold elementMap
  rw [fibrePoint_fibreElement]
  rfl

/-- The element map of the identity. -/
theorem elementMap_id {b : B} (x : F.obj b) : elementMap (𝟙 (orderedFibre F b)) x = x :=
  fibreElement_fibrePoint x

/-- An edge of a fibre is an inequality of its elements. -/
theorem fibreElement_le {b : B} {k l : (orderedFibre F b).obj _⦋0⦌} (e : SSet.Edge k l) :
    fibreElement k ≤ fibreElement l :=
  (nerve.homEquiv (e.map (fibreIso F b).inv)).down

/-- A transformation of maps of fibres makes the one element map lie below the other. -/
theorem elementMap_le_of_hom {a b : B} {f g : orderedFibre F a ⟶ orderedFibre F b} (m : f ⟶ g)
    (x : F.obj a) : elementMap f x ≤ elementMap g x := by
  obtain ⟨h, h₀, h₁, rfl⟩ := TwoCells.exists_twoCell_eq m
  exact fibreElement_le (TwoCells.componentEdge h h₀ h₁ (fibrePoint a x))

/-- The element map of a functor between fibres is monotone. -/
theorem elementMap_mono {a b : B} (f : orderedFibre F a ⟶ orderedFibre F b) :
    Monotone (elementMap f) := fun _ _ h =>
  fibreElement_le (((nerve.edgeMk (C := Fibre F a)
    (PLift.up h : (⟨_⟩ : Fibre F a) ⟶ ⟨_⟩)).map (toFibre F a)).map f.hom)

/-- A transformation of maps of fibres is invertible exactly when the element maps agree. -/
theorem isIso_iff_fibreElement {a b : B} {f g : orderedFibre F a ⟶ orderedFibre F b} (m : f ⟶ g) :
    IsIso m ↔ ∀ x, elementMap f x = elementMap g x := by
  constructor
  · intro hm x
    exact le_antisymm (elementMap_le_of_hom m x) (elementMap_le_of_hom (inv m) x)
  · intro hx
    obtain rfl : f = g := ObjectProperty.hom_ext _ (hom_ext_fibre fun k =>
      (app_eq_fibrePoint f k).trans
        ((congrArg (fibrePoint b) (hx _)).trans (app_eq_fibrePoint g k).symm))
    have := subsingleton_hom_orderedFibre f f
    rw [Subsingleton.elim m (𝟙 f)]
    infer_instance

/-- A left adjoint between fibres gives a Galois connection. -/
theorem galoisConnection_of_adjunction {a b : B} {L : orderedFibre F b ⟶ orderedFibre F a}
    {R : orderedFibre F a ⟶ orderedFibre F b} (adj : Bicategory.Adjunction L R) :
    GaloisConnection (elementMap L) (elementMap R) := by
  have hu : ∀ d, d ≤ elementMap R (elementMap L d) := fun d => by
    have h := elementMap_le_of_hom adj.unit d
    rwa [elementMap_id, elementMap_comp] at h
  have hc : ∀ c, elementMap L (elementMap R c) ≤ c := fun c => by
    have h := elementMap_le_of_hom adj.counit c
    rwa [elementMap_id, elementMap_comp] at h
  exact fun d c => ⟨fun h => (hu d).trans (elementMap_mono R h),
    fun h => (elementMap_mono L h).trans (hc c)⟩

/-- The element of the vertex of an element of the nerve of the partial order. -/
theorem fibreElement_fromNerve {b : B} (y : (nerve (F.obj b)) _⦋0⦌) :
    fibreElement ((fromNerve b).hom.app (op ⦋0⦌) y) = nerveEquiv y := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (fibreIso F b).hom_inv_id (op ⦋0⦌))
    ((nerveMap ({ obj := fun x => (⟨x⟩ : Fibre F b)
                  map := fun {x y} h => (PLift.up (leOfHom h) : (⟨x⟩ : Fibre F b) ⟶ ⟨y⟩) } :
      F.obj b ⥤ Fibre F b)).app (op ⦋0⦌) y)
  exact congrArg (fun z : (nerve (Fibre F b)) _⦋0⦌ => (nerveEquiv z).val) h

/-- A monotone map between the partial orders, as a functor between the fibres. -/
noncomputable def fibreMap {a b : B} (f : F.obj a →o F.obj b) :
    orderedFibre F a ⟶ orderedFibre F b :=
  toNerve a ≫ MonotoneNerve.monotoneMap f ≫ fromNerve b

/-- The element map of the functor of a monotone map. -/
theorem elementMap_fibreMap {a b : B} (f : F.obj a →o F.obj b) (x : F.obj a) :
    elementMap (fibreMap f) x = f x := by
  refine (fibreElement_fromNerve _).trans ?_
  exact congrArg f (fibreElement_fibrePoint x)

/-- A transformation between maps of fibres exists when the one element map lies below the
other. -/
theorem nonempty_hom_of_le {a b : B} (f g : orderedFibre F a ⟶ orderedFibre F b)
    (h : ∀ x, elementMap f x ≤ elementMap g x) : Nonempty (f ⟶ g) := by
  let mf : F.obj a →o F.obj b := ⟨elementMap f, elementMap_mono f⟩
  let mg : F.obj a →o F.obj b := ⟨elementMap g, elementMap_mono g⟩
  have e : ∀ w : orderedFibre F a ⟶ orderedFibre F b,
      fibreMap ⟨elementMap w, elementMap_mono w⟩ = w :=
    fun w => ObjectProperty.hom_ext _ (hom_ext_fibre fun k =>
      (app_eq_fibrePoint _ k).trans
        ((congrArg (fibrePoint b) (elementMap_fibreMap _ _)).trans (app_eq_fibrePoint w k).symm))
  let θ : mf.monotone.functor ⟶ mg.monotone.functor :=
    { app := fun x => homOfLE (h x)
      naturality := fun _ _ _ => Subsingleton.elim _ _ }
  exact ⟨eqToHom (e f).symm ≫ Bicategory.whiskerLeft (toNerve a) (Bicategory.whiskerRight
    (TwoCells.twoCell (f := MonotoneNerve.monotoneMap mf) (g := MonotoneNerve.monotoneMap mg)
      (nerveHomotopy θ) (ι₀_nerveHomotopy θ) (ι₁_nerveHomotopy θ)) (fromNerve b)) ≫
    eqToHom (e g)⟩

/-- A Galois connection gives an adjunction between fibres. -/
noncomputable def adjunctionOfGaloisConnection {a b : B}
    {L : orderedFibre F b ⟶ orderedFibre F a} {R : orderedFibre F a ⟶ orderedFibre F b}
    (gc : GaloisConnection (elementMap L) (elementMap R)) : Bicategory.Adjunction L R where
  unit := (nonempty_hom_of_le _ _ fun d => by
    rw [elementMap_id, elementMap_comp]
    exact gc.le_u_l d).some
  counit := (nonempty_hom_of_le _ _ fun c => by
    rw [elementMap_id, elementMap_comp]
    exact gc.l_u_le c).some
  left_triangle := (subsingleton_hom_orderedFibre _ _).elim _ _
  right_triangle := (subsingleton_hom_orderedFibre _ _).elim _ _

/-- Functors between fibres with the same element map are isomorphic. -/
theorem nonempty_iso_of_elementMap_eq {a b : B} (f g : orderedFibre F a ⟶ orderedFibre F b)
    (h : ∀ x, elementMap f x = elementMap g x) : Nonempty (f ≅ g) := by
  obtain ⟨m⟩ := nonempty_hom_of_le f g fun x => (h x).le
  have := (isIso_iff_fibreElement m).2 h
  exact ⟨asIso m⟩

/-- A functor associated to a morphism `f` of a thin category is `F f` on elements. -/
theorem elementMap_of_isAssociatedFunctor [Quiver.IsThin B] {a b : B} {f : a ⟶ b}
    {G : orderedFibre F a ⟶ orderedFibre F b}
    (hG : IsAssociatedFunctor (nerveMap (π F)) (nerve.edgeMk f) G.hom) (x : F.obj a) :
    elementMap G x = F.map f x := by
  obtain ⟨h, hc, hι₀, hι₁⟩ := hG
  suffices key : ∀ e : (nerve (OrderedElements F)) _⦋1⦌, IsCoCartesianEdge (nerveMap (π F)) e →
      (nerve (OrderedElements F)).δ 1 e = nerveEquiv.symm ⟨a, x⟩ →
      (nerve (OrderedElements F)).δ 0 e = nerveEquiv.symm ⟨b, elementMap G x⟩ →
      elementMap G x = F.map f x by
    refine key _ (hc.2 (fibrePoint a x)) ((δ_one_component h _).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hι₀ (op ⦋0⦌)) _)) ?_
    refine ((δ_zero_component h _).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hι₁ (op ⦋0⦌)) _)).trans ?_
    exact congrArg Subtype.val
      (fibrePoint_fibreElement (F := F) (b := b) (G.hom.app (op ⦋0⦌) (fibrePoint a x))).symm
  intro e he h₁ h₀
  obtain ⟨x', y', φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hφ := (isCoCartesianEdge_iff F φ).1 he
  obtain rfl : x' = ⟨a, x⟩ :=
    congrArg (fun s : ComposableArrows (OrderedElements F) 0 => s.obj 0) h₁
  obtain rfl : y' = ⟨b, elementMap G x⟩ :=
    congrArg (fun s : ComposableArrows (OrderedElements F) 0 => s.obj 0) h₀
  rw [Subsingleton.elim φ.1 f] at hφ
  exact hφ.symm

end OrderedElements

end InfinityCat
