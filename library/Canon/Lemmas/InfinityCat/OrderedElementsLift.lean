import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.OrderedElements

/-!
# Functors and maps to ordered elements

A functor to the ordered elements of a functor to partial orders is a functor to the base with an
element over each object, such that the images of the elements are below the elements at the
targets.  Maps to the nerve of the ordered elements are determined by their composite to the base
and their values on vertices, and a map over one vertex of the base is monotone along edges.

## Main definitions and results

* `InfinityCat.OrderedElements.lift`: the functor of such a family of elements, with
  `InfinityCat.OrderedElements.exists_eq_lift`: every functor is one.
* `InfinityCat.OrderedElements.nerve_hom_ext`.
* `InfinityCat.OrderedElements.val_le_of_edge`.
* `InfinityCat.OrderedElements.fibreVal`: the element of a vertex of a fibre, with
  `InfinityCat.OrderedElements.isColimitCocone_fibre_iff`: a cocone in a fibre is a colimit
  cocone exactly when its point is the least upper bound.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- In the nerve of a thin category a cocone is a colimit cocone exactly when every object
that receives morphisms from the values of the diagram receives one from the point. -/
theorem isColimitCocone_nerve_thin_iff {J K : Type u} [Category.{0} J] [Category.{0} K]
    [Quiver.IsThin J] (h : nerve K ⊗ Δ[1] ⟶ nerve J) (x : (nerve J) _⦋0⦌)
    (hx : ι₁ ≫ h = const x) :
    IsColimitCocone h x ↔ ∀ y : J,
      (∀ k : K, Nonempty (nerveEquiv ((ι₀ ≫ h).app (op ⦋0⦌) (nerveEquiv.symm k)) ⟶ y)) →
        Nonempty (nerveEquiv x ⟶ y) := by
  obtain ⟨F, hF⟩ : ∃ F : K ⥤ J, nerveMap F = ι₀ ≫ h := ⟨_, nerveMap_functorOfNerveMap _⟩
  obtain ⟨c, rfl, rfl⟩ := exists_nerveCocone_eq h x hF.symm hx
  have hval : ∀ k, nerveEquiv ((ι₀ ≫ nerveCocone c).app (op ⦋0⦌) (nerveEquiv.symm k)) = F.obj k :=
    fun k => by rw [← hF]; rfl
  rw [isColimitCocone_nerveCocone_iff]
  constructor
  · rintro ⟨hc⟩ y hy
    let s : Cocone F :=
      { pt := y
        ι :=
          { app := fun k => eqToHom (hval k).symm ≫ (hy k).some
            naturality := fun _ _ _ => Subsingleton.elim _ _ } }
    exact ⟨hc.desc s⟩
  · intro hy
    have hd : ∀ s : Cocone F, Nonempty (c.pt ⟶ s.pt) := fun s =>
      hy s.pt fun k => ⟨eqToHom (hval k) ≫ s.ι.app k⟩
    exact ⟨{ desc := fun s => (hd s).some
             fac := fun _ _ => Subsingleton.elim _ _
             uniq := fun _ _ _ => Subsingleton.elim _ _ }⟩

namespace OrderedElements

variable {B : Type u} [Category.{0} B] (F : B ⥤ PartOrd.{u})

/-! ### Functors to ordered elements -/

section Lift

variable {J : Type*} [Category.{0} J]

/-- The functor to ordered elements of a family of elements over the objects of a functor to
the base. -/
def lift (G : J ⥤ B) (v : ∀ j, F.obj (G.obj j))
    (h : ∀ {i j : J} (f : i ⟶ j), F.map (G.map f) (v i) ≤ v j) : J ⥤ OrderedElements F where
  obj j := ⟨G.obj j, v j⟩
  map f := ⟨G.map f, h f⟩
  map_id j := Subtype.ext (G.map_id j)
  map_comp f g := Subtype.ext (G.map_comp f g)

/-- Functors to ordered elements with the same objects and the same composite to the base are
equal. -/
theorem functor_ext {G G' : J ⥤ OrderedElements F} (hπ : G ⋙ π F = G' ⋙ π F)
    (hobj : ∀ j, G.obj j = G'.obj j) : G = G' := by
  refine CategoryTheory.Functor.ext hobj fun i j f => (π F).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom hπ f

/-- Functors given by the same elements are equal. -/
theorem lift_congr {G : J ⥤ B} {v v' : ∀ j, F.obj (G.obj j)}
    {h : ∀ {i j : J} (f : i ⟶ j), F.map (G.map f) (v i) ≤ v j}
    {h' : ∀ {i j : J} (f : i ⟶ j), F.map (G.map f) (v' i) ≤ v' j} (e : v = v') :
    lift F G v h = lift F G v' h' := by
  subst e
  rfl

/-- Every functor to ordered elements is given by a family of elements. -/
theorem exists_eq_lift (G : J ⥤ B) (Φ : J ⥤ OrderedElements F) (hΦ : Φ ⋙ π F = G) :
    ∃ (v : ∀ j, F.obj (G.obj j))
      (h : ∀ {i j : J} (f : i ⟶ j), F.map (G.map f) (v i) ≤ v j), Φ = lift F G v h := by
  subst hΦ
  exact ⟨fun j => (Φ.obj j).val, fun {i j} f => (Φ.map f).2, functor_ext F rfl fun _ => rfl⟩

/-- The elements over one object that are the same ordered element are equal. -/
theorem val_injective {b : B} {a a' : F.obj b}
    (h : (⟨b, a⟩ : OrderedElements F) = ⟨b, a'⟩) : a = a' := by
  injection h

end Lift

/-- Two maps to the nerve of the ordered elements with the same composite to the base and the
same values on vertices are equal. -/
theorem nerve_hom_ext {Z : SSet.{u}} {f g : Z ⟶ nerve (OrderedElements F)}
    (hπ : f ≫ nerveMap (π F) = g ≫ nerveMap (π F))
    (h : ∀ z : Z _⦋0⦌, f.app _ z = g.app _ z) : f = g := by
  ext Δ s
  have hπ' : f.app Δ s ⋙ π F = g.app Δ s ⋙ π F := congrArg (fun φ : Z ⟶ nerve B => φ.app Δ s) hπ
  refine functor_ext F hπ' fun i => ?_
  have key : ∀ φ : Z ⟶ nerve (OrderedElements F), (φ.app Δ s).obj i =
      (φ.app (op ⦋0⦌) (Z.map (SimplexCategory.const ⦋0⦌ Δ.unop i).op s)).obj 0 := fun φ => by
    rw [NatTrans.naturality_apply]
    rfl
  exact (key f).trans ((congrArg (fun x : (nerve (OrderedElements F)) _⦋0⦌ => x.obj 0) (h _)).trans (key g).symm)

/-! ### The elements of the vertices of a fibre -/

/-- The element of a vertex of the fibre over `b`. -/
noncomputable def fibreVal {b : B}
    (x : (fibre (nerveMap (π F)) (nerveEquiv.symm b) : SSet.{u}) _⦋0⦌) : F.obj b :=
  (nerveEquiv ((fibreIso F b).inv.app _ x)).val

/-- A vertex of the fibre over `b` is the vertex of its element. -/
theorem eq_mk_fibreVal {b : B}
    (x : (fibre (nerveMap (π F)) (nerveEquiv.symm b) : SSet.{u}) _⦋0⦌) :
    x.1 = nerveEquiv.symm (⟨b, fibreVal F x⟩ : OrderedElements F) := by
  have h := congrArg (fun φ : nerve (Fibre F b) ⟶ nerve (OrderedElements F) =>
    φ.app _ ((fibreIso F b).inv.app _ x)) (fibreIso_hom_ι F b)
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, Iso.inv_hom_id_app_apply] at h
  refine h.trans ?_
  apply nerveEquiv.injective
  rfl

/-- The element of a vertex of the fibre is determined by the vertex. -/
theorem fibreVal_eq {b : B}
    {x : (fibre (nerveMap (π F)) (nerveEquiv.symm b) : SSet.{u}) _⦋0⦌} {a : F.obj b}
    (h : x.1 = nerveEquiv.symm (⟨b, a⟩ : OrderedElements F)) : fibreVal F x = a :=
  val_injective F (nerveEquiv.symm.injective ((eq_mk_fibreVal F x).symm.trans h))

/-- A cocone in the fibre over `b` is a colimit cocone exactly when the element of its point
is below every element that is above the elements of the diagram. -/
theorem isColimitCocone_fibre_iff {b : B} {K : Type u} [Category.{0} K]
    (h : nerve K ⊗ Δ[1] ⟶ (fibre (nerveMap (π F)) (nerveEquiv.symm b) : SSet.{u}))
    (x : (fibre (nerveMap (π F)) (nerveEquiv.symm b) : SSet.{u}) _⦋0⦌)
    (hx : ι₁ ≫ h = const x) :
    IsColimitCocone h x ↔ ∀ a : F.obj b,
      (∀ k : K, fibreVal F ((ι₀ ≫ h).app (op ⦋0⦌) (nerveEquiv.symm k)) ≤ a) → fibreVal F x ≤ a := by
  rw [← isColimitCocone_comp_iso_iff (fibreIso F b).inv h x,
    isColimitCocone_nerve_thin_iff _ _ (ι₁_comp_comp_eq_const _ hx)]
  constructor
  · intro H a ha
    exact (H ⟨a⟩ fun k => ⟨⟨ha k⟩⟩).some.down
  · intro H y hy
    exact ⟨⟨H y.val fun k => (hy k).some.down⟩⟩

/-- A map over one vertex of the base is monotone along edges. -/
theorem val_le_of_edge {Z : SSet.{u}} (G : Z ⟶ nerve (OrderedElements F)) {b : B}
    (hG : G ≫ nerveMap (π F) = const (nerveEquiv.symm b)) {x y : Z _⦋0⦌} (e : Edge x y)
    {a a' : F.obj b} (hx : G.app _ x = nerveEquiv.symm (⟨b, a⟩ : OrderedElements F))
    (hy : G.app _ y = nerveEquiv.symm (⟨b, a'⟩ : OrderedElements F)) : a ≤ a' := by
  let G' : Z ⟶ (fibre (nerveMap (π F)) (nerveEquiv.symm b) : SSet.{u}) :=
    Subcomplex.lift G (range_le_fibre _ _ _ hG)
  have hle := (nerve.homEquiv (e.map (G' ≫ (fibreIso F b).inv))).down
  rw [← fibreVal_eq F (x := G'.app _ x) hx, ← fibreVal_eq F (x := G'.app _ y) hy]
  exact hle

end OrderedElements

end InfinityCat
