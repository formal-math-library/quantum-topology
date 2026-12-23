import Canon.Lemmas.InfinityCat.DiscreteRightFibration

/-!
# The elements of a presheaf

For a presheaf `P : Dᵒᵖ ⥤ Type w` the category `PresheafElements P` has as objects the pairs
of an object `d` of `D` and an element of `P` at `d`; a morphism is a morphism of `D` that
restricts the target element to the source element.  A chain of composable morphisms of this
category is determined by its image in `D` and its last object, so the nerve of the projection
to `D` is a discrete right fibration.

## Main definitions and results

* `InfinityCat.PresheafElements P`, `InfinityCat.PresheafElements.proj P`: the category of
  elements and its projection to the base.
* `InfinityCat.PresheafElements.liftLast`: the chain over a chain of the base that ends at a
  given element.
* `InfinityCat.PresheafElements.chain_ext`: chains are determined by their image and their
  last object.
* `InfinityCat.isDiscreteRightFibration_nerveMap_proj`: the nerve of the projection is a
  discrete right fibration.
-/

universe w v u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {D : Type u} [Category.{v} D] (P : Dᵒᵖ ⥤ Type w)

/-- The elements of a presheaf `P` on `D`: pairs of an object `d` of `D` and an element of
`P` at `d`. -/
structure PresheafElements where
  /-- The object of the base. -/
  base : D
  /-- The element of the presheaf over the object of the base. -/
  elt : P.obj (op base)

namespace PresheafElements

variable {P}

/-- A morphism of elements of a presheaf is a morphism of the base that restricts the target
element to the source element. -/
instance : Category.{v} (PresheafElements P) where
  Hom a b := {f : a.base ⟶ b.base // P.map f.op b.elt = a.elt}
  id a := ⟨𝟙 a.base, by simp⟩
  comp f g := ⟨f.1 ≫ g.1, by rw [op_comp, Functor.map_comp_apply, g.2, f.2]⟩

/-- Two morphisms of elements of a presheaf with the same underlying morphism of the base are
equal. -/
lemma hom_ext {a b : PresheafElements P} {f g : a ⟶ b} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

/-- The underlying morphism of the base of an identification morphism of elements. -/
lemma eqToHom_val {a b : PresheafElements P} (h : a = b) :
    (eqToHom h).1 = eqToHom (congrArg base h) := by
  subst h
  rfl

variable (P)

/-- The projection from the elements of a presheaf to the base. -/
def proj : PresheafElements P ⥤ D where
  obj a := a.base
  map f := f.1

/-- The chain of elements of `P` over a chain `τ` of `D` that ends at the element `x` over
the last object of `τ`. -/
def liftLast {m : ℕ} (τ : ComposableArrows D m) (x : P.obj (op (τ.obj (Fin.last m)))) :
    ComposableArrows (PresheafElements P) m where
  obj i := ⟨τ.obj i, P.map (τ.map (homOfLE (Fin.le_last i))).op x⟩
  map {i j} f := ⟨τ.map f, by
    rw [← Functor.map_comp_apply, ← op_comp, ← τ.map_comp]
    rfl⟩
  map_id i := Subtype.ext (τ.map_id i)
  map_comp f g := Subtype.ext (τ.map_comp f g)

/-- The lifted chain lies over the given chain of the base. -/
lemma liftLast_comp_proj {m : ℕ} (τ : ComposableArrows D m)
    (x : P.obj (op (τ.obj (Fin.last m)))) : liftLast P τ x ⋙ proj P = τ :=
  rfl

/-- The lifted chain ends at the given element. -/
lemma liftLast_obj_last {m : ℕ} (τ : ComposableArrows D m)
    (x : P.obj (op (τ.obj (Fin.last m)))) :
    (liftLast P τ x).obj (Fin.last m) = ⟨τ.obj (Fin.last m), x⟩ := by
  change (⟨_, P.map (τ.map (𝟙 _)).op x⟩ : PresheafElements P) = _
  rw [τ.map_id, op_id, P.map_id]
  rfl

/-- A chain of elements of a presheaf is the lift of its image in the base ending at its last
object. -/
lemma eq_liftLast {m : ℕ} (s : ComposableArrows (PresheafElements P) m) :
    s = liftLast P (s ⋙ proj P) (s.obj (Fin.last m)).elt := by
  have hobj : ∀ i, s.obj i = (liftLast P (s ⋙ proj P) (s.obj (Fin.last m)).elt).obj i :=
    fun i ↦ congrArg (PresheafElements.mk (s.obj i).base)
      (s.map (homOfLE (Fin.le_last i))).2.symm
  refine ComposableArrows.ext hobj (fun i hi ↦ ?_)
  apply hom_ext
  have e₁ := eqToHom_val (hobj ⟨i, by omega⟩)
  have e₂ := eqToHom_val (hobj ⟨i + 1, by omega⟩).symm
  have e₃ : (s.map' i (i + 1)).1 = 𝟙 _ ≫ (s.map' i (i + 1)).1 ≫ 𝟙 _ := by simp
  exact e₃.trans (congrArg₂ (fun a b ↦ a ≫ (s.map' i (i + 1)).1 ≫ b) e₁ e₂).symm

/-- The lift of a chain of the base depends only on the chain and on the element it ends
at. -/
lemma liftLast_congr {m : ℕ} {τ τ' : ComposableArrows D m} (hτ : τ = τ')
    {x : P.obj (op (τ.obj (Fin.last m)))} {x' : P.obj (op (τ'.obj (Fin.last m)))}
    (hx : (⟨τ.obj (Fin.last m), x⟩ : PresheafElements P) = ⟨τ'.obj (Fin.last m), x'⟩) :
    liftLast P τ x = liftLast P τ' x' := by
  subst hτ
  obtain rfl : x = x' := eq_of_heq (PresheafElements.mk.inj hx).2
  rfl

/-- A chain of elements of a presheaf is determined by its image in the base and its last
object. -/
lemma chain_ext {m : ℕ} (s t : ComposableArrows (PresheafElements P) m)
    (h : s ⋙ proj P = t ⋙ proj P) (hl : s.obj (Fin.last m) = t.obj (Fin.last m)) : s = t := by
  rw [eq_liftLast P s, eq_liftLast P t]
  exact liftLast_congr P h hl

end PresheafElements


/-- The nerve of the projection from the elements of a presheaf to its base is a discrete
right fibration. -/
theorem isDiscreteRightFibration_nerveMap_proj {D : Type (max u v)} [Category.{v} D]
    (P : Dᵒᵖ ⥤ Type (max u v)) :
    IsDiscreteRightFibration (nerveMap (PresheafElements.proj P)) := by
  intro n t x hx
  obtain ⟨⟨d, a⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
  have hd : d = t.obj (Fin.last n) := congrArg (fun s : ComposableArrows D 0 ↦ s.obj 0) hx
  subst hd
  refine ⟨PresheafElements.liftLast P t a, ⟨rfl, ?_⟩, ?_⟩
  · exact ComposableArrows.ext₀ (PresheafElements.liftLast_obj_last P t a)
  · rintro y ⟨hy, hyv⟩
    refine PresheafElements.chain_ext P _ _ hy ?_
    exact (congrArg (fun s : ComposableArrows (PresheafElements P) 0 ↦ s.obj 0) hyv).trans
      (PresheafElements.liftLast_obj_last P t a).symm

end InfinityCat
