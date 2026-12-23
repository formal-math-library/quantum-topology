import Canon.InfinityCat.DeltaMonoidal
import Canon.Lemmas.FurtherTheory.MonoidalFunctorModule.ActiveInert
import Mathlib.CategoryTheory.FiberedCategory.Fibered

/-!
# The inert arrows of `Δⁿ`

An inert arrow of the opposite of `Δⁿ` goes from an object to an interval in it.  The category of
the inert arrows is fibred over the opposite of `Δⁿ` by the source, because every morphism of `Δⁿ`
is an active morphism followed by an inert one in a unique way.

## Main definitions and results

* `InfinityCat.InertArrow n`: the inert arrows, with `InertArrow.source`, `InertArrow.target` and
  the transformation `InertArrow.restriction` between them.
* `InfinityCat.InertArrow.isFibered_source`
* `InfinityCat.InertArrow.isActive_of_isCartesian`: a cartesian morphism has an active target part.
-/

universe u

open CategoryTheory Opposite

namespace InfinityCat

namespace DeltaN

variable {n : ℕ} {X Y Z W : DeltaN.{u} n}

/-- Every morphism of `Δⁿ` is an active morphism followed by an inert one. -/
theorem exists_isActive_isInert (f : X ⟶ Y) : ∃ (Z : DeltaN.{u} n) (p : X ⟶ Z) (i : Z ⟶ Y),
    IsActive p ∧ IsInert i ∧ p ≫ i = f := by
  choose c p i hp hi h using fun k => FurtherTheory.ActiveInert.exists_active_inert (f k)
  exact ⟨of c, p, i, hp, hi, funext h⟩

/-- Inert morphisms of `Δⁿ` are monomorphisms. -/
theorem IsInert.eq_of_comp_eq {i : Y ⟶ Z} (hi : IsInert i) {f g : X ⟶ Y} (h : f ≫ i = g ≫ i) :
    f = g :=
  funext fun k => (hi k).eq_of_comp_eq (congrFun h k)

/-- Active and inert morphisms of `Δⁿ` are orthogonal. -/
theorem IsActive.exists_lift {p : X ⟶ Y} (hp : IsActive p) {i : Z ⟶ W} (hi : IsInert i)
    {f : X ⟶ Z} {g : Y ⟶ W} (h : p ≫ g = f ≫ i) : ∃ l : Y ⟶ Z, p ≫ l = f ∧ l ≫ i = g := by
  have e : ∀ k y, (g k).toOrderHom ((p k).toOrderHom y) = (i k).toOrderHom ((f k).toOrderHom y) :=
    fun k y => congrArg (fun φ : X ⟶ W => (φ k).toOrderHom y) h
  choose l hl using fun k => (hi k).exists_comp_eq (g k)
    (by
      have h₀ := e k 0
      rw [(hp k).1] at h₀
      rw [h₀]
      exact (i k).toOrderHom.monotone (Fin.zero_le _))
    (by
      have h₁ := e k (Fin.last _)
      rw [(hp k).2] at h₁
      rw [h₁]
      exact (i k).toOrderHom.monotone (Fin.le_last _))
  have hl' : (l : Y ⟶ Z) ≫ i = g := funext hl
  refine ⟨l, hi.eq_of_comp_eq ?_, hl'⟩
  rw [Category.assoc, hl', h]

/-- An isomorphism of `Δⁿ` is active. -/
theorem isActive_of_isIso (f : X ⟶ Y) [IsIso f] : IsActive f := fun k => by
  have h : ∀ y, (f k).toOrderHom ((inv f k).toOrderHom y) = y := fun y =>
    congrArg (fun φ : Y ⟶ Y => (φ k).toOrderHom y) (IsIso.inv_hom_id f)
  exact ⟨le_antisymm (((f k).toOrderHom.monotone (Fin.zero_le _)).trans_eq (h 0)) (Fin.zero_le _),
    le_antisymm (Fin.le_last _) ((h _).symm.trans_le ((f k).toOrderHom.monotone (Fin.le_last _)))⟩

/-- A composite of active morphisms of `Δⁿ` is active. -/
theorem IsActive.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsActive f) (hg : IsActive g) :
    IsActive (f ≫ g) := fun k =>
  ⟨(congrArg (g k).toOrderHom (hf k).1).trans (hg k).1,
    (congrArg (g k).toOrderHom (hf k).2).trans (hg k).2⟩

/-- A morphism of `Δⁿ` that is active and inert is an isomorphism. -/
theorem IsActive.isIso {f : X ⟶ Y} (hf : IsActive f) (hf' : IsInert f) : IsIso f := by
  obtain ⟨l, h, h'⟩ := hf.exists_lift hf' ((Category.comp_id f).trans (Category.id_comp f).symm)
  exact ⟨l, h, h'⟩

/-- A morphism of `Δⁿ` is inert if its composites with two inert morphisms are. -/
theorem IsInert.of_comp {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsInert (f ≫ g)) (hg : IsInert g) :
    IsInert f := fun k i => by
  have h₁ : ((g k).toOrderHom ((f k).toOrderHom i) : ℕ) =
    ((g k).toOrderHom ((f k).toOrderHom 0) : ℕ) + i := h k i
  have h₂ := hg k ((f k).toOrderHom i)
  have h₃ := hg k ((f k).toOrderHom 0)
  omega

/-- A composite of inert morphisms of `Δⁿ` is inert. -/
theorem IsInert.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsInert f) (hg : IsInert g) :
    IsInert (f ≫ g) := fun k i => by
  have h₁ := hf k i
  have h₂ := hg k ((f k).toOrderHom i)
  have h₃ := hg k ((f k).toOrderHom 0)
  change ((g k).toOrderHom ((f k).toOrderHom i) : ℕ) =
    ((g k).toOrderHom ((f k).toOrderHom 0) : ℕ) + i
  omega

end DeltaN

/-- The category of the inert arrows of the opposite of `Δⁿ`. -/
abbrev InertArrow (n : ℕ) : Type u :=
  ObjectProperty.FullSubcategory fun f : Arrow (DeltaN.{u} n)ᵒᵖ => DeltaN.IsInert f.hom.unop

namespace InertArrow

variable {n : ℕ}

/-- The source of an inert arrow. -/
abbrev source (n : ℕ) : InertArrow.{u} n ⥤ (DeltaN.{u} n)ᵒᵖ :=
  ObjectProperty.ι _ ⋙ Arrow.leftFunc

/-- The target of an inert arrow. -/
abbrev target (n : ℕ) : InertArrow.{u} n ⥤ (DeltaN.{u} n)ᵒᵖ :=
  ObjectProperty.ι _ ⋙ Arrow.rightFunc

/-- The inert arrows, as a transformation. -/
abbrev restriction (n : ℕ) : source.{u} n ⟶ target n :=
  Functor.whiskerLeft (ObjectProperty.ι _) Arrow.leftToRight

/-- A morphism of inert arrows with an active target part is strongly cartesian. -/
theorem isStronglyCartesian {a b : InertArrow.{u} n} (f : a ⟶ b)
    (hf : DeltaN.IsActive f.hom.right.unop) :
    (source n).IsStronglyCartesian ((source n).map f) f where
  universal_property' {c} g f' hf' := by
    have h : g ≫ f.hom.left = f'.hom.left :=
      IsHomLift.eq_of_isHomLift (source n) (g ≫ (source n).map f) f'
    obtain ⟨l, hl, hl'⟩ := hf.exists_lift (i := c.obj.hom.unop) c.property
      (f := f'.hom.right.unop) (g := a.obj.hom.unop ≫ g.unop) (by
        have h₁ := congrArg Quiver.Hom.unop (Arrow.w f.hom)
        have h₂ := congrArg Quiver.Hom.unop (Arrow.w f'.hom)
        rw [← h] at h₂
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g.unop) h₁.symm).trans ?_)
        exact (Category.assoc _ _ _).trans h₂)
    refine ⟨ObjectProperty.homMk (Arrow.homMk g l.op (congrArg Quiver.Hom.op hl').symm),
      ⟨.map (p := source n) (ObjectProperty.homMk (Arrow.homMk g l.op _)), ?_⟩, ?_⟩
    · exact ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ h (congrArg Quiver.Hom.op hl))
    · rintro χ ⟨hχ, hχ'⟩
      have e : g = χ.hom.left := IsHomLift.eq_of_isHomLift (source n) g χ
      refine ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ e.symm ?_)
      refine Quiver.Hom.unop_inj (DeltaN.IsInert.eq_of_comp_eq c.property ?_)
      exact (congrArg Quiver.Hom.unop (Arrow.w χ.hom)).symm.trans (by rw [← e]; exact hl'.symm)

/-- Every inert arrow at the end of a morphism is the end of a morphism with an active target
part. -/
theorem exists_isActive (b : InertArrow.{u} n) {X : (DeltaN.{u} n)ᵒᵖ} (f : X ⟶ (source n).obj b) :
    ∃ (Z : (DeltaN.{u} n)ᵒᵖ) (i : X ⟶ Z) (hi : DeltaN.IsInert i.unop)
      (g : (⟨Arrow.mk i, hi⟩ : InertArrow.{u} n) ⟶ b),
      g.hom.left = f ∧ DeltaN.IsActive g.hom.right.unop := by
  obtain ⟨Z, p, i, hp, hi, h⟩ := DeltaN.exists_isActive_isInert (b.obj.hom.unop ≫ f.unop)
  exact ⟨op Z, i.op, hi, ObjectProperty.homMk (Arrow.homMk f p.op
    (congrArg Quiver.Hom.op h).symm), rfl, hp⟩

/-- The inert arrows are fibred over their sources. -/
instance isFibered_source : (source.{u} n).IsFibered :=
  Functor.IsFibered.of_exists_isStronglyCartesian fun b X f => by
    obtain ⟨Z, i, hi, g, rfl, hg⟩ := exists_isActive b f
    exact ⟨_, g, isStronglyCartesian g hg⟩

/-- A cartesian morphism of inert arrows has an active target part. -/
theorem isActive_of_isCartesian {a b : InertArrow.{u} n} (f : a ⟶ b)
    (hf : (source n).IsCartesian ((source n).map f) f) : DeltaN.IsActive f.hom.right.unop := by
  obtain ⟨Z, i, hi, g, hgf, hg⟩ := exists_isActive b f.hom.left
  have hg' : (source n).IsStronglyCartesian ((source n).map f) g := by
    have := isStronglyCartesian g hg
    rwa [show (source n).map g = (source n).map f from hgf] at this
  let e := Functor.IsCartesian.domainUniqueUpToIso (source n) ((source n).map f) g f
  have he : e.hom ≫ g = f := Functor.IsCartesian.fac (source n) ((source n).map f) g f
  rw [← he]
  have : IsIso e.hom.hom.right.unop := by infer_instance
  exact hg.comp (DeltaN.isActive_of_isIso _)

/-- A cartesian morphism of inert arrows with an inert source part has an invertible target
part. -/
theorem isIso_right_of_isCartesian {a b : InertArrow.{u} n} (f : a ⟶ b)
    (hf : (source n).IsCartesian ((source n).map f) f) (hf' : DeltaN.IsInert f.hom.left.unop) :
    IsIso f.hom.right := by
  have h : DeltaN.IsInert f.hom.right.unop := by
    refine DeltaN.IsInert.of_comp (g := a.obj.hom.unop) ?_ a.property
    rw [show f.hom.right.unop ≫ a.obj.hom.unop = b.obj.hom.unop ≫ f.hom.left.unop from
      (congrArg Quiver.Hom.unop (Arrow.w f.hom)).symm]
    exact DeltaN.IsInert.comp b.property hf'
  have := (isActive_of_isCartesian f hf).isIso h
  exact (isIso_unop_iff _).1 this

end InertArrow

end InfinityCat
