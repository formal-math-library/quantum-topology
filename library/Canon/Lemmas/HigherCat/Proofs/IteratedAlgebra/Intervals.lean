import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.InertArrows
import Canon.Lemmas.InfinityCat.TruthValuesAlgebra
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# The intervals of an object of `Δⁿ`

The inert arrows out of an object of the opposite of `Δⁿ` are the intervals of that object, and form
a thin category.  Its cells are the arrows to the corolla.  The cells in an interval are the cells
of the object that the interval is.

## Main definitions and results

* `InfinityCat.InertArrow.Intervals I`: the intervals of `I`, with the cells `InertArrow.cell I`.
* `InfinityCat.InertArrow.exists_equiv_cells`: the cells in an interval.
-/

universe u

open CategoryTheory Opposite

namespace InfinityCat

variable {n : ℕ} {I : Fin n → SimplexCategory}

namespace DeltaN

/-- An inert morphism from the corolla is that of a cell. -/
theorem IsInert.exists_cellHom_eq {f : corolla.{u} n ⟶ of I} (hf : IsInert f) :
    ∃ c, cellHom I c = f := by
  have h : ∀ k, ((f k).toOrderHom (1 : Fin 2) : ℕ) = ((f k).toOrderHom (0 : Fin 2) : ℕ) + 1 :=
    fun k => hf k (1 : Fin 2)
  refine ⟨fun k => ⟨(f k).toOrderHom (0 : Fin 2), ?_⟩, funext fun k =>
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))⟩
  · have := h k
    have : ((f k).toOrderHom (1 : Fin 2) : ℕ) < (I k).len + 1 := Fin.isLt _
    omega
  · match i with
    | 0 => rfl
    | 1 => exact Fin.ext (h k).symm

/-- A cell is determined by its morphism. -/
theorem cellHom_injective : Function.Injective (cellHom.{u} I) := fun _ _ h => funext fun k =>
  Fin.castSucc_injective _
    (congrArg (fun f : corolla.{u} n ⟶ of I => (f k).toOrderHom (0 : Fin 2)) h)

/-- A cell that lies in another one is equal to it. -/
theorem eq_of_comp_cellHom {r : corolla.{u} n ⟶ corolla n} {c c' : Cell I}
    (h : r ≫ cellHom.{u} I c = cellHom.{u} I c') : c = c' := by
  have e : ∀ k (i : Fin 2), (c k : ℕ) + ((r k).toOrderHom i : Fin 2) = c' k + i := fun k i =>
    (isInert_cellHom.{u} I c k ((r k).toOrderHom i)).symm.trans
      ((congrArg (fun f : corolla.{u} n ⟶ of I => ((f k).toOrderHom i : ℕ)) h).trans
        (isInert_cellHom.{u} I c' k i))
  refine funext fun k => Fin.ext ?_
  have h₀ := e k 0
  have h₁ := e k 1
  have h₂ := ((r k).toOrderHom (1 : Fin 2)).isLt
  change _ < 2 at h₂
  change _ = _ + 0 at h₀
  change _ = _ + 1 at h₁
  omega

end DeltaN

namespace InertArrow

variable (I) in
/-- The category of the intervals of `I`: the inert arrows out of `I`. -/
abbrev Intervals : Type u := (source.{u} n).Fiber (op (DeltaN.of I))

/-- An inert arrow has at most one map to another over a map of the sources. -/
instance faithful_source : (source.{u} n).Faithful where
  map_injective {a b f g} h := by
    refine ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ h (Quiver.Hom.unop_inj
      (DeltaN.IsInert.eq_of_comp_eq a.property ?_)))
    refine (congrArg Quiver.Hom.unop (Arrow.w f.hom)).symm.trans
      (Eq.trans ?_ (congrArg Quiver.Hom.unop (Arrow.w g.hom)))
    exact congrArg (fun l => b.obj.hom.unop ≫ Quiver.Hom.unop l) h

/-- Between intervals there is at most one inclusion. -/
instance isThin_intervals : Quiver.IsThin (Intervals.{u} I) := fun a b => ⟨fun f g => by
  refine Functor.Fiber.hom_ext ((source n).map_injective ?_)
  rw [IsHomLift.fac' (source n) (𝟙 (op (DeltaN.of I))) (Functor.Fiber.fiberInclusion.map f),
    IsHomLift.fac' (source n) (𝟙 (op (DeltaN.of I))) (Functor.Fiber.fiberInclusion.map g)]⟩

/-- The interval of an inert arrow. -/
def interval {Z : (DeltaN.{u} n)ᵒᵖ} (i : op (DeltaN.of I) ⟶ Z) (hi : DeltaN.IsInert i.unop) :
    Intervals.{u} I :=
  ⟨⟨Arrow.mk i, hi⟩, rfl⟩

variable (I) in
/-- A cell, as an interval. -/
def cell (c : DeltaN.Cell I) : Intervals.{u} I :=
  interval (DeltaN.cellHom I c).op (DeltaN.isInert_cellHom I c)

/-- The arrows of intervals are the factorisations. -/
theorem exists_hom {Z Z' : (DeltaN.{u} n)ᵒᵖ} {i : op (DeltaN.of I) ⟶ Z}
    {hi : DeltaN.IsInert i.unop} {i' : op (DeltaN.of I) ⟶ Z'} {hi' : DeltaN.IsInert i'.unop}
    {r : Z ⟶ Z'} (h : i ≫ r = i') : ∃ f : interval i hi ⟶ interval i' hi', f.1.hom.right = r := by
  let f : (⟨Arrow.mk i, hi⟩ : InertArrow.{u} n) ⟶ ⟨Arrow.mk i', hi'⟩ :=
    ObjectProperty.homMk (Arrow.homMk (𝟙 _) r ((Category.id_comp _).trans h.symm))
  exact ⟨⟨f, .map (p := source n) f⟩, rfl⟩

/-- The factorisation that an arrow of intervals is. -/
theorem comp_right {Z Z' : (DeltaN.{u} n)ᵒᵖ} {i : op (DeltaN.of I) ⟶ Z}
    {hi : DeltaN.IsInert i.unop} {i' : op (DeltaN.of I) ⟶ Z'} {hi' : DeltaN.IsInert i'.unop}
    (f : interval i hi ⟶ interval i' hi') : i ≫ f.1.hom.right = i' := by
  have h : 𝟙 (op (DeltaN.of I)) = f.1.hom.left :=
    @IsHomLift.eq_of_isHomLift _ _ _ _ (source n) (interval i hi).1 (interval i' hi').1 (𝟙 _)
      f.1 f.2
  exact (Arrow.w f.1.hom).symm.trans ((congrArg (· ≫ i') h.symm).trans (Category.id_comp _))

/-- There are no arrows between different cells. -/
theorem eq_of_hom_cell {c c' : DeltaN.Cell I} (f : cell.{u} I c ⟶ cell I c') : c = c' :=
  DeltaN.eq_of_comp_cellHom (congrArg Quiver.Hom.unop (comp_right f))

/-- The cells in an interval are the cells of the object that the interval is. -/
theorem exists_equiv_cells (b : Intervals.{u} I) :
    ∃ σ : DeltaN.Cell b.1.obj.right.unop.shape ≃ {c // Nonempty (b ⟶ cell I c)},
      ∀ d, ∃ f : b ⟶ cell I (σ d), f.1.hom.right = (DeltaN.cellHom.{u} _ d).op := by
  obtain ⟨⟨⟨l, r, h⟩, hh⟩, hb⟩ := b
  obtain rfl : l = op (DeltaN.of I) := hb
  change ∃ σ : DeltaN.Cell r.unop.shape ≃ {c // Nonempty (interval h hh ⟶ cell I c)},
    ∀ d, ∃ f : interval h hh ⟶ cell I (σ d), f.1.hom.right = (DeltaN.cellHom.{u} _ d).op
  choose σ hσ using fun d : DeltaN.Cell r.unop.shape =>
    DeltaN.IsInert.exists_cellHom_eq ((DeltaN.isInert_cellHom _ d).comp hh)
  have hf : ∀ d, ∃ f : interval h hh ⟶ cell I (σ d), f.1.hom.right = (DeltaN.cellHom.{u} _ d).op :=
    fun d => exists_hom (congrArg Quiver.Hom.op (hσ d)).symm
  refine ⟨Equiv.ofBijective (fun d => ⟨σ d, ⟨(hf d).choose⟩⟩) ⟨fun d d' e => ?_, ?_⟩, hf⟩
  · have e' : DeltaN.cellHom I (σ d) = DeltaN.cellHom I (σ d') :=
      congrArg (DeltaN.cellHom.{u} I) (congrArg Subtype.val e)
    rw [hσ, hσ] at e'
    exact DeltaN.cellHom_injective (hh.eq_of_comp_eq e')
  · rintro ⟨c, ⟨f⟩⟩
    have hf : f.1.hom.right.unop ≫ h.unop = DeltaN.cellHom I c :=
      congrArg Quiver.Hom.unop (comp_right f)
    obtain ⟨d, hd⟩ := DeltaN.IsInert.exists_cellHom_eq (f := f.1.hom.right.unop)
      (DeltaN.IsInert.of_comp (hf ▸ DeltaN.isInert_cellHom I c) hh)
    exact ⟨d, Subtype.ext (DeltaN.cellHom_injective ((hσ d).trans (hd ▸ hf)))⟩

end InertArrow

end InfinityCat
