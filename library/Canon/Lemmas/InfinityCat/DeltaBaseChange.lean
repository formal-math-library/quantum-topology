/-
Base change of infinity-categories with compatible tensor products.
-/
import Canon.InfinityCat.DeltaMonoidal
import Canon.Lemmas.InfinityCat.BaseChange

/-!
# Base change of `Δⁿ`-monoidal infinity-categories along functors that preserve cells

Let `Φ` be a functor from `Δᵃ` to `Δᵇ` that sends the corolla to the corolla and, for every
object `I`, the cells of `I` bijectively to the cells of `Φ I`.  Then the pullback of a
`Δᵇ`-monoidal infinity-category along the nerve of the opposite of `Φ` is a `Δᵃ`-monoidal
infinity-category.  The inclusions of one axis, or of some of the axes, of `Δᵇ` are such
functors.

## Main results

* `InfinityCat.isDeltaMonoidal_of_isPullback_nerveMap`: the base change.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

namespace DeltaN

variable {b : ℕ}

/-- Two morphisms of `Δᵇ` with the same target and equal sources, whose components take the
same values, give the same edge of the nerve of the opposite of `Δᵇ`. -/
theorem mk₁_op_eq_of_val {X X' Y : DeltaN.{u} b} (h : X = X') (f : X ⟶ Y) (f' : X' ⟶ Y)
    (hf : ∀ (j : Fin b) (x : Fin ((X.shape j).len + 1)) (x' : Fin ((X'.shape j).len + 1)),
      (x : ℕ) = x' → ((f j).toOrderHom x : ℕ) = (f' j).toOrderHom x') :
    (ComposableArrows.mk₁ f.op : ComposableArrows (DeltaN.{u} b)ᵒᵖ 1) =
      ComposableArrows.mk₁ f'.op := by
  subst h
  have : f = f' := by
    funext j
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => Fin.ext (hf j x x rfl)))
  rw [this]

end DeltaN

variable {a b : ℕ} {C C' : SSet.{u}} {p : C ⟶ NDelta.{u} a} {p' : C' ⟶ NDelta.{u} b}
  {t : C ⟶ C'}

/-- Let `Φ` be a functor from `Δᵃ` to `Δᵇ` that sends the corolla to the corolla and such that,
for every object `I`, there is a bijection `e` from the cells of `I` to the cells of `Φ I` for
which `Φ` sends the morphism picking out a cell `c` to the morphism picking out `e c`: in each
coordinate `j` it sends `x` to `e c j + x`.  Then a pullback of a `Δᵇ`-monoidal
infinity-category along the nerve of the opposite of `Φ` is a `Δᵃ`-monoidal
infinity-category. -/
theorem isDeltaMonoidal_of_isPullback_nerveMap (Φ : DeltaN.{u} a ⥤ DeltaN.{u} b)
    (sq : IsPullback t p p' (nerveMap Φ.op)) (hp' : IsDeltaMonoidal b p')
    (hcor : Φ.obj (DeltaN.corolla a) = DeltaN.corolla b)
    (hcell : ∀ I : Fin a → SimplexCategory,
      ∃ e : DeltaN.Cell I ≃ DeltaN.Cell (Φ.obj (DeltaN.of I)).shape,
        ∀ (c : DeltaN.Cell I) (j : Fin b)
          (x : Fin (((Φ.obj (DeltaN.corolla a)).shape j).len + 1)),
          ((Φ.map (DeltaN.cellHom I c) j).toOrderHom x : ℕ) = (e c j : ℕ) + x) :
    IsDeltaMonoidal a p := by
  refine ⟨IsCoCartesianFibration.of_isPullback sq hp'.isCoCartesianFibration, fun I => ?_⟩
  obtain ⟨e, he⟩ := hcell I
  obtain ⟨F, hF, hE⟩ := hp'.segal (Φ.obj (DeltaN.of I)).shape
  have hpt : (nerveMap Φ.op).app _ (NDelta.pt I) = NDelta.pt (Φ.obj (DeltaN.of I)).shape := by
    unfold NDelta.pt
    erw [nerveMap_app_mk₀]
    rfl
  have hco : (nerveMap Φ.op).app _ (NDelta.corolla a) = NDelta.corolla b := by
    unfold NDelta.corolla
    erw [nerveMap_app_mk₀]
    exact congrArg (fun X => nerveEquiv.symm (op X)) hcor
  have hedge : ∀ c, (nerveMap Φ.op).app _ (NDelta.cellEdge I c).edge =
      (NDelta.cellEdge (Φ.obj (DeltaN.of I)).shape (e c)).edge := by
    intro c
    refine (nerveMap_app_mk₁ Φ.op (DeltaN.cellHom I c).op).trans ?_
    refine DeltaN.mk₁_op_eq_of_val hcor (Φ.map (DeltaN.cellHom I c)) (DeltaN.cellHom _ (e c))
      fun j x x' hx => ?_
    rw [he c j x, hx]
    change _ = ((SimplexCategory.mkOfSucc (e c j)).toOrderHom x' : ℕ)
    fin_cases x' <;> rfl
  refine exists_isAssociatedFunctor_of_isPullback_of_eq sq (NDelta.cellEdge I)
    (fun c => NDelta.cellEdge _ (e c)) hedge hpt (fun _ => hco)
    (fun c => F (e c)) (fun c => hF _) ?_
  have key : (Pi.lift fun c => F (e c)) =
      Pi.lift F ≫ (Pi.reindex e fun _ => (fibre p' (NDelta.corolla b) : SSet.{u})).inv := by
    apply Pi.hom_ext
    intro c
    rw [Pi.lift_π, Category.assoc]
    erw [Pi.reindex_inv_π]
    rw [Pi.lift_π]
  rw [key]
  have := hE.iso_comp_iso (Iso.refl _)
    (Pi.reindex e fun _ => (fibre p' (NDelta.corolla b) : SSet.{u})).symm
  simpa using this

end InfinityCat
