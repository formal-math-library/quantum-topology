import Canon.Lemmas.InfinityCat.LeftClasses.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Left fibrations with vertices given by families

Let `ι : E ⟶ T` be a map over a quasicategory `C` of left fibrations, and let maps out of `E` to
left fibrations `E j` make the families over one map to `C` the maps to `E`, as for cocones that
are fixed on a simplicial subset of a shape and free on a family of cells outside it.  If `X`
meets only finitely many summands of a coproduct, then for a morphism `α` out of `X` there are
finitely many indices such that `α` is killed by the classes in `T` of all vertices of `E` whose
components at these indices are zero.

## Main definitions and results

* `InfinityCat.LeftClass.MeetsFinitely`: finitely many summands.
* `InfinityCat.LeftClass.LiftsAlong`: morphisms killed by all cokernels lift.
* `InfinityCat.LeftClass.exists_finset_comp_cls_eq_zero`: the finitely many indices.
-/

universe w u

open CategoryTheory Simplicial Opposite SSet Limits

namespace InfinityCat.LeftClass

section Category

variable {D : Type u} [Category D] [HasZeroMorphisms D]

/-- A morphism out of `X` into a small coproduct is killed by whatever is zero on finitely many
of the summands. -/
def MeetsFinitely (X : D) : Prop :=
  ∀ (J : Type u) (_ : Small.{w} J) (Y : J → D) (c : Cofan Y), IsColimit c →
    ∀ α : X ⟶ c.pt, ∃ s : Finset J,
      ∀ (Z : D) (h : c.pt ⟶ Z), (∀ j ∈ s, c.inj j ≫ h = 0) → α ≫ h = 0

/-- A morphism out of `X` killed by everything that kills `g` lifts along `g`. -/
def LiftsAlong (X : D) : Prop :=
  ∀ (A B : D) (g : A ⟶ B) (α : X ⟶ B),
    (∀ (Z : D) (f : B ⟶ Z), g ≫ f = 0 → α ≫ f = 0) → ∃ β : X ⟶ A, β ≫ g = α

end Category

variable {C : SSet.{u}} [Quasicategory C]
  [HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory]

/-- **Finitely many indices.**  For `α` out of an object that meets coproducts finitely, the
classes of the vertices of `E` that are zero at finitely many indices kill `α`. -/
theorem exists_finset_comp_cls_eq_zero {T E : SSet.{u}} {π : T ⟶ C} {ρ : E ⟶ C}
    (hπ : leftFibrations π) (hρ : leftFibrations ρ) {c : T _⦋0⦌} (hc : IsStronglyInitial c)
    (ι : E ⟶ T) (hι : ι ≫ π = ρ) {J : Type u} [Small.{w} J] {F : J → SSet.{u}}
    {ρF : ∀ j, F j ⟶ C} (hρF : ∀ j, leftFibrations (ρF j)) {q : ∀ j, (F j) _⦋0⦌}
    (hq : ∀ j, IsStronglyInitial (q j)) (pr : ∀ j, E ⟶ F j) (hpr : ∀ j, pr j ≫ ρF j = ρ)
    (hexists : ∀ {Z : SSet.{u}} (v : Z ⟶ C) (a : ∀ j, Z ⟶ F j), (∀ j, a j ≫ ρF j = v) →
      ∃ x : Z ⟶ E, x ≫ ρ = v ∧ ∀ j, x ≫ pr j = a j)
    (hext : ∀ {Z : SSet.{u}} (x x' : Z ⟶ E), x ≫ ρ = x' ≫ ρ →
      (∀ j, x ≫ pr j = x' ≫ pr j) → x = x')
    [HasColimit (Discrete.functor fun j => hoObj ((ρF j).app _ (q j)))]
    {X : ((truncation 2).obj C).HomotopyCategory} (hX : MeetsFinitely.{w} X)
    (α : X ⟶ hoObj (π.app _ c)) :
    ∃ s : Finset J, ∀ (z : C _⦋0⦌) (e : E _⦋0⦌) (he : ρ.app _ e = z),
      (∀ j ∈ s, cls (hq j) ((app_map (pr j) (hpr j) e).trans he) = 0) →
        α ≫ cls hc ((app_map ι hι e).trans he) = 0 := by
  let Y : J → ((truncation 2).obj C).HomotopyCategory := fun j => hoObj ((ρF j).app _ (q j))
  obtain ⟨Qv, hQ⟩ := Truncated.HomotopyCategory.mk_surjective (∐ Y)
  let cof : Cofan Y := Cofan.mk (hoObj Qv) fun j => Sigma.ι Y j ≫ eqToHom hQ.symm
  have hcof : IsColimit cof := (coproductIsCoproduct Y).ofIsoColimit
    (Cofan.ext (eqToIso hQ.symm) fun j => rfl)
  choose a ha hacls using fun j => exists_cls_eq (hρF j) (hq j) (cof.inj j)
  -- the universal vertex
  obtain ⟨x, hxρ, hxpr⟩ := hexists (yonedaEquiv.symm Qv) (fun j => yonedaEquiv.symm (a j))
    (fun j => (yonedaEquiv_symm_comp _ _).trans (congrArg yonedaEquiv.symm (ha j)))
  let e₀ : E _⦋0⦌ := yonedaEquiv x
  have he₀ : ρ.app _ e₀ = Qv :=
    (yonedaEquiv_comp x ρ).symm.trans ((congrArg yonedaEquiv hxρ).trans (Equiv.apply_symm_apply _ _))
  have he₀pr : ∀ j, (pr j).app _ e₀ = a j := fun j =>
    (yonedaEquiv_comp x (pr j)).symm.trans
      ((congrArg yonedaEquiv (hxpr j)).trans (Equiv.apply_symm_apply _ _))
  obtain ⟨s, hs⟩ := hX J inferInstance Y cof hcof (α ≫ cls hc ((app_map ι hι e₀).trans he₀))
  refine ⟨s, fun z e he hzero => ?_⟩
  -- the morphism out of the coproduct given by the components
  let h : hoObj Qv ⟶ hoObj z :=
    Cofan.IsColimit.desc hcof fun j => cls (hq j) ((app_map (pr j) (hpr j) e).trans he)
  have hh : ∀ j, cof.inj j ≫ h = cls (hq j) ((app_map (pr j) (hpr j) e).trans he) :=
    fun j => Cofan.IsColimit.fac hcof _ j
  obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq h
  obtain ⟨e₂, he₂, d, hd⟩ := exists_edge_from hρ he₀ f
  have hcomp : ∀ j, cls (hq j) ((app_map (pr j) (hpr j) e₂).trans he₂) =
      cls (hq j) ((app_map (pr j) (hpr j) e).trans he) := fun j => by
    rw [cls_comp (hρF j) (hq j) ((app_map (pr j) (hpr j) e₀).trans he₀)
      ((app_map (pr j) (hpr j) e₂).trans he₂) (d.map (pr j)) f
      ((congrArg (fun ψ : E ⟶ C => ψ.app _ d.edge) (hpr j)).trans hd), ← hh j]
    refine (congrArg₂ (· ≫ ·) ?_ hf :)
    rw [← hacls j]
    congr 1
    exact he₀pr j
  choose g hg using fun j => exists_edge_of_cls_eq (hρF j) (hq j) _ _ (hcomp j)
  obtain ⟨y, hyρ, hypr⟩ := hexists (yonedaEquiv.symm (Edge.id z).edge)
    (fun j => yonedaEquiv.symm (g j).edge)
    (fun j => (yonedaEquiv_symm_comp _ _).trans (congrArg yonedaEquiv.symm (hg j)))
  have hyρ' : ρ.app _ (yonedaEquiv y) = (Edge.id z).edge :=
    (yonedaEquiv_comp y ρ).symm.trans ((congrArg yonedaEquiv hyρ).trans (Equiv.apply_symm_apply _ _))
  have hypr' : ∀ j, (pr j).app _ (yonedaEquiv y) = (g j).edge := fun j =>
    (yonedaEquiv_comp y (pr j)).symm.trans
      ((congrArg yonedaEquiv (hypr j)).trans (Equiv.apply_symm_apply _ _))
  have hend : ∀ (i : Fin 2) (e' : E _⦋0⦌), ρ.app _ e' = z →
      (∀ j, (pr j).app _ e' = (F j).δ i (g j).edge) → E.δ i (yonedaEquiv y) = e' := by
    intro i e' h₁ h₂
    refine yonedaEquiv.symm.injective (hext _ _ ?_ fun j => ?_)
    · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, δ_naturality_apply, hyρ', h₁]
      fin_cases i
      exacts [congrArg _ (Edge.id z).tgt_eq, congrArg _ (Edge.id z).src_eq]
    · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, δ_naturality_apply, hypr', h₂]
  let k : Edge e₂ e := Edge.mk (yonedaEquiv y)
    (hend 1 e₂ he₂ fun j => ((g j).src_eq).symm) (hend 0 e he fun j => ((g j).tgt_eq).symm)
  rw [← cls_eq_of_edge hπ hc ((app_map ι hι e₂).trans he₂) ((app_map ι hι e).trans he) (k.map ι)
      ((congrArg (fun ψ : E ⟶ C => ψ.app _ k.edge) hι).trans hyρ'),
    cls_comp hπ hc ((app_map ι hι e₀).trans he₀) ((app_map ι hι e₂).trans he₂) (d.map ι) f
      ((congrArg (fun ψ : E ⟶ C => ψ.app _ d.edge) hι).trans hd), ← Category.assoc]
  exact hs _ _ fun j hj => (congrArg (_ ≫ ·) hf).trans ((hh j).trans (hzero j hj))

end InfinityCat.LeftClass
