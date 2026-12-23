import Canon.InfinityCat.OperadFibration
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.InfinityCat.CoCartesianOfComposite

/-!
# CoCartesian edges of an isofibration between coCartesian fibrations

Let `φ : X ⟶ A` be an isofibration over `N(D)`, from a coCartesian fibration to one, that
preserves coCartesian edges.  An edge of `X` is coCartesian over `N(D)` exactly when it is
`φ`-coCartesian over a coCartesian edge of `A`, and every coCartesian edge of `A` lifts to one
from any object over its source (Lurie, *Higher topos theory*, Proposition 2.4.1.3).  This is the
argument for left-tensored infinity-categories, made for any base.

## Main results

* `InfinityCat.isCoCartesianEdge_comp_iff_of_preserves`
* `InfinityCat.exists_isCoCartesianEdge_lift_over`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {X A : SSet.{u}} {D : Type u} [Category.{0} D] {φ : X ⟶ A} {p : A ⟶ nerve D}

/-- An edge is coCartesian over `N(D)` exactly when it is coCartesian over a coCartesian edge. -/
theorem isCoCartesianEdge_comp_iff_of_preserves (hφ : IsIsofibration φ)
    (hmap : ∀ e : X _⦋1⦌, IsCoCartesianEdge (φ ≫ p) e → IsCoCartesianEdge p (φ.app _ e))
    (e : X _⦋1⦌) :
    IsCoCartesianEdge (φ ≫ p) e ↔
      IsCoCartesianEdge φ e ∧ IsCoCartesianEdge p (φ.app _ e) := by
  obtain ⟨-, hA, hi, -⟩ := hφ
  refine ⟨fun he => ⟨he.of_comp hi (hmap e he), hmap e he⟩,
    fun ⟨he, hpe⟩ n σ₀ τ hσ₀ he₀ => ?_⟩
  obtain ⟨τ', h₁, h₂⟩ := hpe n (σ₀ ≫ φ) τ (by rw [Category.assoc, hσ₀])
    (congrArg (φ.app _) he₀)
  obtain ⟨σ, h₃, h₄⟩ := he n σ₀ τ' h₁.symm he₀
  exact ⟨σ, h₃, by rw [← Category.assoc, h₄, h₂]⟩

/-- A coCartesian edge of `A` lifts, from any object over its source, to an edge that is
coCartesian over it and over `N(D)`. -/
theorem exists_isCoCartesianEdge_lift_over (hφ : IsIsofibration φ)
    (hp : IsCoCartesianFibration p) (hX : IsCoCartesianFibration (φ ≫ p))
    (hmap : ∀ e : X _⦋1⦌, IsCoCartesianEdge (φ ≫ p) e → IsCoCartesianEdge p (φ.app _ e))
    (y : X _⦋0⦌) (α : A _⦋1⦌) (hy : A.δ 1 α = φ.app _ y) (hα : IsCoCartesianEdge p α) :
    ∃ f : X _⦋1⦌, X.δ 1 f = y ∧ φ.app _ f = α ∧ IsCoCartesianEdge φ f ∧
      IsCoCartesianEdge (φ ≫ p) f := by
  obtain ⟨-, hA, hi, hlift⟩ := id hφ
  have := hA
  have := hi
  have : Quasicategory (nerve D) := inferInstance
  obtain ⟨e, he₁, hepα, he⟩ := hX.2 y (p.app _ α)
    (by rw [← δ_naturality_apply, hy]; rfl)
  have hφe := hmap e he
  let τ : (nerve D) _⦋2⦌ := (nerve D).σ 1 (p.app _ α)
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := hφe.exists_two_simplex α
    (by rw [hy, ← δ_naturality_apply, he₁]) τ
    ((δ_comp_σ_succ_apply (1 : Fin 2) _).trans hepα.symm)
    (δ_comp_σ_self_apply (1 : Fin 2) _)
  have hγ : IsCoCartesianEdge p (A.δ 0 σ) :=
    IsCoCartesianEdge.second_of_triangle hp.1 σ (by rw [hσ₂]; exact hφe) (by rw [hσ₁]; exact hα)
  have hγp : p.app _ (A.δ 0 σ) = (nerve D).σ 0 ((nerve D).δ 0 (p.app _ α)) := by
    rw [δ_naturality_apply, hσ]
    exact δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _
  have hγi : A.IsInvertibleEdge (A.δ 0 σ) :=
    haveI := hp.1; hγ.invStruct_of_degenerate hγp
  have hsrc : A.δ 1 (A.δ 0 σ) = φ.app _ (X.δ 0 e) := by
    rw [δ_naturality_apply, ← hσ₂]
    exact δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) σ |>.symm
  obtain ⟨I⟩ := hγi
  obtain ⟨y', γ', ⟨I'⟩, hγ'⟩ := hlift (X.δ 0 e) (A.δ 0 (A.δ 0 σ))
    (Edge.mk (A.δ 0 σ) hsrc rfl) ⟨I.ofEq rfl⟩
  obtain ⟨t, ht₂, ht₀, htr⟩ :=
    exists_triangle_over φ e γ'.edge γ'.src_eq.symm σ hσ₂ hγ'.symm
  have hf : IsCoCartesianEdge (φ ≫ p) (X.δ 1 t) :=
    IsCoCartesianEdge.long_of_triangle hX.1 t (by rw [ht₂]; exact he)
      (by
        rw [ht₀]
        exact isCoCartesianEdge_of_isInvertibleEdge hX.1 γ' ⟨I'.ofEq rfl⟩)
  refine ⟨X.δ 1 t, ?_, ?_, ((isCoCartesianEdge_comp_iff_of_preserves hφ hmap _).1 hf).1, hf⟩
  · refine (δ_comp_δ_self_apply (i := (1 : Fin 2)) t).trans ?_
    exact (congrArg (X.δ 1) ht₂).trans he₁
  · rw [δ_naturality_apply, htr, hσ₁]

end InfinityCat
