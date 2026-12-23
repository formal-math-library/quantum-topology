import Canon.Bridge.Proofs.InfinityCat.JointlyCofinal.Components
import Canon.Lemmas.InfinityCat.Proofs.JointlyCofinal.BaseChangeCone

/-!
# Colimit cones of families

Let `q : V ⟶ N(Fin_*)` be symmetric monoidal and `p` its base change along a functor `g` from `B` to
pointed finite sets.  A diagram over a cone in `B` has a colimit cone over it, if its members,
reached by coCartesian arrows over the points of the apex, factor through categories with a terminal
object, and the functors to these are jointly cofinal for the points that some arrow out of the apex
identifies.

## Main results

* `InfinityCat.exists_isColimitOver_of_jointlyCofinal`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {B K : Type u} [Category.{0} B] [Category.{0} K] {V X : SSet.{u}} {q : V ⟶ NFin.{u}}
  [hq : IsSymmetricMonoidal q] {g : B ⥤ FinPtd.{u}} {top : X ⟶ V} {p : X ⟶ nerve B}
  (sq : IsPullback top p q (nerveMap g : nerve B ⟶ NFin.{u})) (γ : Join K (Fin 1) ⥤ B)

include hq sq

/-- **A colimit cone of families.** -/
theorem exists_isColimitOver_of_jointlyCofinal {D : nerve K ⟶ X}
    (hD : D ≫ p = nerveMap (Join.inclLeft K (Fin 1) ⋙ γ))
    {P : Fin (g.obj (γ.obj (.right 0))).card → Type u} [∀ j, Category.{0} (P j)]
    {t : ∀ j, P j} (ht : ∀ j, IsTerminal (t j)) (Ψ : ∀ j, K ⥤ P j)
    {v : ∀ j, P j ⥤ FinPtd.{u}} {θ : ∀ j, nerve (P j) ⟶ V} (hθ : ∀ j, θ j ≫ q = nerveMap (v j))
    (β : ∀ j, v j ⟶ (Functor.const _).obj (FinPtd.of 1))
    (η : ∀ j, Join.inclLeft K (Fin 1) ⋙ γ ⋙ g ⟶ Ψ j ⋙ v j)
    (hηβ : ∀ j k, g.map (γ.map (Join.edge k 0)) ≫ FinPtd.rho _ j =
      (η j).app k ≫ (β j).app ((Ψ j).obj k))
    {e : ∀ _ : Fin (g.obj (γ.obj (.right 0))).card, nerve K ⊗ Δ[1] ⟶ V}
    (he : ∀ j, e j ≫ q = nerveHomotopy (η j)) (he₀ : ∀ j, ι₀ ≫ e j = D ≫ top)
    (he₁ : ∀ j, ι₁ ≫ e j = nerveMap (Ψ j) ≫ θ j)
    (hec : ∀ j (k : (nerve K) _⦋0⦌),
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ e j)))
    (hΨ : ∀ j, IsCofinal (nerveMap (Ψ j)))
    (hφ : ∀ {b : B} (φ : γ.obj (.right 0) ⟶ b) (i : Fin (g.obj b).card), IsCofinal (nerveMap
      (Functor.pi' fun j : {j : Fin (g.obj (γ.obj (.right 0))).card // g.map φ j = some i} ↦
        Ψ j.1))) :
    ∃ F : nerve (Join K (Fin 1)) ⟶ X, nerveMap (Join.inclLeft K (Fin 1)) ≫ F = D ∧
      F ≫ p = nerveMap γ ∧ NerveCone.IsColimitOver p F := by
  have hc := hq.isCoCartesianFibration
  -- the transports of the members
  choose r hr hr₀ hrc using fun j ↦ hc.exists_lift_nerveHomotopy (β j) (θ j) (hθ j)
  have hΘ : ∀ j, ∃ Θ : nerve (P j) ⟶ (fibre q (NFin.pt 1) : SSet.{u}),
      ι₁ ≫ r j = Θ ≫ (fibre q _).ι := fun j ↦
    ⟨Subcomplex.lift (ι₁ ≫ r j) (range_le_fibre q _ _ ((Category.assoc _ _ _).trans
      ((congrArg (ι₁ ≫ ·) (hr j)).trans ((ι₁_nerveHomotopy _).trans (nerveMap_const _))))),
      (Subcomplex.lift_ι _ _).symm⟩
  choose Θ hΘ using hΘ
  refine NerveCone.exists_isColimitOver_of_isPullback hc sq γ hD fun l d hl hl₀ hlc hl₁ ↦ ?_
  have hd : ∀ j {E : (fibre q (NFin.pt (g.obj (γ.obj (.right 0))).card) : SSet.{u}) ⟶
      fibre q (NFin.pt 1)}, IsAssociatedFunctor q (NFin.rho _ j) E →
      AreNaturallyEquivalent (d ≫ E) (nerveMap (Ψ j) ≫ Θ j) := fun j E hE ↦ by
    refine hc.areNaturallyEquivalent_transport_square (α := NerveCone.coconeOfJoin (γ ⋙ g))
      (η := η j) (β := Functor.whiskerLeft (Ψ j) (β j)) (hηβ j) hl (he j)
      (hβ := nerveMap (Ψ j) ▷ Δ[1] ≫ r j) ?_ ((he₀ j).trans hl₀.symm) ?_ hlc (hec j)
      (fun k ↦ ?_) hl₁ ?_ hE
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hr j)).trans
        (nerveMap_whiskerRight_nerveHomotopy (Ψ j) _))
    · rw [he₁, ι₀_comp_assoc, hr₀]
    · rw [lift_whiskerRight_assoc, const_comp]
      exact hrc j _
    · rw [ι₁_comp_assoc, hΘ]
      exact (Category.assoc _ _ _).symm
  exact ⟨exists_isColimitCylinder_of_cofinal ht Ψ Θ hd hΨ, fun φ G hG ↦
    preservesColimitOf_of_jointlyCofinal ht Ψ Θ hd (g.map φ) (hφ φ) hG⟩

end InfinityCat
