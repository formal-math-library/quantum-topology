import Canon.Lemmas.InfinityCat.RelativeAdjoint.FromFibres
import Canon.Lemmas.InfinityCat.RelativeAdjoint.Triangles

/-!
# Right adjoints from right adjoints on the fibres

A map of coCartesian fibrations over a quasicategory that preserves coCartesian edges and has a
right adjoint on every fibre has a right adjoint, over the base and with unit and counit over it
(Lurie, *Higher algebra*, Proposition 7.3.2.6); it restricts to a right adjoint on each fibre.
In spectral localisation this makes the push-forwards along the evaluation maps coherent in the
finite set.

## Main results

* `InfinityCat.exists_fibre_lift`: cylinders over the base restrict to the fibres.
* `InfinityCat.exists_adjunction_of_fibres`: the right adjoint and its restrictions.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- A map out of a product that lies over the projection to the first factor restricts to the
fibres. -/
theorem exists_fibre_lift {X Y T S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} (h : X ⊗ T ⟶ Y)
    (hh : h ≫ q = fst _ _ ≫ p) (s : S _⦋0⦌) :
    ∃ h' : (fibre p s : SSet.{u}) ⊗ T ⟶ fibre q s,
      h' ≫ (fibre q s).ι = (fibre p s).ι ▷ T ≫ h :=
  ⟨Subcomplex.lift _ (range_le_fibre q s _ (by
    rw [Category.assoc, hh, whiskerRight_fst_assoc, fibre_ι_comp, comp_const])),
    Subcomplex.lift_ι _ _⟩

/-- The map of fibres of a map over the base, in cylinders. -/
theorem fibreMap_whiskerRight_comp {X Y T Z S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} (F : X ⟶ Y)
    (h : F ≫ q = p) (s : S _⦋0⦌) (k : Y ⊗ T ⟶ Z) :
    fibreMap F h s ▷ T ≫ (fibre q s).ι ▷ T ≫ k = (fibre p s).ι ▷ T ≫ F ▷ T ≫ k := by
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
  exact congrArg (fun f => f ▷ T ≫ k) (Subcomplex.lift_ι _ _)

open vertArrows in
/-- **A right adjoint from the fibres.** -/
theorem exists_adjunction_of_fibres {M N : SSet.QCat.{u}} {S : SSet.{u}} [Quasicategory S]
    (F : M ⟶ N) {p : M.obj ⟶ S} {q : N.obj ⟶ S} (hFq : F.hom ≫ q = p)
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q)
    (hF : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (F.hom.app _ e))
    (hfib : ∀ s, ∃ (_ : Quasicategory (fibre p s : SSet.{u}))
      (_ : Quasicategory (fibre q s : SSet.{u}))
      (G : (⟨(fibre q s : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨(fibre p s : SSet.{u}), inferInstance⟩),
      Nonempty (Adjunction (ObjectProperty.homMk (fibreMap F.hom hFq s)) G)) :
    ∃ (G : N ⟶ M) (hG : G.hom ≫ p = q) (adj : InfinityCat.Adjunction F G),
      adj.unit ≫ p = fst _ _ ≫ p ∧ adj.counit ≫ q = fst _ _ ≫ q ∧
      ∀ s (_ : Quasicategory (fibre p s : SSet.{u})) (_ : Quasicategory (fibre q s : SSet.{u})),
        Nonempty (Adjunction
          (ObjectProperty.homMk (fibreMap F.hom hFq s) :
            (⟨(fibre p s : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶
              ⟨(fibre q s : SSet.{u}), inferInstance⟩)
          (ObjectProperty.homMk (fibreMap G.hom hG s))) := by
  subst hFq
  have := hq.1
  obtain ⟨σ, hσ, hfin⟩ := exists_section_of_fibres hq hp hF hfib
  obtain ⟨η, η₀, η₁, ηp, ⟨t, tq, t₂, t₀, t₁⟩, τ, τq, τ₂, τ₀, τ₁⟩ :=
    exists_unit_of_isFinalOver σ hσ hfin
  refine ⟨ObjectProperty.homMk (σ ≫ π₀ q F.hom (𝟙 N.obj)), source_comp_proj hσ,
    { unit := η
      counit := counit σ
      ι₀_unit := η₀
      ι₁_unit := η₁
      ι₀_counit := ι₀_counit σ
      ι₁_counit := ι₁_counit hσ
      left_triangle := ⟨t, t₂, t₀, t₁⟩
      right_triangle := ⟨τ, τ₂, τ₀, τ₁⟩ },
    ηp, counit_comp_proj hσ, fun s _ _ => ?_⟩
  obtain ⟨u, hu⟩ := exists_fibre_lift η ηp s
  obtain ⟨c, hc⟩ := exists_fibre_lift (counit σ) (counit_comp_proj hσ) s
  obtain ⟨t', ht⟩ := exists_fibre_lift t tq s
  obtain ⟨τ', hτ⟩ := exists_fibre_lift τ τq s
  refine ⟨{
    unit := u
    counit := c
    ι₀_unit := ?_
    ι₁_unit := ?_
    ι₀_counit := ?_
    ι₁_counit := ?_
    left_triangle := ⟨t', ?_, ?_, ?_⟩
    right_triangle := ⟨τ', ?_, ?_, ?_⟩ }⟩
  all_goals refine (cancel_mono (Subcomplex.ι _)).1 ?_
  all_goals simp [hu, hc, ht, hτ, η₀, η₁, ι₀_counit σ, ι₁_counit hσ, t₂, t₀, t₁, τ₂, τ₀, τ₁,
    reassoc_of% whisker_exchange, ι₀_comp_assoc, ι₁_comp_assoc,
    fibreMap_whiskerRight_comp]
  all_goals simp [fibreMap, reassoc_of% hu, reassoc_of% hc]

end InfinityCat
