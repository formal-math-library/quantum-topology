import Canon.InfinityCat.Adjunction
import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.InfinityCat.EquivalentOver

/-!
# Relative adjunctions restrict to fibres

An adjunction between infinity-categories over `S` whose unit, counit and triangles lie over `S`
restricts to an adjunction between the fibres over every vertex of `S` (Lurie, *Higher algebra*,
Proposition 7.3.2.5).

## Main results

* `InfinityCat.exists_adjunction_fibreMap`: the restricted adjunction, with its counit.
* `InfinityCat.nonempty_adjunction_fibreMap`: its existence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- The restriction of an adjunction over `S` to the fibres over a vertex, with the restricted
counit. -/
theorem exists_adjunction_fibreMap {S : SSet.{u}} {C D : SSet.QCat.{u}} {qC : C.obj ⟶ S}
    {qD : D.obj ⟶ S} {F : C ⟶ D} {G : D ⟶ C} (hF : F.hom ≫ qD = qC) (hG : G.hom ≫ qC = qD)
    (adj : Adjunction F G) (hη : adj.unit ≫ qC = fst _ _ ≫ qC)
    (hε : adj.counit ≫ qD = fst _ _ ≫ qD)
    (hσ : ∃ σ : C.obj ⊗ Δ[2] ⟶ D.obj, σ ≫ qD = fst _ _ ≫ qC ∧
      (C.obj ◁ stdSimplex.δ 2) ≫ σ = adj.unit ≫ F.hom ∧
      (C.obj ◁ stdSimplex.δ 0) ≫ σ = (F.hom ▷ Δ[1]) ≫ adj.counit ∧
      (C.obj ◁ stdSimplex.δ 1) ≫ σ = fst C.obj Δ[1] ≫ F.hom)
    (hτ : ∃ τ : D.obj ⊗ Δ[2] ⟶ C.obj, τ ≫ qC = fst _ _ ≫ qD ∧
      (D.obj ◁ stdSimplex.δ 2) ≫ τ = (G.hom ▷ Δ[1]) ≫ adj.unit ∧
      (D.obj ◁ stdSimplex.δ 0) ≫ τ = adj.counit ≫ G.hom ∧
      (D.obj ◁ stdSimplex.δ 1) ≫ τ = fst D.obj Δ[1] ≫ G.hom)
    (s : S _⦋0⦌) [hC : Quasicategory (fibre qC s : SSet.{u})]
    [hD : Quasicategory (fibre qD s : SSet.{u})] :
    ∃ adj' : Adjunction (C := ⟨_, hC⟩) (D := ⟨_, hD⟩) (ObjectProperty.homMk (fibreMap F.hom hF s))
      (ObjectProperty.homMk (fibreMap G.hom hG s)),
      adj'.counit ≫ (fibre qD s).ι = (fibre qD s).ι ▷ Δ[1] ≫ adj.counit := by
  obtain ⟨σ, hσq, hσ₂, hσ₀, hσ₁⟩ := hσ
  obtain ⟨τ, hτq, hτ₂, hτ₀, hτ₁⟩ := hτ
  let res {X Y : SSet.{u}} {q : X ⟶ S} {q' : Y ⟶ S} {T : SSet.{u}} (H : X ⊗ T ⟶ Y)
      (h : H ≫ q' = fst _ _ ≫ q) : (fibre q s : SSet.{u}) ⊗ T ⟶ fibre q' s :=
    Subcomplex.lift ((fibre q s).ι ▷ T ≫ H) (range_le_fibre _ _ _ (by
      rw [Category.assoc, h, whiskerRight_fst_assoc, fibre_ι_comp, comp_const]))
  have hres : ∀ {X Y : SSet.{u}} {q : X ⟶ S} {q' : Y ⟶ S} {T : SSet.{u}} (H : X ⊗ T ⟶ Y)
      (h : H ≫ q' = fst _ _ ≫ q), res H h ≫ (fibre q' s).ι = (fibre q s).ι ▷ T ≫ H :=
    fun H h => Subcomplex.lift_ι _ _
  have hmap : ∀ {X Y : SSet.{u}} {q : X ⟶ S} {q' : Y ⟶ S} (K : X ⟶ Y) (h : K ≫ q' = q),
      fibreMap K h s ≫ (fibre q' s).ι = (fibre q s).ι ≫ K := fun K h => Subcomplex.lift_ι _ _
  refine ⟨{
    unit := res adj.unit hη
    counit := res adj.counit hε
    ι₀_unit := ?_
    ι₁_unit := ?_
    ι₀_counit := ?_
    ι₁_counit := ?_
    left_triangle := ⟨res σ hσq, ?_, ?_, ?_⟩
    right_triangle := ⟨res τ hτq, ?_, ?_, ?_⟩ }, hres _ hε⟩ <;>
    (change (_ : _ ⟶ (_ : SSet.{u})) = _; rw [← cancel_mono (Subcomplex.ι _)];
     simp only [Category.assoc, hres, hmap, ObjectProperty.homMk_hom])
  · rw [ι₀_comp_assoc, adj.ι₀_unit, Category.comp_id, Category.id_comp]
  · rw [ι₁_comp_assoc, adj.ι₁_unit, reassoc_of% hmap F.hom hF]
  · rw [ι₀_comp_assoc, adj.ι₀_counit, reassoc_of% hmap G.hom hG]
  · rw [ι₁_comp_assoc, adj.ι₁_counit, Category.comp_id, Category.id_comp]
  · refine ((whisker_exchange_assoc _ _ _).trans (congrArg (_ ≫ ·) hσ₂)).trans ?_
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hres _ hη).symm)).trans
      (Category.assoc _ _ _)
  · refine ((whisker_exchange_assoc _ _ _).trans (congrArg (_ ≫ ·) hσ₀)).trans ?_
    simp only [← comp_whiskerRight_assoc, hmap]
  · refine ((whisker_exchange_assoc _ _ _).trans (congrArg (_ ≫ ·) hσ₁)).trans ?_
    rw [whiskerRight_fst_assoc]
  · refine ((whisker_exchange_assoc _ _ _).trans (congrArg (_ ≫ ·) hτ₂)).trans ?_
    simp only [← comp_whiskerRight_assoc, hmap]
  · refine ((whisker_exchange_assoc _ _ _).trans (congrArg (_ ≫ ·) hτ₀)).trans ?_
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hres _ hε).symm)).trans
      (Category.assoc _ _ _)
  · refine ((whisker_exchange_assoc _ _ _).trans (congrArg (_ ≫ ·) hτ₁)).trans ?_
    rw [whiskerRight_fst_assoc]

/-- The restriction of an adjunction over `S` to the fibres over a vertex. -/
theorem nonempty_adjunction_fibreMap {S : SSet.{u}} {C D : SSet.QCat.{u}} {qC : C.obj ⟶ S}
    {qD : D.obj ⟶ S} {F : C ⟶ D} {G : D ⟶ C} (hF : F.hom ≫ qD = qC) (hG : G.hom ≫ qC = qD)
    (adj : Adjunction F G) (hη : adj.unit ≫ qC = fst _ _ ≫ qC)
    (hε : adj.counit ≫ qD = fst _ _ ≫ qD)
    (hσ : ∃ σ : C.obj ⊗ Δ[2] ⟶ D.obj, σ ≫ qD = fst _ _ ≫ qC ∧
      (C.obj ◁ stdSimplex.δ 2) ≫ σ = adj.unit ≫ F.hom ∧
      (C.obj ◁ stdSimplex.δ 0) ≫ σ = (F.hom ▷ Δ[1]) ≫ adj.counit ∧
      (C.obj ◁ stdSimplex.δ 1) ≫ σ = fst C.obj Δ[1] ≫ F.hom)
    (hτ : ∃ τ : D.obj ⊗ Δ[2] ⟶ C.obj, τ ≫ qC = fst _ _ ≫ qD ∧
      (D.obj ◁ stdSimplex.δ 2) ≫ τ = (G.hom ▷ Δ[1]) ≫ adj.unit ∧
      (D.obj ◁ stdSimplex.δ 0) ≫ τ = adj.counit ≫ G.hom ∧
      (D.obj ◁ stdSimplex.δ 1) ≫ τ = fst D.obj Δ[1] ≫ G.hom)
    (s : S _⦋0⦌) [hC : Quasicategory (fibre qC s : SSet.{u})]
    [hD : Quasicategory (fibre qD s : SSet.{u})] :
    Nonempty (Adjunction (C := ⟨_, hC⟩) (D := ⟨_, hD⟩) (ObjectProperty.homMk (fibreMap F.hom hF s))
      (ObjectProperty.homMk (fibreMap G.hom hG s))) := by
  obtain ⟨adj', -⟩ := exists_adjunction_fibreMap hF hG adj hη hε hσ hτ s
  exact ⟨adj'⟩

end InfinityCat
