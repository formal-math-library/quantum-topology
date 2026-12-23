import Canon.Lemmas.InfinityCat.CoCartesianSectionsReflect
import Canon.Lemmas.InfinityCat.MappingSimplexDescent

/-!
# CoCartesian edges of families over pairs

A family over the pairs of a diagram is coCartesian on all edges over an edge of the base once it
is on those at constant points of the value at its target: the edges that stand still in the base
are coCartesian.  If restriction of coCartesian sections along a map of diagrams is an equivalence,
it is enough to know this for a family equivalent to the restricted one.

## Main results

* `InfinityCat.diagramMappingSimplex.IsFamily.isCoCartesianEdge_of_restrict`.
-/

universe v u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

noncomputable section

namespace InfinityCat.diagramMappingSimplex

variable {C : Type u} [Category.{v} C] {G G' : C ⥤ SSet.{max u v}} {D : Type (max u v)}
  [Category.{0} D] {K E S M : SSet.{max u v}} [Quasicategory S] {b : K ⟶ nerve Cᵒᵖ}
  {ν : K ⟶ nerve D} {α : G ⟶ (CategoryTheory.Functor.const C).obj E} {χ : E ⊗ nerve D ⟶ S}
  {q : M ⟶ S} {Φ : (pairs b G : SSet.{max u v}) ⟶ M}

/-- Equal composites have equal values. -/
private theorem app_app_eq.{w} {A B B' M : SSet.{w}} {f : A ⟶ B} {g : B ⟶ M} {f' : A ⟶ B'}
    {g' : B' ⟶ M} (h : f ≫ g = f' ≫ g') {d : SimplexCategoryᵒᵖ} (x : A.obj d) :
    g.app d (f.app d x) = g'.app d (f'.app d x) := by
  rw [← NatTrans.comp_app_apply, h, NatTrans.comp_app_apply]

/-- A cell over an edge is coCartesian if it is at constant points. -/
theorem IsFamily.isCoCartesianEdge_cell (hΦ : IsFamily ν α χ q (𝟙 _) Φ) (hq : InnerFibration q)
    (σ : K _⦋1⦌)
    (h : ∀ y, IsCoCartesianEdge q (Φ.app _ ((cell b G σ).app _
      ((G.obj _).σ 0 y, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))))
    (η : (G.obj ((b.app (op ⦋1⦌) σ : ComposableArrows Cᵒᵖ 1).obj (Fin.last 1)).unop) _⦋1⦌) :
    IsCoCartesianEdge q (Φ.app _ ((cell b G σ).app _
      (η, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) := by
  let A := G.obj ((b.app (op ⦋1⦌) σ : ComposableArrows Cᵒᵖ 1).obj (Fin.last 1)).unop
  let L : A ⊗ (Δ[1] : SSet.{max u v}) ⟶ M := cell b G σ ≫ Φ
  let ε : (Δ[1] : SSet.{max u v}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  let t : (A ⊗ (Δ[1] : SSet.{max u v}) : SSet.{max u v}) _⦋2⦌ :=
    (A.σ 1 η, (Δ[1] : SSet.{max u v}).σ 0 ε)
  have hδ : ∀ j : Fin 3, M.δ j (L.app _ t) =
      L.app _ (A.δ j (A.σ 1 η), (Δ[1] : SSet.{max u v}).δ j ((Δ[1] : SSet.{max u v}).σ 0 ε)) :=
    fun j => (δ_naturality_apply L j t).symm
  have h₁ : M.δ 1 (L.app _ t) = L.app _ (η, ε) := by
    rw [hδ]
    exact congrArg (L.app _) (Prod.ext (δ_comp_σ_self_apply (i := (1 : Fin 2)) η)
      (δ_comp_σ_succ_apply (0 : Fin 2) ε))
  have h₂ : IsCoCartesianEdge q (M.δ 2 (L.app _ t)) := by
    rw [hδ, show A.δ 2 (A.σ 1 η) = η from δ_comp_σ_succ_apply (1 : Fin 2) η,
      show (Δ[1] : SSet.{max u v}).δ 2 ((Δ[1] : SSet.{max u v}).σ 0 ε) =
          (Δ[1] : SSet.{max u v}).σ 0 ((Δ[1] : SSet.{max u v}).δ 1 ε) from
        δ_comp_σ_of_gt'_apply (i := (2 : Fin 3)) (j := (0 : Fin 2)) (by decide) ε]
    exact hΦ.edge _ ⟨_, cell_app_fst_degenerate σ η _⟩
  have h₀ : IsCoCartesianEdge q (M.δ 0 (L.app _ t)) := by
    rw [hδ, show A.δ 0 (A.σ 1 η) = A.σ 0 (A.δ 0 η) from
        δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl η,
      show (Δ[1] : SSet.{max u v}).δ 0 ((Δ[1] : SSet.{max u v}).σ 0 ε) = ε from
        δ_comp_σ_self_apply (i := (0 : Fin 2)) ε]
    exact h _
  exact (congrArg (IsCoCartesianEdge q) h₁).mp (IsCoCartesianEdge.long_of_triangle hq _ h₂ h₀)

/-- **An edge of a family is coCartesian if, at constant points along a map of diagrams with
restriction of sections an equivalence, an equivalent family is.** -/
theorem IsFamily.isCoCartesianEdge_of_restrict (hΦ : IsFamily ν α χ q (𝟙 _) Φ)
    (hq : IsCoCartesianFibration q) (ι : G' ⟶ G)
    (hι : ∀ c, IsEquivalence (coCartesianSectionsRestrict q (α.app c ▷ nerve D ≫ χ) (ι.app c)))
    {Φ' : (pairs b G' : SSet.{max u v}) ⟶ M}
    (hΦ' : AreNaturallyEquivalentOver q (pairsMap ι ≫ Φ) Φ')
    (e : (pairs b G : SSet.{max u v}) _⦋1⦌)
    (h : ∀ e' : (pairs b G' : SSet.{max u v}) _⦋1⦌, e'.1.1 = e.1.1 →
      IsCoCartesianEdge q (Φ'.app _ e')) :
    IsCoCartesianEdge q (Φ.app _ e) := by
  have hid : K.map (stdSimplex.objEquiv (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) :
      (Δ[1] : SSet.{max u v}) _⦋1⦌)).op e.1.1 = e.1.1 := by
    rw [Equiv.apply_symm_apply]
    exact Functor.map_id_apply K (op ⦋1⦌) _
  obtain ⟨η, hη⟩ := exists_cell_app_eq (b := b) (G := G) e.1.1
    (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) (by rw [Equiv.apply_symm_apply]; rfl) e hid.symm
  rw [← hη]
  refine hΦ.isCoCartesianEdge_cell hq.1 e.1.1 (fun y => ?_) η
  let c := ((b.app (op ⦋1⦌) e.1.1 : ComposableArrows Cᵒᵖ 1).obj (Fin.last 1)).unop
  let g := α.app c ▷ nerve D ≫ χ
  obtain ⟨s, hs, -⟩ := exists_hom_coCartesianSections (q := q) (g := g) (cell b G e.1.1 ≫ Φ)
    (SSet.yonedaEquiv.symm e.1.1 ≫ ν)
    (by
      refine (Category.assoc _ _ _).trans ?_
      rw [hΦ.comp, Category.id_comp, cell_pairsBase])
    fun a t => hΦ.edge _ ⟨_, cell_app_fst_degenerate e.1.1 a t⟩
  rw [uncurry_eq_familiesMap] at hs
  have hval : ∀ a : (G.obj c) _⦋1⦌,
      Φ.app _ ((cell b G e.1.1).app _ (a, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
        (familiesMap q g).app _ (a, s.app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) := fun a =>
    (app_app_eq.{max u v} hs.symm _).trans (congrArg ((familiesMap q g).app _) rfl)
  rw [hval]
  refine isCoCartesianEdge_familiesMap_of_restrict.{0, max u v} hq g (ι.app c) (hι c) _
    (fun y' => ?_) y
  rw [← hval, ← σ_naturality_apply, cell_app_pairsMap, ← NatTrans.comp_app_apply]
  exact (hΦ'.isCoCartesianEdge_app_iff hq _).2 (h _ hid)

end InfinityCat.diagramMappingSimplex

end
