import Canon.Lemmas.CategoryTheory.Triangulated.HomCommutes
import Canon.Lemmas.InfinityCat.CompactObjects.Components
import Canon.Lemmas.InfinityCat.CompactObjects.HomotopyCocone

/-!
# Maps out of compact objects in the homotopy category

The maps out of a compact object to the colimit of a filtered diagram are, in the homotopy
category, the colimit of the maps to its values. The cocone of a diagram in the homotopy category
is natural in the quasicategory.

## Main results

* `InfinityCat.homCommutes_of_isCardinalCompact`: maps out of compact objects.
* `InfinityCat.homCommutes_mapHomotopyCategory_comp_iff`: naturality.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  CategoryTheory.Triangulated

namespace InfinityCat

variable {K C : SSet.{u}} [Quasicategory C]

omit [Quasicategory C] in
/-- Factorisations that are related along edges of a filtered diagram agree at a later vertex. -/
theorem exists_eq_of_eqvGen (hK : SSet.IsCardinalFiltered.{w} Cardinal.aleph0 K) {p : K ⟶ C}
    {x : C _⦋0⦌}
    {a b : Σ k : K _⦋0⦌, Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) x ⟶
      Truncated.HomotopyCategory.mk (p.app _ k)} (h : Relation.EqvGen (LegStep p x) a b) :
    ∃ (d : ((truncation 2).obj K).HomotopyCategory)
      (l : Truncated.HomotopyCategory.mk a.1 ⟶ d) (m : Truncated.HomotopyCategory.mk b.1 ⟶ d),
      a.2 ≫ (hoDiagram p).map l = b.2 ≫ (hoDiagram p).map m := by
  have := isFilteredOrEmpty_homotopyCategory hK
  induction h with
  | rel a b h =>
    obtain ⟨e, he⟩ := h
    refine ⟨_, Truncated.HomotopyCategory.homMk e.toTruncated, 𝟙 _, ?_⟩
    rw [CategoryTheory.Functor.map_id]
    exact he.trans (Category.comp_id _).symm
  | refl a => exact ⟨_, 𝟙 _, 𝟙 _, rfl⟩
  | symm a b _ ih =>
    obtain ⟨d, l, m, e⟩ := ih
    exact ⟨d, m, l, e.symm⟩
  | trans a b c _ _ ih₁ ih₂ =>
    obtain ⟨d₁, l₁, m₁, e₁⟩ := ih₁
    obtain ⟨d₂, l₂, m₂, e₂⟩ := ih₂
    obtain ⟨d, i, j, hij⟩ := IsFiltered.span m₁ l₂
    refine ⟨d, l₁ ≫ i, m₂ ≫ j, ?_⟩
    let P := hoDiagram p
    exact (congrArg (a.2 ≫ ·) (P.map_comp l₁ i)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ P.map i) e₁).trans ((Category.assoc _ _ _).trans
      ((congrArg (b.2 ≫ ·) ((P.map_comp m₁ i).symm.trans ((congrArg P.map hij).trans
        (P.map_comp l₂ j)))).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ P.map j) e₂).trans ((Category.assoc _ _ _).trans
      (congrArg (c.2 ≫ ·) (P.map_comp m₂ j).symm))))))))

/-- **Maps out of a compact object commute with filtered colimits** in the homotopy category. -/
theorem homCommutes_of_isCardinalCompact [Preadditive ((truncation 2).obj C).HomotopyCategory]
    [∀ n, Small.{w} (K.obj n)] (hK : SSet.IsCardinalFiltered.{w} Cardinal.aleph0 K)
    {h : K ⊗ Δ[1] ⟶ C} {y : C _⦋0⦌} (hh : IsColimitCocone h y) {x : C _⦋0⦌}
    (hx : SSet.IsCardinalCompact.{w} Cardinal.aleph0 x) :
    HomCommutes (𝟭 ((truncation 2).obj C).HomotopyCategory) (hoCocone h hh.1)
      (Truncated.HomotopyCategory.mk x) := by
  have := hK.1
  obtain ⟨k₀⟩ := SSet.IsCardinalFiltered.nonempty_vertex le_rfl hK
  obtain ⟨c, hcyl, rfl⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h y rfl hh.1
  have hc : SSet.IsColimitCocone c := InfinityCat.IsColimitCocone.sset (by rwa [hcyl])
  have hleg : ∀ k, coconeLeg c k = cylinderLeg h hh.1 k := fun k =>
    Edge.ext ((coconeLeg_edge_eq_component c k).trans (by rw [hcyl]; rfl))
  refine ⟨fun f => ?_, fun k₁ g hg => ?_⟩
  · obtain ⟨k, α, hα⟩ := hx.exists_coconeLeg_factor hK hc k₀ f
    rw [hleg] at hα
    exact ⟨Truncated.HomotopyCategory.mk k, α, hα⟩
  · obtain ⟨k, rfl⟩ := Truncated.HomotopyCategory.mk_surjective k₁
    have e : (g : Truncated.HomotopyCategory.mk x ⟶ _) ≫ edgeClass (coconeLeg c k) =
        (0 : Truncated.HomotopyCategory.mk x ⟶
          Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) ((ι₀ ≫ h).app _ k)) ≫
          edgeClass (coconeLeg c k) :=
      ((congrArg (fun e => g ≫ edgeClass e) (hleg k)).trans hg).trans zero_comp.symm
    obtain ⟨d, l, m, hlm⟩ := exists_eq_of_eqvGen hK (hx.eqvGen_of_coconeLeg_eq hK hc
      (SSet.IsCardinalFiltered.exists_join le_rfl hK) e)
    exact ⟨d, l, hlm.trans zero_comp⟩

variable {D : SSet.{u}}

omit [Quasicategory C] in
/-- The cocone in the homotopy category is natural in the quasicategory, followed by any
functor. -/
theorem homCommutes_mapHomotopyCategory_comp_iff [Quasicategory K] {E : Type*} [Category E]
    [Preadditive E] (F : C ⟶ D) (Ψ : ((truncation 2).obj D).HomotopyCategory ⥤ E)
    {h : K ⊗ Δ[1] ⟶ C} {y : C _⦋0⦌} (hy : ι₁ ≫ h = SSet.const y)
    (hy' : ι₁ ≫ h ≫ F = SSet.const (F.app _ y)) {z : E} :
    HomCommutes (Truncated.mapHomotopyCategory ((truncation 2).map F) ⋙ Ψ) (hoCocone h hy) z ↔
      HomCommutes Ψ (hoCocone (h ≫ F) hy') z := by
  constructor <;> intro H <;> refine ⟨fun f => ?_, fun X g hg => ?_⟩
  · obtain ⟨X, g, hg⟩ := H.1 f
    obtain ⟨k, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    exact ⟨Truncated.HomotopyCategory.mk k, g, hg⟩
  · obtain ⟨k, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    obtain ⟨X', l, hl⟩ := H.2 _ g hg
    obtain ⟨k', rfl⟩ := Truncated.HomotopyCategory.mk_surjective X'
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq (E := K) l
    exact ⟨Truncated.HomotopyCategory.mk k', Truncated.HomotopyCategory.homMk e.toTruncated, hl⟩
  · obtain ⟨X, g, hg⟩ := H.1 f
    obtain ⟨k, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    exact ⟨Truncated.HomotopyCategory.mk k, g, hg⟩
  · obtain ⟨k, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    obtain ⟨X', l, hl⟩ := H.2 _ g hg
    obtain ⟨k', rfl⟩ := Truncated.HomotopyCategory.mk_surjective X'
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq (E := K) l
    exact ⟨Truncated.HomotopyCategory.mk k', Truncated.HomotopyCategory.homMk e.toTruncated, hl⟩

end InfinityCat
