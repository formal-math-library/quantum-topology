import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.RelativeAdjoint.FibrewiseAdjunction
import Canon.Lemmas.InfinityCat.RelativeAdjoint.Triangles
import Canon.Lemmas.InfinityCat.RelativelyInitial
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.VertexSubcomplex

/-!
# Vertices of vertical arrows out of objects

An edge over a degenerate one out of an object is a vertex of the vertical arrows out of it, an
edge of vertical arrows gives a commutative square of classes, and choices of vertices that are
initial over their sources extend to a section, whose unit has the chosen edges as components.

## Main results

* `InfinityCat.vertArrows.exists_vertex_of_source`: the vertex.
* `InfinityCat.vertArrows.homMk_square_of_edge`: the square.
* `InfinityCat.IsInitialOver.exists_extension_vertices`: the extension.
* `InfinityCat.vertArrows.yonedaEquiv_component_unit`: the components of the unit.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)
open InfinityCat.LocalizationExistence (pairEdge homMk_square)

namespace InfinityCat

/-- Values at the vertices that are initial over the base extend over a given map to the base. -/
theorem IsInitialOver.exists_extension_vertices {Z S B : SSet.{u}} {π : Z ⟶ S}
    (m : B _⦋0⦌ → Z _⦋0⦌) (v : B ⟶ S) (hm : ∀ b, π.app _ (m b) = v.app _ b)
    (hinit : ∀ b, IsInitialOver π (m b)) :
    ∃ F : B ⟶ Z, (∀ b, F.app _ b = m b) ∧ F ≫ π = v := by
  obtain ⟨m₀, hm₀⟩ := exists_hom_vertexSubcomplex m
  obtain ⟨F, hF, hFπ⟩ := IsInitialOver.exists_extension (π := π) (vertexSubcomplex B)
    mem_vertexSubcomplex m₀ v (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _
      fun y => by
        obtain ⟨b, rfl⟩ := exists_eq_map_const y
        change π.app d (m₀.app d _) = v.app d (B.map _ b)
        refine (congrArg (π.app d) (NatTrans.naturality_apply m₀
          (SimplexCategory.const d.unop ⦋0⦌ 0).op
          (⟨b, mem_vertexSubcomplex b⟩ : (vertexSubcomplex B : SSet.{u}) _⦋0⦌))).trans ?_
        rw [hm₀, NatTrans.naturality_apply, hm, NatTrans.naturality_apply]))
    (fun n b _ _ => by rw [hm₀]; exact hinit _)
  exact ⟨F, fun b => (ConcreteCategory.congr_hom (NatTrans.congr_app hF _)
    ⟨b, mem_vertexSubcomplex b⟩).trans (hm₀ b), hFπ⟩

/-- A vertex of vertical arrows out of an object, from an edge over a degenerate one. -/
theorem vertArrows.exists_vertex_of_source {M N S : SSet.{u}} {q : N ⟶ S} {F : M ⟶ N}
    (y : N _⦋0⦌) (x : M _⦋0⦌) (a : Edge y (F.app _ x))
    (ha : q.app _ a.edge = S.σ 0 (q.app _ y)) :
    ∃ z : (vertArrows q (𝟙 N) F) _⦋0⦌, (π₀ q (𝟙 N) F).app _ z = y ∧
      (π₁ q (𝟙 N) F).app _ z = x ∧
      cylinderEdge (arrow (SSet.const (X := Δ[0]) z)) (stdSimplex.obj₀Equiv.symm 0) = a.edge := by
  let H : Δ[1] ⊗ (Δ[0] : SSet.{u}) ⟶ N := fst _ _ ≫ SSet.yonedaEquiv.symm a.edge
  have hend : ∀ ε : Fin 2, endIncl ε (Δ[0] : SSet.{u}) ≫ H =
      SSet.const (N.δ ε.rev a.edge) := fun ε => by
    rw [lift_fst_assoc, SSet.const_comp]
    congr 1
    fin_cases ε
    · exact (δ_one_yonedaEquiv (SSet.yonedaEquiv.symm a.edge)).symm.trans
        (by rw [Equiv.apply_symm_apply]; rfl)
    · exact (δ_zero_yonedaEquiv (SSet.yonedaEquiv.symm a.edge)).symm.trans
        (by rw [Equiv.apply_symm_apply]; rfl)
  obtain ⟨m, hm₀, hm₁, hma⟩ := exists_lift (q := q) (f₀ := 𝟙 N) (f₁ := F)
    (SSet.const y) (SSet.const x) H
    (by rw [hend, Category.comp_id]; exact congrArg SSet.const a.src_eq)
    (by rw [hend, const_comp]; exact congrArg SSet.const a.tgt_eq)
    (by
      rw [Category.assoc, SSet.yonedaEquiv_symm_comp, ha,
        ← stdSimplex.σ_comp_yonedaEquiv_symm, yonedaEquiv_symm_zero]
      simp)
  have hm : m = SSet.const (SSet.yonedaEquiv m) := by
    rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  refine ⟨SSet.yonedaEquiv m, ?_, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, hm₀, SSet.yonedaEquiv_const]
  · rw [← SSet.yonedaEquiv_comp, hm₁, SSet.yonedaEquiv_const]
  · rw [← hm, hma, cylinderEdge, ← Category.assoc, lift_fst, Category.id_comp,
      Equiv.apply_symm_apply]

/-- The component of the unit of a section of vertical arrows is the edge of its value. -/
theorem vertArrows.yonedaEquiv_component_unit {M N S : SSet.{u}} {q : N ⟶ S} {G : M ⟶ N}
    (σ : N ⟶ vertArrows q (𝟙 N) G) (n : N _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const n) (𝟙 Δ[1]) ≫ unit σ) =
      cylinderEdge (arrow (SSet.const (X := Δ[0]) (σ.app _ n)))
        (stdSimplex.obj₀Equiv.symm 0) := by
  rw [← cylinderEdge_whiskerLeft_app, cylinderEdge, unit, ← Category.assoc]
  congr 2

/-- An edge of vertical arrows gives a commutative square of classes. -/
theorem vertArrows.homMk_square_of_edge {X₀ X₁ N S : SSet.{u}} [Quasicategory N] {q : N ⟶ S}
    {f₀ : X₀ ⟶ N} {f₁ : X₁ ⟶ N} {z z' : (vertArrows q f₀ f₁) _⦋0⦌} (ee : Edge z z')
    (a : Edge (f₀.app _ ((π₀ q f₀ f₁).app _ z)) (f₁.app _ ((π₁ q f₀ f₁).app _ z)))
    (a' : Edge (f₀.app _ ((π₀ q f₀ f₁).app _ z')) (f₁.app _ ((π₁ q f₀ f₁).app _ z')))
    (ha : cylinderEdge (arrow (SSet.const (X := Δ[0]) z)) (stdSimplex.obj₀Equiv.symm 0) = a.edge)
    (ha' : cylinderEdge (arrow (SSet.const (X := Δ[0]) z')) (stdSimplex.obj₀Equiv.symm 0) =
      a'.edge) :
    HomotopyCategory.homMk ((ee.map (π₀ q f₀ f₁)).map f₀).toTruncated ≫
        HomotopyCategory.homMk a'.toTruncated =
      HomotopyCategory.homMk a.toTruncated ≫
        HomotopyCategory.homMk ((ee.map (π₁ q f₀ f₁)).map f₁).toTruncated := by
  let σ : (Δ[1] : SSet.{u}) ⟶ vertArrows q f₀ f₁ := SSet.yonedaEquiv.symm ee.edge
  let w : Edge (X := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)
      (stdSimplex.obj₀Equiv.symm 1) :=
    Edge.mk (yonedaEquiv (𝟙 _)) (by ext i; fin_cases i; rfl) (by ext i; fin_cases i; rfl)
  have hσ₀ : σ.app _ (stdSimplex.obj₀Equiv.symm 0) = z := by
    rw [← w.src_eq, δ_naturality_apply]
    exact (congrArg _ ((SSet.yonedaEquiv_comp _ _).symm.trans
      (by rw [Category.id_comp, Equiv.apply_symm_apply]))).trans ee.src_eq
  have hσ₁ : σ.app _ (stdSimplex.obj₀Equiv.symm 1) = z' := by
    rw [← w.tgt_eq, δ_naturality_apply]
    exact (congrArg _ ((SSet.yonedaEquiv_comp _ _).symm.trans
      (by rw [Category.id_comp, Equiv.apply_symm_apply]))).trans ee.tgt_eq
  have hcyl : ∀ v : (Δ[1] : SSet.{u}) _⦋0⦌, ((pairEdge w (Edge.id v)).map (arrow σ)).edge =
      cylinderEdge (arrow (SSet.const (X := Δ[0]) (σ.app _ v))) (stdSimplex.obj₀Equiv.symm 0) := by
    intro v
    rw [← cylinderEdge_whiskerLeft_app, cylinderEdge, SSet.yonedaEquiv_comp]
    exact congrArg ((arrow σ).app _)
      (Prod.ext rfl (const_app_one (A := (Δ[1] : SSet.{u})) v (SSet.yonedaEquiv (𝟙 _))).symm)
  have hside : ∀ ε : Fin 2, ((pairEdge (Edge.id (stdSimplex.obj₀Equiv.symm ε)) w).map
      (arrow σ)).edge = SSet.yonedaEquiv (endIncl ε Δ[1] ≫ arrow σ) := fun ε => by
    rw [SSet.yonedaEquiv_comp]
    exact congrArg ((arrow σ).app _) (Prod.ext (const_app_one (A := (Δ[1] : SSet.{u}))
      (stdSimplex.obj₀Equiv.symm ε) (SSet.yonedaEquiv (𝟙 _))).symm rfl)
  refine (homMk_square_congr ?_ ?_ ?_ ?_ (homMk_square (arrow σ) w w)).symm
  · exact (hcyl _).trans ((congrArg (fun v => cylinderEdge (arrow (SSet.const (X := Δ[0]) v))
      (stdSimplex.obj₀Equiv.symm 0)) hσ₀).trans ha)
  · rw [hside 1, endIncl_one_arrow, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  · rw [hside 0, endIncl_zero_arrow, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  · exact (hcyl _).trans ((congrArg (fun v => cylinderEdge (arrow (SSet.const (X := Δ[0]) v))
      (stdSimplex.obj₀Equiv.symm 0)) hσ₁).trans ha')

end InfinityCat
