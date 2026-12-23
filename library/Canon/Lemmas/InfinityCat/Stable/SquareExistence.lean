import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.CylinderExtension
import Canon.Lemmas.InfinityCat.Stable.SquareColimit

/-!
# Pushout squares from colimit cocones

A colimit cocone on the span of the square gives a pushout square on the same span with the same
lower right corner: the cocone, carried along the lower right corner by the constant homotopy,
extends backwards over the square, and the collapse of the resulting square has the class of the
cocone in the homotopy category.

## Main result

* `InfinityCat.exists_pushoutSquare`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open MapEdge (cls)

variable {X : SSet.{u}}

/-- The vertices of the square are those of the span and the lower right corner. -/
theorem mem_squareSpan_or_eq (b : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
    b ∈ squareSpan.obj (op ⦋0⦌) ∨ b = unitSquareVertex 1 1 := by
  rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) (SSet.stdSimplex.asOrderHom b.1 0) with h | h
  · exact Or.inl (Or.inl fun l => by rw [Subsingleton.elim (α := Fin 1) l 0, h])
  rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) (SSet.stdSimplex.asOrderHom b.2 0) with h' | h'
  · exact Or.inl (Or.inr fun l => by rw [Subsingleton.elim (α := Fin 1) l 0, h'])
  refine Or.inr (Prod.ext ?_ ?_) <;> refine SSet.stdSimplex.ext _ _ fun l => ?_ <;>
    rw [Subsingleton.elim (α := Fin 1) l 0]
  exacts [h, h']

/-- A degeneracy of the lower right corner outside the span has all its coordinates `1`. -/
theorem not_mem_squareSpan_of_corner {d : SimplexCategoryᵒᵖ}
    {b : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj d}
    (hb : ∀ l, SSet.stdSimplex.asOrderHom b.1 l = 1 ∧ SSet.stdSimplex.asOrderHom b.2 l = 1) :
    b ∉ squareSpan.obj d := by
  rintro (h | h)
  · exact absurd ((h 0).symm.trans (hb 0).1) (by decide)
  · exact absurd ((h 0).symm.trans (hb 0).2) (by decide)

/-- The span together with the lower right corner. -/
def spanAndCorner : (Δ[1] ⊗ Δ[1] : SSet.{u}).Subcomplex where
  obj d := {b | b ∈ squareSpan.obj d ∨
    ∀ l, SSet.stdSimplex.asOrderHom b.1 l = 1 ∧ SSet.stdSimplex.asOrderHom b.2 l = 1}
  map φ _ hb := hb.imp (fun h => squareSpan.map φ h) fun h l => h (φ.unop.toOrderHom l)

/-- Every vertex lies in the span or is the corner. -/
theorem mem_spanAndCorner (b : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
    b ∈ spanAndCorner.obj (op ⦋0⦌) :=
  (mem_squareSpan_or_eq b).imp id fun e l => by
    subst e
    exact ⟨rfl, rfl⟩

/-- The span lies in the span and the corner. -/
theorem squareSpan_le_spanAndCorner : squareSpan.{u} ≤ spanAndCorner :=
  fun _ _ hb => Or.inl hb

open scoped Classical in
/-- A homotopy on the span and the constant one at the corner, glued. -/
theorem exists_spanAndCorner_desc (h : (squareSpan : SSet.{u}) ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌) :
    ∃ G : (spanAndCorner : SSet.{u}) ⊗ Δ[1] ⟶ X,
      Subcomplex.homOfLE squareSpan_le_spanAndCorner ▷ Δ[1] ≫ G = h ∧
        ∀ (d : SimplexCategoryᵒᵖ) (b : (spanAndCorner : SSet.{u}).obj d) (t),
          b.1 ∉ squareSpan.obj d → G.app d (b, t) = (SSet.const x : Δ[1] ⟶ X).app d t := by
  refine ⟨{ app := fun d => ↾fun p =>
              if hp : p.1.1 ∈ squareSpan.obj d then h.app d (⟨p.1.1, hp⟩, p.2)
              else (SSet.const x : Δ[1] ⟶ X).app d p.2
            naturality := fun d e φ => ConcreteCategory.hom_ext _ _ fun p => ?_ }, ?_, ?_⟩
  · change (if hp : ((Δ[1] ⊗ Δ[1] : SSet.{u}).map φ p.1.1) ∈ squareSpan.obj e then _ else _) =
      X.map φ (if hp : p.1.1 ∈ squareSpan.obj d then _ else _)
    by_cases hp : p.1.1 ∈ squareSpan.obj d
    · refine (dif_pos (squareSpan.map φ hp)).trans (Eq.trans ?_
        (congrArg (X.map φ) (dif_pos hp)).symm)
      exact NatTrans.naturality_apply h φ ((⟨p.1.1, hp⟩, p.2) :
        ((squareSpan : SSet.{u}) ⊗ Δ[1]).obj d)
    · have hc := (p.1.2.resolve_left hp)
      refine (dif_neg (not_mem_squareSpan_of_corner
        (b := (Δ[1] ⊗ Δ[1] : SSet.{u}).map φ p.1.1) fun l => hc (φ.unop.toOrderHom l))).trans
          (Eq.trans ?_ (congrArg (X.map φ) (dif_neg hp)).symm)
      exact NatTrans.naturality_apply (SSet.const x : Δ[1] ⟶ X) φ p.2
  · ext d ⟨b, t⟩
    exact dif_pos b.2
  · exact fun d b t hb => dif_neg hb

variable [Quasicategory X]

/-- **A colimit cocone on the span of the square gives a pushout square with the same span and the
same lower right corner.** -/
theorem exists_pushoutSquare {h : (squareSpan : SSet.{u}) ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌}
    (hh : IsColimitCocone h x) :
    ∃ z : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ X, squareSpan.ι ≫ z = ι₀ ≫ h ∧
      z.app _ (unitSquareVertex 1 1) = x ∧
        IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  let j : (squareSpan : SSet.{u}) ⟶ (spanAndCorner : SSet.{u}) :=
    Subcomplex.homOfLE squareSpan_le_spanAndCorner
  obtain ⟨G, hG, hGc⟩ := exists_spanAndCorner_desc h x
  obtain ⟨h₁, -⟩ := id hh
  have hG₁ : ι₁ ≫ G = spanAndCorner.ι ≫ SSet.const x := by
    rw [comp_const]
    ext d b
    by_cases hb : b.1 ∈ squareSpan.obj d
    · exact (congrArg (fun φ => φ.app d (⟨b.1, hb⟩, endSimplex d 1)) hG).trans
        ((congrArg (fun φ : (squareSpan : SSet.{u}) ⟶ X => φ.app d ⟨b.1, hb⟩) h₁))
    · exact (hGc d b (endSimplex d 1) hb)
  obtain ⟨H, hH, hH₁⟩ := exists_cylinder_extension spanAndCorner mem_spanAndCorner G
    (SSet.const x) hG₁ fun n b _ hb => by
      obtain ⟨h₁', h₂'⟩ := not_or.1 fun e => hb (Or.inl e)
      obtain ⟨i, hi⟩ := not_forall.1 h₁'
      obtain ⟨k, hk⟩ := not_forall.1 h₂'
      have key : ∀ a a' : Fin 2, a ≠ 0 → a ≤ a' → a' = 1 := by decide
      let w : (spanAndCorner : SSet.{u}) _⦋0⦌ :=
        ⟨_, mem_spanAndCorner ((Δ[1] ⊗ Δ[1] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b)⟩
      have hw : ∀ l, SSet.stdSimplex.asOrderHom w.1.1 l = 1 ∧
          SSet.stdSimplex.asOrderHom w.1.2 l = 1 := fun _ =>
        ⟨key _ _ hi ((SSet.stdSimplex.asOrderHom b.1).monotone (Fin.le_last i)),
          key _ _ hk ((SSet.stdSimplex.asOrderHom b.2).monotone (Fin.le_last k))⟩
      have e : lift (SSet.const w) (𝟙 Δ[1]) ≫ G = SSet.const x := by
        ext d t
        exact (hGc d _ t (not_mem_squareSpan_of_corner
          (b := ((SSet.const w : Δ[1] ⟶ _).app d t).1) fun l => hw _)).trans rfl
      exact ⟨(Edge.InvStruct.invStructId x).ofEq
        ((const_app_edge x (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).symm.trans
          (congrArg SSet.yonedaEquiv e).symm)⟩
  let z : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ X := ι₀ ≫ H
  have hι : squareSpan.ι = j ≫ spanAndCorner.ι := rfl
  have hzs : squareSpan.ι ≫ z = ι₀ ≫ h := by
    rw [← hG, ι₀_comp_assoc, hι, Category.assoc, ← ι₀_comp_assoc, ← hH]
  have hzc : z.app _ (unitSquareVertex 1 1) = x := by
    refine (congrArg (fun φ => φ.app _ ((⟨_, mem_spanAndCorner (unitSquareVertex 1 1)⟩ :
      (spanAndCorner : SSet.{u}) _⦋0⦌), endSimplex (op ⦋0⦌) 0)) hH).trans ?_
    exact (hGc _ _ _ (not_mem_squareSpan_of_corner fun _ => ⟨rfl, rfl⟩)).trans
      (SSet.const_app_vertex _ _)
  refine ⟨z, hzs, hzc, ?_⟩
  rw [isPushoutSquare_iff_squareSpan, hzc]
  let φ : ((squareSpan : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ X :=
    (squareSpan.ι ▷ Δ[1] ≫ squareCollapse) ▷ Δ[1] ≫ H
  have c₀ : ι₀ ≫ squareSpan.ι ▷ Δ[1] ≫ squareCollapse ≫ z = ι₀ ≫ h := by
    rw [ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_squareCollapse, Category.id_comp, hzs]
  have c₁ : ι₁ ≫ squareSpan.ι ▷ Δ[1] ≫ squareCollapse ≫ z = SSet.const x := by
    rw [ι₁_comp_assoc, ← Category.assoc ι₁, ι₁_squareCollapse, const_comp, hzc, comp_const]
  have hcorner : lift (SSet.const (unitSquareVertex 1 1)) (𝟙 Δ[1]) ≫ H = SSet.const x := by
    ext d t
    refine Eq.trans ?_ (((congrArg (fun ψ => ψ.app d
      ((spanAndCorner : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        ⟨_, mem_spanAndCorner (unitSquareVertex 1 1)⟩, t)) hH).trans
      (hGc d _ t (not_mem_squareSpan_of_corner fun _ => ⟨rfl, rfl⟩))))
    rfl
  have sq := MapEdge.cls_square φ (squareSpan.ι ▷ Δ[1] ≫ squareCollapse ≫ z)
    (fst _ _ ≫ SSet.const x) h (fst _ _ ≫ SSet.const x) c₀ c₁ (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
    rfl h₁ (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
    (by rw [ι₀_comp_assoc]; rfl)
    (by
      rw [← comp_whiskerRight_assoc, ← Category.assoc, ι₁_comp, Category.assoc, ι₁_squareCollapse,
        comp_const]
      ext d ⟨s, t⟩
      exact congrArg (fun ψ : Δ[1] ⟶ X => ψ.app d t) hcorner)
    (by
      rw [← comp_whiskerRight_assoc, ← Category.assoc, ι₀_comp, Category.assoc, ι₀_squareCollapse,
        Category.comp_id, ← hG, hι, comp_whiskerRight_assoc, hH])
    (by
      rw [ι₁_comp_assoc, hH₁, comp_const, comp_const])
  rw [MapEdge.cls_fst, Category.comp_id, Category.comp_id] at sq
  obtain ⟨v, hv⟩ := altSlice.exists_edge_of_cls_comp_constCls_eq rfl h₁ c₀ c₁ (Edge.id x)
    (by rw [constCls_id, Category.comp_id]; exact sq.symm)
  rw [hh.iff_isInvertibleEdge h₁ c₀ c₁ (Edge.mk v.edge v.src_eq v.tgt_eq)]
  exact isInvertibleEdge_of_edge_eq (f := Edge.id x) hv.symm (isInvertibleEdge_id x)

end InfinityCat
