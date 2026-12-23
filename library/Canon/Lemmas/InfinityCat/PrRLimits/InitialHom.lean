import Canon.Lemmas.InfinityCat.RelativeAdjoint.FinalUnique
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Morphisms out of a relatively initial vertex in the homotopy category

For a map of quasicategories `π : Z ⟶ S` and a vertex `m` that is initial over `π`, the morphisms
of the homotopy category from `m` to a vertex `y` are those from `π m` to `π y`: an edge of the
base lifts, and two lifts of homotopic edges bound a triangle.

## Main results

* `InfinityCat.IsInitialOver.bijective_map`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {Z S : SSet.{u}} {π : Z ⟶ S}

/-- An edge of the base out of the image of a relatively initial vertex lifts with given ends. -/
theorem IsInitialOver.exists_edge_lift {m y : Z _⦋0⦌} (hm : IsInitialOver π m)
    (ε : Edge (π.app _ m) (π.app _ y)) : ∃ e : Edge m y, π.app _ e.edge = ε.edge := by
  obtain ⟨σ, h₀, h₁⟩ := exists_boundary_one m y
  obtain ⟨l, hl, hlτ⟩ := hm 0 σ (SSet.yonedaEquiv.symm ε.edge) (by
    refine ((boundary_ι_comp_eq_iff (σ ≫ π) _).2 fun i => ?_).symm
    rw [Equiv.apply_symm_apply, yonedaEquiv_zero, comp_app, ConcreteCategory.comp_apply,
      comp_app, ConcreteCategory.comp_apply, boundary_ι_app_vertex]
    fin_cases i
    · exact ε.tgt_eq.trans (congrArg _ h₁.symm)
    · exact ε.src_eq.trans (congrArg _ h₀.symm)) h₀
  refine ⟨Edge.mk (SSet.yonedaEquiv l) ?_ ?_, ?_⟩
  · rw [(boundary_ι_comp_eq_iff σ l).1 hl 1, yonedaEquiv_zero, comp_app,
      ConcreteCategory.comp_apply, boundary_ι_app_vertex]
    exact h₀
  · rw [(boundary_ι_comp_eq_iff σ l).1 hl 0, yonedaEquiv_zero, comp_app,
      ConcreteCategory.comp_apply, boundary_ι_app_vertex]
    exact h₁
  · exact (SSet.yonedaEquiv_comp l π).symm.trans
      ((congrArg SSet.yonedaEquiv hlτ).trans (SSet.yonedaEquiv.apply_symm_apply _))

/-- A triangle of the base with lifted sides lifts when its first vertex is relatively initial. -/
theorem IsInitialOver.nonempty_compStruct {x y z : Z _⦋0⦌} (hx : IsInitialOver π x)
    (a : Edge x y) (b : Edge y z) (c : Edge x z)
    (t : Edge.CompStruct (a.map π) (b.map π) (c.map π)) :
    Nonempty (Edge.CompStruct a b c) := by
  obtain ⟨σ, hσ⟩ := boundary.exists_desc (X := Z) (n := 0)
    ![SSet.yonedaEquiv.symm b.edge, SSet.yonedaEquiv.symm c.edge,
      SSet.yonedaEquiv.symm a.edge] (by
    intro j k hjk
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp]
    fin_cases j <;> fin_cases k
    all_goals first
      | exact absurd hjk (by decide)
      | simp)
  obtain ⟨l, hl, -⟩ := hx 1 σ (SSet.yonedaEquiv.symm t.simplex) (by
    refine ((boundary_ι_comp_eq_iff (σ ≫ π) _).2 fun i => ?_).symm
    rw [Equiv.apply_symm_apply, ← Category.assoc, hσ, SSet.yonedaEquiv_comp]
    fin_cases i
    · exact t.d₀.trans (congrArg _ (SSet.yonedaEquiv.apply_symm_apply _).symm)
    · exact t.d₁.trans (congrArg _ (SSet.yonedaEquiv.apply_symm_apply _).symm)
    · exact t.d₂.trans (congrArg _ (SSet.yonedaEquiv.apply_symm_apply _).symm))
    (by
      have h := boundary_two_src σ 2
      rw [hσ] at h
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Equiv.apply_symm_apply,
        a.src_eq] at h
      exact h.symm)
  have h := (boundary_ι_comp_eq_iff σ l).1 hl
  simp only [hσ] at h
  exact ⟨Edge.CompStruct.mk (SSet.yonedaEquiv l)
    ((h 2).trans (Equiv.apply_symm_apply _ _)) ((h 0).trans (Equiv.apply_symm_apply _ _))
    ((h 1).trans (Equiv.apply_symm_apply _ _))⟩

/-- **Morphisms out of a relatively initial vertex** of the homotopy category are the morphisms
of the base out of its image. -/
theorem IsInitialOver.bijective_map [Quasicategory Z] [Quasicategory S] {m : Z _⦋0⦌}
    (hm : IsInitialOver π m) (y : Z _⦋0⦌) :
    Function.Bijective fun h : HomotopyCategory.mk (V := (truncation 2).obj Z) m ⟶
        HomotopyCategory.mk y =>
      (SSet.Truncated.mapHomotopyCategory ((truncation 2).map π)).map h := by
  refine ⟨fun h h' e => ?_, fun k => ?_⟩
  · obtain ⟨a, rfl⟩ := TwoCells.exists_homMk_eq h
    obtain ⟨a', rfl⟩ := TwoCells.exists_homMk_eq h'
    obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff (a.map π) ((Edge.id y).map π) (a'.map π)).2 (by
      refine Eq.trans ?_ e
      refine Eq.trans (congrArg (_ ≫ ·) (Eq.trans ?_ (HomotopyCategory.homMk_id _)))
        (Category.comp_id _)
      exact congrArg (fun d => HomotopyCategory.homMk d) (Truncated.Edge.ext
        ((NatTrans.naturality_apply π (SimplexCategory.σ (0 : Fin 1)).op y :))))
    obtain ⟨T⟩ := hm.nonempty_compStruct a (Edge.id y) a' t
    refine Eq.trans ?_ ((TwoCells.nonempty_compStruct_iff a (Edge.id y) a').1 ⟨T⟩)
    exact ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).symm
  · obtain ⟨ε, rfl⟩ := TwoCells.exists_homMk_eq k
    obtain ⟨e, he⟩ := hm.exists_edge_lift ε
    exact ⟨HomotopyCategory.homMk e.toTruncated,
      congrArg (fun d => HomotopyCategory.homMk d) (Truncated.Edge.ext he)⟩

end InfinityCat
