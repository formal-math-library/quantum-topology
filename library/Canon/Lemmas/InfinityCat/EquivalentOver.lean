/-
Natural equivalences over a base through invertibility in the total space.
-/
import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.InnerFibrationInverse

/-!
# Natural equivalences over a base through invertibility in the total space

For an inner fibration, an edge over a degenerate edge is invertible in its fibre exactly when
it is invertible in the total space, so a transformation over the base is a natural equivalence
over it exactly when all its components are invertible in the total space.

## Main results

* `InfinityCat.exists_invertible_fibre_edge`: an invertible edge over a degenerate edge is an
  invertible edge of its fibre.
* `InfinityCat.areNaturallyEquivalentOver_iff`: the criterion in the total space.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C D S : SSet.{u}}

/-- A simplex whose image is the degenerate simplex at `s` lies in the fibre over `s`. -/
theorem mem_fibre_of_app_eq {q : D ⟶ S} {s : S _⦋0⦌} {Δ : SimplexCategoryᵒᵖ} {x : D.obj Δ}
    (f : Δ.unop ⟶ ⦋0⦌) (hx : q.app Δ x = S.map f.op s) : x ∈ (fibre q s).obj Δ :=
  (Subcomplex.mem_ofSimplex_obj_iff s _).2 ⟨f, hx.symm⟩

/-- An invertible edge over the degenerate edge at `s` of the base of an inner fibration is an
invertible edge of the fibre over `s`. -/
theorem exists_invertible_fibre_edge {q : D ⟶ S} [InnerFibration q] {s : S _⦋0⦌} {x y : D _⦋0⦌}
    {f : Edge x y} (hf : IsInvertibleEdge f) (hs : q.app _ f.edge = S.σ 0 s) :
    ∃ e : (fibre q s : SSet.{u}) _⦋1⦌, e.1 = f.edge ∧ IsInvertibleEdge (Edge.mk' e) := by
  obtain ⟨g, l, σ, τ, hσ, hτ⟩ := exists_inverses_over q hf hs
  have hss : S.σ 0 (S.σ 0 s) =
      S.map (SimplexCategory.σ (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1)).op s := by
    rw [op_comp, Functor.map_comp_apply]
    rfl
  let σ' : (fibre q s : SSet.{u}) _⦋2⦌ := ⟨σ.simplex, mem_fibre_of_app_eq _ (hσ.trans hss)⟩
  let τ' : (fibre q s : SSet.{u}) _⦋2⦌ := ⟨τ.simplex, mem_fibre_of_app_eq _ (hτ.trans hss)⟩
  let e : (fibre q s : SSet.{u}) _⦋1⦌ := ⟨f.edge, mem_fibre_of_app_eq (SimplexCategory.σ 0) hs⟩
  let F := (fibre q s : SSet.{u})
  have hx : (F.δ 1 e).1 = x := f.src_eq
  have hy : (F.δ 0 e).1 = y := f.tgt_eq
  refine ⟨e, rfl, Edge.mk (F.δ 0 σ') ?_ ?_, Edge.mk (F.δ 2 τ') ?_ ?_,
    ⟨Edge.CompStruct.mk σ' ?_ rfl ?_⟩, ⟨Edge.CompStruct.mk τ' rfl ?_ ?_⟩⟩
  · exact Subtype.ext ((congrArg (D.δ 1) σ.d₀).trans (g.src_eq.trans hy.symm))
  · exact Subtype.ext ((congrArg (D.δ 0) σ.d₀).trans (g.tgt_eq.trans hx.symm))
  · exact Subtype.ext ((congrArg (D.δ 1) τ.d₂).trans (l.src_eq.trans hy.symm))
  · exact Subtype.ext ((congrArg (D.δ 0) τ.d₂).trans (l.tgt_eq.trans hx.symm))
  · exact Subtype.ext σ.d₂
  · exact Subtype.ext (σ.d₁.trans (congrArg (fun z => (Edge.id z).edge) hx.symm))
  · exact Subtype.ext τ.d₀
  · exact Subtype.ext (τ.d₁.trans (congrArg (fun z => (Edge.id z).edge) hy.symm))

/-- The component at a vertex of a transformation over the base lies over a degenerate edge. -/
theorem app_component_eq {q : D ⟶ S} {F : C ⟶ D} {h : C ⊗ Δ[1] ⟶ D}
    (hq : h ≫ q = fst C Δ[1] ≫ F ≫ q) (k : C _⦋0⦌) :
    q.app _ (yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ h)) = S.σ 0 ((F ≫ q).app _ k) := by
  refine (yonedaEquiv_comp _ _).symm.trans ?_
  rw [Category.assoc, hq]
  exact component_fst_comp (F ≫ q) k

/-- A transformation over the base of an inner fibration whose components are invertible in the
total space is a natural equivalence over the base. -/
theorem areNaturallyEquivalentOver_of_transformation {q : D ⟶ S} [InnerFibration q]
    {F G : C ⟶ D} (h : C ⊗ Δ[1] ⟶ D) (h₀ : ι₀ ≫ h = F) (h₁ : ι₁ ≫ h = G)
    (hq : h ≫ q = fst C Δ[1] ≫ F ≫ q) (hh : IsInvertibleTransformation h) :
    AreNaturallyEquivalentOver q F G :=
  ⟨inferInstance, h, h₀, h₁, hq, fun k => exists_invertible_fibre_edge (hh k)
    (app_component_eq hq k)⟩

/-- A natural equivalence over the base has invertible components in the total space. -/
theorem AreNaturallyEquivalentOver.exists_invertibleTransformation {q : D ⟶ S} {F G : C ⟶ D}
    (h : AreNaturallyEquivalentOver q F G) :
    ∃ h : C ⊗ Δ[1] ⟶ D, ι₀ ≫ h = F ∧ ι₁ ≫ h = G ∧ h ≫ q = fst C Δ[1] ≫ F ≫ q ∧
      IsInvertibleTransformation h := by
  obtain ⟨-, h, h₀, h₁, hq, hh⟩ := h
  refine ⟨h, h₀, h₁, hq, fun k => ?_⟩
  obtain ⟨e, he, g, l, ⟨σ⟩, ⟨τ⟩⟩ := hh k
  exact isInvertibleEdge_of_edge_eq (f := (Edge.mk' e).map (fibre q _).ι) he
    ⟨g.map _, l.map _, ⟨(σ.map (fibre q _).ι).ofEq rfl rfl (by rw [Edge.map_id])⟩,
      ⟨(τ.map (fibre q _).ι).ofEq rfl rfl (by rw [Edge.map_id])⟩⟩

/-- The base map of a natural equivalence over a base is an inner fibration. -/
theorem AreNaturallyEquivalentOver.innerFibration {q : D ⟶ S} {F G : C ⟶ D}
    (h : AreNaturallyEquivalentOver q F G) : InnerFibration q :=
  h.1

/-- For an inner fibration, natural equivalence over the base is the existence of a
transformation over the base with components invertible in the total space. -/
theorem areNaturallyEquivalentOver_iff {q : D ⟶ S} [InnerFibration q] {F G : C ⟶ D} :
    AreNaturallyEquivalentOver q F G ↔
      ∃ h : C ⊗ Δ[1] ⟶ D, ι₀ ≫ h = F ∧ ι₁ ≫ h = G ∧ h ≫ q = fst C Δ[1] ≫ F ≫ q ∧
        IsInvertibleTransformation h :=
  ⟨fun h => h.exists_invertibleTransformation, fun ⟨h, h₀, h₁, hq, hh⟩ =>
    areNaturallyEquivalentOver_of_transformation h h₀ h₁ hq hh⟩

end InfinityCat
