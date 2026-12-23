import Canon.HigherCat.PathSpace
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct

/-!
# The path space of a simplicial set: end points and naturality

The end point of a family of paths `K ⟶ Z^{Δ[1]}` is the restriction of the adjoint map
`Δ[1] ⊗ K ⟶ Z` to an end of the cylinder; end point evaluation and constant paths are natural
in `Z`. The points of the path space are the paths along the maps `Δ[1] ⟶ Z`, so two vertices
are the end points of a point of the path space exactly when an edge joins them; in a standard
simplex this happens exactly for `a ≤ b`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

variable {K Z Z' : SSet.{u}}

/-- The inclusion `K ⟶ Δ[1] ⊗ K` at the vertex `i` of `Δ[1]`. -/
noncomputable def pathSpace.incl (K : SSet.{u}) (i : Fin 2) : K ⟶ Δ[1] ⊗ K :=
  lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 K)

/-- The end point of a family of paths `φ : K ⟶ Z^{Δ[1]}` is the restriction of the adjoint map
`Δ[1] ⊗ K ⟶ Z` to the corresponding end of the cylinder. -/
theorem pathSpace.comp_ev (φ : K ⟶ pathSpace Z) (i : Fin 2) :
    φ ≫ pathSpace.ev Z i = pathSpace.incl K i ≫ MonoidalClosed.uncurry φ := by
  have h1 : φ ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 (pathSpace Z)) =
      pathSpace.incl K i ≫ (Δ[1] ◁ φ) := by
    ext : 1 <;> simp [pathSpace.incl, SSet.comp_const]
  rw [pathSpace.ev, ← Category.assoc, h1, Category.assoc, MonoidalClosed.uncurry_eq]

/-- End point evaluation is natural in the simplicial set. -/
@[reassoc]
theorem pathSpace.map_ev (γ : Z ⟶ Z') (i : Fin 2) :
    (ihom Δ[1]).map γ ≫ pathSpace.ev Z' i = pathSpace.ev Z i ≫ γ := by
  have h1 : (ihom Δ[1]).map γ ≫
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 (pathSpace Z')) =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 (pathSpace Z)) ≫
        (Δ[1] ◁ (ihom Δ[1]).map γ) := by
    ext : 1 <;> simp [SSet.comp_const]
  rw [pathSpace.ev, ← Category.assoc, h1, Category.assoc, ihom.ev_naturality, pathSpace.ev,
    Category.assoc]

/-- The constant path map is natural in the simplicial set. -/
@[reassoc]
theorem pathSpace.const_map (γ : Z ⟶ Z') :
    pathSpace.const Z ≫ (ihom Δ[1]).map γ = γ ≫ pathSpace.const Z' := by
  apply MonoidalClosed.uncurry_injective
  rw [pathSpace.const, pathSpace.const, MonoidalClosed.uncurry_natural_right,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry]
  simp

/-- The constant map at a vertex `z` takes the value `z` on every vertex. -/
theorem const_app_vertex (z : Z _⦋0⦌) (x : K _⦋0⦌) : (SSet.const z : K ⟶ Z).app _ x = z := by
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by decide
  simp [h]

/-- The path in `Z` along a `1`-simplex: the point of the path space `Z^{Δ[1]}` given by a map
`Δ[1] ⟶ Z`. -/
noncomputable def pathSpace.ofHom (γ : Δ[1] ⟶ Z) : Δ[0] ⟶ pathSpace Z :=
  MonoidalClosed.curry (fst Δ[1] Δ[0] ≫ γ)

/-- The end points of the path along `γ : Δ[1] ⟶ Z` are the images of the two vertices. -/
theorem pathSpace.ofHom_ev (γ : Δ[1] ⟶ Z) (i : Fin 2) :
    pathSpace.ofHom γ ≫ pathSpace.ev Z i =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) ≫ γ := by
  rw [pathSpace.comp_ev, pathSpace.ofHom, MonoidalClosed.uncurry_curry, pathSpace.incl,
    lift_fst_assoc]

/-- Every point of the path space is the path along a map `Δ[1] ⟶ Z`. -/
theorem pathSpace.exists_ofHom_eq (p : Δ[0] ⟶ pathSpace Z) :
    ∃ γ : Δ[1] ⟶ Z, pathSpace.ofHom γ = p := by
  refine ⟨lift (𝟙 Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) ≫ MonoidalClosed.uncurry p, ?_⟩
  have h : fst Δ[1] Δ[0] ≫ lift (𝟙 Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) =
      𝟙 (Δ[1] ⊗ Δ[0]) := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [pathSpace.ofHom, reassoc_of% h, MonoidalClosed.curry_uncurry]

/-- There is a point of the path space of `Z` with end points `z₀` (at the vertex `0`) and `z₁`
(at the vertex `1`) exactly when `Z` has an edge from `z₀` to `z₁`. -/
theorem pathSpace.exists_hom_iff_nonempty_edge (z₀ z₁ : Z _⦋0⦌) :
    (∃ p : Δ[0] ⟶ pathSpace Z, p ≫ pathSpace.ev Z 0 = SSet.const z₀ ∧
      p ≫ pathSpace.ev Z 1 = SSet.const z₁) ↔ Nonempty (SSet.Edge z₀ z₁) := by
  constructor
  · rintro ⟨p, h₀, h₁⟩
    obtain ⟨γ, rfl⟩ := pathSpace.exists_ofHom_eq p
    rw [pathSpace.ofHom_ev, ← SSet.stdSimplex.δ_one_eq_const] at h₀
    rw [pathSpace.ofHom_ev, ← SSet.stdSimplex.δ_zero_eq_const] at h₁
    refine ⟨SSet.Edge.mk (SSet.yonedaEquiv γ) ?_ ?_⟩
    · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, h₀, SSet.yonedaEquiv_const]
    · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, h₁, SSet.yonedaEquiv_const]
  · rintro ⟨e⟩
    refine ⟨pathSpace.ofHom (SSet.yonedaEquiv.symm e.edge), ?_, ?_⟩
    · rw [pathSpace.ofHom_ev, ← SSet.stdSimplex.δ_one_eq_const,
        SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, SSet.yonedaEquiv_symm_zero]
    · rw [pathSpace.ofHom_ev, ← SSet.stdSimplex.δ_zero_eq_const,
        SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq, SSet.yonedaEquiv_symm_zero]

/-- The standard simplex `Δ[n]` has an edge from the vertex `a` to the vertex `b` exactly when
`a ≤ b`. -/
theorem stdSimplex_nonempty_edge_iff {n : ℕ} (a b : Fin (n + 1)) :
    Nonempty (SSet.Edge (SSet.stdSimplex.obj₀Equiv.symm a : (Δ[n] : SSet.{u}) _⦋0⦌)
      (SSet.stdSimplex.obj₀Equiv.symm b)) ↔ a ≤ b := by
  constructor
  · rintro ⟨e⟩
    have h₀ : e.edge 0 = a := congrArg (fun x : (Δ[n] : SSet.{u}) _⦋0⦌ => x 0) e.src_eq
    have h₁ : e.edge 1 = b := congrArg (fun x : (Δ[n] : SSet.{u}) _⦋0⦌ => x 0) e.tgt_eq
    have hm : e.edge 0 ≤ e.edge 1 :=
      SSet.stdSimplex.monotone_apply e.edge (show (0 : Fin 2) ≤ 1 by decide)
    calc a = e.edge 0 := h₀.symm
      _ ≤ e.edge 1 := hm
      _ = b := h₁
  · intro hab
    refine ⟨SSet.Edge.mk (SSet.stdSimplex.edge n a b hab) ?_ ?_⟩
    · apply SSet.stdSimplex.ext
      intro i
      fin_cases i
      rfl
    · apply SSet.stdSimplex.ext
      intro i
      fin_cases i
      rfl

/-- The vertex `i` of the interval `Δ[1]`, as a map from the point. -/
abbrev intervalVertex (i : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)

/-- The map `Δ[1] ⟶ K` of an edge of a simplicial set sends the vertex `0` to the source of the
edge. -/
theorem intervalVertex_zero_comp_edge {K : SSet.{u}} {x y : K _⦋0⦌} (e : SSet.Edge x y) :
    intervalVertex 0 ≫ SSet.yonedaEquiv.symm e.edge = SSet.const x := by
  rw [intervalVertex, ← SSet.stdSimplex.δ_one_eq_const, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
    e.src_eq, SSet.yonedaEquiv_symm_zero]

/-- The map `Δ[1] ⟶ K` of an edge of a simplicial set sends the vertex `1` to the target of the
edge. -/
theorem intervalVertex_one_comp_edge {K : SSet.{u}} {x y : K _⦋0⦌} (e : SSet.Edge x y) :
    intervalVertex 1 ≫ SSet.yonedaEquiv.symm e.edge = SSet.const y := by
  rw [intervalVertex, ← SSet.stdSimplex.δ_zero_eq_const, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
    e.tgt_eq, SSet.yonedaEquiv_symm_zero]

end HigherCat
