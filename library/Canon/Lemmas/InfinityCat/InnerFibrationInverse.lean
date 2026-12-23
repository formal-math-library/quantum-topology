/-
Inverses of invertible edges in the fibres of an inner fibration.
-/
import Canon.InfinityCat.Equivalence
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Inverses in the fibres of an inner fibration

An edge of the source of an inner fibration that is invertible and lies over a degenerate edge
is invertible in its fibre: it has a left and a right inverse over the same degenerate edge,
and the two triangles that exhibit them can be chosen over a degenerate triangle.  Nothing is
asked of the source or of the base beyond the lifting of inner horns of dimensions two and
three.

## Main results

* `InfinityCat.exists_triangle_over`: composable edges over two sides of a triangle of the base
  are two sides of a triangle over it.
* `InfinityCat.exists_inverses_over`: invertible edges over degenerate edges are invertible in
  their fibres.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {X S : SSet.{u}} (q : X ⟶ S)

/-- The face of the simplex of a map out of a standard simplex is the restriction of the map. -/
theorem yonedaEquiv_symm_δ {Y : SSet.{u}} {n : ℕ} (i : Fin (n + 2)) (t : Y _⦋n + 1⦌) :
    stdSimplex.δ i ≫ yonedaEquiv.symm t = yonedaEquiv.symm (Y.δ i t) := by
  apply yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The image of a simplex seen as a map is the map of the image. -/
theorem yonedaEquiv_symm_app {n : ℕ} (t : X _⦋n⦌) :
    yonedaEquiv.symm t ≫ q = yonedaEquiv.symm (q.app _ t) :=
  yonedaEquiv.injective (by rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply])

variable [InnerFibration q]

/-- Inner horns lift against an inner fibration. -/
theorem exists_inner_horn_lift {n : ℕ} {i : Fin (n + 3)} (h0 : 0 < i)
    (hn : i < Fin.last (n + 2)) (φ : (Λ[n + 2, i] : SSet.{u}) ⟶ X) (t : Δ[n + 2] ⟶ S)
    (w : φ ≫ q = Λ[n + 2, i].ι ≫ t) :
    ∃ ψ : Δ[n + 2] ⟶ X, Λ[n + 2, i].ι ≫ ψ = φ ∧ ψ ≫ q = t := by
  have := mem_innerFibrations q Λ[n + 2, i].ι (.intro i h0 hn)
  have sq : CommSq φ Λ[n + 2, i].ι q t := ⟨w⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- Two composable edges over two sides of a triangle of the base are two sides of a triangle
over it. -/
theorem exists_triangle_over (a b : X _⦋1⦌) (hab : X.δ 0 a = X.δ 1 b) (τ : S _⦋2⦌)
    (ha : S.δ 2 τ = q.app _ a) (hb : S.δ 0 τ = q.app _ b) :
    ∃ σ : X _⦋2⦌, X.δ 2 σ = a ∧ X.δ 0 σ = b ∧ q.app _ σ = τ := by
  have hcompat : stdSimplex.δ (0 : Fin 2) ≫ yonedaEquiv.symm a =
      stdSimplex.δ (1 : Fin 2) ≫ yonedaEquiv.symm b := by
    rw [yonedaEquiv_symm_δ, yonedaEquiv_symm_δ, hab]
  obtain ⟨φ, hφa, hφb⟩ : ∃ φ : (Λ[2, 1] : SSet.{u}) ⟶ X,
      horn₂₁.ι₀₁ ≫ φ = yonedaEquiv.symm a ∧ horn₂₁.ι₁₂ ≫ φ = yonedaEquiv.symm b :=
    ⟨horn₂₁.isPushout.desc _ _ hcompat, horn₂₁.isPushout.inl_desc _ _ _,
      horn₂₁.isPushout.inr_desc _ _ _⟩
  obtain ⟨ψ, hψ, hψq⟩ := exists_inner_horn_lift q (n := 0) (i := 1) (by decide) (by decide) φ
    (yonedaEquiv.symm τ) (horn₂₁.isPushout.hom_ext
      (by rw [← Category.assoc, hφa, horn.ι_ι_assoc, yonedaEquiv_symm_δ, yonedaEquiv_symm_app, ha])
      (by rw [← Category.assoc, hφb, horn.ι_ι_assoc, yonedaEquiv_symm_δ, yonedaEquiv_symm_app, hb]))
  refine ⟨yonedaEquiv ψ, ?_, ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (1 : Fin 3) 2 (by decide), Category.assoc,
      hψ, hφa, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (1 : Fin 3) 0 (by decide), Category.assoc,
      hψ, hφb, Equiv.apply_symm_apply]
  · rw [← yonedaEquiv_comp, hψq, Equiv.apply_symm_apply]

/-- Three triangles over the faces `0`, `2`, `3` of a tetrahedron of the base, with matching
edges, are these faces of a tetrahedron over it. -/
theorem exists_tetrahedron_over₁ (t₀ t₂ t₃ : X _⦋2⦌) (h₁₂ : X.δ 2 t₀ = X.δ 0 t₃)
    (h₁₃ : X.δ 1 t₀ = X.δ 0 t₂) (h₂₃ : X.δ 2 t₂ = X.δ 2 t₃) (T : S _⦋3⦌)
    (e₀ : S.δ 0 T = q.app _ t₀) (e₂ : S.δ 2 T = q.app _ t₂) (e₃ : S.δ 3 T = q.app _ t₃) :
    ∃ Z : X _⦋3⦌, X.δ 0 Z = t₀ ∧ X.δ 2 Z = t₂ ∧ X.δ 3 Z = t₃ ∧ q.app _ Z = T := by
  obtain ⟨φ, hφ₀, hφ₂, hφ₃⟩ := horn₃₁.exists_desc (yonedaEquiv.symm t₀) (yonedaEquiv.symm t₂)
    (yonedaEquiv.symm t₃) (by rw [yonedaEquiv_symm_δ, yonedaEquiv_symm_δ, h₁₂])
    (by rw [yonedaEquiv_symm_δ, yonedaEquiv_symm_δ, h₁₃])
    (by rw [yonedaEquiv_symm_δ, yonedaEquiv_symm_δ, h₂₃])
  obtain ⟨ψ, hψ, hψq⟩ := exists_inner_horn_lift q (n := 1) (i := 1) (by decide) (by decide) φ
    (yonedaEquiv.symm T) (horn.hom_ext' fun j hj => by
      rw [← Category.assoc, horn.ι_ι_assoc, yonedaEquiv_symm_δ]
      fin_cases j
      · exact (congrArg (· ≫ q) hφ₀).trans ((yonedaEquiv_symm_app q t₀).trans (by rw [← e₀]; rfl))
      · exact absurd rfl hj
      · exact (congrArg (· ≫ q) hφ₂).trans ((yonedaEquiv_symm_app q t₂).trans (by rw [← e₂]; rfl))
      · exact (congrArg (· ≫ q) hφ₃).trans ((yonedaEquiv_symm_app q t₃).trans (by rw [← e₃]; rfl)))
  refine ⟨yonedaEquiv ψ, ?_, ?_, ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (1 : Fin 4) 0 (by decide), Category.assoc,
      hψ, hφ₀, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (1 : Fin 4) 2 (by decide), Category.assoc,
      hψ, hφ₂, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (1 : Fin 4) 3 (by decide), Category.assoc,
      hψ, hφ₃, Equiv.apply_symm_apply]
  · rw [← yonedaEquiv_comp, hψq, Equiv.apply_symm_apply]

/-- Three triangles over the faces `0`, `1`, `3` of a tetrahedron of the base, with matching
edges, are these faces of a tetrahedron over it. -/
theorem exists_tetrahedron_over₂ (t₀ t₁ t₃ : X _⦋2⦌) (h₀₂ : X.δ 2 t₁ = X.δ 1 t₃)
    (h₁₂ : X.δ 2 t₀ = X.δ 0 t₃) (h₂₃ : X.δ 0 t₀ = X.δ 0 t₁) (T : S _⦋3⦌)
    (e₀ : S.δ 0 T = q.app _ t₀) (e₁ : S.δ 1 T = q.app _ t₁) (e₃ : S.δ 3 T = q.app _ t₃) :
    ∃ Z : X _⦋3⦌, X.δ 0 Z = t₀ ∧ X.δ 1 Z = t₁ ∧ X.δ 3 Z = t₃ ∧ q.app _ Z = T := by
  obtain ⟨φ, hφ₀, hφ₁, hφ₃⟩ := horn₃₂.exists_desc (yonedaEquiv.symm t₀) (yonedaEquiv.symm t₁)
    (yonedaEquiv.symm t₃) (by rw [yonedaEquiv_symm_δ, yonedaEquiv_symm_δ, h₀₂])
    (by rw [yonedaEquiv_symm_δ, yonedaEquiv_symm_δ, h₁₂])
    (by rw [yonedaEquiv_symm_δ, yonedaEquiv_symm_δ, h₂₃])
  obtain ⟨ψ, hψ, hψq⟩ := exists_inner_horn_lift q (n := 1) (i := 2) (by decide) (by decide) φ
    (yonedaEquiv.symm T) (horn.hom_ext' fun j hj => by
      rw [← Category.assoc, horn.ι_ι_assoc, yonedaEquiv_symm_δ]
      fin_cases j
      · exact (congrArg (· ≫ q) hφ₀).trans ((yonedaEquiv_symm_app q t₀).trans (by rw [← e₀]; rfl))
      · exact (congrArg (· ≫ q) hφ₁).trans ((yonedaEquiv_symm_app q t₁).trans (by rw [← e₁]; rfl))
      · exact absurd rfl hj
      · exact (congrArg (· ≫ q) hφ₃).trans ((yonedaEquiv_symm_app q t₃).trans (by rw [← e₃]; rfl)))
  refine ⟨yonedaEquiv ψ, ?_, ?_, ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (2 : Fin 4) 0 (by decide), Category.assoc,
      hψ, hφ₀, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (2 : Fin 4) 1 (by decide), Category.assoc,
      hψ, hφ₁, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (2 : Fin 4) 3 (by decide), Category.assoc,
      hψ, hφ₃, Equiv.apply_symm_apply]
  · rw [← yonedaEquiv_comp, hψq, Equiv.apply_symm_apply]

variable {x y : X _⦋0⦌}

/-- An edge over a degenerate edge that has a right inverse has one whose triangle lies over
a degenerate triangle. -/
theorem exists_right_inverse_over {f : Edge x y} {g : Edge y x}
    (σ : Edge.CompStruct f g (Edge.id x)) {s : S _⦋0⦌} (hf : q.app _ f.edge = S.σ 0 s) :
    ∃ (g' : Edge y x) (σ' : Edge.CompStruct f g' (Edge.id x)),
      q.app _ σ'.simplex = S.σ 0 (S.σ 0 s) := by
  have hx : q.app _ x = s := by
    rw [← f.src_eq, δ_naturality_apply, hf]
    exact δ_comp_σ_succ_apply (0 : Fin 1) s
  have hy : q.app _ y = s := by
    rw [← f.tgt_eq, δ_naturality_apply, hf]
    exact δ_comp_σ_self'_apply (i := (0 : Fin 1)) rfl s
  have h2 : S.δ 2 (q.app _ σ.simplex) = S.σ 0 s := by rw [← δ_naturality_apply, σ.d₂, hf]
  have h1 : S.δ 1 (q.app _ σ.simplex) = S.σ 0 s := by
    rw [← δ_naturality_apply, σ.d₁, Edge.id_edge, σ_naturality_apply, hx]
  obtain ⟨ρ, hρ₂, hρ₀, hρ⟩ := exists_triangle_over q (Edge.id y).edge g.edge
    ((Edge.id y).tgt_eq.trans g.src_eq.symm) (q.app _ σ.simplex)
    (by rw [h2, Edge.id_edge, σ_naturality_apply, hy]) (by rw [← δ_naturality_apply, σ.d₀])
  obtain ⟨Z, hZ₀, hZ₁, hZ₃, hZ⟩ := exists_tetrahedron_over₂ q ρ σ.simplex (X.σ 1 f.edge)
    (σ.d₂.trans (δ_comp_σ_self'_apply (i := (1 : Fin 2)) rfl _).symm)
    (hρ₂.trans ((Edge.id_edge y).trans ((congrArg (X.σ 0) f.tgt_eq.symm).trans
      (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl f.edge).symm)))
    (hρ₀.trans σ.d₀.symm) (S.σ 0 (q.app _ σ.simplex))
    ((δ_comp_σ_self'_apply (i := (0 : Fin 3)) rfl _).trans hρ.symm)
    (δ_comp_σ_succ'_apply (i := (0 : Fin 3)) rfl _)
    (by
      rw [σ_naturality_apply, hf]
      refine ((δ_comp_σ_of_gt'_apply (i := (3 : Fin 4)) (j := (0 : Fin 3)) (by decide) _).trans
        ?_)
      exact (congrArg (S.σ 0) h2).trans (σ_comp_σ_apply (i := (0 : Fin 1)) (j := 0) le_rfl s))
  refine ⟨Edge.mk (X.δ 1 ρ) ?_ ?_, Edge.CompStruct.mk (X.δ 2 Z) ?_ ?_ ?_, ?_⟩
  · exact (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl ρ).symm.trans
      ((congrArg (X.δ 1) hρ₂).trans (Edge.id y).src_eq)
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl ρ).trans
      ((congrArg (X.δ 0) hρ₀).trans g.tgt_eq)
  · exact (δ_comp_δ_apply (i := (2 : Fin 3)) (j := 2) le_rfl Z).symm.trans
      ((congrArg (X.δ 2) hZ₃).trans (δ_comp_σ_succ'_apply (i := (1 : Fin 2)) rfl _))
  · exact (δ_comp_δ_apply (i := (0 : Fin 3)) (j := 1) (by decide) Z).trans
      (congrArg (X.δ 1) hZ₀)
  · exact (δ_comp_δ_apply (i := (1 : Fin 3)) (j := 1) le_rfl Z).trans
      ((congrArg (X.δ 1) hZ₁).trans σ.d₁)
  · refine (δ_naturality_apply q _ Z).trans ?_
    rw [hZ]
    exact (δ_comp_σ_of_gt'_apply (i := (2 : Fin 4)) (j := (0 : Fin 3)) (by decide) _).trans
      (congrArg (S.σ 0) h1)

/-- An edge over a degenerate edge that has a left inverse has one whose triangle lies over
a degenerate triangle. -/
theorem exists_left_inverse_over {f : Edge x y} {l : Edge y x}
    (σ : Edge.CompStruct l f (Edge.id y)) {s : S _⦋0⦌} (hf : q.app _ f.edge = S.σ 0 s) :
    ∃ (l' : Edge y x) (σ' : Edge.CompStruct l' f (Edge.id y)),
      q.app _ σ'.simplex = S.σ 0 (S.σ 0 s) := by
  have hx : q.app _ x = s := by
    rw [← f.src_eq, δ_naturality_apply, hf]
    exact δ_comp_σ_succ_apply (0 : Fin 1) s
  have hy : q.app _ y = s := by
    rw [← f.tgt_eq, δ_naturality_apply, hf]
    exact δ_comp_σ_self'_apply (i := (0 : Fin 1)) rfl s
  have h0 : S.δ 0 (q.app _ σ.simplex) = S.σ 0 s := by rw [← δ_naturality_apply, σ.d₀, hf]
  have h1 : S.δ 1 (q.app _ σ.simplex) = S.σ 0 s := by
    rw [← δ_naturality_apply, σ.d₁, Edge.id_edge, σ_naturality_apply, hy]
  obtain ⟨ρ, hρ₂, hρ₀, hρ⟩ := exists_triangle_over q l.edge (Edge.id x).edge
    (l.tgt_eq.trans (Edge.id x).src_eq.symm) (q.app _ σ.simplex)
    (by rw [← δ_naturality_apply, σ.d₂]) (by rw [h0, Edge.id_edge, σ_naturality_apply, hx])
  have hσσ : S.σ 1 (S.σ 0 s) = S.σ 0 (S.σ 0 s) :=
    (σ_comp_σ_apply (i := (0 : Fin 1)) (j := 0) le_rfl s).symm
  obtain ⟨Z, hZ₀, hZ₂, hZ₃, hZ⟩ := exists_tetrahedron_over₁ q (X.σ 0 f.edge) σ.simplex ρ
    ((δ_comp_σ_of_gt'_apply (i := (2 : Fin 3)) (j := (0 : Fin 2)) (by decide) _).trans (by
      rw [hρ₀, Edge.id_edge]
      exact congrArg (X.σ 0) f.src_eq))
    ((δ_comp_σ_succ'_apply (i := (0 : Fin 2)) rfl _).trans σ.d₀.symm)
    (σ.d₂.trans hρ₂.symm) (S.σ 2 (q.app _ σ.simplex))
    (by
      rw [σ_naturality_apply, hf]
      exact (δ_comp_σ_of_le_apply (i := (0 : Fin 3)) (j := (1 : Fin 2)) (by decide) _).trans
        ((congrArg (S.σ 1) h0).trans hσσ))
    (δ_comp_σ_self'_apply (i := (2 : Fin 3)) rfl _)
    ((δ_comp_σ_succ'_apply (i := (2 : Fin 3)) rfl _).trans hρ.symm)
  refine ⟨Edge.mk (X.δ 1 ρ) ?_ ?_, Edge.CompStruct.mk (X.δ 1 Z) ?_ ?_ ?_, ?_⟩
  · exact (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl ρ).symm.trans
      ((congrArg (X.δ 1) hρ₂).trans l.src_eq)
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl ρ).trans
      ((congrArg (X.δ 0) hρ₀).trans (Edge.id x).tgt_eq)
  · exact (δ_comp_δ_apply (i := (1 : Fin 3)) (j := 2) (by decide) Z).symm.trans
      (congrArg (X.δ 1) hZ₃)
  · exact (δ_comp_δ_apply (i := (0 : Fin 3)) (j := 0) le_rfl Z).trans
      ((congrArg (X.δ 0) hZ₀).trans (δ_comp_σ_self'_apply (i := (0 : Fin 2)) rfl _))
  · exact (δ_comp_δ_apply (i := (1 : Fin 3)) (j := 1) le_rfl Z).symm.trans
      ((congrArg (X.δ 1) hZ₂).trans σ.d₁)
  · refine (δ_naturality_apply q _ Z).trans ?_
    rw [hZ]
    exact (δ_comp_σ_of_le_apply (i := (1 : Fin 3)) (j := (1 : Fin 2)) le_rfl _).trans
      ((congrArg (S.σ 1) h1).trans hσσ)

/-- An invertible edge over a degenerate edge is invertible in its fibre. -/
theorem exists_inverses_over {f : Edge x y} (h : IsInvertibleEdge f) {s : S _⦋0⦌}
    (hf : q.app _ f.edge = S.σ 0 s) :
    ∃ (g l : Edge y x) (σ : Edge.CompStruct f g (Edge.id x))
      (τ : Edge.CompStruct l f (Edge.id y)),
      q.app _ σ.simplex = S.σ 0 (S.σ 0 s) ∧ q.app _ τ.simplex = S.σ 0 (S.σ 0 s) := by
  obtain ⟨_, _, ⟨σ⟩, ⟨τ⟩⟩ := h
  obtain ⟨g, σ', hσ⟩ := exists_right_inverse_over q σ hf
  obtain ⟨l, τ', hτ⟩ := exists_left_inverse_over q τ hf
  exact ⟨g, l, σ', τ', hσ, hτ⟩

end InfinityCat
