import Canon.Lemmas.SSet.HomSpaceNerveCat
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Cylinders in the nerve of a category

A map `P ⊗ Δ[1] ⟶ N(D)` is a natural family of morphisms between the restrictions to the two
ends: it is determined by the ends and the vertical edges over the vertices, and over an edge of
`P` the two composites agree.

## Main results

* `LanglandsTheory.Hecke.nerve_cylinder_ext`: cylinders with equal ends and vertical edges agree.
* `LanglandsTheory.Hecke.nerve_cylinder_naturality`: the square over an edge commutes.
-/

universe v u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace LanglandsTheory.Hecke

variable {D : Type u} [Category.{v} D]

/-- The edge of `Δ[1]` from the first vertex to the second. -/
abbrev verticalEdge : (Δ[1] : SSet.{w}) _⦋1⦌ := stdSimplex.edge 1 0 1 (by decide)

/-- An edge of `Δ[1]` is degenerate or the vertical one. -/
theorem eq_verticalEdge_or_degenerate (t : (Δ[1] : SSet.{w}) _⦋1⦌) :
    t = stdSimplex.edge 1 0 1 (by decide) ∨
      ∃ q : (Δ[1] : SSet.{w}) _⦋0⦌, t = (Δ[1] : SSet.{w}).σ 0 q := by
  obtain ⟨i, rfl⟩ := stdSimplex.objMk₁_surjective t
  fin_cases i
  · exact Or.inr ⟨stdSimplex.obj₀Equiv.symm 1, by decide⟩
  · exact Or.inl (by decide)
  · exact Or.inr ⟨stdSimplex.obj₀Equiv.symm 0, by decide⟩

/-- A triangle of the nerve is determined by its first and last edges. -/
theorem nerve_triangle_ext {S S' : (nerve D) _⦋2⦌} (h₂ : (nerve D).δ 2 S = (nerve D).δ 2 S')
    (h₀ : (nerve D).δ 0 S = (nerve D).δ 0 S') : S = S' := by
  apply (Nerve.strictSegal D).spineInjective
  refine Path.ext' fun i => ?_
  have e₀ : SimplexCategory.mkOfSucc (0 : Fin 2) = SimplexCategory.δ 2 := by
    ext j : 3; fin_cases j <;> rfl
  have e₁ : SimplexCategory.mkOfSucc (1 : Fin 2) = SimplexCategory.δ 0 := by
    ext j : 3; fin_cases j <;> rfl
  fin_cases i
  · change (nerve D).map (SimplexCategory.mkOfSucc (0 : Fin 2)).op S =
      (nerve D).map (SimplexCategory.mkOfSucc (0 : Fin 2)).op S'
    rw [e₀]
    exact h₂
  · change (nerve D).map (SimplexCategory.mkOfSucc (1 : Fin 2)).op S =
      (nerve D).map (SimplexCategory.mkOfSucc (1 : Fin 2)).op S'
    rw [e₁]
    exact h₀

/-- The faces of the two triangles on a product of edges. -/
theorem product_triangle_faces {P Q : SSet.{w}} (e : P _⦋1⦌) (t : Q _⦋1⦌) :
    ((P ⊗ Q).δ 2 (P.σ 1 e, Q.σ 0 t) = (e, Q.σ 0 (Q.δ 1 t)) ∧
      (P ⊗ Q).δ 1 (P.σ 1 e, Q.σ 0 t) = (e, t) ∧
      (P ⊗ Q).δ 0 (P.σ 1 e, Q.σ 0 t) = (P.σ 0 (P.δ 0 e), t)) ∧
    ((P ⊗ Q).δ 2 (P.σ 0 e, Q.σ 1 t) = (P.σ 0 (P.δ 1 e), t) ∧
      (P ⊗ Q).δ 1 (P.σ 0 e, Q.σ 1 t) = (e, t) ∧
      (P ⊗ Q).δ 0 (P.σ 0 e, Q.σ 1 t) = (e, Q.σ 0 (Q.δ 0 t))) :=
  ⟨⟨Prod.ext (δ_comp_σ_succ_apply (i := 1) e)
      (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) t),
    Prod.ext (δ_comp_σ_self_apply (i := 1) e) (δ_comp_σ_succ_apply (i := 0) t),
    Prod.ext (δ_comp_σ_of_le_apply (i := 0) (j := 0) (le_refl _) e)
      (δ_comp_σ_self_apply (i := 0) t)⟩,
  ⟨Prod.ext (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) e)
      (δ_comp_σ_succ_apply (i := 1) t),
    Prod.ext (δ_comp_σ_succ_apply (i := 0) e) (δ_comp_σ_self_apply (i := 1) t),
    Prod.ext (δ_comp_σ_self_apply (i := 0) e)
      (δ_comp_σ_of_le_apply (i := 0) (j := 0) (le_refl _) t)⟩⟩

/-- The ends of the vertical edge, as degenerate edges. -/
theorem σ_δ_verticalEdge :
    (Δ[1] : SSet.{w}).σ 0 ((Δ[1] : SSet.{w}).δ 1 verticalEdge) = stdSimplex.const 1 0 (op ⦋1⦌) ∧
      (Δ[1] : SSet.{w}).σ 0 ((Δ[1] : SSet.{w}).δ 0 verticalEdge) =
        stdSimplex.const 1 1 (op ⦋1⦌) := by
  decide

variable {P : SSet.{max u v}} {h h' : P ⊗ (Δ[1] : SSet.{max u v}) ⟶ nerve D}

/-- **Cylinders in a nerve are equal** when their ends and their vertical edges are. -/
theorem nerve_cylinder_ext (h₀ : ι₀ ≫ h = ι₀ ≫ h') (h₁ : ι₁ ≫ h = ι₁ ≫ h')
    (hv : ∀ v : P _⦋0⦌, h.app _ (P.σ 0 v, verticalEdge.{max u v}) = h'.app _ (P.σ 0 v, verticalEdge.{max u v})) :
    h = h' := by
  have hq : ∀ (m : SimplexCategoryᵒᵖ) (a : P.obj m) (i : Fin 2),
      h.app m (a, stdSimplex.const 1 i m) = h'.app m (a, stdSimplex.const 1 i m) := fun m a i => by
    fin_cases i
    · exact congrArg (fun k => k.app m a) h₀
    · exact congrArg (fun k => k.app m a) h₁
  refine SSet.nerve_hom_ext_of_edges fun ⟨e, t⟩ => ?_
  rcases eq_verticalEdge_or_degenerate t with rfl | ⟨q, rfl⟩
  · obtain ⟨d₂, d₁, d₀⟩ := (product_triangle_faces e verticalEdge.{max u v}).1
    rw [σ_δ_verticalEdge.1] at d₂
    have hS : h.app _ (P.σ 1 e, (Δ[1] : SSet.{max u v}).σ 0 verticalEdge.{max u v}) =
        h'.app _ (P.σ 1 e, (Δ[1] : SSet.{max u v}).σ 0 verticalEdge.{max u v}) := by
      refine nerve_triangle_ext ?_ ?_
      · exact ((δ_naturality_apply h 2 _).symm.trans (congrArg _ d₂)).trans ((hq _ e 0).trans
          ((congrArg _ d₂.symm).trans (δ_naturality_apply h' 2 _)))
      · exact ((δ_naturality_apply h 0 _).symm.trans (congrArg _ d₀)).trans ((hv _).trans
          ((congrArg _ d₀.symm).trans (δ_naturality_apply h' 0 _)))
    exact ((congrArg _ d₁.symm).trans (δ_naturality_apply h 1 _)).trans
      ((congrArg ((nerve D).δ 1) hS).trans
        ((δ_naturality_apply h' 1 _).symm.trans (congrArg _ d₁)))
  · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective q
    exact hq _ e i

variable (h) in
/-- **The square over an edge** of the source commutes. -/
theorem nerve_cylinder_naturality (e : P _⦋1⦌) {A B A' B' : D} {a : A ⟶ B} {b : B ⟶ B'}
    {c : A ⟶ A'} {d : A' ⟶ B'}
    (ha : h.app _ (e, stdSimplex.const 1 0 (op ⦋1⦌)) = ComposableArrows.mk₁ a)
    (hb : h.app _ (P.σ 0 (P.δ 0 e), verticalEdge.{max u v}) = ComposableArrows.mk₁ b)
    (hc : h.app _ (P.σ 0 (P.δ 1 e), verticalEdge.{max u v}) = ComposableArrows.mk₁ c)
    (hd : h.app _ (e, stdSimplex.const 1 1 (op ⦋1⦌)) = ComposableArrows.mk₁ d) :
    a ≫ b = c ≫ d := by
  obtain ⟨⟨a₂, a₁, a₀⟩, ⟨b₂, b₁, b₀⟩⟩ := product_triangle_faces e verticalEdge.{max u v}
  rw [σ_δ_verticalEdge.1] at a₂
  rw [σ_δ_verticalEdge.2] at b₀
  have hS : h.app _ (P.σ 1 e, (Δ[1] : SSet.{max u v}).σ 0 verticalEdge.{max u v}) =
      ComposableArrows.mk₂ a b :=
    nerve_triangle_ext (((δ_naturality_apply h 2 _).symm.trans (congrArg _ a₂)).trans
        (ha.trans (nerve.δ₂_mk₂_eq a b).symm))
      (((δ_naturality_apply h 0 _).symm.trans (congrArg _ a₀)).trans
        (hb.trans (nerve.δ₀_mk₂_eq a b).symm))
  have hS' : h.app _ (P.σ 0 e, (Δ[1] : SSet.{max u v}).σ 1 verticalEdge.{max u v}) =
      ComposableArrows.mk₂ c d :=
    nerve_triangle_ext (((δ_naturality_apply h 2 _).symm.trans (congrArg _ b₂)).trans
        (hc.trans (nerve.δ₂_mk₂_eq c d).symm))
      (((δ_naturality_apply h 0 _).symm.trans (congrArg _ b₀)).trans
        (hd.trans (nerve.δ₀_mk₂_eq c d).symm))
  have key : ComposableArrows.mk₁ (a ≫ b) = ComposableArrows.mk₁ (c ≫ d) := by
    refine (nerve.δ₁_mk₂_eq a b).symm.trans (Eq.trans ?_ (nerve.δ₁_mk₂_eq c d))
    rw [← hS, ← hS']
    exact ((δ_naturality_apply h 1 _).symm.trans (congrArg _ (a₁.trans b₁.symm))).trans
      (δ_naturality_apply h 1 _)
  exact eq_of_heq (Functor.hcongr_hom key (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1) :)

end LanglandsTheory.Hecke

end
