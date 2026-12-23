import Canon.Lemmas.LanglandsTheory.Hecke.SegalJoin.NerveSquares

/-!
# Cylinders in a nerve that are constant near their end

A homotopy of maps to the nerve of a category is determined by its end and its components (see
`LanglandsTheory.Hecke.nerve_cylinder_ext`).  It is also determined by its end and its values on a
simplicial subset with all the vertices, as soon as it is constant at the target of every other
edge.

## Main results

* `InfinityCat.nerve_cylinder_ext_of_subcomplex`
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open LanglandsTheory.Hecke (verticalEdge nerve_triangle_ext product_triangle_faces σ_δ_verticalEdge
  nerve_cylinder_ext)

namespace InfinityCat

variable {D : Type u} [Category.{v} D]

/-- In a triangle of a nerve with an identity as last edge the two other edges agree. -/
theorem nerve_δ_two_eq_of_δ_zero {T : (nerve D) _⦋2⦌} {x : (nerve D) _⦋0⦌}
    (h : (nerve D).δ 0 T = (nerve D).σ 0 x) : (nerve D).δ 2 T = (nerve D).δ 1 T := by
  have hx : (nerve D).δ 0 ((nerve D).δ 2 T) = x := by
    have := δ_comp_δ_apply (S := nerve D) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide) T
    refine this.trans ((congrArg ((nerve D).δ 1) h).trans ?_)
    exact δ_comp_σ_succ_apply (0 : Fin 1) x
  have hT : T = (nerve D).σ 1 ((nerve D).δ 2 T) := by
    refine nerve_triangle_ext ?_ ?_
    · exact (δ_comp_σ_succ_apply (1 : Fin 2) _).symm
    · rw [h, ← hx]
      exact (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).symm
  exact (δ_comp_σ_self_apply (1 : Fin 2) _).symm.trans (congrArg ((nerve D).δ 1) hT.symm)

variable {Z : SSet.{max u v}}

/-- A cylinder in a nerve is determined by its end and its values on a simplicial subset with all
vertices, if it is constant at the targets of the other edges. -/
theorem nerve_cylinder_ext_of_subcomplex (A : Z.Subcomplex) (hA : ∀ z : Z _⦋0⦌, z ∈ A.obj (op ⦋0⦌))
    {h c : Z ⊗ Δ[1] ⟶ nerve D} (h₁ : ι₁ ≫ h = ι₁ ≫ c) (hc : A.ι ▷ Δ[1] ≫ h = A.ι ▷ Δ[1] ≫ c)
    (hi : ∀ e : Z _⦋1⦌, e ∉ A.obj (op ⦋1⦌) →
      ∃ x, c.app _ (Z.σ 0 (Z.δ 0 e), verticalEdge) = (nerve D).σ 0 x) : h = c := by
  have hAe : ∀ (m : SimplexCategoryᵒᵖ) (a : Z.obj m) (t : (Δ[1] : SSet.{max u v}).obj m),
      a ∈ A.obj m → h.app m (a, t) = c.app m (a, t) := fun m a t ha =>
    congrArg (fun φ => φ.app m ((⟨a, ha⟩ : (A : SSet.{max u v}).obj m), t)) hc
  have hv : ∀ z : Z _⦋0⦌, h.app _ (Z.σ 0 z, verticalEdge) = c.app _ (Z.σ 0 z, verticalEdge) :=
    fun z => hAe _ _ _ (A.map _ (hA z))
  refine nerve_cylinder_ext (nerve_hom_ext_of_edges fun e => ?_) h₁ hv
  change h.app _ (e, stdSimplex.const 1 0 (op ⦋1⦌)) = c.app _ (e, stdSimplex.const 1 0 (op ⦋1⦌))
  by_cases he : e ∈ A.obj (op ⦋1⦌)
  · exact hAe _ _ _ he
  obtain ⟨x, hx⟩ := hi e he
  obtain ⟨⟨a₂, a₁, a₀⟩, ⟨b₂, b₁, b₀⟩⟩ :=
    product_triangle_faces e (verticalEdge : (Δ[1] : SSet.{max u v}) _⦋1⦌)
  rw [σ_δ_verticalEdge.1] at a₂
  rw [σ_δ_verticalEdge.2] at b₀
  -- the edge at the start is the diagonal
  have key : ∀ k : Z ⊗ Δ[1] ⟶ nerve D,
      k.app _ (Z.σ 0 (Z.δ 0 e), verticalEdge) = (nerve D).σ 0 x →
        k.app _ (e, stdSimplex.const 1 0 (op ⦋1⦌)) = k.app _ (e, verticalEdge) := fun k hk => by
    have := nerve_δ_two_eq_of_δ_zero
      (T := k.app _ (Z.σ 1 e, (Δ[1] : SSet.{max u v}).σ 0 verticalEdge))
      (x := x) ((δ_naturality_apply k 0 _).symm.trans ((congrArg _ a₀).trans hk))
    exact ((congrArg _ a₂.symm).trans (δ_naturality_apply k 2 _)).trans
      (this.trans ((δ_naturality_apply k 1 _).symm.trans (congrArg _ a₁)))
  rw [key h ((hv _).trans hx), key c hx]
  have hS : h.app _ (Z.σ 0 e, (Δ[1] : SSet.{max u v}).σ 1 verticalEdge) =
      c.app _ (Z.σ 0 e, (Δ[1] : SSet.{max u v}).σ 1 verticalEdge) := by
    refine nerve_triangle_ext ?_ ?_
    · exact ((δ_naturality_apply h 2 _).symm.trans (congrArg _ b₂)).trans ((hv _).trans
        ((congrArg _ b₂.symm).trans (δ_naturality_apply c 2 _)))
    · exact ((δ_naturality_apply h 0 _).symm.trans (congrArg _ b₀)).trans
        ((congrArg (fun φ => φ.app _ e) h₁).trans
          ((congrArg _ b₀.symm).trans (δ_naturality_apply c 0 _)))
  exact ((congrArg _ b₁.symm).trans (δ_naturality_apply h 1 _)).trans
    ((congrArg ((nerve D).δ 1) hS).trans ((δ_naturality_apply c 1 _).symm.trans (congrArg _ b₁)))

end InfinityCat
