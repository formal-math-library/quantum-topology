import Canon.InfinityCat.StronglyInitial
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.DiscreteRightFibration
import Canon.Lemmas.InfinityCat.NerveFibration

/-!
# Discrete left fibrations

A map `q : X ⟶ T` of simplicial sets is a discrete left fibration when every simplex of `T`
has exactly one lift with a prescribed first vertex.

* `InfinityCat.IsDiscreteLeftFibration.exists_boundary_lift`: a map from the boundary of a
  simplex of dimension at least `2` to `X` extends to the simplex as soon as its image in `T`
  does.
* `InfinityCat.IsDiscreteLeftFibration.isStronglyInitial_iff`: over the nerve of a category, a
  vertex `x` of `X` is strongly initial exactly when every vertex of `X` is the end of the lift
  starting at `x` of exactly one morphism.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {X T : SSet.{u}}

/-- A map `q : X ⟶ T` is a *discrete left fibration* if every simplex `t` of `T` has exactly
one lift with a prescribed vertex `0` over the vertex `0` of `t`. -/
def IsDiscreteLeftFibration (q : X ⟶ T) : Prop :=
  ∀ (n : ℕ) (t : T _⦋n⦌) (x : X _⦋0⦌), q.app _ x = vertexOf t 0 →
    ∃! y : X _⦋n⦌, q.app _ y = t ∧ vertexOf y 0 = x

/-- The first vertex of an edge is its face opposite to the vertex `1`. -/
lemma vertexOf_zero_one (y : X _⦋1⦌) : vertexOf y 0 = X.δ 1 y :=
  congrArg (fun f : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦ X.map f.op y)
    (SimplexCategory.Hom.ext_zero_left _ _)

/-- The vertices of a face of a simplex. -/
lemma vertexOf_δ {n : ℕ} (i : Fin (n + 2)) (y : X _⦋n + 1⦌) (b : Fin (n + 1)) :
    vertexOf (X.δ i y) b = vertexOf y (i.succAbove b) :=
  vertexOf_map (SimplexCategory.δ i).op y b

/-- The vertices of the face of a map out of a boundary. -/
lemma vertexOf_yonedaEquiv_boundary_ι {n : ℕ} (σ : (∂Δ[n + 1] : SSet.{u}) ⟶ X)
    (i : Fin (n + 2)) (b : Fin (n + 1)) :
    vertexOf (SSet.yonedaEquiv (boundary.ι i ≫ σ)) b =
      σ.app _ (boundaryVertex n (i.succAbove b)) := by
  rw [vertexOf_yonedaEquiv, comp_app, ConcreteCategory.comp_apply, boundary_ι_app_vertex]

namespace IsDiscreteLeftFibration

variable {q : X ⟶ T}

/-- Two simplices of the source of a discrete left fibration with the same image and the same
first vertex are equal. -/
lemma eq_of_app_eq (hq : IsDiscreteLeftFibration q) {n : ℕ} {y y' : X _⦋n⦌}
    (h : q.app _ y = q.app _ y') (hv : vertexOf y 0 = vertexOf y' 0) : y = y' :=
  (hq n (q.app _ y') (vertexOf y' 0) (vertexOf_app q y' _).symm).unique ⟨h, hv⟩ ⟨rfl, rfl⟩

/-- For a discrete left fibration `q : X ⟶ T`, a map from the boundary of a simplex of
dimension at least `2` to `X` extends to the simplex as soon as its composite with `q` does:
the lift of the extension starting at the image of the vertex `0` has the right faces. -/
theorem exists_boundary_lift (hq : IsDiscreteLeftFibration q) {n : ℕ}
    (σ : (∂Δ[n + 2] : SSet.{u}) ⟶ X) (τ : Δ[n + 2] ⟶ T) (h : ∂Δ[n + 2].ι ≫ τ = σ ≫ q) :
    ∃ θ : Δ[n + 2] ⟶ X, ∂Δ[n + 2].ι ≫ θ = σ := by
  have h0 : q.app _ (σ.app _ (boundaryVertex (n + 1) 0)) = vertexOf (SSet.yonedaEquiv τ) 0 := by
    rw [vertexOf_yonedaEquiv]
    exact (congrFun (congrArg (fun f : (∂Δ[n + 2] : SSet.{u}) ⟶ T ↦
      (f.app (op ⦋0⦌) : _ → _)) h) (boundaryVertex (n + 1) 0)).symm
  obtain ⟨y, ⟨hy, hy0⟩, -⟩ := hq (n + 2) (SSet.yonedaEquiv τ) _ h0
  have hface : ∀ i : Fin (n + 3),
      q.app _ (X.δ i y) = q.app _ (SSet.yonedaEquiv (boundary.ι i ≫ σ)) := by
    intro i
    rw [δ_naturality_apply, hy, ← yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp, Category.assoc,
      ← h, boundary.ι_ι_assoc]
  have key : ∀ i : Fin (n + 3), i ≠ 0 → X.δ i y = SSet.yonedaEquiv (boundary.ι i ≫ σ) :=
    fun i hi ↦ hq.eq_of_app_eq (hface i) (by
      rw [vertexOf_δ, vertexOf_yonedaEquiv_boundary_ι, Fin.succAbove_ne_zero_zero hi, hy0])
  have h1 : vertexOf y 1 = σ.app _ (boundaryVertex (n + 1) 1) := by
    have h2 := congrArg (fun s ↦ vertexOf s (1 : Fin (n + 2))) (key 2 (fun h2 ↦ by
      have := congrArg Fin.val h2
      rw [Fin.val_two, Fin.val_zero] at this
      exact absurd this (by decide)))
    simp only [vertexOf_δ, vertexOf_yonedaEquiv_boundary_ι] at h2
    have e : (2 : Fin (n + 3)).succAbove (1 : Fin (n + 2)) = 1 := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (by
        rw [Fin.lt_def, Fin.val_castSucc, Fin.val_one, Fin.val_two]
        decide)]
      rfl
    rwa [e] at h2
  refine ⟨SSet.yonedaEquiv.symm y, (boundary_ι_comp_eq_iff _ _).2 fun i ↦ ?_⟩
  rw [Equiv.apply_symm_apply]
  by_cases hi : i = 0
  · subst hi
    refine hq.eq_of_app_eq (hface 0) ?_
    rw [vertexOf_δ, vertexOf_yonedaEquiv_boundary_ι, Fin.succAbove_zero]
    exact h1
  · exact key i hi

end IsDiscreteLeftFibration

section Nerve

variable {D : Type u} [Category.{v} D]

/-- An edge of the nerve of a category between the vertices of two objects is the edge of a
morphism between them. -/
lemma exists_eq_mk₁ {a b : D} (A : (nerve D) _⦋1⦌) (h₁ : (nerve D).δ 1 A = nerveEquiv.symm a)
    (h₀ : (nerve D).δ 0 A = nerveEquiv.symm b) : ∃ f : a ⟶ b, A = ComposableArrows.mk₁ f := by
  obtain ⟨f, hf⟩ := nerve.edgeMk_surjective (Edge.mk A h₁ h₀)
  exact ⟨f, (congrArg Edge.edge hf).symm⟩

/-- Two morphisms with the same source and target that give the same edge of the nerve are
equal. -/
lemma mk₁_injective {a b : D} {f g : a ⟶ b}
    (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g) : f = g := by
  obtain ⟨_, _, h'⟩ := (mk₁_eq_mk₁_iff _ _).1 h
  simpa using h'

/-- Let `q : X ⟶ nerve D` be a discrete left fibration over the nerve of a category and `x` a
vertex of `X` over an object `a`.  Then `x` is strongly initial exactly when, for every vertex
`t` of `X` over an object `b`, there is exactly one morphism `a ⟶ b` whose lift starting at `x`
ends at `t`. -/
theorem IsDiscreteLeftFibration.isStronglyInitial_iff {X : SSet.{max u v}} {q : X ⟶ nerve D}
    (hq : IsDiscreteLeftFibration q) (x : X _⦋0⦌) (a : D) (hx : q.app _ x = nerveEquiv.symm a) :
    IsStronglyInitial x ↔ ∀ (t : X _⦋0⦌) (b : D), q.app _ t = nerveEquiv.symm b →
      ∃! f : a ⟶ b, ∃ e : X _⦋1⦌,
        q.app _ e = ComposableArrows.mk₁ f ∧ X.δ 1 e = x ∧ X.δ 0 e = t := by
  have hend : ∀ {s s' : X _⦋0⦌} {c c' : D} (e : X _⦋1⦌), X.δ 1 e = s → X.δ 0 e = s' →
      q.app _ s = nerveEquiv.symm c → q.app _ s' = nerveEquiv.symm c' →
      ∃ f : c ⟶ c', q.app _ e = ComposableArrows.mk₁ f := fun e h1 h0 hs hs' ↦
    exists_eq_mk₁ (q.app _ e)
      ((δ_naturality_apply q 1 e).symm.trans ((congrArg (q.app _) h1).trans hs))
      ((δ_naturality_apply q 0 e).symm.trans ((congrArg (q.app _) h0).trans hs'))
  constructor
  · intro hinit t b ht
    obtain ⟨σ, h₀, h₁⟩ := exists_boundary_one x t
    obtain ⟨e⟩ := (boundary_one_extension_iff σ).1 (hinit 0 σ h₀)
    rw [h₀, h₁] at e
    obtain ⟨f, hf⟩ := hend e.edge e.src_eq e.tgt_eq hx ht
    refine ⟨f, ⟨e.edge, hf, e.src_eq, e.tgt_eq⟩, ?_⟩
    rintro f' ⟨e', hf', h1', h0'⟩
    obtain ⟨σ₂, hσ₂, hext⟩ := exists_boundary_two (Edge.mk e' h1' h0') (Edge.id t) e
    obtain ⟨c⟩ := hext.1 (hinit 1 σ₂ hσ₂)
    have hc : nerve.homEquiv ((Edge.mk e' h1' h0').map q) = nerve.homEquiv (e.map q) := by
      have h := nerve.homEquiv_comp (c.map q)
      rw [Edge.map_id] at h
      exact ((Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) (nerve.homEquiv_id _).symm)).trans h
    have k : ∀ {s s' : X _⦋0⦌} (E : Edge s s'),
        ComposableArrows.mk₁ (nerve.homEquiv (E.map q)) = q.app _ E.edge := fun E ↦
      (nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)
    exact mk₁_injective
      (hf'.symm.trans
        ((((k _).symm.trans (congrArg ComposableArrows.mk₁ hc)).trans (k _)).trans hf))
  · intro H n σ hσ
    obtain _ | _ | n := n
    · obtain ⟨f, ⟨e, -, h1, h0⟩, -⟩ := H (σ.app _ (boundaryVertex 0 1))
        (nerveEquiv (q.app _ (σ.app _ (boundaryVertex 0 1)))) (Equiv.symm_apply_apply _ _).symm
      rw [boundary_one_extension_iff, hσ]
      exact ⟨Edge.mk e h1 h0⟩
    · have hb₁ : q.app _ (σ.app _ (boundaryVertex 1 1)) =
          nerveEquiv.symm (nerveEquiv (q.app _ (σ.app _ (boundaryVertex 1 1)))) :=
        (Equiv.symm_apply_apply _ _).symm
      have hb₂ : q.app _ (σ.app _ (boundaryVertex 1 2)) =
          nerveEquiv.symm (nerveEquiv (q.app _ (σ.app _ (boundaryVertex 1 2)))) :=
        (Equiv.symm_apply_apply _ _).symm
      have s₀₁ : X.δ 1 (boundaryTwoEdge₀₁ σ).edge = x := (boundaryTwoEdge₀₁ σ).src_eq.trans hσ
      have s₀₂ : X.δ 1 (boundaryTwoEdge₀₂ σ).edge = x := (boundaryTwoEdge₀₂ σ).src_eq.trans hσ
      obtain ⟨f₀₁, h₀₁⟩ := hend _ s₀₁ (boundaryTwoEdge₀₁ σ).tgt_eq hx hb₁
      obtain ⟨f₁₂, h₁₂⟩ := hend _ (boundaryTwoEdge₁₂ σ).src_eq (boundaryTwoEdge₁₂ σ).tgt_eq hb₁ hb₂
      obtain ⟨f₀₂, h₀₂⟩ := hend _ s₀₂ (boundaryTwoEdge₀₂ σ).tgt_eq hx hb₂
      obtain ⟨y, ⟨hy, hy0⟩, -⟩ := hq 2 (ComposableArrows.mk₂ f₀₁ f₁₂) x
        (hx.trans (ComposableArrows.ext₀ rfl))
      have hd₂ : X.δ 2 y = (boundaryTwoEdge₀₁ σ).edge := hq.eq_of_app_eq
        (by rw [δ_naturality_apply, hy, nerve.δ₂_mk₂_eq, h₀₁])
        (by rw [vertexOf_δ, vertexOf_zero_one, s₀₁]; exact hy0)
      have hv1 : vertexOf y 1 = σ.app _ (boundaryVertex 1 1) := by
        have h := congrArg (fun s ↦ vertexOf s (1 : Fin 2)) hd₂
        simp only [vertexOf_δ] at h
        exact h.trans ((vertexOf_last_one _).trans (boundaryTwoEdge₀₁ σ).tgt_eq)
      have hd₀ : X.δ 0 y = (boundaryTwoEdge₁₂ σ).edge := hq.eq_of_app_eq
        (by rw [δ_naturality_apply, hy, nerve.δ₀_mk₂_eq, h₁₂])
        (by rw [vertexOf_δ, vertexOf_zero_one, (boundaryTwoEdge₁₂ σ).src_eq]; exact hv1)
      have hv2 : vertexOf y 2 = σ.app _ (boundaryVertex 1 2) := by
        have h := congrArg (fun s ↦ vertexOf s (1 : Fin 2)) hd₀
        simp only [vertexOf_δ] at h
        exact h.trans ((vertexOf_last_one _).trans (boundaryTwoEdge₁₂ σ).tgt_eq)
      have hcomp : f₀₁ ≫ f₁₂ = f₀₂ := (H _ _ hb₂).unique
        ⟨X.δ 1 y, by rw [δ_naturality_apply, hy, nerve.δ₁_mk₂_eq],
          by rw [← vertexOf_zero_one, vertexOf_δ]; exact hy0,
          by rw [← vertexOf_last_one, vertexOf_δ]; exact hv2⟩
        ⟨_, h₀₂, s₀₂, (boundaryTwoEdge₀₂ σ).tgt_eq⟩
      have hd₁ : X.δ 1 y = (boundaryTwoEdge₀₂ σ).edge := hq.eq_of_app_eq
        (by rw [δ_naturality_apply, hy, nerve.δ₁_mk₂_eq, hcomp, h₀₂])
        (by rw [vertexOf_δ, vertexOf_zero_one, s₀₂]; exact hy0)
      rw [boundary_two_extension_iff]
      exact ⟨Edge.CompStruct.mk y hd₂ hd₀ hd₁⟩
    · obtain ⟨τ, hτ, -⟩ := existsUnique_boundary_extension_of_isCoskeletal (by omega) (σ ≫ q)
      exact hq.exists_boundary_lift σ τ hτ

end Nerve

end InfinityCat
