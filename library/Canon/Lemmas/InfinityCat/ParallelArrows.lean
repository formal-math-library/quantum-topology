import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Parallel arrows in the nerve of a category

A pair of parallel arrows `f, g : X ⟶ Y` of a category `C` is a diagram in the nerve of `C`,
indexed by a finite simplicial set with two edges that have the same ends.  If this diagram has
a cone, or is homotopic to a constant diagram, then some arrow `h` out of `Y` satisfies
`f ≫ h = g ≫ h`: the leg of the cone at `Y` is such an arrow.

## Main results

* `InfinityCat.exists_finite_parallel_edges`: the finite diagram of a pair of parallel arrows.
* `InfinityCat.exists_comp_eq_comp_of_nerve_faces`: two triangles in the nerve over `f` and `g`
  with the same two other sides give an arrow `h` with `f ≫ h = g ≫ h`.
* `InfinityCat.exists_prism_of_homotopy`: the triangles of a homotopy `Δ¹ ⊗ W ⟶ X` over an edge of `W`.
* `InfinityCat.exists_comp_eq_comp_of_nerve_homotopy`: a homotopy from a diagram with parallel
  edges `f` and `g` to a diagram that is degenerate on them gives an arrow `h` with
  `f ≫ h = g ≫ h`.
-/

universe v u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace InfinityCat

open SSet

section Nerve

variable {C : Type u} [Category.{v} C]

/-- Two arrows that give the same edge of the nerve are the same arrow. -/
theorem arrow_mk_eq_of_mk₁_eq {X Y X' Y' : C} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ f') : Arrow.mk f = Arrow.mk f' :=
  congrArg (fun y : ComposableArrows C 1 => Arrow.mk y.hom) h

/-- A triangle of the nerve whose last side is degenerate has its two other sides equal. -/
theorem nerve_δ_one_eq_δ_two (T : (nerve C) _⦋2⦌) (v : (nerve C) _⦋0⦌)
    (h : (nerve C).δ 0 T = (nerve C).σ 0 v) : (nerve C).δ 1 T = (nerve C).δ 2 T := by
  obtain ⟨A₀, A₁, A₂, a, c, rfl⟩ := ComposableArrows.mk₂_surjective T
  obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective v
  rw [nerve.δ₀_mk₂_eq, nerve.σ₀_mk₀_eq] at h
  obtain ⟨rfl, rfl, hc⟩ := (Arrow.mk_eq_mk_iff _ _).1 (arrow_mk_eq_of_mk₁_eq h)
  simp only [eqToHom_refl, Category.comp_id] at hc
  rw [nerve.δ₁_mk₂_eq, nerve.δ₂_mk₂_eq, hc, Category.comp_id]

/-- Two triangles of the nerve whose first sides are the parallel arrows `f` and `g`, and which
have the same second side and the same composite side, give an arrow `h` with
`f ≫ h = g ≫ h`: the common second side. -/
theorem exists_comp_eq_comp_of_nerve_faces {X Y : C} (f g : X ⟶ Y) (T T' : (nerve C) _⦋2⦌)
    (hf : (nerve C).δ 2 T = ComposableArrows.mk₁ f)
    (hg : (nerve C).δ 2 T' = ComposableArrows.mk₁ g)
    (h0 : (nerve C).δ 0 T = (nerve C).δ 0 T') (h1 : (nerve C).δ 1 T = (nerve C).δ 1 T') :
    ∃ (Z : C) (h : Y ⟶ Z), f ≫ h = g ≫ h := by
  obtain ⟨A₀, A₁, A₂, a, b, rfl⟩ := ComposableArrows.mk₂_surjective T
  obtain ⟨A₀', A₁', A₂', a', b', rfl⟩ := ComposableArrows.mk₂_surjective T'
  rw [nerve.δ₂_mk₂_eq] at hf hg
  rw [nerve.δ₀_mk₂_eq, nerve.δ₀_mk₂_eq] at h0
  rw [nerve.δ₁_mk₂_eq, nerve.δ₁_mk₂_eq] at h1
  obtain ⟨rfl, rfl, ha⟩ := (Arrow.mk_eq_mk_iff _ _).1 (arrow_mk_eq_of_mk₁_eq hf)
  obtain ⟨rfl, rfl, ha'⟩ := (Arrow.mk_eq_mk_iff _ _).1 (arrow_mk_eq_of_mk₁_eq hg)
  obtain ⟨_, rfl, hb⟩ := (Arrow.mk_eq_mk_iff _ _).1 (arrow_mk_eq_of_mk₁_eq h0)
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at ha ha' hb
  subst ha ha' hb
  exact ⟨_, b, (Arrow.mk_inj _ _).1 (arrow_mk_eq_of_mk₁_eq h1)⟩

/-- A pair of parallel arrows `f` and `g` of a category is a diagram in its nerve indexed by a
finite simplicial set: one with two edges that have the same ends, sent to `f` and to `g`. -/
theorem exists_finite_parallel_edges {X Y : C} (f g : X ⟶ Y) :
    ∃ (K : SSet.{max u v}) (_ : K.Finite) (p : K ⟶ nerve C) (e₁ e₂ : K _⦋1⦌),
      K.δ 1 e₁ = K.δ 1 e₂ ∧ K.δ 0 e₁ = K.δ 0 e₂ ∧
        p.app _ e₁ = ComposableArrows.mk₁ f ∧ p.app _ e₂ = ComposableArrows.mk₁ g := by
  let φ : (Δ[1] : SSet.{max u v}) ⨿ Δ[1] ⟶ nerve C :=
    coprod.desc (yonedaEquiv.symm (ComposableArrows.mk₁ f))
      (yonedaEquiv.symm (ComposableArrows.mk₁ g))
  have h₁ : ComposableArrows.mk₁ f ∈ (Subcomplex.range φ).obj (op ⦋1⦌) :=
    ⟨(coprod.inl : (Δ[1] : SSet.{max u v}) ⟶ Δ[1] ⨿ Δ[1]).app _ (yonedaEquiv (𝟙 _)), by
      change ((coprod.inl : (Δ[1] : SSet.{max u v}) ⟶ Δ[1] ⨿ Δ[1]) ≫ φ).app _ _ = _
      rw [coprod.inl_desc]
      exact yonedaEquiv_symm_app_id _⟩
  have h₂ : ComposableArrows.mk₁ g ∈ (Subcomplex.range φ).obj (op ⦋1⦌) :=
    ⟨(coprod.inr : (Δ[1] : SSet.{max u v}) ⟶ Δ[1] ⨿ Δ[1]).app _ (yonedaEquiv (𝟙 _)), by
      change ((coprod.inr : (Δ[1] : SSet.{max u v}) ⟶ Δ[1] ⨿ Δ[1]) ≫ φ).app _ _ = _
      rw [coprod.inr_desc]
      exact yonedaEquiv_symm_app_id _⟩
  exact ⟨Subcomplex.range φ, inferInstance, (Subcomplex.range φ).ι, ⟨_, h₁⟩, ⟨_, h₂⟩,
    Subtype.ext (ComposableArrows.ext₀ rfl), Subtype.ext (ComposableArrows.ext₀ rfl), rfl, rfl⟩

end Nerve

section Prism

variable {W X : SSet.{u}}

/-- The end at the vertex `i` of `Δ¹` of a map `Δ¹ ⊗ W ⟶ X`, at an edge of `W`. -/
theorem app_σ_vertex (H : (Δ[1] : SSet.{u}) ⊗ W ⟶ X) (i : Fin 2) (q : W ⟶ X)
    (h : (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ W ≫ H =
      snd Δ[0] W ≫ q) (e : W _⦋1⦌) :
    H.app (op ⦋1⦌) ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm i), e) = q.app _ e :=
  congrArg (fun F : (Δ[0] : SSet.{u}) ⊗ W ⟶ X =>
    F.app (op ⦋1⦌) ((Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0), e)) h

/-- The faces of the image of a simplex of the product `Δ¹ ⊗ W`. -/
theorem δ_app_pair (H : (Δ[1] : SSet.{u}) ⊗ W ⟶ X) {n : ℕ} (i : Fin (n + 2))
    (a : (Δ[1] : SSet.{u}) _⦋n + 1⦌) (b : W _⦋n + 1⦌) :
    X.δ i (H.app _ (a, b)) = H.app _ ((Δ[1] : SSet.{u}).δ i a, W.δ i b) :=
  (δ_naturality_apply H i (a, b)).symm

/-- The triangles of a homotopy.  A map `H : Δ¹ ⊗ W ⟶ X` with ends `q` and `a` has an edge
`l w` from `q w` to `a w` for every vertex `w` of `W`, and for every edge `e` of `W`, from `w`
to `w'`, two triangles with the same composite side: one with first side `l w` and second side
`a e`, the other with first side `q e` and second side `l w'`. -/
theorem exists_prism_of_homotopy (H : (Δ[1] : SSet.{u}) ⊗ W ⟶ X) (q a : W ⟶ X)
    (h0 : (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ W ≫ H =
      snd Δ[0] W ≫ q)
    (h1 : (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ W ≫ H =
      snd Δ[0] W ≫ a) :
    ∃ l : W _⦋0⦌ → X _⦋1⦌, ∀ e : W _⦋1⦌, ∃ T₁ T₂ : X _⦋2⦌,
      X.δ 2 T₁ = l (W.δ 1 e) ∧ X.δ 0 T₁ = a.app _ e ∧ X.δ 2 T₂ = q.app _ e ∧
        X.δ 0 T₂ = l (W.δ 0 e) ∧ X.δ 1 T₁ = X.δ 1 T₂ := by
  obtain ⟨ι, hι1, hι0⟩ : ∃ ι : (Δ[1] : SSet.{u}) _⦋1⦌,
      (Δ[1] : SSet.{u}).δ 1 ι = stdSimplex.obj₀Equiv.symm 0 ∧
        (Δ[1] : SSet.{u}).δ 0 ι = stdSimplex.obj₀Equiv.symm 1 :=
    ⟨stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), by decide, by decide⟩
  refine ⟨fun w => H.app _ (ι, W.σ 0 w), fun e =>
    ⟨H.app _ ((Δ[1] : SSet.{u}).σ 1 ι, W.σ 0 e), H.app _ ((Δ[1] : SSet.{u}).σ 0 ι, W.σ 1 e),
      ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [δ_app_pair, δ_comp_σ_succ'_apply (i := 1) (j := 2) rfl,
      show W.δ 2 (W.σ 0 e) = W.σ 0 (W.δ 1 e) from δ_comp_σ_of_gt_apply (i := 1) (j := 0)
        (by decide) e]
  · rw [δ_app_pair, δ_comp_σ_self'_apply (i := 0) (j := 0) rfl,
      show (Δ[1] : SSet.{u}).δ 0 ((Δ[1] : SSet.{u}).σ 1 ι) =
        (Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ 0 ι) from
          δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) ι, hι0]
    exact app_σ_vertex H 1 a h1 e
  · rw [δ_app_pair, δ_comp_σ_succ'_apply (i := 1) (j := 2) rfl,
      show (Δ[1] : SSet.{u}).δ 2 ((Δ[1] : SSet.{u}).σ 0 ι) =
        (Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ 1 ι) from
          δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) ι, hι1]
    exact app_σ_vertex H 0 q h0 e
  · rw [δ_app_pair, δ_comp_σ_self'_apply (i := 0) (j := 0) rfl,
      show W.δ 0 (W.σ 1 e) = W.σ 0 (W.δ 0 e) from δ_comp_σ_of_le_apply (i := 0) (j := 0)
        (by decide) e]
  · rw [δ_app_pair, δ_app_pair, δ_comp_σ_self'_apply (i := 1) (j := 1) rfl,
      δ_comp_σ_succ'_apply (i := 0) (j := 1) rfl, δ_comp_σ_succ'_apply (i := 0) (j := 1) rfl,
      δ_comp_σ_self'_apply (i := 1) (j := 1) rfl]

end Prism

section Homotopy

variable {C : Type u} [Category.{v} C] {W : SSet.{max u v}}

/-- Let `q : W ⟶ N(C)` be a diagram with two edges `e₁` and `e₂` that have the same ends and
are sent to the parallel arrows `f` and `g`.  A homotopy `H : Δ¹ ⊗ W ⟶ N(C)` from `q` to a
diagram `a` that sends `e₁` and `e₂` to degenerate edges, such as a constant diagram, gives an
arrow `h` with `f ≫ h = g ≫ h`: the edge of the homotopy at the common end of `e₁` and `e₂`. -/
theorem exists_comp_eq_comp_of_nerve_homotopy {X Y : C} (f g : X ⟶ Y)
    (H : (Δ[1] : SSet.{max u v}) ⊗ W ⟶ nerve C) (q a : W ⟶ nerve C)
    (h0 : (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{max u v}) ⟶ Δ[1]) ▷ W ≫ H =
      snd Δ[0] W ≫ q)
    (h1 : (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{max u v}) ⟶ Δ[1]) ▷ W ≫ H =
      snd Δ[0] W ≫ a)
    (e₁ e₂ : W _⦋1⦌) (hs : W.δ 1 e₁ = W.δ 1 e₂) (ht : W.δ 0 e₁ = W.δ 0 e₂)
    (h₁ : q.app _ e₁ = ComposableArrows.mk₁ f) (h₂ : q.app _ e₂ = ComposableArrows.mk₁ g)
    (ha₁ : ∃ v, a.app _ e₁ = (nerve C).σ 0 v) (ha₂ : ∃ v, a.app _ e₂ = (nerve C).σ 0 v) :
    ∃ (Z : C) (h : Y ⟶ Z), f ≫ h = g ≫ h := by
  obtain ⟨l, hl⟩ := exists_prism_of_homotopy H q a h0 h1
  obtain ⟨T₁, T₂, t1, t2, t3, t4, t5⟩ := hl e₁
  obtain ⟨T₁', T₂', t1', t2', t3', t4', t5'⟩ := hl e₂
  obtain ⟨v, hv⟩ := ha₁
  obtain ⟨v', hv'⟩ := ha₂
  refine exists_comp_eq_comp_of_nerve_faces f g T₂ T₂' (t3.trans h₁) (t3'.trans h₂)
    (t4.trans ((congrArg l ht).trans t4'.symm)) ?_
  rw [← t5, ← t5', nerve_δ_one_eq_δ_two T₁ v (t2.trans hv),
    nerve_δ_one_eq_δ_two T₁' v' (t2'.trans hv'), t1, t1', hs]

end Homotopy

end InfinityCat
