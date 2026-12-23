import Canon.InfinityCat.AltSlice
import Canon.InfinityCat.StronglyInitial
import Canon.Lemmas.InfinityCat.Boundary

/-!
# Simplices of the alternative slice under a diagram

Tools for working with the simplices of `InfinityCat.altSlice p`.

* `InfinityCat.isStronglyInitial_app_iff_of_isIso`: strong initiality is invariant under
  isomorphisms.
* `InfinityCat.altSlice.proj`: the projection `InfinityCat.altSlice.forget p` from the slice
  under `p : K ⟶ C` to `C`; it is an isomorphism when `K` has no vertices
  (`InfinityCat.altSlice.isIso_proj_of_isEmpty`).
* For a diagram `p : K ⟶ nerve P` in the nerve of a preorder, the projection identifies the
  slice under `p` with the simplices of `nerve P` all of whose vertices are upper bounds of
  `p` (`InfinityCat.altSlice.nerve_obj_ext`, `InfinityCat.altSlice.nerve_le`,
  `InfinityCat.altSlice.nerve_exists_obj`); two vertices of the slice are joined by an edge
  exactly when their projections are ordered (`InfinityCat.altSlice.nerve_nonempty_edge_iff`),
  and a vertex of the slice is strongly initial exactly when it lies below every upper bound
  of `p` (`InfinityCat.altSlice.isStronglyInitial_nerve_iff`).
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- Strong initiality is invariant under isomorphisms of simplicial sets. -/
theorem isStronglyInitial_app_iff_of_isIso {X Y : SSet.{u}} (φ : X ⟶ Y) [IsIso φ]
    (x : X _⦋0⦌) : IsStronglyInitial (φ.app _ x) ↔ IsStronglyInitial x := by
  have key : ∀ {A B : SSet.{u}} (ψ : A ⟶ B) [IsIso ψ] (a : A _⦋0⦌),
      IsStronglyInitial a → IsStronglyInitial (ψ.app _ a) := by
    intro A B ψ _ a ha n σ hσ
    have hinv : (inv ψ).app _ (ψ.app _ a) = a :=
      congrFun (congrArg (fun f : A ⟶ A ↦ (f.app (op ⦋0⦌) : _ → _)) (IsIso.hom_inv_id ψ)) a
    obtain ⟨τ, hτ⟩ := ha n (σ ≫ inv ψ) (by
      change (inv ψ).app _ (σ.app _ (boundaryVertex n 0)) = a
      rw [hσ, hinv])
    exact ⟨τ ≫ ψ, by
      rw [← Category.assoc, hτ, Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
  refine ⟨fun h ↦ ?_, key φ x⟩
  have h' := key (inv φ) (φ.app _ x) h
  rwa [show (inv φ).app _ (φ.app _ x) = x from
    congrFun (congrArg (fun f : X ⟶ X ↦ (f.app (op ⦋0⦌) : _ → _)) (IsIso.hom_inv_id φ)) x] at h'

namespace altSlice

variable {K C : SSet.{u}} {p : K ⟶ C}

/-- Two simplices of the slice under `p` are equal when their two components are equal. -/
lemma obj_ext {n : SimplexCategoryᵒᵖ} {s t : (altSlice p).obj n} (h₁ : s.1.1 = t.1.1)
    (h₂ : s.1.2 = t.1.2) : s = t :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- The first component of a simplex of the slice under `p` transported along a simplicial
operator. -/
lemma map_fst {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m) (s : (altSlice p).obj n) :
    ((altSlice p).map φ s).1.1 = ((K ◁ stdSimplex.map φ.unop) ▷ Δ[1]) ≫ s.1.1 :=
  rfl

/-- The second component of a simplex of the slice under `p` transported along a simplicial
operator. -/
lemma map_snd {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m) (s : (altSlice p).obj n) :
    ((altSlice p).map φ s).1.2 = stdSimplex.map φ.unop ≫ s.1.2 :=
  rfl

variable (p) in
/-- The projection `altSlice.forget p` from the slice under `p : K ⟶ C` to `C`, under the name
used in this file: a simplex `(G, v)` goes to the simplex of `C` classified by `v`. -/
noncomputable abbrev proj : altSlice p ⟶ C :=
  forget p

lemma proj_app {n : SimplexCategoryᵒᵖ} (s : (altSlice p).obj n) :
    (proj p).app n s = yonedaEquiv s.1.2 :=
  rfl

/-- The second component of a vertex of the slice is the constant map at its projection. -/
lemma snd_eq_const (s : (altSlice p) _⦋0⦌) : s.1.2 = const ((proj p).app _ s) := by
  rw [← yonedaEquiv_symm_zero, proj_app, Equiv.symm_apply_apply]

/-- The simplex of the slice under `p` classified by a map `τ : Δ[n] ⟶ altSlice p` has
second component `τ ≫ proj p`. -/
lemma yonedaEquiv_snd {n : SimplexCategory} (τ : stdSimplex.obj n ⟶ altSlice p) :
    (yonedaEquiv τ).1.2 = τ ≫ proj p := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp]
  rfl

/-- Under a diagram without vertices, the projection from the slice to the ambient simplicial
set is an isomorphism. -/
lemma isIso_proj_of_isEmpty [IsEmpty (K _⦋0⦌)] (p : K ⟶ C) : IsIso (proj p) := by
  have : ∀ n, IsIso ((proj p).app n) := fun n ↦ by
    have h₁ : IsEmpty ((K ⊗ stdSimplex.obj n.unop) _⦋0⦌) :=
      inferInstanceAs (IsEmpty (K _⦋0⦌ × (stdSimplex.obj n.unop) _⦋0⦌))
    have h₂ : IsEmpty (((K ⊗ stdSimplex.obj n.unop) ⊗ Δ[1]) _⦋0⦌) :=
      inferInstanceAs (IsEmpty ((K ⊗ stdSimplex.obj n.unop) _⦋0⦌ × (Δ[1] : SSet.{u}) _⦋0⦌))
    rw [isIso_iff_bijective]
    constructor
    · intro s t h
      exact obj_ext (hom_ext_of_isEmpty_vertex _ _) (SSet.yonedaEquiv.injective h)
    · intro w
      exact ⟨⟨⟨(fst _ _ ≫ fst _ _) ≫ p, SSet.yonedaEquiv.symm w⟩, hom_ext_of_isEmpty_vertex _ _,
        hom_ext_of_isEmpty_vertex _ _⟩, SSet.yonedaEquiv.apply_symm_apply w⟩
  exact NatIso.isIso_of_isIso_app _

section Preorder

variable {P : Type u} [Preorder P] {p : K ⟶ nerve P}

/-- In the nerve of a preorder, a simplex of the slice under `p` is determined by its second
component. -/
lemma nerve_obj_ext {n : SimplexCategoryᵒᵖ} {s t : (altSlice p).obj n} (h : s.1.2 = t.1.2) :
    s = t :=
  obj_ext (nerve_homotopy_ext (by rw [s.2.1, t.2.1]) (by rw [s.2.2, t.2.2, h])) h

/-- In the nerve of a preorder, the projection from the slice under `p` is a monomorphism. -/
lemma nerve_hom_ext_proj {A : SSet.{u}} {f g : A ⟶ altSlice p} (h : f ≫ proj p = g ≫ proj p) :
    f = g := by
  apply NatTrans.ext
  funext n
  refine ConcreteCategory.hom_ext _ _ fun a ↦ nerve_obj_ext (yonedaEquiv.injective ?_)
  exact congrFun (congrArg (fun φ : A ⟶ nerve P ↦ (φ.app n : _ → _)) h) a

/-- In the nerve of a preorder, every vertex of the second component of a simplex of the
slice under `p` is an upper bound of `p`. -/
lemma nerve_le {n : SimplexCategoryᵒᵖ} (s : (altSlice p).obj n) (k : K _⦋0⦌)
    (a : (stdSimplex.obj n.unop) _⦋0⦌) :
    nerveEquiv (p.app _ k) ≤ nerveEquiv (s.1.2.app _ a) := by
  have h := nerve_homotopy_le s.1.1 ((k, a) : (K ⊗ stdSimplex.obj n.unop) _⦋0⦌)
  rw [s.2.1, s.2.2] at h
  exact h

/-- In the nerve of a preorder, a map `v : Δ[n] ⟶ nerve P` all of whose vertices are upper
bounds of `p` is the second component of a simplex of the slice under `p`. -/
lemma nerve_exists_obj {n : SimplexCategoryᵒᵖ} (v : stdSimplex.obj n.unop ⟶ nerve P)
    (hv : ∀ (k : K _⦋0⦌) (a : (stdSimplex.obj n.unop) _⦋0⦌),
      nerveEquiv (p.app _ k) ≤ nerveEquiv (v.app _ a)) :
    ∃ s : (altSlice p).obj n, s.1.2 = v := by
  obtain ⟨G, h₀, h₁⟩ := exists_nerve_homotopy (fst K _ ≫ p) (snd K _ ≫ v)
    (fun w ↦ hv w.1 w.2)
  exact ⟨⟨(G, v), h₀, h₁⟩, rfl⟩

/-- In the nerve of a preorder, the projection of a vertex of the slice under `p` is an upper
bound of `p`. -/
lemma nerve_le_proj (s : (altSlice p) _⦋0⦌) (k : K _⦋0⦌) :
    nerveEquiv (p.app _ k) ≤ nerveEquiv ((proj p).app _ s) := by
  have h := nerve_le s k (stdSimplex.obj₀Equiv.symm 0)
  rwa [snd_eq_const, const_app_zero] at h

/-- In the nerve of a preorder, every upper bound of `p` is the projection of a vertex of the
slice under `p`. -/
lemma nerve_exists_vertex (y : P) (hy : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ≤ y) :
    ∃ s : (altSlice p) _⦋0⦌, (proj p).app _ s = nerveEquiv.symm y := by
  obtain ⟨s, hs⟩ := nerve_exists_obj (p := p) (n := op ⦋0⦌) (const (nerveEquiv.symm y))
    (fun k a ↦ (hy k).trans (le_of_eq ((nerveEquiv.apply_symm_apply y).symm.trans
      (congrArg nerveEquiv (const_app_zero (Y := nerve P) (nerveEquiv.symm y) a).symm))))
  refine ⟨s, ?_⟩
  rw [proj_app, hs]
  exact yonedaEquiv_const _

/-- In the nerve of a preorder, a map `σ : ∂Δ[n + 1] ⟶ altSlice p` extends to `Δ[n + 1]` as
soon as its projection to `nerve P` does. -/
lemma nerve_exists_boundary_lift {n : ℕ} (σ : (∂Δ[n + 1] : SSet.{u}) ⟶ altSlice p)
    (τ' : Δ[n + 1] ⟶ nerve P) (hτ' : ∂Δ[n + 1].ι ≫ τ' = σ ≫ proj p) :
    ∃ τ : Δ[n + 1] ⟶ altSlice p, ∂Δ[n + 1].ι ≫ τ = σ := by
  obtain ⟨S, hS⟩ := nerve_exists_obj (p := p) (n := op ⦋n + 1⦌) τ' (fun k a ↦ by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    have h : τ'.app _ (stdSimplex.obj₀Equiv.symm i) =
        (proj p).app _ (σ.app _ (boundaryVertex n i)) :=
      congrFun (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ nerve P ↦
        (φ.app (op ⦋0⦌) : _ → _)) hτ') (boundaryVertex n i)
    rw [h]
    exact nerve_le_proj _ k)
  refine ⟨yonedaEquiv.symm S, nerve_hom_ext_proj ?_⟩
  rw [Category.assoc, yonedaEquiv_symm_comp, proj_app, hS, Equiv.symm_apply_apply, hτ']

/-- In the nerve of a preorder, there is an edge between two vertices of the slice under `p`
exactly when their projections are ordered. -/
theorem nerve_nonempty_edge_iff (s t : (altSlice p) _⦋0⦌) :
    Nonempty (Edge s t) ↔ nerveEquiv ((proj p).app _ s) ≤ nerveEquiv ((proj p).app _ t) := by
  constructor
  · rintro ⟨e⟩
    have h := nerve_le_of_edge (proj p) e.edge
    rwa [e.src_eq, e.tgt_eq] at h
  · intro h
    obtain ⟨σ, h₀, h₁⟩ := exists_boundary_one s t
    have hext : ∃ τ' : Δ[1] ⟶ nerve P, ∂Δ[1].ι ≫ τ' = σ ≫ proj p := by
      rw [nerve_preorder_boundary_one_extension_iff]
      rw [← h₀, ← h₁] at h
      exact h
    obtain ⟨τ', hτ'⟩ := hext
    obtain ⟨e⟩ := (boundary_one_extension_iff σ).1 (nerve_exists_boundary_lift σ τ' hτ')
    rw [h₀, h₁] at e
    exact ⟨e⟩

/-- In the nerve of a preorder, a vertex of the slice under `p` is strongly initial exactly
when its projection lies below the projection of every vertex of the slice. -/
theorem isStronglyInitial_nerve_iff_forall_vertex (s : (altSlice p) _⦋0⦌) :
    IsStronglyInitial s ↔ ∀ t : (altSlice p) _⦋0⦌,
      nerveEquiv ((proj p).app _ s) ≤ nerveEquiv ((proj p).app _ t) := by
  constructor
  · intro hs t
    obtain ⟨σ, h₀, h₁⟩ := exists_boundary_one s t
    obtain ⟨e⟩ := (boundary_one_extension_iff σ).1 (hs 0 σ h₀)
    rw [h₀, h₁] at e
    exact (nerve_nonempty_edge_iff s t).1 ⟨e⟩
  · intro hs n σ hσ
    have hext : ∃ τ' : Δ[n + 1] ⟶ nerve P, ∂Δ[n + 1].ι ≫ τ' = σ ≫ proj p := by
      obtain _ | n := n
      · rw [nerve_preorder_boundary_one_extension_iff]
        have h := hs (σ.app _ (boundaryVertex 0 1))
        rw [← hσ] at h
        exact h
      · exact nerve_preorder_boundary_extension n _
    obtain ⟨τ', hτ'⟩ := hext
    exact nerve_exists_boundary_lift σ τ' hτ'

/-- In the nerve of a preorder, a vertex of the slice under `p` is strongly initial exactly
when its projection lies below every upper bound of `p`. -/
theorem isStronglyInitial_nerve_iff (s : (altSlice p) _⦋0⦌) :
    IsStronglyInitial s ↔ ∀ y : P, (∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ≤ y) →
      nerveEquiv ((proj p).app _ s) ≤ y := by
  rw [isStronglyInitial_nerve_iff_forall_vertex]
  constructor
  · intro h y hy
    obtain ⟨t, ht⟩ := nerve_exists_vertex y hy
    have := h t
    rwa [ht, Equiv.apply_symm_apply] at this
  · intro h t
    exact h _ (nerve_le_proj t)

end Preorder

end altSlice

end InfinityCat
