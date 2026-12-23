import Canon.Lemmas.InfinityCat.StrictTriangles

/-!
# Factorisations along maps of left fibrations

Let `F : X' ⟶ X` be a map of left fibrations over `B`. If the image of an edge `e` of `X'` factors
through an edge `b` of `X`, then `e` factors through each edge of `X'` over the image of `b`, and
the two factorisations correspond.

## Main results

* `SSet.leftFibrations.exists_second_side`: the second side of a triangle over a given one.
* `SSet.leftFibrations.exists_factor`: the factorisation.
-/

universe u

open CategoryTheory Simplicial

namespace SSet.leftFibrations

variable {X X' B : SSet.{u}} {q : X ⟶ B} {q' : X' ⟶ B}

/-- Two edges out of one vertex of a left fibration are joined over any triangle on their images. -/
theorem exists_second_side (hq : leftFibrations q) {x y z : X _⦋0⦌} (e₁ : Edge x y) (e₃ : Edge x z)
    {σ : B _⦋2⦌} (h₁ : B.δ 2 σ = q.app _ e₁.edge) (h₃ : B.δ 1 σ = q.app _ e₃.edge) :
    ∃ (e₂ : Edge y z) (t : Edge.CompStruct e₁ e₂ e₃), q.app _ t.simplex = σ := by
  obtain ⟨τ, hτ, hτf⟩ := hq.exists_lift_faces (n := 1) 0 (by decide)
    (fun j _ => if j = 1 then e₃.edge else e₁.edge) σ
    (isCompatible_symm _ fun j k hj hk hjk => by
      obtain ⟨rfl, rfl⟩ : j = 1 ∧ k = 2 := by revert hj hk hjk; decide +revert
      simp)
    (fun j hj => by
      obtain rfl | rfl : j = 1 ∨ j = 2 := by revert hj; decide +revert
      · simpa using h₃.symm
      · simpa using h₁.symm)
  have t₁ : X.δ 1 τ = e₃.edge := by simpa using hτf 1 (by decide)
  have t₂ : X.δ 2 τ = e₁.edge := by simpa using hτf 2 (by decide)
  exact ⟨Edge.mk (X.δ 0 τ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (X.δ 0) t₂).trans e₁.tgt_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (X.δ 0) t₁).trans e₃.tgt_eq)), Edge.CompStruct.mk τ t₂ rfl t₁, hτ⟩

/-- Three faces of a tetrahedron over a given one give the face opposite to the first vertex. -/
theorem nonempty_first_face (hq : leftFibrations q) {x₀ x₁ x₂ x₃ : X _⦋0⦌} {e₀₁ : Edge x₀ x₁}
    {e₀₂ : Edge x₀ x₂} {e₀₃ : Edge x₀ x₃} {e₁₂ : Edge x₁ x₂} {e₁₃ : Edge x₁ x₃} {e₂₃ : Edge x₂ x₃}
    (t₃ : Edge.CompStruct e₀₁ e₁₂ e₀₂) (t₂ : Edge.CompStruct e₀₁ e₁₃ e₀₃)
    (t₁ : Edge.CompStruct e₀₂ e₂₃ e₀₃) {σ : B _⦋3⦌} (h₃ : B.δ 3 σ = q.app _ t₃.simplex)
    (h₂ : B.δ 2 σ = q.app _ t₂.simplex) (h₁ : B.δ 1 σ = q.app _ t₁.simplex) :
    Nonempty (Edge.CompStruct e₁₂ e₂₃ e₁₃) := by
  obtain ⟨τ, hτ, hτf⟩ := hq.exists_lift_faces (n := 2) 0 (by decide)
    (fun j _ => if j = 1 then t₁.simplex else if j = 2 then t₂.simplex else t₃.simplex) σ
    (isCompatible_symm _ fun j k hj hk hjk => by
      fin_cases j <;> fin_cases k <;> simp at hj hk hjk <;> simp
      exact t₃.d₂.symm)
    (fun j hj => by fin_cases j <;> simp at hj <;> simp [h₁, h₂, h₃])
  exact ⟨Edge.CompStruct.mk (X.δ 0 τ)
    ((δ_comp_δ_apply (i := (0 : Fin 3)) (j := 2) (by decide) τ).symm.trans
      ((congrArg (X.δ 0) (hτf 3 (by decide))).trans t₃.d₀))
    ((δ_comp_δ_apply (i := (0 : Fin 3)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (X.δ 0) (hτf 1 (by decide))).trans t₁.d₀))
    ((δ_comp_δ_apply (i := (0 : Fin 3)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (X.δ 0) (hτf 2 (by decide))).trans t₂.d₀))⟩

/-- **Factorisations lift along maps of left fibrations.** -/
theorem exists_factor (hq : leftFibrations q) (hq' : leftFibrations q') {F : X' ⟶ X}
    (hF : F ≫ q = q') {x z w : X' _⦋0⦌} {c : X _⦋0⦌} (l : Edge x z) (e : Edge x w)
    {b : Edge (F.app _ x) c} (hl : q'.app _ l.edge = q.app _ b.edge) {t : Edge c (F.app _ w)}
    (τ : Edge.CompStruct b t (e.map F)) :
    ∃ (r : Edge z w) (ε : Edge c (F.app _ z)), Nonempty (Edge.CompStruct l r e) ∧
      Nonempty (Edge.CompStruct b ε (l.map F)) ∧ Nonempty (Edge.CompStruct ε (r.map F) t) := by
  have hF' {n : ℕ} (s : X' _⦋n⦌) : q.app _ (F.app _ s) = q'.app _ s :=
    congrArg (fun φ : X' ⟶ B => φ.app _ s) hF
  have h₂ : B.δ 2 (q.app _ τ.simplex) = q.app _ b.edge :=
    (δ_naturality_apply q 2 _).symm.trans (congrArg _ τ.d₂)
  obtain ⟨r, ρ, hρ⟩ := hq'.exists_second_side l e (σ := q.app _ τ.simplex) (h₂.trans hl.symm)
    ((δ_naturality_apply q 1 _).symm.trans ((congrArg _ τ.d₁).trans (hF' _)))
  obtain ⟨ε, κ, hκ⟩ := hq.exists_second_side b (l.map F) (σ := B.σ 1 (q.app _ b.edge))
    (δ_comp_σ_succ_apply 1 _) ((δ_comp_σ_self_apply 1 _).trans (hl.symm.trans (hF' _).symm))
  exact ⟨r, ε, ⟨ρ⟩, ⟨κ⟩, hq.nonempty_first_face κ τ (ρ.map F) (σ := B.σ 1 (q.app _ τ.simplex))
    ((δ_comp_σ_of_gt_apply (i := (2 : Fin 3)) (j := 1) (by decide) _).trans
      ((congrArg (B.σ 1) h₂).trans hκ.symm))
    (δ_comp_σ_succ_apply 1 _) ((δ_comp_σ_self_apply 1 _).trans (hρ.symm.trans (hF' _).symm))⟩

end SSet.leftFibrations
