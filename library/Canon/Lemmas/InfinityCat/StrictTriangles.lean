import Canon.Lemmas.InfinityCat.LeftFibrationTransport
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.CompactObjects.SquareTriangles

/-!
# Triangles over strict composites

For a left fibration `q : X ⟶ B` and a map `Θ : nerve C ⟶ B`, a triangle of `X` is over the
composite of `f` and `g` when its image is that of the pair `(f, g)`.  Such triangles compose as
commutative triangles do: they exist on any two sides that meet at the first or the middle
vertex, and three faces of a tetrahedron over three composable arrows give the fourth unless
this is the one opposite to the last vertex.

## Main results

* `SSet.IsOverComposite`: the triangles.
* `SSet.leftFibrations.exists_overComposite_comp`, `SSet.leftFibrations.exists_overComposite_left`.
* `SSet.leftFibrations.overComposite_face₀`, `SSet.leftFibrations.overComposite_face₁`,
  `SSet.leftFibrations.overComposite_face₂`: tetrahedra.
* `SSet.leftFibrations.exists_overComposite_right`: over an invertible last arrow.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat (lowerTriangle upperTriangle)

namespace SSet

variable {X B : SSet.{u}} {q : X ⟶ B}

/-- A left fibration lifts simplices from compatible lifts of all faces but one, other than the
one opposite to the last vertex. -/
theorem leftFibrations.exists_lift_faces (hq : leftFibrations q) {n : ℕ} (i : Fin (n + 2))
    (hi : i < Fin.last (n + 1)) (f : ∀ j : Fin (n + 2), j ≠ i → X _⦋n⦌) (σ : B _⦋n + 1⦌)
    (hc : horn.IsCompatible fun j hj => yonedaEquiv.symm (f j hj))
    (hf : ∀ j hj, q.app _ (f j hj) = B.δ j σ) :
    ∃ τ : X _⦋n + 1⦌, q.app _ τ = σ ∧ ∀ j hj, X.δ j τ = f j hj := by
  have := hq _ (leftHornInclusions.intro (n := n) i hi)
  have sq : CommSq hc.desc Λ[n + 1, i].ι q (yonedaEquiv.symm σ) := ⟨horn.hom_ext' fun j hj => by
    rw [horn.IsCompatible.ι_desc_assoc, horn.ι_ι_assoc, yonedaEquiv_symm_comp, hf,
      stdSimplex.δ_comp_yonedaEquiv_symm]⟩
  refine ⟨yonedaEquiv sq.lift, ?_, fun j hj => ?_⟩
  · rw [← yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι i j hj, Category.assoc, sq.fac_left,
      horn.IsCompatible.ι_desc, Equiv.apply_symm_apply]

/-- Compatibility of faces, on simplices. -/
theorem isCompatible_symm {n : ℕ} {i : Fin (n + 3)}
    (f : ∀ j : Fin (n + 3), j ≠ i → X _⦋n + 1⦌)
    (h : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k),
      X.δ (k.pred (Fin.ne_zero_of_lt hjk)) (f j hj) =
        X.δ (j.castPred (Fin.ne_last_of_lt hjk)) (f k hk)) :
    horn.IsCompatible fun j hj => yonedaEquiv.symm (f j hj) := by
  rw [horn.isCompatible_iff]
  intro j k hj hk hjk
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, h j k hj hk hjk]

variable {C : Type u} [SmallCategory C] (Θ : nerve C ⟶ B)

/-- An edge over an arrow. -/
def IsOverArrow (q : X ⟶ B) {a b : C} (f : a ⟶ b) {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
  q.app _ e.edge = Θ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)

/-- A triangle over the composite of two arrows. -/
def IsOverComposite (q : X ⟶ B) {a b c : C} (f : a ⟶ b) (g : b ⟶ c) {x y z : X _⦋0⦌}
    (e₁ : Edge x y) (e₂ : Edge y z) (e₃ : Edge x z) : Prop :=
  ∃ t : Edge.CompStruct e₁ e₂ e₃, q.app _ t.simplex = Θ.app (op ⦋2⦌) (ComposableArrows.mk₂ f g)

variable {Θ}

section nerve

variable {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)

set_option backward.isDefEq.respectTransparency false in
/-- The face opposite to the first vertex of a tetrahedron of a nerve. -/
theorem δ₀_mk₃ : (nerve C).δ 0 (ComposableArrows.mk₃ f g h) = ComposableArrows.mk₂ g h :=
  ComposableArrows.ext₂ rfl rfl rfl (by simp; rfl) (by simp; rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The face opposite to the second vertex of a tetrahedron of a nerve. -/
theorem δ₁_mk₃ : (nerve C).δ 1 (ComposableArrows.mk₃ f g h) = ComposableArrows.mk₂ (f ≫ g) h :=
  ComposableArrows.ext₂ rfl rfl rfl (by simp; rfl) (by simp; rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The face opposite to the third vertex of a tetrahedron of a nerve. -/
theorem δ₂_mk₃ : (nerve C).δ 2 (ComposableArrows.mk₃ f g h) = ComposableArrows.mk₂ f (g ≫ h) :=
  ComposableArrows.ext₂ rfl rfl rfl (by simp; rfl) (by simp; rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The face opposite to the last vertex of a tetrahedron of a nerve. -/
theorem δ₃_mk₃ : (nerve C).δ 3 (ComposableArrows.mk₃ f g h) = ComposableArrows.mk₂ f g :=
  ComposableArrows.ext₂ rfl rfl rfl (by simp; rfl) (by simp; rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The first degeneracy of an arrow of a nerve. -/
theorem σ₀_mk₁ : (nerve C).σ 0 (ComposableArrows.mk₁ f) = ComposableArrows.mk₂ (𝟙 a) f :=
  ComposableArrows.ext₂ rfl rfl rfl (by simp; rfl) (by simp; rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The second degeneracy of an arrow of a nerve. -/
theorem σ₁_mk₁ : (nerve C).σ 1 (ComposableArrows.mk₁ f) = ComposableArrows.mk₂ f (𝟙 b) :=
  ComposableArrows.ext₂ rfl rfl rfl (by simp; rfl) (by simp; rfl)

end nerve

/-- Faces of images of simplices of a nerve. -/
theorem δ_app_nerve {n : ℕ} {i : Fin (n + 2)} {s : (nerve C) _⦋n + 1⦌} {t : (nerve C) _⦋n⦌}
    (h : (nerve C).δ i s = t) :
    B.δ i (Θ.app (op ⦋n + 1⦌) s) = Θ.app (op ⦋n⦌) t :=
  (δ_naturality_apply Θ i s).symm.trans (congrArg _ h)

/-- Degeneracies of images of simplices of a nerve. -/
theorem σ_app_nerve {n : ℕ} {i : Fin (n + 1)} {s : (nerve C) _⦋n⦌} {t : (nerve C) _⦋n + 1⦌}
    (h : (nerve C).σ i s = t) :
    B.σ i (Θ.app (op ⦋n⦌) s) = Θ.app (op ⦋n + 1⦌) t :=
  (σ_naturality_apply Θ i s).symm.trans (congrArg _ h)

variable {a b c d : C} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} {x y z : X _⦋0⦌}
  {e₁ : Edge x y} {e₂ : Edge y z} {e₃ : Edge x z}

namespace IsOverComposite

variable (ht : IsOverComposite Θ q f g e₁ e₂ e₃)
include ht

/-- The first side of a triangle over a composite. -/
theorem first : IsOverArrow Θ q f e₁ := by
  obtain ⟨t, ht⟩ := ht
  rw [IsOverArrow, ← t.d₂, δ_naturality_apply, ht]
  exact δ_app_nerve (nerve.δ₂_mk₂_eq _ _)

/-- The second side of a triangle over a composite. -/
theorem second : IsOverArrow Θ q g e₂ := by
  obtain ⟨t, ht⟩ := ht
  rw [IsOverArrow, ← t.d₀, δ_naturality_apply, ht]
  exact δ_app_nerve (nerve.δ₀_mk₂_eq _ _)

/-- The long side of a triangle over a composite. -/
theorem long : IsOverArrow Θ q (f ≫ g) e₃ := by
  obtain ⟨t, ht⟩ := ht
  rw [IsOverArrow, ← t.d₁, δ_naturality_apply, ht]
  exact δ_app_nerve (nerve.δ₁_mk₂_eq _ _)

/-- A map over the base keeps triangles over composites. -/
theorem map {Y : SSet.{u}} {r : Y ⟶ B} {s : X ⟶ Y} (hs : s ≫ r = q) :
    IsOverComposite Θ r f g (e₁.map s) (e₂.map s) (e₃.map s) := by
  obtain ⟨t, ht⟩ := ht
  exact ⟨t.map s, (congrArg (fun φ : X ⟶ B => φ.app _ t.simplex) hs).trans ht⟩

end IsOverComposite

/-- The vertices under an edge over an arrow. -/
theorem IsOverArrow.src {e : Edge x y} (he : IsOverArrow Θ q f e) :
    q.app _ x = Θ.app (op ⦋0⦌) (ComposableArrows.mk₀ a) := by
  rw [← e.src_eq, δ_naturality_apply, he]
  exact δ_app_nerve (ComposableArrows.ext₀ rfl)

/-- The vertices under an edge over an arrow. -/
theorem IsOverArrow.tgt {e : Edge x y} (he : IsOverArrow Θ q f e) :
    q.app _ y = Θ.app (op ⦋0⦌) (ComposableArrows.mk₀ b) := by
  rw [← e.tgt_eq, δ_naturality_apply, he]
  exact δ_app_nerve (ComposableArrows.ext₀ rfl)

/-- The constant edge is over the identity. -/
theorem isOverArrow_id (hx : q.app _ x = Θ.app (op ⦋0⦌) (ComposableArrows.mk₀ a)) :
    IsOverArrow Θ q (𝟙 a) (Edge.id x) := by
  rw [IsOverArrow, Edge.id_edge, σ_naturality_apply, hx]
  exact σ_app_nerve (nerve.σ₀_mk₀_eq a)

/-- An edge is its composite with the constant edge at its end. -/
theorem IsOverArrow.comp_id {e : Edge x y} (he : IsOverArrow Θ q f e) :
    IsOverComposite Θ q f (𝟙 b) e (Edge.id y) e := by
  refine ⟨Edge.CompStruct.compId e, ?_⟩
  rw [Edge.CompStruct.compId_simplex, σ_naturality_apply, he]
  exact σ_app_nerve (σ₁_mk₁ f)

/-- An edge is the composite of the constant edge at its start with it. -/
theorem IsOverArrow.id_comp {e : Edge x y} (he : IsOverArrow Θ q f e) :
    IsOverComposite Θ q (𝟙 a) f (Edge.id x) e e := by
  refine ⟨Edge.CompStruct.idComp e, ?_⟩
  rw [Edge.CompStruct.idComp_simplex, σ_naturality_apply, he]
  exact σ_app_nerve (σ₀_mk₁ f)

namespace leftFibrations

variable (hq : leftFibrations q)
include hq

/-- Edges over composable arrows have a composite. -/
theorem exists_overComposite_comp (h₁ : IsOverArrow Θ q f e₁) (h₂ : IsOverArrow Θ q g e₂) :
    ∃ e : Edge x z, IsOverComposite Θ q f g e₁ e₂ e := by
  let σ := Θ.app (op ⦋2⦌) (ComposableArrows.mk₂ f g)
  have k₁ : B.δ 2 σ = q.app _ e₁.edge := by
    rw [h₁]
    exact δ_app_nerve (nerve.δ₂_mk₂_eq _ _)
  have k₂ : B.δ 0 σ = q.app _ e₂.edge := by
    rw [h₂]
    exact δ_app_nerve (nerve.δ₀_mk₂_eq _ _)
  obtain ⟨τ, hτ, hτf⟩ := hq.exists_lift_faces (n := 1) 1 (by decide)
    (fun j _ => if j = 0 then e₂.edge else e₁.edge) σ
    (isCompatible_symm _ fun j k hj hk hjk => by
      obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 2 := by revert hj hk hjk; decide +revert
      simp)
    (fun j hj => by
      obtain rfl | rfl : j = 0 ∨ j = 2 := by revert hj; decide +revert
      · simpa using k₂.symm
      · simpa using k₁.symm)
  have t₀ : X.δ 0 τ = e₂.edge := by simpa using hτf 0 (by decide)
  have t₂ : X.δ 2 τ = e₁.edge := by simpa using hτf 2 (by decide)
  refine ⟨Edge.mk (X.δ 1 τ) ?_ ?_, ⟨Edge.CompStruct.mk τ t₂ t₀ rfl, hτ⟩⟩
  · exact (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl τ).symm.trans
      ((congrArg (X.δ 1) t₂).trans e₁.src_eq)
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).trans
      ((congrArg (X.δ 0) t₀).trans e₂.tgt_eq)

/-- Edges out of one vertex are joined over any factorisation. -/
theorem exists_overComposite_left {fg : a ⟶ c} (hfg : f ≫ g = fg) (h₁ : IsOverArrow Θ q f e₁)
    (h₃ : IsOverArrow Θ q fg e₃) :
    ∃ e : Edge y z, IsOverComposite Θ q f g e₁ e e₃ := by
  subst hfg
  let σ := Θ.app (op ⦋2⦌) (ComposableArrows.mk₂ f g)
  have k₁ : B.δ 2 σ = q.app _ e₁.edge := by
    rw [h₁]
    exact δ_app_nerve (nerve.δ₂_mk₂_eq _ _)
  have k₃ : B.δ 1 σ = q.app _ e₃.edge := by
    rw [h₃]
    exact δ_app_nerve (nerve.δ₁_mk₂_eq _ _)
  obtain ⟨τ, hτ, hτf⟩ := hq.exists_lift_faces (n := 1) 0 (by decide)
    (fun j _ => if j = 1 then e₃.edge else e₁.edge) σ
    (isCompatible_symm _ fun j k hj hk hjk => by
      obtain ⟨rfl, rfl⟩ : j = 1 ∧ k = 2 := by revert hj hk hjk; decide +revert
      simp)
    (fun j hj => by
      obtain rfl | rfl : j = 1 ∨ j = 2 := by revert hj; decide +revert
      · simpa using k₃.symm
      · simpa using k₁.symm)
  have t₁ : X.δ 1 τ = e₃.edge := by simpa using hτf 1 (by decide)
  have t₂ : X.δ 2 τ = e₁.edge := by simpa using hτf 2 (by decide)
  refine ⟨Edge.mk (X.δ 0 τ) ?_ ?_, ⟨Edge.CompStruct.mk τ t₂ rfl t₁, hτ⟩⟩
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (X.δ 0) t₂).trans e₁.tgt_eq)
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (X.δ 0) t₁).trans e₃.tgt_eq)

section Tetrahedron

variable {x₀ x₁ x₂ x₃ : X _⦋0⦌} {e₀₁ : Edge x₀ x₁} {e₀₂ : Edge x₀ x₂} {e₀₃ : Edge x₀ x₃}
  {e₁₂ : Edge x₁ x₂} {e₁₃ : Edge x₁ x₃} {e₂₃ : Edge x₂ x₃} {gh : b ⟶ d} {fg : a ⟶ c}

/-- The face of a tetrahedron opposite to the first vertex. -/
theorem overComposite_face₀ (hgh : g ≫ h = gh) (hfg : f ≫ g = fg)
    (t₃ : IsOverComposite Θ q f g e₀₁ e₁₂ e₀₂) (t₂ : IsOverComposite Θ q f gh e₀₁ e₁₃ e₀₃)
    (t₁ : IsOverComposite Θ q fg h e₀₂ e₂₃ e₀₃) : IsOverComposite Θ q g h e₁₂ e₂₃ e₁₃ := by
  subst hgh hfg
  obtain ⟨⟨t₃, h₃⟩, ⟨t₂, h₂⟩, ⟨t₁, h₁⟩⟩ := And.intro t₃ (And.intro t₂ t₁)
  obtain ⟨τ, hτ, hτf⟩ := hq.exists_lift_faces (n := 2) 0 (by decide)
    (fun j _ => if j = 1 then t₁.simplex else if j = 2 then t₂.simplex else t₃.simplex)
    (Θ.app (op ⦋3⦌) (ComposableArrows.mk₃ f g h))
    (isCompatible_symm _ fun j k hj hk hjk => by
      fin_cases j <;> fin_cases k <;> simp at hj hk hjk <;> simp
      exact t₃.d₂.symm)
    (fun j hj => by
      fin_cases j <;> simp at hj <;>
        simp [h₁, h₂, h₃, δ_app_nerve (δ₁_mk₃ f g h), δ_app_nerve (δ₂_mk₃ f g h),
          δ_app_nerve (δ₃_mk₃ f g h)])
  have k₂ : X.δ 2 (X.δ 0 τ) = e₁₂.edge := by
    refine ((δ_comp_δ_apply (i := (0 : Fin 3)) (j := 2) (by decide) τ).symm.trans ?_)
    exact (congrArg (X.δ 0) (hτf 3 (by decide))).trans t₃.d₀
  have k₀ : X.δ 0 (X.δ 0 τ) = e₂₃.edge := by
    refine ((δ_comp_δ_apply (i := (0 : Fin 3)) (j := 0) le_rfl τ).symm.trans ?_)
    exact (congrArg (X.δ 0) (hτf 1 (by decide))).trans t₁.d₀
  have k₁ : X.δ 1 (X.δ 0 τ) = e₁₃.edge := by
    refine ((δ_comp_δ_apply (i := (0 : Fin 3)) (j := 1) (by decide) τ).symm.trans ?_)
    exact (congrArg (X.δ 0) (hτf 2 (by decide))).trans t₂.d₀
  refine ⟨Edge.CompStruct.mk (X.δ 0 τ) k₂ k₀ k₁, ?_⟩
  refine (δ_naturality_apply q _ τ).trans ?_
  rw [hτ]
  exact δ_app_nerve (δ₀_mk₃ f g h)

/-- The face of a tetrahedron opposite to the second vertex. -/
theorem overComposite_face₁ (hgh : g ≫ h = gh) (hfg : f ≫ g = fg)
    (t₃ : IsOverComposite Θ q f g e₀₁ e₁₂ e₀₂) (t₂ : IsOverComposite Θ q f gh e₀₁ e₁₃ e₀₃)
    (t₀ : IsOverComposite Θ q g h e₁₂ e₂₃ e₁₃) : IsOverComposite Θ q fg h e₀₂ e₂₃ e₀₃ := by
  subst hgh hfg
  obtain ⟨⟨t₃, h₃⟩, ⟨t₂, h₂⟩, ⟨t₀, h₀⟩⟩ := And.intro t₃ (And.intro t₂ t₀)
  obtain ⟨τ, hτ, hτf⟩ := hq.exists_lift_faces (n := 2) 1 (by decide)
    (fun j _ => if j = 0 then t₀.simplex else if j = 2 then t₂.simplex else t₃.simplex)
    (Θ.app (op ⦋3⦌) (ComposableArrows.mk₃ f g h))
    (isCompatible_symm _ fun j k hj hk hjk => by
      fin_cases j <;> fin_cases k <;> simp at hj hk hjk <;> simp
      exact t₃.d₂.symm)
    (fun j hj => by
      fin_cases j <;> simp at hj <;>
        simp [h₀, h₂, h₃, δ_app_nerve (δ₀_mk₃ f g h), δ_app_nerve (δ₂_mk₃ f g h),
          δ_app_nerve (δ₃_mk₃ f g h)])
  have k₂ : X.δ 2 (X.δ 1 τ) = e₀₂.edge := by
    refine ((δ_comp_δ_apply (i := (1 : Fin 3)) (j := 2) (by decide) τ).symm.trans ?_)
    exact (congrArg (X.δ 1) (hτf 3 (by decide))).trans t₃.d₁
  have k₀ : X.δ 0 (X.δ 1 τ) = e₂₃.edge := by
    refine ((δ_comp_δ_apply (i := (0 : Fin 3)) (j := 0) le_rfl τ).trans ?_)
    exact (congrArg (X.δ 0) (hτf 0 (by decide))).trans t₀.d₀
  have k₁ : X.δ 1 (X.δ 1 τ) = e₀₃.edge := by
    refine ((δ_comp_δ_apply (i := (1 : Fin 3)) (j := 1) le_rfl τ).symm.trans ?_)
    exact (congrArg (X.δ 1) (hτf 2 (by decide))).trans t₂.d₁
  refine ⟨Edge.CompStruct.mk (X.δ 1 τ) k₂ k₀ k₁, ?_⟩
  refine (δ_naturality_apply q _ τ).trans ?_
  rw [hτ]
  exact δ_app_nerve (δ₁_mk₃ f g h)

/-- The face of a tetrahedron opposite to the third vertex. -/
theorem overComposite_face₂ (hgh : g ≫ h = gh) (hfg : f ≫ g = fg)
    (t₃ : IsOverComposite Θ q f g e₀₁ e₁₂ e₀₂) (t₁ : IsOverComposite Θ q fg h e₀₂ e₂₃ e₀₃)
    (t₀ : IsOverComposite Θ q g h e₁₂ e₂₃ e₁₃) : IsOverComposite Θ q f gh e₀₁ e₁₃ e₀₃ := by
  subst hgh hfg
  obtain ⟨⟨t₃, h₃⟩, ⟨t₁, h₁⟩, ⟨t₀, h₀⟩⟩ := And.intro t₃ (And.intro t₁ t₀)
  obtain ⟨τ, hτ, hτf⟩ := hq.exists_lift_faces (n := 2) 2 (by decide)
    (fun j _ => if j = 0 then t₀.simplex else if j = 1 then t₁.simplex else t₃.simplex)
    (Θ.app (op ⦋3⦌) (ComposableArrows.mk₃ f g h))
    (isCompatible_symm _ fun j k hj hk hjk => by
      fin_cases j <;> fin_cases k <;> simp at hj hk hjk <;> simp)
    (fun j hj => by
      fin_cases j <;> simp at hj <;>
        simp [h₀, h₁, h₃, δ_app_nerve (δ₀_mk₃ f g h), δ_app_nerve (δ₁_mk₃ f g h),
          δ_app_nerve (δ₃_mk₃ f g h)])
  have k₂ : X.δ 2 (X.δ 2 τ) = e₀₁.edge := by
    refine ((δ_comp_δ_apply (i := (2 : Fin 3)) (j := 2) le_rfl τ).symm.trans ?_)
    exact (congrArg (X.δ 2) (hτf 3 (by decide))).trans t₃.d₂
  have k₀ : X.δ 0 (X.δ 2 τ) = e₁₃.edge := by
    refine ((δ_comp_δ_apply (i := (0 : Fin 3)) (j := 1) (by decide) τ).trans ?_)
    exact (congrArg (X.δ 1) (hτf 0 (by decide))).trans t₀.d₁
  have k₁ : X.δ 1 (X.δ 2 τ) = e₀₃.edge := by
    refine ((δ_comp_δ_apply (i := (1 : Fin 3)) (j := 1) le_rfl τ).trans ?_)
    exact (congrArg (X.δ 1) (hτf 1 (by decide))).trans t₁.d₁
  refine ⟨Edge.CompStruct.mk (X.δ 2 τ) k₂ k₀ k₁, ?_⟩
  refine (δ_naturality_apply q _ τ).trans ?_
  rw [hτ]
  exact δ_app_nerve (δ₂_mk₃ f g h)

end Tetrahedron

end leftFibrations

section Square

/-- The segment of a point. -/
abbrev pointSegment : (Δ[1] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1] :=
  lift (const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) (𝟙 _)

/-- The triangle over a point. -/
abbrev pointTriangle : (Δ[2] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[2] :=
  lift (const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) (𝟙 _)

/-- Maps into a square over a point are determined by their two coordinates. -/
theorem pointSquare_hom_ext {T : SSet.{u}} {φ ψ : T ⟶ ((Δ[0] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]}
    (h₁ : φ ≫ fst _ _ ≫ snd _ _ = ψ ≫ fst _ _ ≫ snd _ _) (h₂ : φ ≫ snd _ _ = ψ ≫ snd _ _) :
    φ = ψ := by
  refine CartesianMonoidalCategory.hom_ext _ _
    (CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_) h₂
  simpa only [Category.assoc] using h₁

/-- The first side of the lower triangle of a square. -/
theorem δ_two_lowerTriangle :
    stdSimplex.δ 2 ≫ pointTriangle.{u} ≫ lowerTriangle Δ[0] = pointSegment ≫ ι₀ := by
  refine pointSquare_hom_ext ?_ ?_ <;>
    · refine SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun i => ?_)
      fin_cases i <;> rfl

/-- The second side of the lower triangle of a square. -/
theorem δ_zero_lowerTriangle :
    stdSimplex.δ 0 ≫ pointTriangle.{u} ≫ lowerTriangle Δ[0] = pointSegment ≫ ι₁ ▷ Δ[1] := by
  refine pointSquare_hom_ext ?_ ?_ <;>
    · refine SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun i => ?_)
      fin_cases i <;> rfl

/-- The first side of the upper triangle of a square. -/
theorem δ_two_upperTriangle :
    stdSimplex.δ 2 ≫ pointTriangle.{u} ≫ upperTriangle Δ[0] = pointSegment ≫ ι₀ ▷ Δ[1] := by
  refine pointSquare_hom_ext ?_ ?_ <;>
    · refine SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun i => ?_)
      fin_cases i <;> rfl

/-- The second side of the upper triangle of a square. -/
theorem δ_zero_upperTriangle :
    stdSimplex.δ 0 ≫ pointTriangle.{u} ≫ upperTriangle Δ[0] = pointSegment ≫ ι₁ := by
  refine pointSquare_hom_ext ?_ ?_ <;>
    · refine SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun i => ?_)
      fin_cases i <;> rfl

/-- The two triangles of a square have one diagonal. -/
theorem δ_one_upperTriangle :
    stdSimplex.δ 1 ≫ pointTriangle.{u} ≫ upperTriangle Δ[0] =
      stdSimplex.δ 1 ≫ pointTriangle ≫ lowerTriangle Δ[0] := by
  refine pointSquare_hom_ext ?_ ?_ <;>
    · refine SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun i => ?_)
      fin_cases i <;> rfl

end Square

namespace leftFibrations

variable (hq : leftFibrations q)
include hq

/-- Two edges over an invertible arrow with a common end are joined by an edge over the identity
in a triangle. -/
theorem exists_overComposite_id_of_end [Quasicategory B]
    (hinv : B.IsInvertibleEdge (Θ.app (op ⦋1⦌) (ComposableArrows.mk₁ g))) {y' : X _⦋0⦌}
    {e' : Edge y' z} (h' : IsOverArrow Θ q g e') (h₂ : IsOverArrow Θ q g e₂) :
    ∃ ν : Edge y' y, IsOverComposite Θ q (𝟙 b) g ν e₂ e' := by
  let H := snd (Δ[0] : SSet.{u}) _ ≫ yonedaEquiv.symm e'.edge
  let H' := snd (Δ[0] : SSet.{u}) _ ≫ yonedaEquiv.symm e₂.edge
  have hHq : H ≫ q = H' ≫ q := by
    simp only [H, H', Category.assoc, yonedaEquiv_symm_comp, show q.app _ e'.edge = _ from h',
      show q.app _ e₂.edge = _ from h₂]
  let w : (Δ[0] : SSet.{u}) ⟶ Limits.pullback q q := ι₁ ≫ Limits.pullback.lift H H' hHq
  have hqq : leftFibrations (Limits.pullback.fst q q ≫ q) :=
    leftHornInclusions.rlp.comp_mem _ _
      (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
        (IsPullback.of_hasPullback q q).flip hq) hq
  have := hqq.innerFibration
  have : Quasicategory (Limits.pullback q q) :=
    quasicategory_of_innerFibration (Limits.pullback.fst q q ≫ q)
  have hseg : pointSegment ≫ H = yonedaEquiv.symm e'.edge := by
    simp [H]
  have hseg' : pointSegment ≫ H' = yonedaEquiv.symm e₂.edge := by
    simp [H']
  have hone : ι₁ ≫ H = const z ∧ ι₁ ≫ H' = const z := by
    constructor <;>
      · simp only [H, H', ι₁_snd_assoc, const_comp]
        refine congrArg const ?_
        first
          | exact (InfinityCat.δ_zero_yonedaEquiv (yonedaEquiv.symm e'.edge)).symm.trans
              ((congrArg (X.δ 0) (Equiv.apply_symm_apply _ _)).trans e'.tgt_eq)
          | exact (InfinityCat.δ_zero_yonedaEquiv (yonedaEquiv.symm e₂.edge)).symm.trans
              ((congrArg (X.δ 0) (Equiv.apply_symm_apply _ _)).trans e₂.tgt_eq)
  obtain ⟨Φ, hΦ₁, hΦ⟩ := (hq.leftFibrations_ends).exists_lift_from_one
    (Limits.pullback.lift H H' hHq) (fun pt => (InfinityCat.isInvertibleEdge_iff_edge _).2
      (hqq.isInvertibleEdge_of_map (by
        change B.IsInvertibleEdge ((Limits.pullback.fst q q ≫ q).app _
          (yonedaEquiv (lift (const pt) (𝟙 Δ[1]) ≫ Limits.pullback.lift H H' hHq)))
        rw [← SSet.yonedaEquiv_comp, Category.assoc, Limits.pullback.lift_fst_assoc]
        simp only [H, Category.assoc, lift_snd_assoc, Category.id_comp, yonedaEquiv_symm_comp,
          Equiv.apply_symm_apply]
        exact (show q.app _ e'.edge = _ from h').symm ▸ hinv)))
    (ι₁ ≫ H ≫ VerticalPath.refl q) (by
      apply Limits.pullback.hom_ext
      · simp only [Category.assoc, Limits.pullback.lift_fst, VerticalPath.ends_fst,
          VerticalPath.refl_source, Category.comp_id]
      · simp only [Category.assoc, Limits.pullback.lift_snd, VerticalPath.ends_snd,
          VerticalPath.refl_target, Category.comp_id]
        rw [hone.1, hone.2])
  let Q := Φ ▷ Δ[1] ≫ VerticalPath.ev q
  have hQ₀ : ι₀ ≫ Q = H := by
    rw [← VerticalPath.comp_source, ← VerticalPath.ends_fst, reassoc_of% hΦ,
      Limits.pullback.lift_fst]
  have hQ₁ : ι₁ ≫ Q = H' := by
    rw [← VerticalPath.comp_target, ← VerticalPath.ends_snd, reassoc_of% hΦ,
      Limits.pullback.lift_snd]
  have hQz : ι₁ ▷ Δ[1] ≫ Q = fst _ _ ≫ const z := by
    simp only [Q, ← comp_whiskerRight_assoc, hΦ₁]
    simp only [comp_whiskerRight, Category.assoc, VerticalPath.refl,
      VerticalPath.whiskerRight_curry_ev, whiskerRight_fst]
    rw [whiskerRight_fst_assoc, hone.1]
  have hQq : Q ≫ q = fst _ _ ≫ snd _ _ ≫ yonedaEquiv.symm (q.app _ e'.edge) := by
    rw [Category.assoc, VerticalPath.ev_comp, whiskerRight_fst_assoc, ← VerticalPath.source_comp,
      ← VerticalPath.ends_fst, Category.assoc, reassoc_of% hΦ, Limits.pullback.lift_fst_assoc,
      Category.assoc, yonedaEquiv_symm_comp]
  let L := yonedaEquiv (pointTriangle ≫ lowerTriangle Δ[0] ≫ Q)
  let U := yonedaEquiv (pointTriangle ≫ upperTriangle Δ[0] ≫ Q)
  have hδ : ∀ (i : Fin 3) (φ : (Δ[2] : SSet.{u}) ⟶ ((Δ[0] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]),
      X.δ i (yonedaEquiv (φ ≫ Q)) = yonedaEquiv ((stdSimplex.δ i ≫ φ) ≫ Q) := fun i φ => by
    rw [Category.assoc, stdSimplex.yonedaEquiv_δ_comp]
  have L₂ : X.δ 2 L = e'.edge := by
    refine (hδ 2 (pointTriangle ≫ lowerTriangle Δ[0])).trans ?_
    rw [δ_two_lowerTriangle, Category.assoc, hQ₀, hseg, Equiv.apply_symm_apply]
  have L₀ : X.δ 0 L = (Edge.id z).edge := by
    refine (hδ 0 (pointTriangle ≫ lowerTriangle Δ[0])).trans ?_
    rw [δ_zero_lowerTriangle, Category.assoc, hQz, ← Category.assoc, comp_const, Edge.id_edge]
    exact congrArg (fun φ => X.map φ z) (Subsingleton.elim _ _)
  have U₀ : X.δ 0 U = e₂.edge := by
    refine (hδ 0 (pointTriangle ≫ upperTriangle Δ[0])).trans ?_
    rw [δ_zero_upperTriangle, Category.assoc, hQ₁, hseg', Equiv.apply_symm_apply]
  have U₁ : X.δ 1 U = X.δ 1 L := by
    refine (hδ 1 (pointTriangle ≫ upperTriangle Δ[0])).trans ?_
    rw [δ_one_upperTriangle]
    exact (hδ 1 (pointTriangle ≫ lowerTriangle Δ[0])).symm
  have hL : q.app _ L = Θ.app (op ⦋2⦌) (ComposableArrows.mk₂ g (𝟙 c)) := by
    rw [← yonedaEquiv_comp, Category.assoc, Category.assoc, hQq,
      show q.app _ e'.edge = _ from h', ← σ_app_nerve (Θ := Θ) (i := (1 : Fin 2))
        (σ₁_mk₁ g)]
    rfl
  have hU : q.app _ U = Θ.app (op ⦋2⦌) (ComposableArrows.mk₂ (𝟙 b) g) := by
    rw [← yonedaEquiv_comp, Category.assoc, Category.assoc, hQq,
      show q.app _ e'.edge = _ from h', ← σ_app_nerve (Θ := Θ) (i := (0 : Fin 2))
        (σ₀_mk₁ g)]
    rfl
  let D : Edge y' z := Edge.mk (X.δ 1 L)
    ((δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl L).symm.trans
      ((congrArg (X.δ 1) L₂).trans e'.src_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl L).trans
      ((congrArg (X.δ 0) L₀).trans (Edge.id z).tgt_eq))
  let ν : Edge y' y := Edge.mk (X.δ 2 U)
    ((δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl U).trans
      ((congrArg (X.δ 1) U₁).trans D.src_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) U).trans
      ((congrArg (X.δ 1) U₀).trans e₂.src_eq))
  have tU : IsOverComposite Θ q (𝟙 b) g ν e₂ D := ⟨Edge.CompStruct.mk U rfl U₀ U₁, hU⟩
  have tL : IsOverComposite Θ q g (𝟙 c) e' (Edge.id z) D := ⟨Edge.CompStruct.mk L L₂ L₀ rfl, hL⟩
  have h₀ : IsOverComposite Θ q (𝟙 b) g (Edge.id y') D e' :=
    hq.overComposite_face₂ (Category.comp_id g) (Category.id_comp g) h'.id_comp h'.comp_id tL
  exact ⟨ν, hq.overComposite_face₁ (Category.id_comp g) (Category.id_comp _) tU.first.id_comp h₀ tU⟩

/-- Edges into one vertex over an invertible arrow are joined over any factorisation. -/
theorem exists_overComposite_right [Quasicategory B]
    (hinv : B.IsInvertibleEdge (Θ.app (op ⦋1⦌) (ComposableArrows.mk₁ g))) {fg : a ⟶ c}
    (hfg : f ≫ g = fg) (h₂ : IsOverArrow Θ q g e₂) (h₃ : IsOverArrow Θ q fg e₃) :
    ∃ e : Edge x y, IsOverComposite Θ q f g e e₂ e₃ := by
  obtain ⟨l, hl, hlq⟩ := exists_lift_edge hq x (Θ.app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    ((δ_app_nerve (t := ComposableArrows.mk₀ a) (ComposableArrows.ext₀ rfl)).trans h₃.src.symm)
  let e₁' : Edge x (X.δ 0 l) := Edge.mk l hl rfl
  obtain ⟨e', t'⟩ := hq.exists_overComposite_left hfg (e₁ := e₁') hlq h₃
  obtain ⟨ν, tν⟩ := hq.exists_overComposite_id_of_end hinv t'.second h₂
  obtain ⟨e, te⟩ := hq.exists_overComposite_comp (e₁ := e₁') hlq tν.first
  exact ⟨e, hq.overComposite_face₁ (Category.id_comp g) (Category.comp_id f) te t' tν⟩

end leftFibrations

end SSet
