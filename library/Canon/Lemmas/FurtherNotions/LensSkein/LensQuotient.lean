/-
Two solid tori glued to a closed three-manifold, as a quotient of their disjoint union.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphFibres
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.FurtherNotions.LensSkein.LensGluing
import Canon.Lemmas.FurtherNotions.LensSkein.QuotGluing

/-!
# The quotient of two solid tori

The quotient of the disjoint union of two open solid tori by the relation that relates the point
`shell w` of the first to the point `shell (torusFlip a b c d w)` of the second, for an integer
matrix `(a b; c d)` of determinant `-1`, is the glued space of `FurtherNotions.torusGluing`.  Its
properties follow.

## Main results

* `FurtherNotions.isLocalHomeomorph_torusQuot`, `FurtherNotions.hasContMDiffTransitions_torusQuot`: the
  quotient is a manifold.
* `FurtherNotions.t2Space_torusQuot`, `FurtherNotions.compactSpace_torusQuot`: it is closed.
* `FurtherNotions.existsUnique_isTorusGluing_of_fibres`: its orientation and the two solid tori.
-/

open Set Function Topology Skein Skein.Lens
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

/-- An orientation preserving diffeomorphism carries a union of two solid tori to a union of two
solid tori with the same gluing matrix. -/
theorem IsTorusGluing.comp_diffeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] {o : Manifold.Orientation I M}
    {o' : Manifold.Orientation I' M'} {i₁ i₂ : (Circle × ℝ) × ℝ → M} {a b p q : ℤ}
    (h : IsTorusGluing o i₁ i₂ a b p q) (Φ : M ≃ₘ^∞⟮I, I'⟯ M') (hΦ : o.Preserves o' Φ) :
    IsTorusGluing o' (Φ ∘ i₁) (Φ ∘ i₂) a b p q where
  det := h.det
  contMDiff₁ := Φ.contMDiff.comp h.contMDiff₁
  injective₁ := Φ.injective.comp h.injective₁
  preserves₁ x := (hΦ _).comp (h.preserves₁ x) (Φ.contMDiff.mdifferentiableAt (by simp))
    (h.contMDiff₁.mdifferentiableAt (by simp))
  contMDiff₂ := Φ.contMDiff.comp h.contMDiff₂
  injective₂ := Φ.injective.comp h.injective₂
  preserves₂ x := (hΦ _).comp (h.preserves₂ x) (Φ.contMDiff.mdifferentiableAt (by simp))
    (h.contMDiff₂.mdifferentiableAt (by simp))
  glue w := congrArg Φ (h.glue w)
  range₁ := by
    rw [range_comp, h.range₁, image_compl_eq (f := Φ) ⟨Φ.injective, Φ.surjective⟩, image_comp]
  range₂ := by
    rw [range_comp, h.range₂, image_compl_eq (f := Φ) ⟨Φ.injective, Φ.surjective⟩, image_comp]

variable {a b p q : ℤ} (h : a * q - b * p = -1)
  {r : (Circle × ℝ) × ℝ ⊕ (Circle × ℝ) × ℝ → (Circle × ℝ) × ℝ ⊕ (Circle × ℝ) × ℝ → Prop}

/-- The relation of the gluing of two solid tori. -/
theorem rel_iff_torusGluing
    (hr : ∀ x y, r x y ↔ ∃ w, x = Sum.inl (shell w) ∧ y = Sum.inr (shell (torusFlip a p b q w)))
    (x y : (Circle × ℝ) × ℝ ⊕ (Circle × ℝ) × ℝ) :
    r x y ↔ ∃ u ∈ (torusGluing h).U, x = Sum.inl u ∧ y = Sum.inr ((torusGluing h).σ u) := by
  rw [hr]
  constructor
  · rintro ⟨w, rfl, rfl⟩
    exact ⟨_, mem_range_self w, rfl, by rw [torusGluing_σ]⟩
  · rintro ⟨_, ⟨w, rfl⟩, rfl, rfl⟩
    exact ⟨w, rfl, by rw [torusGluing_σ]⟩

include h

/-- The quotient map is a local homeomorphism. -/
theorem isLocalHomeomorph_torusQuot
    (hr : ∀ x y, r x y ↔ ∃ w, x = Sum.inl (shell w) ∧ y = Sum.inr (shell (torusFlip a p b q w))) :
    IsLocalHomeomorph (Quot.mk r) :=
  isLocalHomeomorph_quotMk (torusGluing h) (rel_iff_torusGluing h hr)

/-- The identifications made by the quotient map are smooth. -/
theorem hasContMDiffTransitions_torusQuot
    (hr : ∀ x y, r x y ↔ ∃ w, x = Sum.inl (shell w) ∧ y = Sum.inr (shell (torusFlip a p b q w))) :
    Manifold.HasContMDiffTransitions (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ (Quot.mk r) :=
  hasContMDiffTransitions_quotMk (rel_iff_torusGluing h hr) (isSmooth_torusGluing h)

/-- The quotient is Hausdorff. -/
theorem t2Space_torusQuot
    (hr : ∀ x y, r x y ↔ ∃ w, x = Sum.inl (shell w) ∧ y = Sum.inr (shell (torusFlip a p b q w))) :
    T2Space (Quot r) :=
  have := t2Space_torusGluing h
  (quotHomeomorph (torusGluing h) (rel_iff_torusGluing h hr)).symm.t2Space

/-- The quotient is compact. -/
theorem compactSpace_torusQuot
    (hr : ∀ x y, r x y ↔ ∃ w, x = Sum.inl (shell w) ∧ y = Sum.inr (shell (torusFlip a p b q w))) :
    CompactSpace (Quot r) :=
  have := compactSpace_torusGluing h
  (quotHomeomorph (torusGluing h) (rel_iff_torusGluing h hr)).symm.compactSpace

/-- **The orientation of the glued manifold.**  Let a surjective local diffeomorphism `π` of the
disjoint union of two open solid tori onto a manifold identify the points that the gluing by the
matrix `(a p; b q)` identifies.  Then the manifold has exactly one orientation for which it is the
union of the two solid tori. -/
theorem existsUnique_isTorusGluing_of_fibres {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (ModelProd (ModelProd (EuclideanSpace ℝ (Fin 1)) ℝ) ℝ) Y]
    [IsManifold (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ Y]
    {π : (Circle × ℝ) × ℝ ⊕ (Circle × ℝ) × ℝ → Y}
    (hπ : IsLocalDiffeomorph (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ π) (hsurj : Surjective π)
    (hfib : ∀ x y, π x = π y ↔ (torusGluing h).proj x = (torusGluing h).proj y) :
    ∃! o : Manifold.Orientation (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) Y,
      IsTorusGluing o (π ∘ Sum.inl) (π ∘ Sum.inr) a b p q := by
  obtain ⟨Φ, hΦ⟩ := (Manifold.OpenGluing.isLocalDiffeomorph_proj
    (isSmooth_torusGluing h)).exists_diffeomorph_comp_eq hπ (torusGluing h).surjective_proj hsurj
    fun x y => (hfib x y).symm
  obtain ⟨o, ⟨ho₁, ho₂⟩, -⟩ := existsUnique_orientation_torusGluing h
  obtain ⟨o', ho', -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph (by simp) o Φ
  have key := (isTorusGluing_torusGluing h ho₁ ho₂).comp_diffeomorph Φ ho'
  rw [show Φ ∘ (torusGluing h).inl = π ∘ Sum.inl from funext fun x => hΦ (Sum.inl x),
    show Φ ∘ (torusGluing h).inr = π ∘ Sum.inr from funext fun x => hΦ (Sum.inr x)] at key
  exact ⟨o', key, fun o'' ho'' => Manifold.Orientation.eq_of_preserves_of_surjective hsurj
    ((Manifold.Orientation.preserves_sum_iff _ _ _ _).2 ⟨ho''.preserves₁, ho''.preserves₂⟩)
    ((Manifold.Orientation.preserves_sum_iff _ _ _ _).2 ⟨key.preserves₁, key.preserves₂⟩)⟩

end FurtherNotions
