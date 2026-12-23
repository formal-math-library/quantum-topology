/-
Two solid tori glued by an integer matrix form a lens space.
-/
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.Manifold3.LensSpace.Chirality
import Canon.Lemmas.Manifold3.LensSpace.Oriented
import Canon.Lemmas.Manifold3.LensSpace.SmoothModel
import Canon.Lemmas.FurtherNotions.LensSkein.LensQuotient
import Canon.Lemmas.Skein.LensSpace.Swap
import Canon.Manifold3.OrientedLensSpace

/-!
# The union of two solid tori is a lens space

An oriented 3-manifold that is the union of two open solid tori glued by an integer matrix
`(a p; b q)` of determinant `-1`, `p ≥ 1`, is the oriented lens space `L(p, q)`, the quotient of the
sphere by the rotation `(z, w) ↦ (ζ z, ζ ^ q w)`, `ζ = exp (2πi/p)`: the quotient is such a union,
and two such unions are diffeomorphic.

## Main results

* `FurtherNotions.IsTorusGluing.exists_diffeomorph`: two unions of solid tori glued by one matrix.
* `FurtherNotions.IsTorusGluing.isOrientedLensSpace`: the union is the lens space.
-/

open Set Function Skein Skein.Lens Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

attribute [local instance] Quaternion.fact_finrank_euclideanSpace_four
attribute [local instance] finrank_real_complexPlane_eq_three_add_one

/-- The half turn of the solid torus which reverses the core and the meridians. -/
def turn (x : (Circle × ℝ) × ℝ) : (Circle × ℝ) × ℝ :=
  Prod.map (Prod.map Inv.inv id) Neg.neg x

/-- The half turn is an involution. -/
theorem involutive_turn : Involutive turn := fun x => by simp [turn, Prod.map]

/-- The half turn is smooth. -/
theorem contMDiff_turn :
    ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ turn :=
  ((contMDiff_inv (𝓡 1) ∞).prodMap contMDiff_id).prodMap contDiff_neg.contMDiff

/-- The half turn preserves orientation: it reverses the circle and one coordinate of the plane. -/
theorem preserves_turn : (thickenedOrientation annulusOrientation).Preserves
    (thickenedOrientation annulusOrientation) turn := by
  have h1 : Manifold3.realLine.Preserves (-Manifold3.realLine) (Neg.neg : ℝ → ℝ) := fun t =>
    Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg (hasDerivAt_neg t)
      (by norm_num) _
  have hd := (contMDiff_inv (𝓡 1) ∞ (G := Circle)).mdifferentiable (by simp)
  have h0 : annulusOrientation.Preserves (-annulusOrientation) (Prod.map Inv.inv id) := by
    have h2 := Manifold.Orientation.Preserves.prodMap Surface.reverses_circleOrientation_inv
      (Manifold.Orientation.Preserves.id Manifold3.realLine) hd mdifferentiable_id
    rwa [Manifold.Orientation.neg_prod] at h2
  have h2 := Manifold.Orientation.Preserves.prodMap h0 h1 (hd.prodMap mdifferentiable_id)
    differentiable_neg.mdifferentiable
  rwa [Manifold.Orientation.neg_prod_neg] at h2

/-- The half turn on the thickened torus around the core. -/
theorem turn_shell (w : (Circle × Circle) × ℝ) :
    turn (shell w) = shell (Prod.map (Prod.map Inv.inv Inv.inv) id w) := by
  simp [turn, shell]

/-- The half turn fixes the core as a set. -/
theorem image_turn_core : turn '' {x | x.1.2 = 0 ∧ x.2 = 0} = {x | x.1.2 = 0 ∧ x.2 = 0} := by
  rw [involutive_turn.image_eq_preimage_symm]
  ext x
  simp [turn]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- The quotient of the sphere is the union of two solid tori. -/
theorem isTorusGluing_tubeChart {p : ℕ} {a b q : ℤ}
    {π : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} (h : IsCover p q o π) (hp : p ≠ 0)
    (hdet : a * q - b * p = -1) :
    IsTorusGluing o (tubeChart p (-a) (π ∘ swap) ∘ turn) (tubeChart p q π) a b p q where
  det := hdet
  contMDiff₁ := ((h.comp_swap hdet).contMDiff_tubeChart hp).comp contMDiff_turn
  injective₁ := ((h.comp_swap hdet).injective_tubeChart hp).comp involutive_turn.injective
  preserves₁ x := ((h.comp_swap hdet).preserves_tubeChart hp _).comp (preserves_turn x)
    (((h.comp_swap hdet).contMDiff_tubeChart hp).mdifferentiableAt (by simp))
    (contMDiff_turn.mdifferentiableAt (by simp))
  contMDiff₂ := h.contMDiff_tubeChart hp
  injective₂ := h.injective_tubeChart hp
  preserves₂ := h.preserves_tubeChart hp
  glue w := by
    rw [comp_apply, turn_shell]
    refine (h.torusChart_swap hp hdet _).trans (congrArg (torusChart p q π) ?_)
    simp [gluing, torusFlip, Torus.linMap]
  range₁ := by
    have e : {x : (Circle × ℝ) × ℝ | x.1.2 = 0 ∧ x.2 = 0} = {x | (x.1.2, x.2) = (0, 0)} := by
      ext x
      simp
    rw [involutive_turn.surjective.range_comp, (h.comp_swap hdet).range_tubeChart hp,
      coreB_comp_swap, e, h.image_tubeChart_core hp]
  range₂ := by
    have e : {x : (Circle × ℝ) × ℝ | x.1.2 = 0 ∧ x.2 = 0} = {x | (x.1.2, x.2) = (0, 0)} := by
      ext x
      simp
    rw [image_comp, image_turn_core, e, (h.comp_swap hdet).image_tubeChart_core hp,
      coreA_comp_swap, h.range_tubeChart hp]

namespace IsTorusGluing

variable {i₁ i₂ : (Circle × ℝ) × ℝ → M} {a b p q : ℤ}

/-- The two solid tori cover the manifold. -/
theorem surjective_sumElim (h : IsTorusGluing o i₁ i₂ a b p q) : Surjective (Sum.elim i₁ i₂) :=
  fun x => by
    by_cases hx : x ∈ range i₁
    · obtain ⟨y, rfl⟩ := hx
      exact ⟨Sum.inl y, rfl⟩
    · rw [h.range₁, notMem_compl_iff] at hx
      obtain ⟨y, -, rfl⟩ := hx
      exact ⟨Sum.inr y, rfl⟩

/-- The map of the two solid tori to the manifold is a local diffeomorphism. -/
theorem isLocalDiffeomorph_sumElim [FiniteDimensional ℝ E] (h : IsTorusGluing o i₁ i₂ a b p q) :
    IsLocalDiffeomorph (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) I ∞ (Sum.elim i₁ i₂) :=
  isLocalDiffeomorph_sum_iff.2 ⟨h.preserves₁.isLocalDiffeomorph h.contMDiff₁,
    h.preserves₂.isLocalDiffeomorph h.contMDiff₂⟩

/-- **Uniqueness.**  Two unions of solid tori glued by the same matrix are diffeomorphic, with
orientations and solid tori. -/
theorem exists_diffeomorph [FiniteDimensional ℝ E] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'} {j₁ j₂ : (Circle × ℝ) × ℝ → M'}
    (h : IsTorusGluing o i₁ i₂ a b p q) (h' : IsTorusGluing o' j₁ j₂ a b p q) :
    ∃ Φ : M ≃ₘ^∞⟮I, I'⟯ M', o.Preserves o' Φ ∧ Φ ∘ i₁ = j₁ ∧ Φ ∘ i₂ = j₂ := by
  obtain ⟨Φ, hΦ⟩ := h.isLocalDiffeomorph_sumElim.exists_diffeomorph_comp_eq
    h'.isLocalDiffeomorph_sumElim h.surjective_sumElim h'.surjective_sumElim (by
      rintro (x | x) (y | y)
      · exact h.injective₁.eq_iff.trans h'.injective₁.eq_iff.symm
      · exact h.eq_iff.trans h'.eq_iff.symm
      · exact eq_comm.trans ((h.eq_iff.trans h'.eq_iff.symm).trans eq_comm)
      · exact h.injective₂.eq_iff.trans h'.injective₂.eq_iff.symm)
  refine ⟨Φ, fun x => ?_, funext fun x => hΦ (Sum.inl x), funext fun x => hΦ (Sum.inr x)⟩
  obtain ⟨y, rfl⟩ := h.surjective_sumElim x
  have h1 := (Manifold.Orientation.preserves_sum_iff _ _ o (Sum.elim i₁ i₂)).2
    ⟨h.preserves₁, h.preserves₂⟩ y
  have h2 := (Manifold.Orientation.preserves_sum_iff _ _ o' (Sum.elim j₁ j₂)).2
    ⟨h'.preserves₁, h'.preserves₂⟩ y
  rw [← show Φ ∘ Sum.elim i₁ i₂ = Sum.elim j₁ j₂ from funext hΦ] at h2
  exact Manifold.Orientation.PreservesAt.of_comp_right h1 h2
    (Φ.contMDiff.mdifferentiableAt (by simp))
    (h.isLocalDiffeomorph_sumElim.contMDiff.mdifferentiableAt (by simp))

end IsTorusGluing

/-- A projection of the sphere onto a lens space, read in real coordinates. -/
theorem isCover_of_isLensSpaceProjection {p : ℕ} {q : ℤ}
    {π : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M} (h : IsLensSpaceProjection I p q π)
    (ho : (Manifold.sphereOrientation 3).Preserves o (π ∘ coordSphere.symm)) :
    IsCover p q o (π ∘ coordSphere.symm) where
  contMDiff := h.1.contMDiff.comp coordSphere.symm.contMDiff
  surjective := h.2.1.comp coordSphere.symm.surjective
  preserves := ho
  eq_iff x y := by
    exact h.eq_iff_exists_zpow (coordSphere.symm x) (coordSphere.symm y)

/-- **The union is the lens space.**  A union of two solid tori glued by the matrix `(a p; b q)`,
`p ≥ 1`, is the oriented lens space `L(p, q)`. -/
theorem IsTorusGluing.isOrientedLensSpace {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    {i₁ i₂ : (Circle × ℝ) × ℝ → M} {a b q : ℤ} {p : ℕ} (h : IsTorusGluing o i₁ i₂ a b p q)
    (hp : 0 < p) : IsOrientedLensSpace p q o := by
  obtain ⟨cs, hM, hloc⟩ := LensSpace.exists_chartedSpace_isManifold_smooth p hp q
    ⟨b, -a, by linarith [h.det]⟩
  have hπ : @IsLensSpaceProjection _ _ _ _ _ (𝓡 3) (LensSpace p q) _ cs hM p q
      (LensSpace.mk p q) := ⟨hloc, Quotient.mk_surjective, fun _ _ => Iff.rfl⟩
  obtain ⟨o', ho'⟩ := hπ.exists_orientation
  have hc := isCover_of_isLensSpaceProjection hπ ho'
  obtain ⟨Φ, hΦ, -⟩ := (isTorusGluing_tubeChart hc hp.ne' h.det).exists_diffeomorph h
  refine ⟨hp, Φ ∘ LensSpace.mk p q ∘ coordSphere.symm, ?_, fun x => (hΦ _).comp (ho' x)
    (Φ.contMDiff.mdifferentiableAt (by simp)) (hc.contMDiff.mdifferentiableAt (by simp))⟩
  have e : (Φ ∘ LensSpace.mk p q ∘ coordSphere.symm) ∘ complexCoordinates = Φ ∘ LensSpace.mk p q :=
    funext fun x => congrArg (Φ ∘ LensSpace.mk p q)
      ((congrArg coordSphere.symm (Subtype.ext rfl)).trans (coordSphere.toEquiv.symm_apply_apply x))
  rw [e]
  exact hπ.comp_diffeomorph Φ

end FurtherNotions
