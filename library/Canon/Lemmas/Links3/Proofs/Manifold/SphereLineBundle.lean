import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.Manifold3.EightResolution.Blowup
import Canon.Published3.Manifold.SphereLineBundle

/-!
# The line bundle of degree `-2` on the Riemann sphere

`Manifold3.EightResolution.Ruled` is glued from two complex planes, as the official total space
`Published3.SphereLineBundle (-2)` of `O(-2)` is.  It is a real four-manifold with charts in the
half-space, whose points in the second plane have the coordinate of the fibre first.

## Main results

* `Published3.Links.SphereLineBundle.exists_diffeomorph`: the two manifolds are diffeomorphic, by a
  map that is the identity in the complex coordinates.
-/

open Manifold3.EightResolution
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.SphereLineBundle

open Published3.SphereLineBundle

/-- The total space of a line bundle is a smooth real manifold. -/
theorem isManifold_real (k : ℤ) :
    IsManifold 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ∞ (SphereLineBundle k) := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  have h := (contDiffGroupoid ω 𝓘(ℂ, EuclideanSpace ℂ (Fin 2))).compatible he he'
  exact (ContDiffOn.restrict_scalars ℝ (mem_groupoid_of_pregroupoid.1 h).1).of_le le_top

/-- The complex coordinates of a vector, in the order given by a truth value. -/
def pair (i : Bool) : EuclideanSpace ℂ (Fin 2) ≃L[ℝ] ℂ × ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => if i then (p 1, p 0) else (p 0, p 1)
      invFun := fun q => if i then !₂[q.2, q.1] else !₂[q.1, q.2]
      map_add' := fun p q => by cases i <;> simp
      map_smul' := fun c p => by cases i <;> simp
      left_inv := fun p => by ext j; cases i <;> fin_cases j <;> simp
      right_inv := fun q => by cases i <;> simp }

/-- The two planes of the real manifold. -/
def plane (i : Bool) : ℂ × ℂ → Ruled :=
  if i then Ruled.inr else Ruled.inl

/-- The map between the two total spaces that is the identity in the complex coordinates. -/
def toRuled : SphereLineBundle (-2) → Ruled :=
  Quotient.lift (fun a => plane a.1 (pair a.1 a.2)) (by
    rintro ⟨i, p⟩ ⟨j, q⟩ (h | ⟨hij, h0, rfl : q = coordChange (-2) p⟩)
    · rw [h]
    · have hp : p 0 ≠ 0 := h0
      cases i <;> cases j
      · exact absurd rfl hij
      · exact Ruled.inl_eq_inr_iff.2 ⟨hp, by
          simp [pair, coordChange, blowup]⟩
      · refine (Ruled.inl_eq_inr_iff.2 ⟨inv_ne_zero hp, ?_⟩).symm
        simp [pair, coordChange, blowup, hp]
      · exact absurd rfl hij)

/-- The map in the complex coordinates. -/
theorem toRuled_ofCoord (i : Bool) (p : EuclideanSpace ℂ (Fin 2)) :
    toRuled (ofCoord (-2) i p) = plane i (pair i p) :=
  rfl

/-- The planes of the real manifold are local diffeomorphisms. -/
theorem isLocalDiffeomorph_plane (i : Bool) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (plane i) := fun q => by
  have h := Plane.diffeomorph.symm.isLocalDiffeomorph q
  cases i
  · exact h.comp _ _ (Manifold.OpenGluing.isLocalDiffeomorphAt_inl isSmooth_ruledGluing _)
  · exact h.comp _ _ (Manifold.OpenGluing.isLocalDiffeomorphAt_inr isSmooth_ruledGluing _)

/-- The map is a local diffeomorphism. -/
theorem isLocalDiffeomorph_toRuled :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) (𝓡∂ 4) ∞ toRuled := fun x => by
  obtain ⟨⟨i, p⟩, rfl⟩ := Quotient.exists_rep x
  have := isManifold_real (-2)
  have hi : coord (-2) i ∈ IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ∞
      (SphereLineBundle (-2)) := IsManifold.subset_maximalAtlas (Set.mem_range_self i)
  exact Manifold.isLocalDiffeomorphAt_of_comp_right (j := ofCoord (-2) i)
    (Manifold.isLocalDiffeomorphAt_chart_symm hi (Set.mem_univ p))
    (((pair i).toDiffeomorph.isLocalDiffeomorph p).comp _ _ (isLocalDiffeomorph_plane i _))

/-- Points of different planes with the same image are the same point. -/
theorem ofCoord_eq_of_inl_eq_inr {p q : EuclideanSpace ℂ (Fin 2)}
    (h : Ruled.inl (pair false p) = Ruled.inr (pair true q)) :
    ofCoord (-2) false p = ofCoord (-2) true q := by
  obtain ⟨h0, h⟩ := Ruled.inl_eq_inr_iff.1 h
  refine (ofCoord_eq_iff (-2)).2 (.inr ⟨by simp, h0, (pair true).injective (h.symm.trans ?_)⟩)
  simp [pair, coordChange, blowup]

/-- The map is a bijection. -/
theorem bijective_toRuled : Function.Bijective toRuled := by
  constructor
  · intro x y h
    obtain ⟨⟨i, p⟩, rfl⟩ := Quotient.exists_rep x
    obtain ⟨⟨j, q⟩, rfl⟩ := Quotient.exists_rep y
    cases i <;> cases j
    · exact congrArg (ofCoord (-2) false)
        ((pair false).injective (Ruled.isOpenEmbedding_inl.injective h))
    · exact ofCoord_eq_of_inl_eq_inr h
    · exact (ofCoord_eq_of_inl_eq_inr h.symm).symm
    · exact congrArg (ofCoord (-2) true)
        ((pair true).injective (Ruled.isOpenEmbedding_inr.injective h))
  · intro y
    obtain ⟨p, rfl | rfl⟩ := Ruled.exists_eq_inl_or_inr y
    · exact ⟨ofCoord (-2) false ((pair false).symm p),
        congrArg Ruled.inl ((pair false).apply_symm_apply p)⟩
    · exact ⟨ofCoord (-2) true ((pair true).symm p),
        congrArg Ruled.inr ((pair true).apply_symm_apply p)⟩

/-- **The total space of `O(-2)`** over the Riemann sphere is the official one: the map that is the
identity in the complex coordinates of both planes is a diffeomorphism. -/
theorem exists_diffeomorph :
    ∃ f : SphereLineBundle (-2) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℂ (Fin 2)), 𝓡∂ 4⟯ Ruled,
      ∀ p, f (ofCoord (-2) false p) = Ruled.inl (p 0, p 1) ∧
        f (ofCoord (-2) true p) = Ruled.inr (p 1, p 0) :=
  ⟨isLocalDiffeomorph_toRuled.diffeomorphOfBijective bijective_toRuled, fun _ => ⟨rfl, rfl⟩⟩

end Published3.Links.SphereLineBundle
