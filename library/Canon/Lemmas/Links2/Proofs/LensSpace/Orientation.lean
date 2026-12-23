/-
The lens space glued from two solid tori, and its orientation, in the two parts of the library.
-/
import Canon.Lemmas.Links2.Proofs.Skein.GluingEpimorphism
import Canon.Skein.LensSpace.Gluing

/-!
# Oriented lens spaces

Both parts of the library glue a lens space from two open solid tori by an integer matrix of determinant `-1`.
`Canon.LensSpace G` has the solid tori `Circle × ℂ`; `FurtherNotions.GluedLensSpace` has the solid tori
`(Circle × ℝ) × ℝ`, and its meridians run the other way around the core.  So the gluing with the
matrix `(a p; b q)` in the first is the gluing with the matrix `(a -p; -b q)` in the second.

## Main definitions

* `Published2.Links.LensSpace.diffeomorph`: the diffeomorphism of the two lens spaces that is the
  change of coordinates on either solid torus.

## Main results

* `Published2.Links.LensSpace.preserves_diffeomorph`: it preserves the orientations.
* `Published2.Links.LensSpace.preserves_diffeomorph_iff`: the orientation of one lens space is the
  orientation of the other, moved along the diffeomorphism.
-/

open Function Set Skein Skein.Lens FurtherNotions
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.LensSpace

open GluingEpimorphism

variable (G : Canon.LensGluing)

/-- The matrix with the meridians reversed has determinant `-1`. -/
theorem det_reversed : G.a * G.q - -G.b * -G.p = -1 := by linarith [G.det_eq]

/-- A point off the core of the solid torus, in the coordinates of the thickened torus around
the core. -/
theorem solidTorusDiffeomorph_eq_shell {x : Circle × ℂ} (hx : x.2 ≠ 0) :
    solidTorusDiffeomorph x =
      shell ((x.1, (Canon.LensGluing.phase x.2)⁻¹), Real.log ‖x.2‖) := by
  have h := shell_plane ((x.1, (Canon.LensGluing.phase x.2)⁻¹), Real.log ‖x.2‖)
  simp only [Real.exp_log (norm_pos_iff.2 hx), Circle.coe_inv_eq_conj, starRingEnd_self_apply] at h
  rw [mul_comm, Canon.LensGluing.phase_mul_norm] at h
  exact Prod.ext (Prod.ext rfl (congrArg Complex.re h).symm) (congrArg Complex.im h).symm

/-- The two parts of the library glue the thickened tori around the cores in the same way. -/
theorem solidTorusDiffeomorph_torusChange {x : Circle × ℂ} (hx : x.2 ≠ 0) :
    solidTorusDiffeomorph (G.torusChange x) =
      shell (torusFlip G.a (-G.p) (-G.b) G.q
        ((x.1, (Canon.LensGluing.phase x.2)⁻¹), Real.log ‖x.2‖)) := by
  have hp : Canon.LensGluing.phase (G.torusChange x).2 =
      x.1 ^ G.b * Canon.LensGluing.phase x.2 ^ G.q :=
    Canon.LensGluing.phase_ofReal_mul (inv_pos.2 (norm_pos_iff.2 hx)) _
  rw [solidTorusDiffeomorph_eq_shell (G.torusChange_snd_ne_zero hx), hp,
    Canon.LensGluing.norm_torusChange, Real.log_inv]
  refine congrArg shell (Prod.ext (Prod.ext ?_ ?_) rfl)
  · simp [Canon.LensGluing.torusChange, torusFlip, Torus.linMap]
  · simp [torusFlip, Torus.linMap, mul_comm]

/-- The two parts of the library identify the same points of the solid tori. -/
theorem proj_eq_proj_iff (x y : (Circle × ℂ) ⊕ (Circle × ℂ)) :
    Canon.LensSpace.proj G x = Canon.LensSpace.proj G y ↔
      GluedLensSpace.proj (det_reversed G) (x.map solidTorusDiffeomorph solidTorusDiffeomorph) =
        GluedLensSpace.proj (det_reversed G)
          (y.map solidTorusDiffeomorph solidTorusDiffeomorph) := by
  have h := GluedLensSpace.isTorusGluing (det_reversed G)
  have key : ∀ x y : Circle × ℂ, (x.2 ≠ 0 ∧ G.torusChange x = y) ↔
      GluedLensSpace.first (det_reversed G) (solidTorusDiffeomorph x) =
        GluedLensSpace.second (det_reversed G) (solidTorusDiffeomorph y) := fun x y => by
    rw [h.eq_iff]
    constructor
    · rintro ⟨hx, rfl⟩
      exact ⟨_, (solidTorusDiffeomorph_eq_shell hx).symm,
        (solidTorusDiffeomorph_torusChange G hx).symm⟩
    · rintro ⟨w, hw, hy⟩
      have hx : x.2 ≠ 0 := by
        intro h0
        have hr : solidTorusDiffeomorph x ∈ range shell := ⟨w, hw⟩
        rw [range_shell, solidTorusDiffeomorph_apply, h0] at hr
        exact hr rfl
      rw [solidTorusDiffeomorph_eq_shell hx] at hw
      rw [injective_shell hw, ← solidTorusDiffeomorph_torusChange G hx] at hy
      exact ⟨hx, solidTorusDiffeomorph.injective hy⟩
  rw [Canon.LensSpace.proj_eq_proj_iff]
  rcases x with x | x <;> rcases y with y | y
  · exact (h.injective₁.comp solidTorusDiffeomorph.injective).eq_iff.symm
  · exact key x y
  · exact (key y x).trans eq_comm
  · exact (h.injective₂.comp solidTorusDiffeomorph.injective).eq_iff.symm

/-- There is a diffeomorphism of the two lens spaces that is the change of coordinates on either
solid torus. -/
theorem exists_diffeomorph : ∃ Φ : Canon.LensSpace G
    ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), ((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)⟯ GluedLensSpace (det_reversed G),
      ∀ x, Φ (Canon.LensSpace.proj G x) = GluedLensSpace.proj (det_reversed G)
        (x.map solidTorusDiffeomorph solidTorusDiffeomorph) := by
  have hl := Manifold.isLocalDiffeomorph_chartedSpace
    (GluedLensSpace.isLocalHomeomorph_proj (det_reversed G))
    (GluedLensSpace.surjective_proj (det_reversed G))
    (GluedLensSpace.hasContMDiffTransitions_proj (det_reversed G))
  have e := solidTorusDiffeomorph.isLocalDiffeomorph.sum_map
    solidTorusDiffeomorph.isLocalDiffeomorph
  exact Canon.LensSpace.isLocalDiffeomorph_proj.exists_diffeomorph_comp_eq
    (fun x => (e x).comp _ _ (hl _)) Canon.LensSpace.surjective_proj
    ((GluedLensSpace.surjective_proj (det_reversed G)).comp
      (solidTorusDiffeomorph.surjective.sumMap solidTorusDiffeomorph.surjective))
    (proj_eq_proj_iff G)

/-- The diffeomorphism of the two lens spaces that is the change of coordinates on either solid
torus. -/
def diffeomorph : Canon.LensSpace G
    ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), ((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)⟯ GluedLensSpace (det_reversed G) :=
  (exists_diffeomorph G).choose

/-- The diffeomorphism on the first solid torus. -/
theorem diffeomorph_left (x : Circle × ℂ) : diffeomorph G (Canon.LensSpace.left G x) =
    GluedLensSpace.first (det_reversed G) (solidTorusDiffeomorph x) :=
  (exists_diffeomorph G).choose_spec (Sum.inl x)

/-- The diffeomorphism on the second solid torus. -/
theorem diffeomorph_right (x : Circle × ℂ) : diffeomorph G (Canon.LensSpace.right G x) =
    GluedLensSpace.second (det_reversed G) (solidTorusDiffeomorph x) :=
  (exists_diffeomorph G).choose_spec (Sum.inr x)

/-- The diffeomorphism preserves the orientations of the two parts of the library. -/
theorem preserves_diffeomorph :
    (Manifold.Orientation.ofOther (Canon.LensSpace.orientation G)).Preserves
      (GluedLensSpace.orientation (det_reversed G)) (diffeomorph G) := by
  have h := GluedLensSpace.isTorusGluing (det_reversed G)
  intro y
  obtain ⟨x | x, rfl⟩ := Canon.LensSpace.surjective_proj y
  · exact (preserves_solidTorusDiffeomorph x).of_semiconj
      ((Manifold.Orientation.preserves_ofOther_iff _ _ _).2
        Canon.LensSpace.isOrientationPreserving_left x) (h.preserves₁ _) (diffeomorph_left G)
      (solidTorusDiffeomorph.contMDiff.mdifferentiableAt (by simp))
      (Canon.LensSpace.contMDiff_left.mdifferentiableAt (by simp))
      (h.contMDiff₁.mdifferentiableAt (by simp))
      ((diffeomorph G).contMDiff.mdifferentiableAt (by simp))
  · exact (preserves_solidTorusDiffeomorph x).of_semiconj
      ((Manifold.Orientation.preserves_ofOther_iff _ _ _).2
        Canon.LensSpace.isOrientationPreserving_right x) (h.preserves₂ _) (diffeomorph_right G)
      (solidTorusDiffeomorph.contMDiff.mdifferentiableAt (by simp))
      (Canon.LensSpace.contMDiff_right.mdifferentiableAt (by simp))
      (h.contMDiff₂.mdifferentiableAt (by simp))
      ((diffeomorph G).contMDiff.mdifferentiableAt (by simp))

/-- **The orientations of a lens space agree.**  An orientation of the lens space glued from the
solid tori `(Circle × ℝ) × ℝ` is `FurtherNotions.GluedLensSpace.orientation` exactly when the change of
coordinates from the lens space glued from the solid tori `Circle × ℂ`, with its orientation
`Canon.LensSpace.orientation`, preserves orientation. -/
theorem preserves_diffeomorph_iff {o : Manifold.Orientation (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
    (GluedLensSpace (det_reversed G))} :
    (Manifold.Orientation.ofOther (Canon.LensSpace.orientation G)).Preserves o (diffeomorph G) ↔
      o = GluedLensSpace.orientation (det_reversed G) :=
  ⟨fun h => Manifold.Orientation.eq_of_preserves_of_surjective (diffeomorph G).surjective h
    (preserves_diffeomorph G), fun h => h ▸ preserves_diffeomorph G⟩

end Published2.Links.LensSpace
