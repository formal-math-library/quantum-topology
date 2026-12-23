/-
The orientation of a lens space in the two parts of the library.
-/
import Canon.Lemmas.Links2.Proofs.Skein.GluingEpimorphism
import Canon.Skein.LensSpace.Gluing

/-!
# The orientation of a lens space

A lens space is glued from two oriented solid tori by an integer matrix `(a p; b q)` of determinant
`-1`.  `Canon.LensSpace G` and `FurtherNotions.GluedLensSpace h` read the angle around the core of a
solid torus in opposite directions.  So the oriented lens space of the matrix `(a p; b q)` in the
first sense is the oriented lens space of the matrix `(a -p; -b q)` in the second.

## Main definitions

* `Published2.Links.LensSpaceOrientation.diffeomorph`: the identification of the two lens spaces.

## Main results

* `Published2.Links.LensSpaceOrientation.preserves_orientation`: it carries
  `Canon.LensSpace.orientation` to `FurtherNotions.GluedLensSpace.orientation`.
-/

open Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.LensSpaceOrientation

open FurtherNotions Skein GluingEpimorphism

variable (G : Canon.LensGluing)

/-- The determinant of the matrix `(a -p; -b q)` of a gluing. -/
theorem det_reflected : G.a * G.q - -G.b * -G.p = -1 := by rw [neg_mul_neg, G.det_eq]

/-- The thickened torus around the core of a solid torus, as a subset of `Circle × ℂ`. -/
def shell (w : (Circle × Circle) × ℝ) : Circle × ℂ := solidTorusDiffeomorph.symm (Lens.shell w)

theorem shell_apply (w : (Circle × Circle) × ℝ) :
    shell w = (w.1.1, (Real.exp w.2 : ℂ) * ((w.1.2⁻¹ : Circle) : ℂ)) := by
  rw [Circle.coe_inv_eq_conj, ← Lens.shell_plane]
  rfl

theorem shell_snd_ne_zero (w : (Circle × Circle) × ℝ) : (shell w).2 ≠ 0 := by
  rw [shell_apply]
  exact mul_ne_zero (by exact_mod_cast (Real.exp_pos _).ne') (Circle.coe_ne_zero _)

/-- The gluing of the two solid tori on the thickened torus around a core. -/
theorem torusChange_shell (w : (Circle × Circle) × ℝ) :
    G.torusChange (shell w) = shell (torusFlipDiffeomorph (det_reflected G) w) := by
  have hn : ‖(shell w).2‖ = Real.exp w.2 := by
    rw [shell_apply, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      Real.abs_exp]
  have hp : Canon.LensGluing.phase (shell w).2 = w.1.2⁻¹ := by
    rw [shell_apply]
    exact Canon.LensGluing.phase_ofReal_mul (Real.exp_pos _) _
  have e : torusFlipDiffeomorph (det_reflected G) w = ((w.1.1 ^ G.a * w.1.2 ^ (-G.p),
      w.1.1 ^ (-G.b) * w.1.2 ^ G.q), -w.2) := rfl
  rw [Canon.LensGluing.torusChange, hn, hp, e, shell_apply, shell_apply]
  simp only [mul_inv, zpow_neg, inv_inv, inv_zpow, Real.exp_neg]

/-- The two solid tori in the coordinates `(Circle × ℝ) × ℝ`. -/
def toriDiffeomorph : ((Circle × ℂ) ⊕ (Circle × ℂ))
    ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), ((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)⟯
      ((Circle × ℝ) × ℝ ⊕ (Circle × ℝ) × ℝ) where
  toEquiv := Equiv.sumCongr solidTorusDiffeomorph.toEquiv solidTorusDiffeomorph.toEquiv
  contMDiff_toFun := (ContMDiff.inl.comp solidTorusDiffeomorph.contMDiff).sumElim
    (ContMDiff.inr.comp solidTorusDiffeomorph.contMDiff)
  contMDiff_invFun := (ContMDiff.inl.comp solidTorusDiffeomorph.symm.contMDiff).sumElim
    (ContMDiff.inr.comp solidTorusDiffeomorph.symm.contMDiff)

/-- The two gluing relations agree in the coordinates of the two solid tori. -/
theorem glue_iff (u v : (Circle × ℂ) ⊕ (Circle × ℂ)) :
    G.Glue u v ↔ ∃ w, toriDiffeomorph u = Sum.inl (Lens.shell w) ∧
      toriDiffeomorph v = Sum.inr (Lens.shell (torusFlipDiffeomorph (det_reflected G) w)) := by
  have hs : ∀ w, solidTorusDiffeomorph (shell w) = Lens.shell w :=
    fun w => solidTorusDiffeomorph.apply_symm_apply _
  constructor
  · rintro ⟨x, hx, rfl, rfl⟩
    obtain ⟨w, hw⟩ : solidTorusDiffeomorph x ∈ Set.range Lens.shell := by
      rw [Lens.range_shell]
      exact fun h => hx (Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    obtain rfl : shell w = x := solidTorusDiffeomorph.injective ((hs w).trans hw)
    exact ⟨w, congrArg Sum.inl (hs w), by rw [torusChange_shell]; exact congrArg Sum.inr (hs _)⟩
  · rintro ⟨w, hu, hv⟩
    exact ⟨shell w, shell_snd_ne_zero w,
      toriDiffeomorph.injective (hu.trans (congrArg Sum.inl (hs w).symm)),
      toriDiffeomorph.injective (hv.trans (by
        rw [torusChange_shell]; exact congrArg Sum.inr (hs _).symm))⟩

/-- The lens space of a matrix `(a p; b q)` in the first sense, as the lens space of the matrix
`(a -p; -b q)` in the second. -/
def diffeomorph : Canon.LensSpace G
    ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), ((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)⟯ GluedLensSpace (det_reflected G) where
  toFun := Quot.map toriDiffeomorph fun _ _ h => (glue_iff G _ _).1 h
  invFun := Quot.map toriDiffeomorph.symm fun _ _ h => (glue_iff G _ _).2 (by simpa using h)
  left_inv := by rintro ⟨x⟩; exact congrArg (Quot.mk _) (toriDiffeomorph.symm_apply_apply x)
  right_inv := by rintro ⟨x⟩; exact congrArg (Quot.mk _) (toriDiffeomorph.apply_symm_apply x)
  contMDiff_toFun :=
    Canon.LensSpace.isLocalDiffeomorph_proj.contMDiff_of_comp Canon.LensSpace.surjective_proj
      ((Manifold.isLocalDiffeomorph_chartedSpace (GluedLensSpace.isLocalHomeomorph_proj _)
        (GluedLensSpace.surjective_proj _)
        (GluedLensSpace.hasContMDiffTransitions_proj _)).contMDiff.comp toriDiffeomorph.contMDiff)
  contMDiff_invFun :=
    (Manifold.isLocalDiffeomorph_chartedSpace (GluedLensSpace.isLocalHomeomorph_proj _)
      (GluedLensSpace.surjective_proj _)
      (GluedLensSpace.hasContMDiffTransitions_proj _)).contMDiff_of_comp
        (GluedLensSpace.surjective_proj _)
      (Canon.LensSpace.isLocalDiffeomorph_proj.contMDiff.comp toriDiffeomorph.symm.contMDiff)

/-- The first solid torus is carried to the first solid torus. -/
theorem diffeomorph_left (x : Circle × ℂ) : diffeomorph G (Canon.LensSpace.left G x) =
    GluedLensSpace.first (det_reflected G) (solidTorusDiffeomorph x) := rfl

/-- The second solid torus is carried to the second solid torus. -/
theorem diffeomorph_right (x : Circle × ℂ) : diffeomorph G (Canon.LensSpace.right G x) =
    GluedLensSpace.second (det_reflected G) (solidTorusDiffeomorph x) := rfl

/-- A map of the solid torus preserves the orientation of the one library if its composite with
the coordinates preserves the orientation of the other. -/
theorem preserves_of_comp_coordinates
    {o : Manifold.Orientation (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (GluedLensSpace (det_reflected G))}
    {f : (Circle × ℝ) × ℝ → GluedLensSpace (det_reflected G)} {g : Circle × ℂ → Canon.LensSpace G}
    (ho : (Manifold.Orientation.ofOther (Canon.LensSpace.orientation G)).Preserves o
      (diffeomorph G))
    (hg : Canon.IsOrientationPreserving Canon.SolidTorus.orientation
      (Canon.LensSpace.orientation G) g)
    (hgd : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ g)
    (hfd : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ f)
    (hfg : ∀ x, diffeomorph G (g x) = f (solidTorusDiffeomorph x)) :
    (thickenedOrientation annulusOrientation).Preserves o f := fun y => by
  obtain ⟨x, rfl⟩ := solidTorusDiffeomorph.surjective y
  refine (preserves_solidTorusDiffeomorph x).of_comp_right ?_ (hfd.mdifferentiableAt (by simp))
    (solidTorusDiffeomorph.contMDiff.mdifferentiableAt (by simp))
  rw [← show diffeomorph G ∘ g = f ∘ solidTorusDiffeomorph from funext hfg]
  exact (ho _).comp ((Manifold.Orientation.preserves_ofOther_iff _ _ _).2 hg x)
    ((diffeomorph G).contMDiff.mdifferentiableAt (by simp)) (hgd.mdifferentiableAt (by simp))

/-- **The orientation of a lens space.**  For every gluing matrix `(a p; b q)` the identification of
the lens spaces carries `Canon.LensSpace.orientation` to `FurtherNotions.GluedLensSpace.orientation`. -/
theorem preserves_orientation :
    (Manifold.Orientation.ofOther (Canon.LensSpace.orientation G)).Preserves
      (GluedLensSpace.orientation (det_reflected G)) (diffeomorph G) := by
  obtain ⟨o, ho, -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph (by simp)
    (Manifold.Orientation.ofOther (Canon.LensSpace.orientation G)) (diffeomorph G)
  have h := GluedLensSpace.isTorusGluing (det_reflected G)
  rwa [(GluedLensSpace.existsUnique_orientation (det_reflected G)).unique
    ⟨h.preserves₁, h.preserves₂⟩
    ⟨preserves_of_comp_coordinates G ho Canon.LensSpace.isOrientationPreserving_left
      Canon.LensSpace.contMDiff_left h.contMDiff₁ (diffeomorph_left G),
    preserves_of_comp_coordinates G ho Canon.LensSpace.isOrientationPreserving_right
      Canon.LensSpace.contMDiff_right h.contMDiff₂ (diffeomorph_right G)⟩]

end Published2.Links.LensSpaceOrientation
