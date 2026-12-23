import Canon.Lemmas.Links2.TensorPowerTower.LevelFrame
import Canon.Lemmas.TensorCat.VecG.Unitary

/-!
# The tensor powers of the regular object

In the category of the Hilbert spaces graded by a finite group `G` let `A` be the sum of the lines
of all degrees.  The tensor product of `A` with the line of degree `h` is unitarily isomorphic to
`A`.
-/

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Published2.TensorPowerTower.Regular

variable {G : Type} [Group G] {ω : groupCohomology.mulCocycles₃ G ℂˣ}

section Permutation

variable {X Y : VecG ℂ ω} (e : X.ι ≃ Y.ι) (he : VecG.Obj.DegPreserving X Y e)

/-- A permutation of basis vectors is unitary. -/
theorem dagger_comp_mono :
    dagger (VecG.mono e he fun _ => 1) ≫ VecG.mono e he (fun _ => 1) = 𝟙 Y := by
  rw [VecG.dagger_eq_adjoint, VecG.adjoint_mono, VecG.mono_comp_mono, VecG.id_eq_mono]
  exact VecG.mono_congr (fun _ => Equiv.apply_symm_apply _ _) fun _ => by simp

theorem mono_comp_diagonal_comp_dagger (t : Y.ι → ℂ) :
    VecG.mono e he (fun _ => 1) ≫ VecG.mono (.refl Y.ι) (.refl Y) t ≫
      dagger (VecG.mono e he fun _ => 1) = VecG.mono (.refl X.ι) (.refl X) fun i => t (e i) := by
  rw [VecG.dagger_eq_adjoint, VecG.adjoint_mono, VecG.mono_comp_mono, VecG.mono_comp_mono]
  exact VecG.mono_congr (fun _ => Equiv.symm_apply_apply _ _) fun _ => by simp

theorem diagonal_whiskerRight (t : X.ι → ℂ) (Z : VecG ℂ ω) :
    VecG.mono (.refl X.ι) (.refl X) t ▷ Z =
      VecG.mono (.refl (X ⊗ Z).ι) (.refl (X ⊗ Z)) fun p => t p.1 := by
  refine (congrArg (VecG.tensorHom (VecG.mono (.refl X.ι) (.refl X) t))
    (VecG.id_eq_mono Z)).trans ?_
  rw [VecG.tensorHom_mono_mono]
  exact VecG.mono_congr (fun _ => rfl) fun _ => mul_one _

end Permutation

variable [Fintype G] [DecidableEq G] (ω)

/-- The sum of the lines of all degrees. -/
abbrev obj : VecG ℂ ω := .of ℂ ω G id

theorem not_isZero : ¬ Limits.IsZero (obj ω) := fun h => by
  have := congrArg (fun f => VecG.mat f (1 : G) (1 : G)) (h.eq_of_src (𝟙 (obj ω)) 0)
  simp at this

/-- The projection of the first power onto the line of degree `g`. -/
def proj (g : G) : BraidRep.tensorPow (obj ω) 1 ⟶ BraidRep.tensorPow (obj ω) 1 :=
  VecG.mono (.refl (G × PUnit)) (.refl _) fun p => if p.1 = g then 1 else 0

theorem proj_injective : Function.Injective (proj ω) := fun g h e => by
  have : (if g = g then (1 : ℂ) else 0) = if g = h then 1 else 0 :=
    (if_pos rfl).symm.trans ((congrArg (fun f : obj ω ⊗ 𝟙_ _ ⟶ obj ω ⊗ 𝟙_ _ =>
      VecG.mat f (g, PUnit.unit) (g, PUnit.unit)) e).trans (if_pos rfl))
  simpa using this

/-- The isomorphism of the first power with its tensor product with the line of degree `h`. -/
def shift (h : G) (_ : Unit) :
    BraidRep.tensorPow (obj ω) 1 ⟶ BraidRep.tensorPow (obj ω) 1 ⊗ VecG.single ℂ ω h :=
  VecG.mono ((Equiv.prodCongrLeft fun _ => Equiv.mulRight h⁻¹).trans (Equiv.prodPUnit _).symm)
    (fun p => by
      change p.1 * h⁻¹ * 1 * h = p.1 * 1
      group) fun _ => 1

theorem isFrame_shift (h : G) : DaggerFrame.IsFrame (shift ω h) :=
  (Fintype.sum_unique _).trans (dagger_comp_mono _ _)

/-- The tensor product with the line of degree `h` takes the projection onto the line of degree `g`
to the projection onto the line of degree `g * h`. -/
theorem shift_comp (g h : G) :
    shift ω h () ≫ proj ω g ▷ VecG.single ℂ ω h ≫ dagger (shift ω h ()) = proj ω (g * h) := by
  refine (congrArg (_ ≫ · ≫ _) (diagonal_whiskerRight _ _)).trans
    ((mono_comp_diagonal_comp_dagger _ _ _).trans (VecG.mono_congr (fun _ => rfl) fun p => ?_))
  exact if_congr mul_inv_eq_iff_eq_mul rfl rfl

end Published2.TensorPowerTower.Regular
