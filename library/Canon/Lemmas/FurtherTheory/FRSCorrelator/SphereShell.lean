/-
The shell between two round spheres as the connecting manifold of the round sphere.
-/
import Canon.Bordism.Bend
import Canon.Lemmas.Bordism.CylinderHeight
import Canon.Lemmas.DefectTQFT.FRS.BareSphere
import Canon.Lemmas.DefectTQFT.FRS.RoundSheets
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Surface.IntervalCircle

/-!
# The shell over the round sphere

The cylinder over the round sphere with both ends going out, the lower one read through the
reflection, is the connecting manifold of the round sphere, with or without insertions: the level
`t` of the cylinder is the height `2 t - 1`.

## Main definitions

* `FurtherTheory.FRSCorrelator.shell`: the bordism.
* `FurtherTheory.FRSCorrelator.readShell`: its embedding in the sphere times the line.

## Main results

* `FurtherTheory.FRSCorrelator.isConnectingManifold_shell`,
  `FurtherTheory.FRSCorrelator.isConnectingManifold_shell_spherePair`.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory MonObj BordismB DGGPR Set
open DefectTQFT DefectTQFT.FRS DefectTQFT.RoundSphere DefectTQFT.RoundSheets

noncomputable section

universe w v u

namespace FurtherTheory.FRSCorrelator

/-- Two round spheres, the lower one reversed. -/
abbrev bothSides : ClosedOrientedManifold 2 :=
  (ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2).reverse

/-- Two round spheres, the lower one reflected. -/
def flipLower : ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2)).carrier
    ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ bothSides.carrier :=
  Diffeomorph.sumCongr (Diffeomorph.refl (𝓡 2) S2 ∞) flip

theorem preserves_flipLower :
    ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2)).orientation.Preserves
      bothSides.orientation flipLower :=
  Manifold.Orientation.Preserves.sumMap
    (ClosedOrientedManifold.sphere 2).orientation.preserves_diffeomorph_refl reverses_flip

/-- The shell over the round sphere: the cylinder with both ends going out, the lower one read
through the reflection. -/
def shell : BordismB (ClosedOrientedManifold.empty 2)
    ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2)) :=
  (BordismB.cylinder (ClosedOrientedManifold.sphere 2)).bendIn.relabelOut flipLower.symm
    (BordismB.preserves_symm flipLower preserves_flipLower)

/-- The level and the place of a point of the shell. -/
abbrev shellCoord : shell.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ 1).prod (𝓡 2)⟯ (Icc (0 : ℝ) 1 × S2) :=
  BordismB.cylinderDiffeomorph (ClosedOrientedManifold.sphere 2)

/-- The shell in the sphere times the line. -/
def readShell (z : shell.carrier) : Sheet × ℝ :=
  (toSheet (shellCoord z).2, 2 * ((shellCoord z).1 : ℝ) - 1)

theorem contMDiff_readShell : ContMDiff (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ readShell := by
  have h1 : ContMDiff (𝓡∂ (2 + 1)) (𝓡 2) ∞ fun z => (shellCoord z).2 :=
    contMDiff_snd.comp shellCoord.contMDiff
  have h2 : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) ∞ fun z => ((shellCoord z).1 : ℝ) :=
    contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp shellCoord.contMDiff)
  exact (toSheet.contMDiff.comp h1).prodMk
    (((contDiff_const.mul contDiff_id).sub contDiff_const : ContDiff ℝ ∞ fun t : ℝ => 2 * t - 1)
      |>.contMDiff.comp h2)

theorem injective_readShell : Function.Injective readShell := fun z w h => by
  have h1 := toSheet.injective (congrArg Prod.fst h)
  have h2 : 2 * ((shellCoord z).1 : ℝ) - 1 = 2 * ((shellCoord w).1 : ℝ) - 1 := congrArg Prod.snd h
  have h3 : ((shellCoord z).1 : ℝ) = ((shellCoord w).1 : ℝ) := by linarith
  exact shellCoord.injective (Prod.ext (Subtype.ext h3) h1)

theorem range_readShell : range readShell = {p : Sheet × ℝ | p.2 ^ 2 ≤ 1} := by
  ext ⟨x, t⟩
  rw [mem_ofPred_eq, sq_le_one_iff_abs_le_one, abs_le]
  constructor
  · rintro ⟨z, h⟩
    obtain rfl : 2 * ((shellCoord z).1 : ℝ) - 1 = t := congrArg Prod.snd h
    have := (shellCoord z).1.2
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · rintro ⟨h0, h1⟩
    refine ⟨shellCoord.symm (⟨(t + 1) / 2, by linarith, by linarith⟩, toSheet.symm x), ?_⟩
    unfold readShell
    rw [shellCoord.apply_symm_apply]
    exact Prod.ext (toSheet.apply_symm_apply x) (by ring)

theorem mdifferentiable_height : MDifferentiable (𝓡∂ 1) 𝓘(ℝ, ℝ)
    fun t : Icc (0 : ℝ) 1 => 2 * (t : ℝ) - 1 :=
  (by fun_prop : Differentiable ℝ fun s : ℝ => 2 * s - 1).mdifferentiable.comp
    (contMDiff_subtypeVal_Icc.mdifferentiable one_ne_zero)

/-- The height grows with the level. -/
theorem preserves_height : (Manifold.Orientation.icc 0 1).Preserves realLine
    fun t : Icc (0 : ℝ) 1 => 2 * (t : ℝ) - 1 := fun t =>
  Manifold.Orientation.PreservesAt.comp
    (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos
      (((hasDerivAt_id (t : ℝ)).const_mul 2).sub_const 1) (by norm_num) _)
    (Manifold.Orientation.preserves_subtypeVal_Icc t)
    (by fun_prop : Differentiable ℝ fun s : ℝ => 2 * s - 1).mdifferentiable.mdifferentiableAt
    (contMDiff_subtypeVal_Icc.mdifferentiable one_ne_zero t)

theorem preserves_readShell :
    shell.orientation.Preserves (sheetOrientation.prod realLine) readShell := by
  have h1 : shell.orientation.Preserves
      ((Manifold.Orientation.icc 0 1).prod (ClosedOrientedManifold.sphere 2).orientation)
      shellCoord := BordismB.preserves_cylinderDiffeomorph (ClosedOrientedManifold.sphere 2)
  have h2 := Manifold.Orientation.preserves_prod_swap_of_even (Manifold.Orientation.icc 0 1)
    (ClosedOrientedManifold.sphere 2).orientation (by simp)
  have h3 := Manifold.Orientation.Preserves.prodMap preserves_toSheet preserves_height
    (toSheet.mdifferentiable (by simp)) mdifferentiable_height
  have d2 : MDifferentiable ((𝓡∂ 1).prod (𝓡 2)) ((𝓡 2).prod (𝓡∂ 1))
      (Prod.swap : Icc (0 : ℝ) 1 × S2 → S2 × Icc (0 : ℝ) 1) :=
    mdifferentiable_snd.prodMk mdifferentiable_fst
  have d3 := (toSheet.mdifferentiable (by simp)).prodMap mdifferentiable_height
  exact fun z => Manifold.Orientation.PreservesAt.comp
    (Manifold.Orientation.PreservesAt.comp (h3 _) (h2 _) (d3 _) (d2 _)) (h1 z)
    ((d3.comp d2) _) (shellCoord.mdifferentiable (by simp) z)

/-- The ends of the shell are the two spheres over the sheet. -/
theorem readShell_outEnd (s : S2 ⊕ S2) : readShell (shell.outEnd s) = RoundSheets.incl s := by
  rcases s with p | p
  · have h : shellCoord (shell.outEnd (Sum.inl p)) = (⟨1, by simp⟩, p) :=
      BordismB.cylinderDiffeomorph_outCollar_zero (M := ClosedOrientedManifold.sphere 2) p
    unfold readShell
    rw [h]
    exact Prod.ext rfl (by norm_num [RoundSheets.incl])
  · have h : shellCoord (shell.outEnd (Sum.inr p)) = (⟨0, by simp⟩, flip p) :=
      BordismB.cylinderDiffeomorph_inCollar_zero (M := ClosedOrientedManifold.sphere 2) (flip p)
    unfold readShell
    rw [h]
    exact Prod.ext rfl (by norm_num [RoundSheets.incl])

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {l r : Bool → C}

/-- **The shell is the connecting manifold** of the sphere without insertions. -/
theorem isConnectingManifold_shell :
    (BareSphere.double k A).IsConnectingManifold shell readShell where
  contMDiff := contMDiff_readShell
  injective := injective_readShell
  preserves := preserves_readShell
  range_eq := range_readShell
  outEnd := readShell_outEnd

/-- It is also the connecting manifold of the sphere with two bulk insertions. -/
theorem isConnectingManifold_shell_spherePair (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A)
    (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b)) :
    (sphereDouble φ hφ).IsConnectingManifold shell readShell where
  contMDiff := contMDiff_readShell
  injective := injective_readShell
  preserves := preserves_readShell
  range_eq := range_readShell
  outEnd := readShell_outEnd

end FurtherTheory.FRSCorrelator

end
