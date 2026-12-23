/-
Symmetries of the gluing map.
-/
import Canon.Lemmas.Kleinian.Gluing.Glued
import Canon.Lemmas.Kleinian.Teichmueller.Mirror
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# A unique fixed point is symmetric

A mirror symmetry of the setting of the gluing map pairs the groups by antiholomorphic Möbius
transformations that carry discs to discs and the gluing maps to the gluing maps.  Mirror images
of glued deformations are then glued, so if all fixed points of the gluing map are equivalent, a
fixed point is its own mirror image: on the rest of the sphere of each group it intertwines the
antiholomorphic transformation with an antiholomorphic Möbius transformation.

## Main definitions

* `Kleinian.Gluing.Setup.MirrorMap`: the transformations and the permutations.
* `Kleinian.Gluing.Setup.MirrorMap.IsSymmetry`: their properties.

## Main results

* `Kleinian.Gluing.Setup.MirrorMap.IsSymmetry.isGlued`: mirror images are glued.
* `Kleinian.Gluing.Setup.MirrorMap.IsSymmetry.exists_conj_of_unique`: the symmetric fixed point.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open scoped MatrixGroups OnePoint ComplexConjugate
open StableMappingClass.Moduli MeasurableRiemann Kleinian.Deformation Kleinian.Teichmueller
  Kleinian.Skinning
open Kleinian.Uniformisation (conjSphere conjSphere_conjSphere conjSphere_coe)

namespace Kleinian.Gluing.Setup

/-- Antiholomorphic transformations between the groups with the permutations of the groups and of
the discs, and for each disc an element of the target group moving to its image. -/
structure MirrorMap {I J : Type*} (S : Setup I J) where
  /-- The permutation of the groups. -/
  σ : I → I
  /-- The permutation of the discs. -/
  π : J → J
  /-- The transformation of a group, composed with complex conjugation. -/
  move : I → Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ
  /-- The element of the target group at a disc. -/
  adjust : J → Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ

namespace MirrorMap

variable {I J : Type*} {S : Setup I J} (M : S.MirrorMap)

/-- The antiholomorphic transformation at a disc, in the two normalisations. -/
def flip (j : J) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ :=
  S.chart (M.π j) * M.adjust j * M.move (S.piece j) * conjMoebius (S.chart j)⁻¹

/-- The transformations carry groups to groups, discs to discs and gluing maps to gluing maps. -/
structure IsSymmetry : Prop where
  /-- The groups are paired. -/
  σ_σ : ∀ i, M.σ (M.σ i) = i
  /-- Every disc is the image of one. -/
  π_surjective : Surjective M.π
  /-- The transformations carry the frames. -/
  carries : ∀ i, (S.frame i).conjugated.Carries (S.frame (M.σ i)) (M.move i)
  /-- The image of a disc belongs to the image of its group. -/
  piece_π : ∀ j, S.piece (M.π j) = M.σ (S.piece j)
  /-- The pairing is respected. -/
  τ_π : ∀ j, S.τ (M.π j) = M.π (S.τ j)
  /-- The adjustments lie in the groups. -/
  adjust_mem : ∀ j, M.adjust j ∈ (S.frame (S.piece (M.π j))).group
  /-- Discs go to discs. -/
  disc_π : ∀ j, ((↑) '' S.disc (M.π j) : Set (OnePoint ℂ)) =
    (fun u : OnePoint ℂ => sphereMoebius (M.flip j) (conjSphere u)) '' ((↑) '' S.disc j)
  /-- Gluing maps go to gluing maps. -/
  glue_π : ∀ j, ∀ u ∈ S.disc j,
    (S.glue (M.π j)).onePointCongr (sphereMoebius (M.flip j) (conjSphere (u : OnePoint ℂ))) =
      sphereMoebius (M.flip (S.τ j)) (conjSphere (S.glue j u : OnePoint ℂ))

/-- `x'` is the mirror image of the family `x`. -/
def Image (x x' : ∀ i, Deformation (S.frame i)) : Prop :=
  ∀ i i', M.σ i = i' → Transported (M.move i) (x i).conjugated (x' i')

variable {M}

/-- Mirror images of families exist. -/
theorem IsSymmetry.exists_image (hM : M.IsSymmetry) (x : ∀ i, Deformation (S.frame i)) :
    ∃ x', M.Image x x' := by
  choose x' hx' using fun i => exists_transported
    (show (S.frame (M.σ i)).conjugated.Carries (S.frame i) (M.move (M.σ i)) by
      have h := hM.carries (M.σ i)
      rwa [hM.σ_σ] at h) (x (M.σ i)).conjugated
  refine ⟨x', fun i i' h => ?_⟩
  subst h
  have h := hx' (M.σ i)
  rwa [hM.σ_σ] at h

/-- The mirror image in the normalisations of a disc and of its image. -/
theorem IsSymmetry.flip_transported (hM : M.IsSymmetry) {x x' : ∀ i, Deformation (S.frame i)}
    (h : M.Image x x') {j j' : J} (hj : M.π j = j') {y : Deformation (S.side j)}
    {y' : Deformation (S.side j')} (hy : Transported (S.chart j) (x (S.piece j)) y)
    (hy' : Transported (S.chart j') (x' (S.piece j')) y') :
    Transported (M.flip j) y.conjugated y' := by
  subst hj
  exact (h _ _ (hM.piece_π j).symm).conjugated_of_transported hy hy' (hM.adjust_mem j)

/-- **Mirror images of glued deformations are glued.** -/
theorem IsSymmetry.isGlued (hM : M.IsSymmetry) (hS : S.IsValid)
    {x z x' z' : ∀ i, Deformation (S.frame i)} (hg : S.IsGlued x z) (hx : M.Image x x')
    (hz : M.Image z z') : S.IsGlued x' z' := by
  intro j' xj' zj' hxj' hzj'
  obtain ⟨j, rfl⟩ := hM.π_surjective j'
  obtain ⟨xj, hxj⟩ := exists_transported (hS.carries (S.τ j)) (x (S.piece (S.τ j)))
  obtain ⟨zj, hzj⟩ := exists_transported (hS.carries j) (z (S.piece j))
  obtain ⟨c₁, hc₁⟩ := hM.flip_transported hx (hM.τ_π j).symm hxj hxj'
  obtain ⟨c₂, hc₂⟩ := hM.flip_transported hz rfl hzj hzj'
  set h := fun w => xj.map (S.glue j (zj.map.symm w))
  have hd : DifferentiableOn ℂ h (zj.map '' S.disc j) := hg j xj zj hxj hzj
  -- a point of the mirrored disc comes from a point of the disc
  have key : ∀ w ∈ zj'.map '' S.disc (M.π j), ∃ v ∈ S.disc j,
      sphereMoebius c₂⁻¹ (w : OnePoint ℂ) = ((conj (zj.map v) : ℂ) : OnePoint ℂ) ∧
      sphereMoebius c₁ ((conj (h (zj.map v)) : ℂ) : OnePoint ℂ) =
        ((xj'.map (S.glue (M.π j) (zj'.map.symm w)) : ℂ) : OnePoint ℂ) := by
    rintro _ ⟨v', hv', rfl⟩
    have hmem : ((v' : ℂ) : OnePoint ℂ) ∈ ((↑) '' S.disc (M.π j) : Set (OnePoint ℂ)) :=
      mem_image_of_mem _ hv'
    rw [hM.disc_π j] at hmem
    obtain ⟨_, ⟨v, hv, rfl⟩, e⟩ := hmem
    refine ⟨v, hv, ?_, ?_⟩
    · have e2 := hc₂ (conjSphere (v : OnePoint ℂ))
      rw [show sphereMoebius (M.flip j) (conjSphere (v : OnePoint ℂ)) = ↑v' from e,
        Deformation.conjugated_apply, conjSphere_conjSphere, onePointCongr_coe, onePointCongr_coe,
        conjSphere_coe] at e2
      rw [e2, map_inv, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
    · have e1 := hc₁ (conjSphere ((S.glue j v : ℂ) : OnePoint ℂ))
      rw [← hM.glue_π j v hv,
        show sphereMoebius (M.flip j) (conjSphere (v : OnePoint ℂ)) = ↑v' from e,
        Deformation.conjugated_apply, conjSphere_conjSphere] at e1
      simp only [onePointCongr_coe, conjSphere_coe] at e1
      simp only [h, Homeomorph.symm_apply_apply, e1]
  intro w₀ hw₀
  obtain ⟨v₀, hv₀, h2, h1⟩ := key w₀ hw₀
  rw [sphereMoebius_eq_out] at h1 h2
  set A₁ : SL(2, ℂ) := c₁.out with hA₁
  set A₂ : SL(2, ℂ) := (c₂⁻¹).out with hA₂
  have hden₂ : A₂ 1 0 * w₀ + A₂ 1 1 ≠ 0 :=
    denom_ne_zero_of_ne_infty (h2 ▸ OnePoint.coe_ne_infty _)
  have hden₁ : A₁ 1 0 * conj (h (zj.map v₀)) + A₁ 1 1 ≠ 0 :=
    denom_ne_zero_of_ne_infty (h1 ▸ OnePoint.coe_ne_infty _)
  rw [moebiusAtInfinity_coe_of_ne hden₂, OnePoint.coe_eq_coe] at h2
  have hmir : DifferentiableAt ℂ (conj ∘ h ∘ conj) (moebiusMap A₂ w₀) := by
    rw [h2]
    exact DifferentiableAt.conj_conj (hd.differentiableAt
      ((zj.map.isOpenMap _ (hS.isOpen j)).mem_nhds (mem_image_of_mem _ hv₀)))
  have hout : DifferentiableAt ℂ (moebiusMap A₁)
      ((conj ∘ h ∘ conj) (moebiusMap A₂ w₀)) := by
    rw [h2]
    simpa using differentiableAt_moebiusMap hden₁
  refine (((hout.comp _ hmir).comp w₀ (differentiableAt_moebiusMap hden₂)).congr_of_eventuallyEq
    ?_).differentiableWithinAt
  filter_upwards [(zj'.map.isOpenMap _ (hS.isOpen (M.π j))).mem_nhds hw₀] with w hw
  obtain ⟨v, hv, g2, g1⟩ := key w hw
  rw [sphereMoebius_eq_out] at g1 g2
  have hw₂ : A₂ 1 0 * w + A₂ 1 1 ≠ 0 :=
    denom_ne_zero_of_ne_infty (g2 ▸ OnePoint.coe_ne_infty _)
  have hw₁ : A₁ 1 0 * conj (h (zj.map v)) + A₁ 1 1 ≠ 0 :=
    denom_ne_zero_of_ne_infty (g1 ▸ OnePoint.coe_ne_infty _)
  rw [moebiusAtInfinity_coe_of_ne hw₂, OnePoint.coe_eq_coe] at g2
  rw [moebiusAtInfinity_coe_of_ne hw₁, OnePoint.coe_eq_coe] at g1
  simp only [comp_apply, g2, Complex.conj_conj, g1]

/-- **The symmetric fixed point.**  If all fixed points of the gluing map are equivalent, each
group's deformation intertwines, on its invariant set, the antiholomorphic transformation with an
antiholomorphic Möbius transformation into the deformation of the image group. -/
theorem IsSymmetry.exists_conj_of_unique (hM : M.IsSymmetry) (hS : S.IsValid)
    {x z : ∀ i, Deformation (S.frame i)} (hxz : ∀ i, x i ≈ z i) (hg : S.IsGlued x z)
    (huniq : ∀ x' z' : ∀ i, Deformation (S.frame i),
      (∀ i, x' i ≈ z' i) → S.IsGlued x' z' → ∀ i, x' i ≈ x i) (i : I) :
    ∃ c, ∀ u ∈ (S.frame i).boundary,
      (x (M.σ i)).map.onePointCongr (sphereMoebius (M.move i) (conjSphere u)) =
        sphereMoebius c (conjSphere ((x i).map.onePointCongr u)) := by
  obtain ⟨x', hx'⟩ := hM.exists_image x
  obtain ⟨z', hz'⟩ := hM.exists_image z
  have hxz' : ∀ i', x' i' ≈ z' i' := fun i' => by
    have h := hM.carries (M.σ i')
    rw [hM.σ_σ] at h
    exact Transported.equiv h (Deformation.conjugated_congr (hxz _)) (hx' _ i' (hM.σ_σ i'))
      (hz' _ i' (hM.σ_σ i'))
  have hx := huniq x' z' hxz' (hM.isGlued hS hg hx' hz') (M.σ i)
  obtain ⟨c, hc⟩ := hx' i _ rfl
  refine ⟨c, fun u hu => (hx (((hM.carries i).mem_boundary _).2 ?_)).symm.trans ?_⟩
  · show conjSphere (conjSphere u) ∈ (S.frame i).boundary
    rwa [conjSphere_conjSphere]
  · rw [hc, Deformation.conjugated_apply, conjSphere_conjSphere]

end MirrorMap

end Kleinian.Gluing.Setup
