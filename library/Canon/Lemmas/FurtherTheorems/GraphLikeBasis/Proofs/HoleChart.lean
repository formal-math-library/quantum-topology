/-
Coordinates of space over an embedded plane of a surface, in a cylinder which continues a bordism.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.SectorLinks
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.OuterCylinder
import Canon.Lemmas.Skein.FiniteGeneration.ArcSystem
import Canon.Lemmas.Skein.HeightMirror
import Canon.Lemmas.Skein.SurfaceChart

/-!
# Coordinates over an embedded plane

An embedded plane of a surface gives coordinates of the product of the surface and the line.  If a
cylinder is mapped to the product, they are coordinates of the cylinder.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.overPlane X f₀ f₁ f₂`: the coordinates over the plane `X`.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_preserves_overPlane`: the coordinates are positive for one of
  the two directions of the line.
* `FurtherTheorems.GraphLikeBasis.IsOuterCylinder.exists_coordinates`: the coordinates of the cylinder.
* `FurtherTheorems.GraphLikeBasis.IsOuterCylinder.exists_slabCoordinates`: the coordinates of a slab
  over the plane.
-/

open scoped Manifold ContDiff Topology
open BordismB Set Function Filter
open Canon.Skein (IsPositiveEmbedding)
open Canon.Skein.LineKink (Space)

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- Space mapped to the product of a surface and the line: the first two coordinates, changed by
functions, go through the plane `X` and the third one, changed by a function, to the line. -/
def overPlane {F : Type*} (X : ℝ × ℝ → F) (f₀ f₁ f₂ : ℝ → ℝ) (p : Space) : F × ℝ :=
  (X (f₀ (p 0), f₁ (p 1)), f₂ (p 2))

/-- The map is injective if its parts are. -/
theorem injective_overPlane {F : Type*} {X : ℝ × ℝ → F} {f₀ f₁ f₂ : ℝ → ℝ} (hX : Injective X)
    (h₀ : Injective f₀) (h₁ : Injective f₁) (h₂ : Injective f₂) :
    Injective (overPlane X f₀ f₁ f₂) := fun p q h => by
  obtain ⟨h3, h4⟩ := Prod.mk.inj h
  obtain ⟨h5, h6⟩ := Prod.mk.inj (hX h3)
  ext k
  fin_cases k
  exacts [h₀ h5, h₁ h6, h₂ h4]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {X : ℝ × ℝ → F} {f₀ f₁ f₂ : ℝ → ℝ}

/-- The map is a local diffeomorphism if its parts are. -/
theorem isLocalDiffeomorph_overPlane (hX : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ X)
    (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂)
    (h₀' : ∀ t, deriv f₀ t ≠ 0) (h₁' : ∀ t, deriv f₁ t ≠ 0) (h₂' : ∀ t, deriv f₂ t ≠ 0) :
    IsLocalDiffeomorph (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (overPlane X f₀ f₁ f₂) := by
  have hs : IsLocalDiffeomorph (𝓡 3) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      fun p : Space => ((p 0, p 1), p 2) := fun p => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (.of_forall fun q => Skein.isOrientedBall_splitPlane.1 q) ?_
    obtain ⟨A, hA, -⟩ := Skein.preserves_splitPlane p
    rw [← show (A : _ → _) = _ from funext hA]
    exact A.bijective
  have hf : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (Prod.map f₀ f₁) := by
    have := (Manifold.isLocalDiffeomorph_of_deriv_ne_zero h₀ h₀').prodMap
      (Manifold.isLocalDiffeomorph_of_deriv_ne_zero h₁ h₁')
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact this
  have hXf : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ (X ∘ Prod.map f₀ f₁) := fun q =>
    (hf q).comp _ _ (hX _)
  exact fun p => (hs p).comp _ _
    ((hXf.prodMap (Manifold.isLocalDiffeomorph_of_deriv_ne_zero h₂ h₂')) _)

/-- **One of the two directions of the line gives positive coordinates.** -/
theorem exists_preserves_overPlane [IsManifold (𝓡 2) ∞ F] (o : Manifold.Orientation (𝓡 2) F)
    (hX : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ X)
    (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂)
    (h₀' : ∀ t, deriv f₀ t ≠ 0) (h₁' : ∀ t, deriv f₁ t ≠ 0) (h₂' : ∀ t, deriv f₂ t ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ (Manifold.Orientation.euclidean 3).Preserves
      (Skein.thickenedOrientation o) (overPlane X f₀ f₁ fun t => s * f₂ t) := by
  have hl := isLocalDiffeomorph_overPlane hX h₀ h₁ h₂ h₀' h₁' h₂'
  rcases (Manifold.Orientation.euclidean 3).forall_preservesAt_or_forall_neg
    (Skein.thickenedOrientation o) (n := ∞) (by simp) isPreconnected_univ fun p _ => hl p with h | h
  · exact ⟨1, Or.inl rfl, fun p => by simpa using h p (mem_univ p)⟩
  · refine ⟨-1, Or.inr rfl, fun p => ?_⟩
    have h1 := (Manifold.Orientation.preservesAt_neg_left_iff.2
      (Skein.preserves_heightMirror o (overPlane X f₀ f₁ f₂ p))).comp (h p (mem_univ p))
      (Skein.contMDiff_heightMirror.mdifferentiable (by simp) _)
      ((hl p).mdifferentiableAt (by simp))
    have h2 : Skein.heightMirror ∘ overPlane X f₀ f₁ f₂ =
        overPlane X f₀ f₁ fun t => -1 * f₂ t := funext fun p =>
      Prod.ext rfl (neg_one_mul (f₂ (p 2))).symm
    rwa [h2] at h1

section Lift

variable {S E : ClosedOrientedManifold 2} {H : BordismB E S}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {B : Type*} [TopologicalSpace B]
  {I : ModelWithCorners ℝ V B} {W : Type*} [TopologicalSpace W] [ChartedSpace B W]
  [IsManifold I ∞ W] {o : Manifold.Orientation I W} {κ : H.carrier → W}
  {μ : (cylinder S).carrier → W}

/-- **Coordinates of the outer cylinder.**  Positive coordinates of the manifold in the image of the
cylinder, off its ends, are coordinates of the cylinder. -/
theorem IsOuterCylinder.exists_coordinates (hμ : IsOuterCylinder o κ μ) {Ψ : Space → W}
    (hΨ : IsLocalDiffeomorph (𝓡 3) I ∞ Ψ) (hΨi : Injective Ψ)
    (hΨo : (Manifold.Orientation.euclidean 3).Preserves o Ψ)
    (hΨμ : ∀ p, ∃ z, ((cylinderDiffeomorph S z).1 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ μ z = Ψ p) :
    ∃ Φ : Space → (cylinder S).carrier, IsLocalDiffeomorph (𝓡 3) (𝓡∂ (2 + 1)) ∞ Φ ∧
      IsPositiveEmbedding (cylinder S).toOther.orientation ((cylinder S).toOtherDiffeomorph ∘ Φ) ∧
      (∀ p, ((cylinderDiffeomorph S (Φ p)).1 : ℝ) ∈ Ioo (0 : ℝ) 1) ∧ ∀ p, μ (Φ p) = Ψ p := by
  choose Φ hΦ hμΦ using hΨμ
  have hμd : ∀ p, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) I ∞ μ (Φ p) := fun p => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (GilmerMasbaum.isInteriorPoint_of_level (hΦ p)) (.of_forall fun q => hμ.contMDiff q) ?_
    obtain ⟨A, hA, -⟩ := hμ.preservesAt _ (hΦ p).2
    rw [← show (A : _ → _) = _ from funext hA]
    exact A.bijective
  have hc : μ ∘ Φ = Ψ := funext hμΦ
  have hl : IsLocalDiffeomorph (𝓡 3) (𝓡∂ (2 + 1)) ∞ Φ := fun p =>
    Manifold.isLocalDiffeomorphAt_of_comp_left hμ.injective (hμd p) (hc ▸ hΨ p)
  have hi : Injective Φ := .of_comp (f := μ) (hc ▸ hΨi)
  have ho : (Manifold.Orientation.euclidean 3).Preserves (cylinder S).orientation Φ := fun p =>
    (hμ.preservesAt _ (hΦ p).2).of_comp_left (hc ▸ hΨo p) ((hμd p).mdifferentiableAt (by simp))
      ((hl p).mdifferentiableAt (by simp))
  have h1 : Canon.IsOrientationPreserving (Canon.standardOrientation 3)
      (cylinder S).orientation.toOther Φ := by
    rw [← Manifold.Orientation.toOther_euclidean]
    exact (Manifold.Orientation.preserves_toOther_iff _ _ _).2 ho
  exact ⟨Φ, hl, Canon.Skein.isPositiveEmbedding_of_isOrientationPreserving
    ((cylinder S).toOtherDiffeomorph.contMDiff.comp hl.contMDiff)
    ((cylinder S).toOtherDiffeomorph.injective.comp hi)
    ((cylinder S).isOrientationPreserving_toOtherDiffeomorph.comp h1
      ((cylinder S).toOtherDiffeomorph.mdifferentiable (by simp))
      (hl.mdifferentiable (by simp))), hΦ, hμΦ⟩

end Lift

/-- **Coordinates of a slab of the outer cylinder.**  If the cylinder contains the slab `t² < 2 c`
over the part `y < 4` of an embedded plane, then it has positive coordinates over the plane.  The
heights from `0` to `1` are those of the slab `t² ≤ c`, and the other two coordinates are those of
the plane for `-13/2 ≤ y ≤ 3`. -/
theorem IsOuterCylinder.exists_slabCoordinates {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    {o : Manifold.Orientation (𝓡 2) F} {S E : BordismB.ClosedOrientedManifold 2} {H : BordismB E S}
    {κ : H.carrier → F × ℝ} {μ : (cylinder S).carrier → F × ℝ}
    (hμ : IsOuterCylinder (Skein.thickenedOrientation o) κ μ) {X : ℝ × ℝ → F}
    (hX : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ X) (hXi : Injective X) {c : ℝ} (hc : 0 < c)
    (hXμ : ∀ x y t, y < 4 → t ^ 2 < 2 * c →
      ∃ z, ((cylinderDiffeomorph S z).1 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ μ z = (X (x, y), t)) :
    ∃ (Φ : Space → (cylinder S).carrier) (f w : ℝ → ℝ),
      IsPositiveEmbedding (cylinder S).toOther.orientation ((cylinder S).toOtherDiffeomorph ∘ Φ) ∧
      (∀ p, ((cylinderDiffeomorph S (Φ p)).1 : ℝ) ∈ Ioo (0 : ℝ) 1) ∧
      (∀ p, μ (Φ p) = (X (p 0, f (p 1)), w (p 2))) ∧
      ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧ (∀ t ∈ Icc (-(13 / 2)) 3, f t = t) ∧
      (∀ t, f t ∈ Ioo (-7) (7 / 2)) ∧ Injective w ∧ w (1 / 2) = 0 ∧ (∀ t, w t ^ 2 < 2 * c) ∧
      (∀ t ∈ Icc (1 / 20) (19 / 20), w t ^ 2 ≤ 9 / 10 * c) ∧ ∀ t, t ≤ 0 ∨ 1 ≤ t → c ≤ w t ^ 2 := by
  obtain ⟨f₁, hf₁, hf₁', hf₁i, hf₁I⟩ := GilmerMasbaum.exists_squash (A := -7) (a := -(13 / 2))
    (b := 3) (B := 7 / 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨f₂, hf₂, hf₂', hf₂i, hf₂I⟩ := GilmerMasbaum.exists_squash (A := -(1 / 5)) (a := 0)
    (b := 1) (B := 6 / 5) (by norm_num) (by norm_num) (by norm_num)
  have hf₂m : StrictMono f₂ := strictMono_of_deriv_pos hf₂'
  set w : ℝ → ℝ := fun t => √c * (2 * f₂ t - 1) with hw
  have hws : ContDiff ℝ ∞ w := contDiff_const.mul ((contDiff_const.mul hf₂).sub contDiff_const)
  have hw' : ∀ t, 0 < deriv w t := fun t => by
    have h1 : HasDerivAt w (√c * (2 * deriv f₂ t)) t :=
      (((hf₂.differentiable (by simp) t).hasDerivAt.const_mul 2).sub_const 1).const_mul _
    rw [h1.deriv]
    exact mul_pos (Real.sqrt_pos.2 hc) (mul_pos two_pos (hf₂' t))
  obtain ⟨a, ha, hpos⟩ := exists_preserves_overPlane o hX contDiff_id hf₁ hws
    (by simp) (fun t => (hf₁' t).ne') (fun t => (hw' t).ne')
  have ha0 : a ≠ 0 := by rcases ha with rfl | rfl <;> norm_num
  have haw' : ∀ t, deriv (fun t => a * w t) t ≠ 0 := fun t => by
    rw [deriv_const_mul _ (hws.differentiable (by simp) t)]
    exact mul_ne_zero ha0 (hw' t).ne'
  have haw : Injective fun t => a * w t :=
    (mul_right_injective₀ ha0).comp (strictMono_of_deriv_pos hw').injective
  have haw2 : ∀ t, (a * w t) ^ 2 = c * (2 * f₂ t - 1) ^ 2 := fun t => by
    rw [mul_pow, show a ^ 2 = 1 by rcases ha with rfl | rfl <;> norm_num, one_mul, hw, mul_pow,
      Real.sq_sqrt hc.le]
  have hw2 : ∀ t, (a * w t) ^ 2 < 2 * c := fun t => by
    have h3 : (2 * f₂ t - 1) ^ 2 < (7 / 5) ^ 2 :=
      sq_lt_sq' (by linarith [(hf₂I t).1]) (by linarith [(hf₂I t).2])
    rw [haw2, mul_comm 2 c]
    exact mul_lt_mul_of_pos_left (h3.trans (by norm_num)) hc
  obtain ⟨Φ, -, hΦe, hΦI, hΦ⟩ := hμ.exists_coordinates
    (isLocalDiffeomorph_overPlane hX contDiff_id hf₁ (contDiff_const.mul hws)
      (by simp) (fun t => (hf₁' t).ne') haw')
    (injective_overPlane hXi injective_id (strictMono_of_deriv_pos hf₁').injective haw) hpos
    fun p => hXμ _ _ _ ((hf₁I _).2.trans (by norm_num)) (hw2 _)
  refine ⟨Φ, f₁, fun t => a * w t, hΦe, hΦI, hΦ, hf₁, hf₁', hf₁i, hf₁I, haw, ?_, hw2,
    fun t ht => ?_, fun t ht => ?_⟩
  · show a * (√c * (2 * f₂ (1 / 2) - 1)) = 0
    rw [hf₂i _ ⟨by norm_num, by norm_num⟩]
    ring
  · have h1 : (2 * t - 1) ^ 2 ≤ (9 / 10) ^ 2 := sq_le_sq' (by linarith [ht.1]) (by linarith [ht.2])
    show (a * w t) ^ 2 ≤ _
    rw [haw2, hf₂i t ⟨by linarith [ht.1], by linarith [ht.2]⟩, mul_comm (9 / 10) c]
    exact mul_le_mul_of_nonneg_left (h1.trans (by norm_num)) hc.le
  · have h1 : 1 ≤ (2 * f₂ t - 1) ^ 2 := by
      rw [one_le_sq_iff_one_le_abs, le_abs']
      rcases ht with ht | ht
      · have h2 := hf₂m.monotone ht
        rw [hf₂i 0 ⟨le_rfl, zero_le_one⟩] at h2
        exact Or.inl (by linarith)
      · have h2 := hf₂m.monotone ht
        rw [hf₂i 1 ⟨zero_le_one, le_rfl⟩] at h2
        exact Or.inr (by linarith)
    show c ≤ (a * w t) ^ 2
    rw [haw2]
    exact le_mul_of_one_le_right hc.le h1

end FurtherTheorems.GraphLikeBasis
