/-
Transverse surfaces given by collars over a compact surface, and the twisted polar collars of the
torus.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Configuration
import Canon.Lemmas.InstantonFloer.SurfaceOrientation
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Surfaces given by their collars

An open embedding of `T × ℝ`, for a compact orientable surface `T`, gives a closed bicollared
surface, the image of `T × {0}`; it is transverse to every set whose preimage consists of finitely
many lines of the product.

## Main results

* `InstantonFloer.exists_isTransverseSurface_range`,
  `InstantonFloer.exists_isTransverseSurface_of_collar`: the surface of a collar.
* `InstantonFloer.isOpenEmbedding_polarCollar`: polar coordinates in the punctured plane with the
  radius in an open interval, twisted along the radius, give a collar over the torus.
-/

open Set Topology

noncomputable section

namespace InstantonFloer

/-- **The surface of a collar.**  An open embedding `c` of `T × ℝ`, with `T` a compact orientable
surface, gives a surface, the image of `T × {0}`.  It is transverse to every set whose preimage
under `c` is a union of finitely many lines, meeting it in as many points as there are lines. -/
theorem exists_isTransverseSurface_range {Y T : Type} [TopologicalSpace Y] [TopologicalSpace T]
    [CompactSpace T] [T2Space T] {c : T × ℝ → Y} (hc : IsOpenEmbedding c)
    (hT : ∀ τ : T, ∃ ψ : EuclideanSpace ℝ (Fin 2) → T, IsOpenEmbedding ψ ∧ τ ∈ range ψ)
    (hν : Nonempty (TopManifold.ROrientation ℤ 2 T)) {j : T → Y} (hj : ∀ τ, c (τ, 0) = j τ)
    {K : Set Y} {F : Finset T} (hK : c ⁻¹' K = (F : Set T) ×ˢ univ) :
    ∃ G : Finset (range j), IsTransverseSurface K (range j) G ∧ G.card = F.card := by
  obtain rfl : (fun τ => c (τ, 0)) = j := funext hj
  have he : IsEmbedding fun τ : T => c (τ, 0) :=
    hc.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  let σ : T ≃ₜ range fun τ : T => c (τ, 0) := he.toHomeomorph
  refine ⟨F.map σ.toEquiv.toEmbedding, ⟨?_, ?_, ?_, fun p => c (σ.symm p.1, p.2), ?_, ?_, ?_⟩, ?_⟩
  · exact isCompact_range he.continuous
  · exact nonempty_rOrientation_of_homeomorph σ.symm hν
  · intro x
    obtain ⟨ψ, hψ, u, hu⟩ := hT (σ.symm x)
    exact ⟨σ ∘ ψ, σ.isOpenEmbedding.comp hψ, u, by simp [hu]⟩
  · exact hc.comp (σ.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding
  · intro x
    exact congrArg Subtype.val (σ.apply_symm_apply x)
  · ext ⟨x, u⟩
    change (σ.symm x, u) ∈ c ⁻¹' K ↔ _
    rw [hK]
    simp only [mem_prod, mem_univ, and_true, Finset.mem_coe, Finset.mem_map_equiv]
    rfl
  · simp

/-- A collar gives one surface for all the sets that consist of lines of the collar. -/
theorem exists_isTransverseSurface_of_collar {Y T : Type} [TopologicalSpace Y]
    [TopologicalSpace T] [CompactSpace T] [T2Space T] {c : T × ℝ → Y} (hc : IsOpenEmbedding c)
    (hT : ∀ τ : T, ∃ ψ : EuclideanSpace ℝ (Fin 2) → T, IsOpenEmbedding ψ ∧ τ ∈ range ψ)
    (hν : Nonempty (TopManifold.ROrientation ℤ 2 T)) :
    ∃ S : Set Y, ∀ (K : Set Y) (F : Finset T), c ⁻¹' K = (F : Set T) ×ˢ univ →
      ∃ G : Finset S, IsTransverseSurface K S G ∧ G.card = F.card :=
  ⟨_, fun _ _ hK => exists_isTransverseSurface_range hc hT hν (fun _ => rfl) hK⟩

/-- The coordinate of the open interval `(0, R)` by the line. -/
theorem exists_isOpenEmbedding_interval {R : ℝ} (hR : 0 < R) :
    ∃ ρ : ℝ → Ioi (0 : ℝ), IsOpenEmbedding ρ ∧ ∀ u, (ρ u : ℝ) < R := by
  have hr : (0 : ℝ) < R / 2 := half_pos hR
  have hb : ∀ u, OpenPartialHomeomorph.univBall (R / 2) (R / 2) u ∈ Metric.ball (R / 2) (R / 2) :=
    fun u => by
      have h := (OpenPartialHomeomorph.univBall (R / 2) (R / 2)).map_source (x := u) (by simp)
      rwa [OpenPartialHomeomorph.univBall_target _ hr] at h
  have hu : IsOpenEmbedding (OpenPartialHomeomorph.univBall (R / 2) (R / 2) : ℝ → ℝ) :=
    (OpenPartialHomeomorph.univBall (R / 2) (R / 2)).isOpenEmbedding (by simp)
  have hpos : ∀ u, OpenPartialHomeomorph.univBall (R / 2) (R / 2) u ∈ Ioi (0 : ℝ) := fun u => by
    have h := hb u
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at h
    show (0 : ℝ) < _
    linarith
  refine ⟨fun u => ⟨_, hpos u⟩, IsOpenEmbedding.of_comp (g := Subtype.val) _
    (isOpen_Ioi.isOpenEmbedding_subtypeVal) hu, fun u => ?_⟩
  have h := hb u
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at h
  show OpenPartialHomeomorph.univBall (R / 2) (R / 2) u < R
  linarith

/-- The point of radius `r` in the direction `z` gives polar coordinates of the punctured
plane. -/
theorem isOpenEmbedding_polar :
    IsOpenEmbedding fun p : Circle × Ioi (0 : ℝ) => ((p.2 : ℝ) : ℂ) * (p.1 : ℂ) := by
  let e : Circle ≃ₜ Metric.sphere (0 : ℂ) 1 :=
    { toFun := fun z => ⟨(z : ℂ), mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)⟩
      invFun := fun z => ⟨(z : ℂ), z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  have h : (fun p : Circle × Ioi (0 : ℝ) => ((p.2 : ℝ) : ℂ) * (p.1 : ℂ)) =
      Subtype.val ∘ (homeomorphUnitSphereProd ℂ).symm ∘ (e.prodCongr (Homeomorph.refl _)) := by
    funext p
    simp only [Function.comp_apply, homeomorphUnitSphereProd]
    exact Complex.real_smul.symm
  rw [h]
  exact isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
    ((homeomorphUnitSphereProd ℂ).symm.isOpenEmbedding.comp
      (e.prodCongr (Homeomorph.refl _)).isOpenEmbedding)

/-- **Twisted polar collars.**  The map `((a, b), u) ↦ (a Z(u), ρ(u) b W(u))` of the product of
the torus with the line into `S¹ × ℂ` is an open embedding. -/
theorem isOpenEmbedding_polarCollar {ρ : ℝ → Ioi (0 : ℝ)} (hρ : IsOpenEmbedding ρ)
    {Z W : ℝ → Circle} (hZ : Continuous Z) (hW : Continuous W) :
    IsOpenEmbedding fun p : (Circle × Circle) × ℝ =>
      (p.1.1 * Z p.2, ((ρ p.2 : ℝ) : ℂ) * ((p.1.2 * W p.2 : Circle) : ℂ)) := by
  let shear : (Circle × Circle) × ℝ ≃ₜ Circle × (Circle × ℝ) :=
    { toFun := fun p => (p.1.1 * Z p.2, (p.1.2 * W p.2, p.2))
      invFun := fun p => ((p.1 * (Z p.2.2)⁻¹, p.2.1 * (W p.2.2)⁻¹), p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := ((continuous_fst.comp continuous_fst).mul (hZ.comp continuous_snd)).prodMk
        (((continuous_snd.comp continuous_fst).mul (hW.comp continuous_snd)).prodMk continuous_snd)
      continuous_invFun :=
        ((continuous_fst.mul (hZ.comp (continuous_snd.comp continuous_snd)).inv).prodMk
          ((continuous_fst.comp continuous_snd).mul
            (hW.comp (continuous_snd.comp continuous_snd)).inv)).prodMk
          (continuous_snd.comp continuous_snd) }
  exact ((IsOpenEmbedding.id (X := Circle)).prodMap
    (isOpenEmbedding_polar.comp ((IsOpenEmbedding.id (X := Circle)).prodMap hρ))).comp
      shear.isOpenEmbedding

/-- The torus `(ℝ/ℤ)²` as the product of two unit circles. -/
def torusHomeo : (Fin 2 → AddCircle (1 : ℝ)) ≃ₜ Circle × Circle :=
  Homeomorph.finTwoArrow.trans
    ((AddCircle.homeomorphCircle one_ne_zero).prodCongr (AddCircle.homeomorphCircle one_ne_zero))

end InstantonFloer
