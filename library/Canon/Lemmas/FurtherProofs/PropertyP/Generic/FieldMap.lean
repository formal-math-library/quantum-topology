/-
Holonomies round closed paths, carried to a larger manifold with another frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathCover

/-!
# Holonomies in an open part

An open embedding of framed four-manifolds carries families of paths along.  The frames need not
correspond: it is enough that the matrix of the two frames is smooth and invertible.

## Main definitions

* `FurtherProofs.PropertyP.IsFramedMap G f e B φ`: the matrix of the frames is `B`.
* `FurtherProofs.PropertyP.PathFamily.map`: the image of a family of paths.

## Main results

* `FurtherProofs.PropertyP.IsHolonomyField.map`: holonomies on the larger manifold.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  {G : Type*} [Group G] [MulAction G M] [MulAction G L]
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 4 → (x : L) → TangentSpace J x}
  {B : L → Matrix (Fin 4) (Fin 4) ℝ} {φ : L → M} {q : G → ℍ[ℝ]}

variable (G) in
/-- The smooth injective map `φ` commutes with the group, and `B` is the matrix of the images of the
fields `f` in the frame `e`. -/
structure IsFramedMap (f : Fin 4 → (x : L) → TangentSpace J x)
    (e : Fin 4 → (x : M) → TangentSpace I x) (B : L → Matrix (Fin 4) (Fin 4) ℝ) (φ : L → M) :
    Prop where
  contMDiff : ContMDiff J I ∞ φ
  injective : Injective φ
  smul (g : G) (x : L) : φ (g • x) = g • φ x
  contMDiff_matrix (i k : Fin 4) : ContMDiff J 𝓘(ℝ) ∞ fun x => B x i k
  det_ne_zero (x : L) : (B x).det ≠ 0
  matrix_smul (g : G) (x : L) : B (g • x) = B x
  mfderiv_eq (i : Fin 4) (x : L) : mfderiv J I φ x (f i x) = ∑ k, B x i k • e k (φ x)

/-- The image of a family of paths. -/
def PathFamily.map (γ : PathFamily f G) (h : IsFramedMap G f e B φ) : PathFamily e G where
  coord := φ ∘ γ.coord
  matrix p := γ.matrix p * B (γ.coord p)
  domain := γ.domain
  box := γ.box
  path := γ.path
  element := γ.element
  contMDiff_coord := h.contMDiff.comp γ.contMDiff_coord
  contDiff_matrix i j := by
    simp_rw [Matrix.mul_apply]
    exact ContDiff.sum fun l _ => (γ.contDiff_matrix i l).mul
      ((h.contMDiff_matrix l j).comp γ.contMDiff_coord).contDiff
  det_matrix_ne_zero p := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (γ.det_matrix_ne_zero p) (h.det_ne_zero _)
  isOpen_domain := γ.isOpen_domain
  mfderiv_coord {p} hp i := by
    refine (congrArg (fun T : (Fin 4 → ℝ) →L[ℝ] E => T (Pi.single i 1)) (mfderiv_comp p
      (h.contMDiff.mdifferentiableAt (by simp))
      (γ.contMDiff_coord.mdifferentiableAt (by simp)))).trans
        ((congrArg (mfderiv J I φ (γ.coord p)) (γ.mfderiv_coord hp i)).trans ?_)
    rw [map_sum]
    simp only [map_smul, h.mfderiv_eq, Matrix.mul_apply, Finset.smul_sum, smul_smul,
      Finset.sum_smul]
    exact Finset.sum_comm
  isOpen_box := γ.isOpen_box
  isBounded_box := γ.isBounded_box
  contDiff_path := γ.contDiff_path
  path_zero := γ.path_zero
  deriv_path_ne_zero := γ.deriv_path_ne_zero
  add_path_mem := γ.add_path_mem
  coord_add_path hp := (congrArg φ (γ.coord_add_path hp)).trans (h.smul _ _)
  injOn_coord hs _ hp _ hp' hpp' := γ.injOn_coord hs hp hp' (h.injective hpp')

/-- A form along the images of the paths. -/
theorem PathFamily.along_map (γ : PathFamily f G) (h : IsFramedMap G f e B φ)
    (A : Fin 4 → M → ℍ[ℝ]) :
    (γ.map h).along A = γ.along fun i x => ∑ k, B x i k • A k (φ x) := by
  funext z
  have h1 : ∀ k, (γ.map h).velocity k z = ∑ l, γ.velocity l z * B (γ.point z) l k := fun k => by
    simp only [velocity, map, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, point, mul_assoc]
    exact Finset.sum_comm
  simp only [along, h1, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  rfl

/-- The components of a connection in the other frame. -/
theorem IsConnection.comp_framedMap {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A)
    (h : IsFramedMap G f e B φ) :
    IsConnection J q fun (i : Fin 4) x => ∑ k, B x i k • A k (φ x) := fun i =>
  ⟨contMDiff_finsetSum fun k _ => (h.contMDiff_matrix i k).smul ((hA k).1.comp h.contMDiff),
    fun x => Finset.sum_induction _ (fun z : ℍ[ℝ] => z.re = 0) (fun a b ha hb => by simp [ha, hb])
      rfl fun k _ => by simp [(hA k).2.1],
    fun g x => by
      simp only [h.matrix_smul, h.smul, (hA _).2.2 g, Finset.mul_sum, Finset.sum_mul,
        mul_smul_comm, smul_mul_assoc]⟩

/-- **Holonomies on the larger manifold.** -/
theorem IsHolonomyField.map {U : Set L} {π : L → ℝ} {u : (Fin 4 → L → ℍ[ℝ]) → L → ℍ[ℝ]}
    {u' : (Fin 4 → L → ℍ[ℝ]) → (Fin 4 → L → ℍ[ℝ]) → L → ℍ[ℝ]} (H : IsHolonomyField f q U π u u')
    (h : IsFramedMap G f e B φ) {σ : M → ℝ} {v : (Fin 4 → M → ℍ[ℝ]) → M → ℍ[ℝ]}
    {v' : (Fin 4 → M → ℍ[ℝ]) → (Fin 4 → M → ℍ[ℝ]) → M → ℍ[ℝ]}
    (hσ : ∀ x y, π x = π y → σ (φ x) = σ (φ y))
    (hv : ∀ A, ∀ x ∈ U, v A (φ x) = u (fun i x => ∑ k, B x i k • A k (φ x)) x)
    (hv' : ∀ A a, ∀ x ∈ U, v' A a (φ x) = u' (fun i x => ∑ k, B x i k • A k (φ x))
      (fun i x => ∑ k, B x i k • a k (φ x)) x) :
    IsHolonomyField e q (φ '' U) σ v v' where
  smul g := by
    rintro _ hA ⟨x, hx, rfl⟩
    rw [← h.smul, hv _ _ (H.smul_mem g hx), hv _ _ hx, H.smul g (hA.comp_framedMap h) hx]
  smul_deriv g := by
    rintro _ hA ha ⟨x, hx, rfl⟩
    rw [← h.smul, hv' _ _ _ (H.smul_mem g hx), hv' _ _ _ hx,
      H.smul_deriv g (hA.comp_framedMap h) (ha.comp_framedMap h) hx]
  smul_mem g := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨g • x, H.smul_mem g hx, h.smul g x⟩
  height_smul g := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← h.smul]
    exact hσ _ _ (H.height_smul g hx)
  exists_pathFamily := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨γ, ε, hε, hxγ, hγU, hπ, hu, hu'⟩ := H.exists_pathFamily hx
    have h1 : ∀ p ∈ γ.box, γ.coord p ∈ U := fun p hp => hγU (mem_image_of_mem _ hp)
    refine ⟨γ.map h, ε, hε, ?_, ?_, fun p hp s => hσ _ _ (hπ p hp s), fun A hA p hp => ?_,
      fun A a hA ha p hp => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := hxγ
      exact ⟨p, hp, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact mem_image_of_mem φ (h1 p hp)
    · refine Eq.trans ?_ ((hu _ (hA.comp_framedMap h) p hp).trans
        (congrArg (ε • ·) (hv A _ (h1 p hp)).symm))
      rw [PathFamily.holonomy, γ.along_map h]
      rfl
    · refine Eq.trans ?_ ((hu' _ _ (hA.comp_framedMap h) (ha.comp_framedMap h) p hp).trans
        (congrArg (ε • ·) (hv' A a _ (h1 p hp)).symm))
      rw [PathFamily.holonomyDeriv, γ.along_map h, γ.along_map h]
      rfl

end FurtherProofs.PropertyP
