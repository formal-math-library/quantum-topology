import Canon.Lemmas.Bordism.CollarGerm

/-!
# Germs of collar diffeomorphisms and isotopies

A germ `g` of diffeomorphism along the end of a collar `[0, ∞) × N` is, near the end, the level
map `p ↦ (p.1, (g p).2)` followed by the inverse of a height map `(s, y) ↦ (A (s, y), y)`.  Both
maps are joined to the identity by diffeotopies fixing the end and the far part of the collar:
the first by shrinking the height at which `g` is evaluated, the second by convex combinations of
heights.  Carried into a manifold by a collar they give diffeotopies of the manifold.

## Main definitions

* `StableMappingClass.IsCollarIsotopy Φ R`: a smooth path of diffeomorphisms of the collar from
  the identity, fixing the end and the points of height at least `R`.
-/

open Set Filter Topology Function Manifold

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.StableMappingClass

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type} [TopologicalSpace N] [ChartedSpace G N]

/-- The coordinate of the half line of a map into the collar with given height. -/
theorem halfLineCoord_mk_comp {α : Type*} {B : α → ℝ} (hB : ∀ a, 0 ≤ B a) :
    (fun a => halfLineCoord (halfLineMk (B a))) = B :=
  funext fun a => halfLineCoord_mk_of_nonneg (hB a)

/-- At the end the differential of the map with height `B` is injective exactly when the inward
derivative of the height is not zero. -/
theorem injective_mfderiv_prodMk_halfLineMk_iff {B : EuclideanHalfSpace 1 × N → ℝ}
    (hB : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ) ∞ B) (hnn : ∀ q, 0 ≤ B q) (y : N) :
    Injective (mfderiv ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J)
        (fun q : EuclideanHalfSpace 1 × N => (halfLineMk (B q), q.2)) (halfLineMk 0, y)) ↔
      mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun p : EuclideanHalfSpace 1 => B (p, y)) (halfLineMk 0)
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ≠ (0 : ℝ) := by
  set p₀ : EuclideanHalfSpace 1 × N := (halfLineMk 0, y) with hp₀
  set Ψ : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N :=
    fun q => (halfLineMk (B q), q.2) with hΨ
  have hΨd : MDifferentiableAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) Ψ p₀ :=
    (((contMDiff_halfLineMk_comp hB hnn).prodMk contMDiff_snd) p₀).mdifferentiableAt (by simp)
  have hBd : MDifferentiableAt ((𝓡∂ 1).prod J) 𝓘(ℝ) B p₀ := (hB p₀).mdifferentiableAt (by simp)
  set D : EuclideanSpace ℝ (Fin 1) × F →L[ℝ] EuclideanSpace ℝ (Fin 1) × F :=
    mfderiv ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) Ψ p₀ with hD
  set DB : EuclideanSpace ℝ (Fin 1) × F →L[ℝ] ℝ :=
    mfderiv ((𝓡∂ 1).prod J) 𝓘(ℝ) B p₀ with hDB
  have hfst : ∀ v, (D v).1 0 = DB v := by
    have h1 : HasMFDerivAt ((𝓡∂ 1).prod J) 𝓘(ℝ) (fun q => halfLineCoord (Ψ q).1) p₀
        (((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.fst ℝ _ F)).comp D) :=
      ((hasMFDerivAt_halfLineCoord (Ψ p₀).1).comp _ (hasMFDerivAt_fst (Ψ p₀))).comp _
        hΨd.hasMFDerivAt
    rw [show (fun q => halfLineCoord (Ψ q).1) = B from halfLineCoord_mk_comp hnn] at h1
    exact fun v => (congrArg (fun L : EuclideanSpace ℝ (Fin 1) × F →L[ℝ] ℝ => L v) h1.mfderiv).symm
  have hsnd : ∀ v, (D v).2 = v.2 := mfderiv_apply_snd_of_snd_eq hΨd fun _ => rfl
  have hcurve : ∀ w, mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun p : EuclideanHalfSpace 1 => B (p, y))
      (halfLineMk 0) w = DB (w, 0) := by
    intro w
    have h1 : HasMFDerivAt (𝓡∂ 1) ((𝓡∂ 1).prod J) (fun p => ((p, y) : EuclideanHalfSpace 1 × N))
        (halfLineMk 0) ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).prod 0) :=
      (hasMFDerivAt_id (halfLineMk 0)).prodMk (hasMFDerivAt_const y (halfLineMk 0))
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ => L w)
      (HasMFDerivAt.comp (f := fun p : EuclideanHalfSpace 1 => ((p, y) : EuclideanHalfSpace 1 × N))
        (halfLineMk 0) hBd.hasMFDerivAt h1).mfderiv
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ) with he
  suffices key : Injective D ↔ DB (e, 0) ≠ 0 from
    key.trans (Iff.of_eq (congrArg (fun r : ℝ => r ≠ 0) (hcurve e).symm))
  constructor
  · intro hinj h
    have h1 : D (e, 0) = 0 := by
      refine Prod.ext ?_ (hsnd _)
      ext i
      rw [Subsingleton.elim i 0]
      exact (hfst _).trans h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) × F => v.1 0)
      ((injective_iff_map_eq_zero D).1 hinj _ h1)
    simp [he] at h2
  · intro hne
    refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
    have hv2 : v.2 = 0 := by rw [← hsnd v, hv]; rfl
    have hv1 : v = (v.1 0) • ((e, 0) : EuclideanSpace ℝ (Fin 1) × F) := by
      refine Prod.ext ?_ (by simp [hv2])
      ext i
      rw [Subsingleton.elim i 0]
      simp [he]
    have h1 : (v.1 0) * DB (e, 0) = 0 := by
      rw [← smul_eq_mul, ← map_smul, ← hv1, ← hfst v, hv]
      rfl
    rw [hv1, (mul_eq_zero.1 h1).resolve_right hne, zero_smul]

end FurtherProofs.DInvariant.StableMappingClass
