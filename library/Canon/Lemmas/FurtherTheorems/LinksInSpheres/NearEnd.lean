/-
Surfaces that are products near an end, and shorter collars.
-/
import Canon.Lemmas.Manifold.ShrunkCollar
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.CollarFrames
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.Frames
import Canon.FurtherTheorems.LinksInSpheres.Cobordism

/-!
# Surfaces near an end

A surface that is a product near an end of a 4-manifold is a product in a whole collar of this end:
in a shorter one.

## Main results

* `FurtherTheorems.LinksInSpheres.IsProductNearEnd.exists_shrunkCollar`: the shorter collar.
-/

open scoped Manifold ContDiff EuclideanSpace Topology
open Set Function Metric Manifold FoamCat Lasagna

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- The zero vector of the line. -/
theorem single_zero : (EuclideanSpace.single (0 : Fin 1) (0 : ℝ) : EuclideanSpace ℝ (Fin 1)) = 0 :=
  PiLp.ext fun i => by simp

/-- The differential of a map into the half line from that of its coordinate. -/
theorem mfderiv_halfLine {E H A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace A] [ChartedSpace H A]
    {g : A → EuclideanHalfSpace 1} {x : A} (hg : MDifferentiableAt I (𝓡∂ 1) g x)
    {L : TangentSpace I x →L[ℝ] ℝ} (h : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y => halfLineCoord (g y)) x L)
    (u : TangentSpace I x) :
    mfderiv I (𝓡∂ 1) g x u =
      (EuclideanSpace.single (0 : Fin 1) (L u) : EuclideanSpace ℝ (Fin 1)) := by
  have h1 := HasMFDerivAt.comp x (hasMFDerivAt_halfLineCoord (g x)) hg.hasMFDerivAt
  have h2 := DFunLike.congr_fun (hasMFDerivAt_unique h1 h) u
  refine PiLp.ext fun i => ?_
  rw [Subsingleton.elim i 0, PiLp.single_apply, if_pos rfl]
  exact h2

variable {S W : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) S]
  [IsManifold (𝓡 3) ∞ S] [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (3 + 1)) W]
  [IsManifold (𝓡∂ (3 + 1)) ∞ W] {K : OrientedFramedLink (𝓡 3) S}
  {c c' : EuclideanHalfSpace 1 × S → W} {s : ℝ} {F : OrientedSurface (𝓡∂ (3 + 1)) W}

omit [IsManifold (𝓡 3) ∞ S] [IsManifold (𝓡∂ (3 + 1)) ∞ W] in
/-- Tangent vectors in a collar whose half line is moved by `φ`. -/
theorem tangentMap_halfLineMap (hc : MDifferentiable ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) c)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ t, 0 ≤ t → 0 ≤ φ t) (t : EuclideanHalfSpace 1) (x : S)
    (u : TangentSpace ((𝓡∂ 1).prod (𝓡 3)) (t, x)) :
    tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) (fun q => c (halfLineMap φ q.1, q.2)) ⟨(t, x), u⟩ =
      tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) c ⟨(halfLineMap φ t, x),
        (EuclideanSpace.single (0 : Fin 1) (u.1 0 * deriv φ (halfLineCoord t)), u.2)⟩ := by
  have h1 : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (halfLineMap φ) t :=
    ((contMDiff_halfLineMap hφ h0) t).mdifferentiableAt (n := ∞) (by simp)
  have h2 : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun y => halfLineCoord (halfLineMap φ y)) t _ :=
    ((HasMFDerivAt.comp t ((hφ.differentiable (by simp) _).hasDerivAt.hasFDerivAt).hasMFDerivAt
      (hasMFDerivAt_halfLineCoord t))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y =>
        halfLineCoord_map (h0 _ (halfLineCoord_nonneg y)))
  have h3 : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3))
      (fun q : EuclideanHalfSpace 1 × S => (halfLineMap φ q.1, q.2)) (t, x) _ :=
    (HasMFDerivAt.comp (t, x) h1.hasMFDerivAt (hasMFDerivAt_fst _)).prodMk (hasMFDerivAt_snd (t, x))
  refine (tangentMap_comp_at (⟨(t, x), u⟩ : TangentBundle ((𝓡∂ 1).prod (𝓡 3)) _) (hc _)
    h3.mdifferentiableAt).trans ?_
  congr 1
  refine congrArg (Bundle.TotalSpace.mk (halfLineMap φ t, x)) ?_
  refine (DFunLike.congr_fun h3.mfderiv u).trans ?_
  exact Prod.ext (mfderiv_halfLine h1 h2 u.1) rfl

omit [IsManifold (𝓡 3) ∞ S] in
/-- The direction of the collar may be scaled. -/
theorem scale_frame {t : EuclideanHalfSpace 1} {v : TangentBundle (𝓡 3) S}
    (h : (tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) c ⟨(t, v.proj),
        (EuclideanSpace.single (0 : Fin 1) s, (0 : EuclideanSpace ℝ (Fin 3)))⟩,
      tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) c
        ⟨(t, v.proj), ((0 : EuclideanSpace ℝ (Fin 1)), v.2)⟩) ∈ F.frames) {a : ℝ} (ha : 0 < a) :
    (tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) c ⟨(t, v.proj),
        (EuclideanSpace.single (0 : Fin 1) (a * s), (0 : EuclideanSpace ℝ (Fin 3)))⟩,
      tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) c
        ⟨(t, v.proj), ((0 : EuclideanSpace ℝ (Fin 1)), v.2)⟩) ∈ F.frames := by
  refine (mem_frames_iff h).2 ⟨a, 0, 0, 1, by simpa using ha, ?_, by simp⟩
  rw [zero_smul, add_zero, ← map_smul]
  congr 1
  refine Prod.ext (PiLp.ext fun i => ?_) (smul_zero a).symm
  rw [Subsingleton.elim i 0]
  change (EuclideanSpace.single (0 : Fin 1) (a * s) : EuclideanSpace ℝ (Fin 1)) 0 =
    (a • (EuclideanSpace.single (0 : Fin 1) s : EuclideanSpace ℝ (Fin 1))) 0
  simp

/-- A surface that is a product in a whole collar is one near the end. -/
theorem IsProductInCollar.isProductNearEnd (h : IsProductInCollar K c s F) :
    IsProductNearEnd K c s F :=
  ⟨1, one_pos, fun t _ => ⟨fun _ => h.1 _, h.2 t⟩⟩

/-- A surface that is a product near an end is a product in each collar that is short enough. -/
theorem IsProductNearEnd.exists_shrunkCollar (h : IsProductNearEnd K c s F)
    (hc : MDifferentiable ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ δ', 0 < δ' → δ' ≤ δ → IsProductInCollar K (shrunkCollar c δ') s F := by
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ, hδ, fun δ' hδ' hle => ⟨fun p => ?_, fun t v hv => ?_⟩⟩
  · exact (h _ ((halfLineCoord_halfLineMap_shrink_lt hδ' p.1).trans_le hle)).1 p.2
  · have key := tangentMap_halfLineMap hc (SmoothReparam.contDiff_shrink δ')
      (fun t ht => SmoothReparam.shrink_nonneg hδ' ht) t v.proj
    refine mem_of_eq_of_mem (Prod.ext
      ((key (EuclideanSpace.single (0 : Fin 1) s, (0 : EuclideanSpace ℝ (Fin 3)))).trans ?_)
      ((key ((0 : EuclideanSpace ℝ (Fin 1)), v.2)).trans ?_))
      (scale_frame ((h _ ((halfLineCoord_halfLineMap_shrink_lt hδ' t).trans_le hle)).2 v hv)
        (SmoothReparam.deriv_shrink_pos hδ' (halfLineCoord t)))
    · simp [mul_comm]
    · simp [single_zero]

end FurtherTheorems.LinksInSpheres

end
