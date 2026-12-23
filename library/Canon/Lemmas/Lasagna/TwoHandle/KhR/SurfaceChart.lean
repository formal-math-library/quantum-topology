/-
Surfaces covered by one chart of the plane.
-/
import Canon.Lasagna.Filling
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Pullback
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The frames of a surface with one chart

If the points of a surface of `ℝ⁴` are the image of a connected set of the plane under an immersion
with a smooth left inverse, its frames are the images of the pairs of vectors of one sign of the
determinant.

## Main results

* `Lasagna.Surface.exists_sign_frames`.
-/

open scoped Manifold ContDiff Topology
open Module Set Function

noncomputable section

namespace Lasagna

/-- The determinant of two vectors of the plane. -/
def frameDet (u v : EuclideanSpace ℝ (Fin 2)) : ℝ := u 0 * v 1 - u 1 * v 0

/-- The bases which are positive for the orientation pulled back from the plane. -/
theorem orientation_eq_comap_iff {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) ∞ X]
    {h : X → EuclideanSpace ℝ (Fin 2)} (hh : ContMDiff (𝓡∂ 2) (𝓡 2) 1 h)
    (hb : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) h x)) (s : X)
    (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)) :
    b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)))
        (((Manifold.Orientation.euclidean 2).comap h hh hb).toFun s) ↔
      0 < frameDet (mfderiv (𝓡∂ 2) (𝓡 2) h s (b 0)) (mfderiv (𝓡∂ 2) (𝓡 2) h s (b 1)) := by
  let b₀ : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := b
  obtain ⟨A, hA, hA'⟩ := Manifold.Orientation.preserves_comap
    (Manifold.Orientation.euclidean 2) h hh hb s
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A
  have hL : ∀ v, L v = mfderiv (𝓡∂ 2) (𝓡 2) h s v := fun v => hA v
  set σ := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
  have key : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) L
      (b₀.reindex σ.symm).orientation =
      _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2)) σ.symm (b₀.map L).orientation := by
    rw [← Basis.orientation_map, ← Basis.orientation_reindex]
    congr 1
  have hdet : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det (b₀.map L) =
      frameDet (L (b₀ 0)) (L (b₀ 1)) := by
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix_apply, frameDet]
    ring
  have hstd : ((Manifold.Orientation.euclidean 2).comap h hh hb).toFun s =
      (b.reindex σ.symm).orientation ↔
      0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det (b₀.map L) := by
    rw [← Basis.orientation_eq_iff_det_pos]
    constructor
    · intro h
      refine ((_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2)) σ.symm).injective
        (key.symm.trans ?_)).symm
      exact (congrArg _ h.symm).trans hA'
    · intro h
      refine (_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) L).injective ?_
      exact hA'.trans ((congrArg _ h).trans key.symm)
  rw [show mfderiv (𝓡∂ 2) (𝓡 2) h s (b 0) = L (b₀ 0) from (hL _).symm,
    show mfderiv (𝓡∂ 2) (𝓡 2) h s (b 1) = L (b₀ 1) from (hL _).symm, ← hdet, ← hstd,
    Basis.orientation_reindex, ← _root_.Orientation.reindex_symm, Equiv.eq_symm_apply]
  exact eq_comm

/-- **The frames of a surface with one chart.** -/
theorem Surface.exists_sign_frames (S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
    {ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)}
    {φ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 2)}
    {U : Set (EuclideanSpace ℝ (Fin 4))} {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hφ : ContDiffOn ℝ ∞ φ U) (hψ : ContDiff ℝ ∞ ψ) (hSU : S.carrier ⊆ U)
    (hcar : S.carrier = ψ '' K) (hK : IsPreconnected K) (hinv : ∀ y, φ (ψ y) = y) :
    ∃ ε : ℝ, ε ≠ 0 ∧ S.frames = {p | ∃ y ∈ K, ∃ u v, 0 < ε * frameDet u v ∧
      p = (⟨ψ y, fderiv ℝ ψ y u⟩, ⟨ψ y, fderiv ℝ ψ y v⟩)} := by
  obtain ⟨X, _, _, _, _, _, o, i, ν, hi, hii, hid, -, -, -, hc, -, hf, -⟩ :=
    S.exists_parametrization'
  have hiU : ∀ s, i s ∈ U := fun s => hSU (hc.symm ▸ mem_range_self s)
  have hiK : ∀ s, φ (i s) ∈ K ∧ ψ (φ (i s)) = i s := fun s => by
    obtain ⟨y, hy, e⟩ := hcar.subset (hc.symm ▸ mem_range_self s : i s ∈ S.carrier)
    rw [← e, hinv]
    exact ⟨hy, rfl⟩
  let h : X → EuclideanSpace ℝ (Fin 2) := φ ∘ i
  have hh : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ h := (hφ.contMDiffOn).comp_contMDiff hi hiU
  have hd : ∀ s w, mfderiv (𝓡∂ 2) (𝓡 4) i s w =
      fderiv ℝ ψ (h s) (mfderiv (𝓡∂ 2) (𝓡 2) h s w) := fun s w => by
    have e := ((hψ.differentiable (by simp) (h s)).hasFDerivAt.hasMFDerivAt.comp s
      ((hh s).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [show ψ ∘ h = i from funext fun s => (hiK s).2] at e
    rw [e]
    rfl
  have hinj : ∀ s, Injective (mfderiv (𝓡∂ 2) (𝓡 2) h s) := fun s a b hab =>
    hid s (by rw [hd, hd, hab])
  have hb : ∀ s, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) h s) := fun s => by
    let f : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡∂ 2) (𝓡 2) h s
    have hfi : Injective f := hinj s
    exact ⟨hinj s, (LinearMap.surjective_of_injective (f := f.toLinearMap) hfi : Surjective f)⟩
  have : PreconnectedSpace X := ⟨by
    rw [(hi.continuous.isClosedEmbedding hii).isInducing.isPreconnected_image.symm, image_univ,
      ← hc, hcar]
    exact hK.image _ hψ.continuous.continuousOn⟩
  have h1 : ContMDiff (𝓡∂ 2) (𝓡 2) 1 h := hh.of_le (by simp)
  obtain ⟨ε, hε, hcrit⟩ : ∃ ε : ℝ, ε ≠ 0 ∧ ∀ s, ∀ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s),
      (b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (o.toFun s) ↔
      0 < ε * frameDet (mfderiv (𝓡∂ 2) (𝓡 2) h s (b 0))
        (mfderiv (𝓡∂ 2) (𝓡 2) h s (b 1))) := by
    rcases Manifold.Orientation.eq_or_eq_neg o
      ((Manifold.Orientation.euclidean 2).comap h h1 hb) with e | e
    · exact ⟨1, one_ne_zero, fun s b => by rw [one_mul, e, orientation_eq_comap_iff h1 hb]⟩
    · refine ⟨-1, by norm_num, fun s b => ?_⟩
      have hne : frameDet (mfderiv (𝓡∂ 2) (𝓡 2) h s (b 0))
          (mfderiv (𝓡∂ 2) (𝓡 2) h s (b 1)) ≠ 0 := by
        intro h0
        let L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
          LinearEquiv.ofBijective _ (hb s)
        let b₀ : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := b
        have hu := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.isUnit_det (b₀.map L)
        rw [Basis.det_apply, Matrix.det_fin_two] at hu
        refine hu.ne_zero ?_
        simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
          EuclideanSpace.basisFun_repr, Basis.map_apply]
        show (L (b₀ 0)) 0 * (L (b₀ 1)) 1 - (L (b₀ 1)) 0 * (L (b₀ 0)) 1 = 0
        rw [mul_comm ((L (b₀ 1)) 0)]
        exact h0
      rw [e, Manifold.Orientation.neg_toFun, _root_.Orientation.reindex_neg, neg_one_mul,
        neg_pos]
      rcases Basis.orientation_eq_or_eq_neg b (_root_.Orientation.reindex ℝ
        (TangentSpace (𝓡∂ 2) s) (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)))
        (((Manifold.Orientation.euclidean 2).comap h h1 hb).toFun s)) with e' | e'
      · have := (orientation_eq_comap_iff h1 hb s b).1 e'.symm
        exact iff_of_false (fun e'' => Module.Ray.ne_neg_self _ (e'.trans e''))
          (not_lt.2 this.le)
      · exact iff_of_true (by rw [e']; exact (neg_neg b.orientation).symm)
          (lt_of_le_of_ne (not_lt.1 fun hp => Module.Ray.ne_neg_self _
            (((orientation_eq_comap_iff h1 hb s b).2 hp).trans e')) hne)
  refine ⟨ε, hε, ?_⟩
  rw [hf]
  ext p
  constructor
  · rintro ⟨s, b, hbo, rfl⟩
    refine ⟨h s, (hiK s).1, _, _, (hcrit s b).1 hbo, ?_⟩
    rw [← hd, ← hd, show ψ (h s) = i s from (hiK s).2]
  · rintro ⟨y, hy, u, v, huv, rfl⟩
    obtain ⟨s, hs⟩ := hc.subset (hcar.symm.subset (mem_image_of_mem ψ hy))
    have hsy : h s = y := by simp only [h, comp_apply, hs, hinv]
    let L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearEquiv.ofBijective _ (hb s)
    have hli : LinearIndependent ℝ ![u, v] := by
      rw [LinearIndependent.pair_iff]
      intro a c e
      have e0 : a * u 0 + c * v 0 = 0 := by
        simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) e
      have e1 : a * u 1 + c * v 1 = 0 := by
        simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) e
      have hne : frameDet u v ≠ 0 := fun h0 => by rw [h0, mul_zero] at huv; exact lt_irrefl _ huv
      constructor
      · have : a * frameDet u v = 0 := by
          unfold frameDet
          linear_combination v 1 * e0 - v 0 * e1
        exact (mul_eq_zero.1 this).resolve_right hne
      · have : c * frameDet u v = 0 := by
          unfold frameDet
          linear_combination u 0 * e1 - u 1 * e0
        exact (mul_eq_zero.1 this).resolve_right hne
    let b₀ : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
      (basisOfLinearIndependentOfCardEqFinrank hli (by simp)).map L.symm
    let b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s) := b₀
    have hb0 : mfderiv (𝓡∂ 2) (𝓡 2) h s (b 0) = u := by
      show L (b₀ 0) = u
      simp [b₀]
    have hb1 : mfderiv (𝓡∂ 2) (𝓡 2) h s (b 1) = v := by
      show L (b₀ 1) = v
      simp [b₀]
    refine ⟨s, b, (hcrit s b).2 (by rw [hb0, hb1]; exact huv), ?_⟩
    rw [hd, hd, hb0, hb1, hsy, hs]

end Lasagna

end
