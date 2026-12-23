/-
Balls in which a link is the picture of a crossing, seen in a chart over the plane.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Squeeze
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.VerticalChart

/-!
# A contracted ball in a chart over the plane

## Main result

* `FurtherProofs.SingularCube.exists_diffeomorph_apply_eq_squeeze`: a contracted ball is the image
  of a ball in the chart under a diffeomorphism that keeps the arcs.
-/

open Diagram Metric Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SingularCube

/-- The contraction commutes with the shifts along the first axis. -/
theorem squeeze_add (δ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    squeeze δ (p + h • EuclideanSpace.single 0 1) =
      squeeze δ p + h • EuclideanSpace.single 0 1 := by
  ext k
  fin_cases k <;> simp [squeeze]
  ring

/-- The contraction is smooth. -/
theorem contDiff_squeeze (δ : ℝ) : ContDiff ℝ ∞ (squeeze δ) := by
  have hk (i : Fin 3) : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i :=
    contDiff_euclidean.1 contDiff_id i
  have h1 := ((hk 1).add (hk 2)).div_const 2
  have h2 := ((hk 2).sub (hk 1)).div_const 2
  have hp := contDiff_pictureHeight
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  · exact ((((hk 0).sub (hp.comp h1)).add (hp.comp h2)).add (hp.comp (contDiff_const.mul h1))).sub
      (hp.comp (contDiff_const.mul h2))
  · exact contDiff_const.mul (hk 1)
  · exact contDiff_const.mul (hk 2)

/-- **A contracted ball seen in a chart.**  If a chart over the plane runs over the same part of the
plane as a contracted ball and agrees with it on the arcs, then the ball is the image of a ball in
the chart under a diffeomorphism that keeps the arcs. -/
theorem exists_diffeomorph_apply_eq_squeeze
    {φ ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hψ : IsColumnChart ψ)
    (hφ : Skein.IsOrientedBall (Manifold.Orientation.euclidean 3) φ) (hv : IsVerticalChart φ)
    {δ : ℝ}
    (h1 : ∀ p, |p 1| ≤ 1 → |p 2| ≤ 1 → vertProj (ψ p) = vertProj (φ (squeeze δ p)))
    (h2 : ∀ p ∈ longArcs, |p 2| ≤ 1 → ψ p = φ (squeeze δ p)) :
    ∃ (Θ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
      (C : Set (EuclideanSpace ℝ (Fin 3))), IsCompact C ∧ (∀ p ∉ C, Θ p = p) ∧
        (∀ p, Θ p ∈ longArcs ↔ p ∈ longArcs) ∧
          ∀ p, ‖p‖ ≤ 31 / 32 → ψ (Θ p) = φ (squeeze δ p) := by
  obtain ⟨a, ha, hs⟩ := hψ.exists_shift
  have hφs : ContDiff ℝ ∞ φ := hφ.1.contDiff
  have hψs : ContDiff ℝ ∞ ψ := hψ.isOrientedBall.1.contDiff
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let τ : EuclideanSpace ℝ (Fin 3) → ℝ := fun p => (φ (squeeze δ p) 2 - ψ p 2) / a
  have hτ : ContDiff ℝ ∞ τ :=
    ((contDiff_euclidean.1 (hφs.comp (contDiff_squeeze δ)) 2).sub
      (contDiff_euclidean.1 hψs 2)).div_const a
  have key (p : EuclideanSpace ℝ (Fin 3)) (h : ℝ) : τ (p + h • e) =
      τ p + (φ (squeeze δ p + h • e) 2 - φ (squeeze δ p) 2) / a - h := by
    simp only [τ, e, squeeze_add, hs]
    simp
    field_simp
    ring
  let f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun s p => p + (s * τ p) • e
  have hfk (s : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : f s p 1 = p 1 ∧ f s p 2 = p 2 := by
    simp [f, e]
  have hinj {s : ℝ} (h0 : s ∈ Icc (0 : ℝ) 1) : Injective (f s) := by
    have hlt (p : EuclideanSpace ℝ (Fin 3)) {h : ℝ} (hh : 0 < h) : f s p 0 < f s (p + h • e) 0 := by
      have h3 := div_pos (sub_pos.2 (hv (squeeze δ p) h hh).2) ha
      have h4 : f s (p + h • e) 0 - f s p 0 = (1 - s) * h +
          s * ((φ (squeeze δ p + h • e) 2 - φ (squeeze δ p) 2) / a) := by
        simp only [f, key]
        simp [e]
        ring
      rcases h0.1.eq_or_lt with h5 | h5
      · rw [← sub_pos, h4, ← h5]
        simpa
      · rw [← sub_pos, h4]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h0.2) hh.le) (mul_pos h5 h3)
    intro p q hpq
    have hq (p q : EuclideanSpace ℝ (Fin 3)) (hpq : f s p = f s q) : q = p + (q 0 - p 0) • e := by
      have h3 := (hfk s p).1.symm.trans ((congrArg (· 1) hpq).trans (hfk s q).1)
      have h4 := (hfk s p).2.symm.trans ((congrArg (· 2) hpq).trans (hfk s q).2)
      ext k
      fin_cases k <;> simp [e, h3, h4]
    rcases lt_trichotomy (p 0) (q 0) with h | h | h
    · have h3 := hlt p (sub_pos.2 h)
      rw [← hq p q hpq, hpq] at h3
      exact (lt_irrefl _ h3).elim
    · have h3 := hq p q hpq
      rwa [h, sub_self, zero_smul, add_zero, eq_comm] at h3
    · have h3 := hlt q (sub_pos.2 h)
      rw [← hq q p hpq.symm, hpq] at h3
      exact (lt_irrefl _ h3).elim
  have hfs : ContDiff ℝ ∞ (uncurry f) :=
    contDiff_snd.add ((contDiff_fst.mul (hτ.comp contDiff_snd)).smul contDiff_const)
  have hder {s : ℝ} (h0 : s ∈ Icc (0 : ℝ) 1) (p : EuclideanSpace ℝ (Fin 3)) :
      Bijective (fderiv ℝ (f s) p) := by
    have hd (v : EuclideanSpace ℝ (Fin 3)) :
        fderiv ℝ (f s) p v = v + (s * fderiv ℝ τ p v) • e := by
      have h3 := ((hasFDerivAt_id (𝕜 := ℝ) p).add (((hτ.differentiable (by simp)
        p).hasFDerivAt.const_mul s).smul_const e)).fderiv
      exact congrArg (· v) h3
    have hl {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hg : ContDiff ℝ ∞ g)
        (q : EuclideanSpace ℝ (Fin 3)) :
        HasDerivAt (fun t : ℝ => g (q + t • e)) (fderiv ℝ g q e) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq 0 (hg.differentiable (by simp) q).hasFDerivAt
        (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add q) (by simp)
    have hde : -1 < fderiv ℝ τ p e := by
      obtain ⟨κ, hκ, hκ1, -⟩ := exists_fderiv_single hφ hv (squeeze δ p)
      have h3 : HasDerivAt (fun t : ℝ => τ (p + t • e)) (fderiv ℝ τ p e) 0 :=
        HasFDerivAt.comp_hasDerivAt_of_eq 0 (hτ.differentiable (by simp) p).hasFDerivAt
          (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p) (by simp)
      have h4 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0
        (hl hφs (squeeze δ p))
      have h5 : HasDerivAt (fun t : ℝ => τ (p + t • e)) (κ / a - 1) 0 := by
        simp only [key]
        refine ((((h4.sub_const _).div_const a).const_add _).sub
          (hasDerivAt_id (0 : ℝ))).congr_deriv ?_
        simp [e, hκ1]
      rw [h3.unique h5]
      linarith [div_pos hκ ha]
    have hi : Injective (fderiv ℝ (f s) p) := (injective_iff_map_eq_zero _).2 fun v hv0 => by
      rw [hd] at hv0
      set c := s * fderiv ℝ τ p v
      have h3 : v = -c • e := by rw [neg_smul, eq_neg_of_add_eq_zero_left hv0]
      have h4 : c * (1 + s * fderiv ℝ τ p e) = 0 := by
        have h5 : c = s * fderiv ℝ τ p (-c • e) := congrArg (s * fderiv ℝ τ p ·) h3
        rw [map_smul, smul_eq_mul] at h5
        linear_combination h5
      have h5 : 0 < 1 + s * fderiv ℝ τ p e := by
        rcases h0.1.eq_or_lt with h5 | h5
        · rw [← h5, zero_mul, add_zero]
          exact one_pos
        · linarith [mul_lt_mul_of_pos_left hde h5, h0.2]
      rw [h3, (mul_eq_zero.1 h4).resolve_right h5.ne', neg_zero, zero_smul]
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  have hW {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ 31 / 32) (k : Fin 3) : |p k| < 1 :=
    (PiLp.norm_apply_le p k).trans_lt (hp.trans_lt (by norm_num))
  have hfix (s : ℝ) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ longArcs) (hp2 : |p 2| ≤ 1) :
      f s p = p := by
    simp only [f, τ, h2 p hp hp2, sub_self, zero_div, mul_zero, zero_smul, add_zero]
  have hWo : IsOpen {p : EuclideanSpace ℝ (Fin 3) | |p 1| < 1 ∧ |p 2| < 1} :=
    (isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt (by fun_prop) continuous_const)
  obtain ⟨Θ, ρ, hΘ, -, -, hΘA, -, -, hρ, -, hΘf⟩ :=
    Manifold.exists_supportedFamily_extending_fixing (K := closedBall 0 (31 / 32))
      (W := {p : EuclideanSpace ℝ (Fin 3) | |p 1| < 1 ∧ |p 2| < 1}) (O := univ) (V := ∅) (f := f)
      (A₀ := longArcs) (isCompact_closedBall _ _)
      hWo
      (fun p hp => ⟨hW (mem_closedBall_zero_iff.1 hp) 1, hW (mem_closedBall_zero_iff.1 hp) 2⟩)
      hfs.contDiffOn (fun y _ => by simp [f])
      isOpen_univ isOpen_empty (fun _ _ h => h.1.elim) (fun s hs => (hinj hs).injOn)
      (fun s hs y _ => hder hs y) (fun _ _ _ _ => Or.inl (mem_univ _)) isClosed_longArcs
      (fun s _ p hp => hfix s hp.1 hp.2.2.le)
      (fun s hs p hp hfp => by
        have h3 := hfix s hfp (by
          rw [(hfk s p).2]
          exact (hW (mem_closedBall_zero_iff.1 hp) 2).le)
        rwa [hinj hs h3] at hfp)
  obtain ⟨-, -, ⟨Θ', hΘ', hinv⟩, C, hC, -, hCΘ⟩ := id hΘ
  have hiff (p : EuclideanSpace ℝ (Fin 3)) : Θ 1 p ∈ longArcs ↔ p ∈ longArcs :=
    ⟨fun h => by rwa [(hΘ.bijective 1).1 (hΘA 1 _ h)] at h, fun h => by rwa [hΘA 1 p h]⟩
  refine ⟨⟨⟨Θ 1, Θ' 1, fun x => (hinv 1 x).1, fun x => (hinv 1 x).2⟩, (hΘ.contDiff 1).contMDiff,
    (hΘ'.comp (contDiff_const.prodMk contDiff_id)).contMDiff⟩, C, hC, hCΘ 1, hiff, fun p hp => ?_⟩
  have h3 : Θ 1 p = p + τ p • e := by
    rw [hΘf.self_of_nhdsSet p (mem_closedBall_zero_iff.2 hp), hρ]
    simp only [f, one_mul]
  refine (congrArg ψ h3).trans ((hs p (τ p)).trans (eq_of_vertProj_eq_of_apply_two_eq ?_ ?_))
  · rw [← h1 p (hW hp 1).le (hW hp 2).le, ← vertProjL_apply, map_add, vertProjL_apply]
    ext k
    fin_cases k <;> simp [vertProjL_apply, vertProj]
  · simp [τ]
    field_simp
    ring

end FurtherProofs.SingularCube
