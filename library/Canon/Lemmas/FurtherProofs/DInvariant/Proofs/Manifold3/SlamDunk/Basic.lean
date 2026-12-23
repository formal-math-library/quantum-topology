import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Manifold3.SurgeryTubeChange
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.SphereLinkingClass

/-!
# Coefficients and isotopies

The surgery coefficient is the fraction, not the pair: changing the signs of both numbers on some
components gives the same oriented surgery.  In the 3-sphere a surgery along zero-framed tubes
follows an isotopy of the link.

## Main results

* `FurtherProofs.DInvariant.Manifold3.IsOrientedDehnSurgery.neg_coefficients`: the sign of the
  pair.
* `FurtherProofs.DInvariant.Manifold3.IsOrientedDehnSurgery.exists_of_isotopicB`: isotopy. -/

open Set

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Knot.Tube

open _root_.Knot

open FurtherProofs.DInvariant

variable {n : ℕ} {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- In the sphere a tube is zero-framed exactly when its parallels do not link the components. -/
theorem isZeroFramed_iff_sphereLinkingNumber_corePair (T : Tube L) :
    T.IsZeroFramed ↔ ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = 0 :=
  forall_congr' fun i => T.abelianization_parallel_eq_one_iff i (T.parallelLoop i) fun _ => rfl

end FurtherProofs.DInvariant.Knot.Tube

namespace FurtherProofs.DInvariant.Manifold3

open _root_.Manifold3

open FurtherProofs.DInvariant

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
  {p q : Fin n → ℤ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- Changing the signs of both numbers of some coefficients gives the same surgery. -/
theorem IsOrientedDehnSurgery.neg_coefficients (h : IsOrientedDehnSurgery oY T p q oM)
    {p' q' : Fin n → ℤ}
    (hpq : ∀ i, p' i = p i ∧ q' i = q i ∨ p' i = -p i ∧ q' i = -q i) :
    IsOrientedDehnSurgery oY T p' q' oM := by
  classical
  obtain ⟨hM, hT, e, k, r, s, he, hes, heo, hks, hko, hcov, hdet, hglue⟩ := h
  set ε : Fin n → ℤ := fun i => if p' i = p i ∧ q' i = q i then 1 else -1 with hε
  have hε2 : ∀ i, ε i = 1 ∨ ε i = -1 := fun i => by
    simp only [hε]
    split_ifs <;> simp
  have hεp : ∀ i, p' i = ε i * p i ∧ q' i = ε i * q i := fun i => by
    simp only [hε]
    split_ifs with hi
    · simpa using hi
    · simpa using (hpq i).resolve_left hi
  have hεε : ∀ i, ε i * ε i = 1 := fun i => by rcases hε2 i with h | h <;> rw [h] <;> rfl
  set A : Fin n → (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) := fun i => angleChange (ε i) 0 0 (ε i) with hA
  refine ⟨hM, hT, e, fun i => k i ∘ A i, fun i => ε i * r i, fun i => ε i * s i, he, hes, heo,
    fun i => (hks i).comp (A i).contDiff.contMDiff, fun i x => ?_, ?_, fun i => ?_,
    fun i y t u θ hy => ?_⟩
  · refine Manifold.Orientation.PreservesAt.comp (g := k i) (f := A i) (hko i _)
      (preservesAt_angleChange ?_ x) ((hks i).mdifferentiableAt (by simp))
      (A i).differentiableAt.mdifferentiableAt
    have h1 : (ε i : ℝ) * ε i = 1 := by exact_mod_cast hεε i
    simp [h1]
  · refine eq_univ_of_forall fun x => ?_
    rcases (hcov ▸ mem_univ x : x ∈ _ ∪ _) with hx | hx
    · exact Or.inl hx
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hx
      refine Or.inr (mem_iUnion.2 ⟨i, A i z, congrArg (k i) ?_⟩)
      have h1 : (ε i : ℝ) * ε i - (0 : ℝ) * 0 = 1 := by
        rw [mul_zero, sub_zero]
        exact_mod_cast hεε i
      have h2 := angleChange_inv_apply h1 z
      rwa [neg_zero] at h2
  · rw [(hεp i).1, (hεp i).2]
    linear_combination (s i * p i - q i * r i) * hεε i + hdet i
  · have hk := hglue i y ((ε i : ℝ) * t) u ((ε i : ℝ) * θ) (by
      rw [hy, (hεp i).1, (hεp i).2]
      push_cast
      congr 1
      refine Prod.ext ?_ ?_
      · simp only
        ring
      · simp only
        congr 1
        ring)
    rw [hk]
    refine congrArg (k i) ?_
    simp only [hA]
    rw [angleChange_apply]
    refine Prod.ext (by simp) ?_
    rcases hε2 i with h1 | h1 <;> rw [h1] <;> apply Complex.ext <;>
      simp [Complex.exp_re, Complex.exp_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

/-- A surgery of the 3-sphere along zero-framed tubes follows an isotopy of the link. -/
theorem IsOrientedDehnSurgery.exists_of_isotopicB
    {L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {T : Knot.Tube L}
    (h : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q oM) (hT : T.IsZeroFramed)
    (hL : L.IsotopicB L') :
    ∃ T' : Knot.Tube L', T'.IsZeroFramed ∧
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' p q oM := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hL.exists_diffeomorph_family_sphere
  have hψo : ∀ u, (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (ψ u) :=
    fun u => (Manifold.sphereOrientation 3).preserves_of_diffeomorph_family ψ hψ hψ0 u
  have hT' : ((T.mapDiffeo (ψ 1)).copy L' fun i t => (hψ1 i t).symm).PreservesOrientation
      (Manifold.sphereOrientation 3) := fun i => (h.2.1.mapDiffeo (hψo 1)) i
  refine ⟨(T.mapDiffeo (ψ 1)).copy L' fun i t => (hψ1 i t).symm, ?_, ?_⟩
  · rw [Knot.Tube.isZeroFramed_iff_sphereLinkingNumber_corePair] at hT ⊢
    intro i
    rw [← hT i, ← (T.corePair i).sphereLinkingNumber_mapDiffeo (ψ 1) (hψo 1)]
    rfl
  · exact h.of_eqOn_closedBall hT' (ψ 1).symm
      ((hψo 1).of_inverse (ψ 1).apply_symm_apply ((ψ 1).contMDiff.mdifferentiable (by simp))
        ((ψ 1).symm.contMDiff.mdifferentiable (by simp)))
      fun i t w _ => (ψ 1).symm_apply_apply _

end FurtherProofs.DInvariant.Manifold3

end
