/-
Exteriors of equivalent links in the 3-sphere.
-/
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Knot.TubeAmbient
import Canon.Lemmas.Knot.TubeExteriorMap
import Canon.Lemmas.Knot.TubeFraming
import Canon.Lemmas.Manifold.Orientation.Descent

/-!
# Exteriors of equivalent links in the 3-sphere

Equivalent oriented links in the 3-sphere have the same exterior, whatever the tubes: an
orientation-preserving diffeomorphism of the sphere carries one exterior onto the other, each
boundary torus onto the corresponding one and each meridian onto the corresponding meridian.

* `Knot.Tube.SameExterior`: the correspondence of exteriors.
* `Knot.Tube.sameExterior_of_equivalent`: the theorem.
* `Knot.Tube.SameExterior.exists_diffeomorph`: what it does to exteriors and meridians.
* `Knot.Tube.exists_diffeomorph_of_isotopicB`: the diffeomorphism of isotopic links, numbering
  kept.
-/

open scoped Manifold ContDiff
open Metric Set

namespace Knot.Tube

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n : ℕ} {L L' : Link (𝓡 3) S3 n}

/-- Two tubes of links in the 3-sphere have the same exterior if an orientation-preserving
diffeomorphism of the sphere carries, along a bijection of the components, the solid tori of the
first, twisted, onto those of the second as parametrized. -/
def SameExterior {m : ℕ} {L : Link (𝓡 3) S3 n} {L' : Link (𝓡 3) S3 m} (T : Tube L)
    (T' : Tube L') : Prop :=
  ∃ (e : Fin m ≃ Fin n) (k : Fin n → ℤ) (Φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3),
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ ∧
    ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Φ (T.twist k (e i) (t, w)) = T' i (t, w)

/-- Two orientation-preserving tubes of one link in the 3-sphere: an orientation-preserving
diffeomorphism carries the solid tori of the first, twisted, onto those of the second. No
component is reflected, since a reflection would reverse the effect of a twist on the linking
number with the parallel. -/
private theorem exists_diffeomorph_twist_of_preserves (A B : Tube L)
    (hA : A.PreservesOrientation (Manifold.sphereOrientation 3))
    (hB : B.PreservesOrientation (Manifold.sphereOrientation 3)) :
    ∃ (k : Fin n → ℤ) (Ξ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3),
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ ∧
      ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (A.twist k i (t, w)) = B i (t, w) := by
  obtain ⟨S, G, k, ε, Ξ, -, -, -, -, hΞo, hΞ⟩ := A.exists_diffeomorph_twist B
  have htw : ∀ (C : Tube L) (l : Fin n → ℤ) (i : Fin n) (t : ℝ) (w : ℂ),
      C.twist l i (t, w) = C i (t, Complex.exp ((l i : ℂ) * (t : ℂ) * Complex.I) * w) := by
    intro C l i t w
    rfl
  have hcore : ∀ (i : Fin n) (t : ℝ), Ξ (L.toFun i t) = L.toFun i t := by
    intro i t
    have h := hΞ i t 0 (by simp)
    simp only [map_zero, ite_self, mul_zero] at h
    exact (congrArg (fun x => Ξ x) (A.core' i t)).symm.trans (h.trans (B.core' i t))
  let C : Tube L := (A.mapDiffeo Ξ).copy L fun i t => (hcore i t).symm
  have hC : C.PreservesOrientation (Manifold.sphereOrientation 3) :=
    (PreservesOrientation.mapDiffeo (T := A) hA (hΞo _) :)
  have hCB : ∀ (i : Fin n) (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
      C i (t, Complex.exp ((k i : ℂ) * (t : ℂ) * Complex.I) *
        if ε i = true then w else (starRingEnd ℂ) w) = B i (t, w) := hΞ
  have hε : ∀ i, ε i = true := by
    intro i
    by_contra hi
    have hpair : ∀ P Q : Tube L, (∀ t : ℝ, P i (t, 1) = Q i (t, 1)) →
        P.corePair i = Q.corePair i := by
      intro P Q h
      have hf : (P.corePair i).toFun = (Q.corePair i).toFun := by
        funext j t
        revert j
        have hc : P i (t, 0) = Q i (t, 0) := (P.core' i t).trans (Q.core' i t).symm
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · simp [corePair, P.core' i t, Q.core' i t]
        · simpa [corePair] using h t
      generalize P.corePair i = p at hf ⊢
      generalize Q.corePair i = q at hf ⊢
      cases p
      cases q
      cases hf
      rfl
    have h0 : (C.twist k).corePair i = B.corePair i := by
      refine hpair _ _ fun t => ?_
      have h := hCB i t 1 (by simp)
      rw [if_neg hi, map_one] at h
      rw [htw]
      exact h
    have h1 : (C.twist fun j => k j - 1).corePair i = (B.twist fun _ => 1).corePair i := by
      refine hpair _ _ fun t => ?_
      have hw : Complex.exp (((k i - 1 : ℤ) : ℂ) * (t : ℂ) * Complex.I) * 1 =
          Complex.exp ((k i : ℂ) * (t : ℂ) * Complex.I) *
            (starRingEnd ℂ) (Complex.exp (((1 : ℤ) : ℂ) * (t : ℂ) * Complex.I) * 1) := by
        simp only [mul_one]
        rw [← Complex.exp_conj, ← Complex.exp_add]
        congr 1
        simp only [map_mul, map_intCast, Complex.conj_ofReal, Complex.conj_I]
        push_cast
        ring
      have hn : ‖Complex.exp (((1 : ℤ) : ℂ) * (t : ℂ) * Complex.I) * 1‖ = 1 := by
        rw [mul_one, Int.cast_one, one_mul, Complex.norm_exp_ofReal_mul_I]
      have h := hCB i t _ hn.le
      rw [if_neg hi, ← hw] at h
      rw [htw, htw]
      exact h
    have e0 := sphereLinkingNumber_corePair_twist_of_preservesOrientation hC k i
    have e1 := sphereLinkingNumber_corePair_twist_of_preservesOrientation hC
      (fun j => k j - 1) i
    have e2 := sphereLinkingNumber_corePair_twist_of_preservesOrientation hB (fun _ => 1) i
    rw [h0] at e0
    rw [h1] at e1
    beta_reduce at e1 e2
    omega
  refine ⟨k, Ξ, hΞo _, fun i t w hw => ?_⟩
  have h := hΞ i t w hw
  rw [if_pos (hε i)] at h
  rw [htw]
  exact h

/-- Isotopic links in the 3-sphere: an orientation-preserving diffeomorphism carries the solid
tori of the first tube, twisted, onto those of the second as parametrized, component by
component. -/
private theorem exists_diffeomorph_twist_of_isotopicB (T : Tube L) (T' : Tube L')
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hT' : T'.PreservesOrientation (Manifold.sphereOrientation 3)) (h : L.IsotopicB L') :
    ∃ (k : Fin n → ℤ) (Φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3),
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ ∧
      ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Φ (T.twist k i (t, w)) = T' i (t, w) := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := h.exists_diffeomorph_family_sphere
  have hψo := Manifold.Orientation.preserves_of_diffeomorph_family
    (Manifold.sphereOrientation 3) ψ hψ hψ0 1
  let T₁ : Tube L' := (T.mapDiffeo (ψ 1)).copy L' fun i t => (hψ1 i t).symm
  have hT₁ : T₁.PreservesOrientation (Manifold.sphereOrientation 3) :=
    (PreservesOrientation.mapDiffeo (T := T) hT hψo :)
  obtain ⟨k, Ξ, hΞo, hΞ⟩ := exists_diffeomorph_twist_of_preserves T₁ T' hT₁ hT'
  refine ⟨k, (ψ 1).trans Ξ,
    hΞo.comp hψo (Ξ.mdifferentiable (by simp)) ((ψ 1).mdifferentiable (by simp)),
    fun i t w hw => ?_⟩
  rw [← hΞ i t w hw, twist_apply, twist_apply]
  rfl

/-- **Equivalent links in the 3-sphere have the same exterior**, whatever the
orientation-preserving tubes. -/
theorem sameExterior_of_equivalent (T : Tube L) (T' : Tube L')
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hT' : T'.PreservesOrientation (Manifold.sphereOrientation 3)) (h : L.Equivalent L') :
    T.SameExterior T' := by
  obtain ⟨σ, hiso⟩ := h
  obtain ⟨k, Φ, hΦo, hΦ⟩ := exists_diffeomorph_twist_of_isotopicB
    (T.relabel σ.toEmbedding fun _ => false) T' (fun i => hT (σ i)) hT' hiso
  refine ⟨σ, k ∘ σ.symm, Φ, hΦo, fun i t w hw => ?_⟩
  rw [← hΦ i t w hw, twist_apply, twist_apply, Function.comp_apply, Equiv.symm_apply_apply]
  rfl

/-- A map carrying the twisted solid tori onto those of a second tube along a numbering carries
the exterior, the boundary tori and the meridian discs. -/
private theorem image_eq_of_twist {m : ℕ} {L' : Link (𝓡 3) S3 m} (T : Tube L) (T' : Tube L')
    (e : Fin m ≃ Fin n) (k : Fin n → ℤ) (Φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hΦ : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Φ (T.twist k (e i) (t, w)) = T' i (t, w)) :
    Φ '' T.exterior = T'.exterior ∧
      (∀ i, Φ '' T.boundaryTorus (e i) = T'.boundaryTorus i) ∧
      ∀ i (w : ℂ), ‖w‖ ≤ 1 → Φ (T (e i) (0, w)) = T' i (0, w) := by
  have hS : ∀ i {S : Set ℂ}, (∀ w ∈ S, ‖w‖ ≤ 1) →
      Φ '' (T.twist k (e i) '' (univ ×ˢ S)) = T' i '' (univ ×ˢ S) := by
    intro i S hS
    rw [← image_comp]
    exact image_congr fun p hp => hΦ i p.1 p.2 (hS _ hp.2)
  refine ⟨?_, fun i => ?_, fun i w hw => ?_⟩
  · have hopen : Φ '' T.openTube = T'.openTube := by
      rw [← T.openTube_twist k, openTube, openTube, image_iUnion]
      exact (e.surjective.iUnion_comp fun j => Φ '' _).symm.trans
        (iUnion_congr fun i => hS i fun w hw => (mem_ball_zero_iff.1 hw).le)
    rw [exterior, exterior, ← hopen]
    exact image_compl_eq Φ.bijective
  · rw [← T.boundaryTorus_twist k]
    exact hS i fun w hw => (mem_sphere_zero_iff_norm.1 hw).le
  · rw [← T.twist_apply_zero k]
    exact hΦ i 0 w hw

/-- **Isotopic links in the 3-sphere have the same exterior, numbering kept**: an
orientation-preserving diffeomorphism of the sphere carries one exterior onto the other and the
meridian disc of each component onto that of the same component, as parametrized. -/
theorem exists_diffeomorph_of_isotopicB (T : Tube L) (T' : Tube L')
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hT' : T'.PreservesOrientation (Manifold.sphereOrientation 3)) (h : L.IsotopicB L') :
    ∃ Φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ ∧
      Φ '' T.exterior = T'.exterior ∧
      ∀ i (w : ℂ), ‖w‖ ≤ 1 → Φ (T i (0, w)) = T' i (0, w) := by
  obtain ⟨k, Φ, hΦo, hΦ⟩ := exists_diffeomorph_twist_of_isotopicB T T' hT hT' h
  have hi := image_eq_of_twist T T' (Equiv.refl _) k Φ hΦ
  exact ⟨Φ, hΦo, hi.1, hi.2.2⟩

/-- The diffeomorphism of tubes with the same exterior carries the exterior onto the exterior,
boundary tori onto boundary tori and meridian discs onto meridian discs as parametrized. -/
theorem SameExterior.exists_diffeomorph {m : ℕ} {L' : Link (𝓡 3) S3 m} {T : Tube L}
    {T' : Tube L'} (h : T.SameExterior T') :
    ∃ (e : Fin m ≃ Fin n) (Φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3),
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ ∧
      Φ '' T.exterior = T'.exterior ∧
      (∀ i, Φ '' T.boundaryTorus (e i) = T'.boundaryTorus i) ∧
      ∀ i (w : ℂ), ‖w‖ ≤ 1 → Φ (T (e i) (0, w)) = T' i (0, w) := by
  obtain ⟨e, k, Φ, hΦo, hΦ⟩ := h
  exact ⟨e, Φ, hΦo, image_eq_of_twist T T' e k Φ hΦ⟩

end Knot.Tube
