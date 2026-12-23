/-
The shapes of the complete hyperbolic structure are unique.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.WhiteheadRigidity
import Canon.Lemmas.KnotResurgence.GeometricVolume
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.RepresentationVolume.CrossRatio
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.HolonomyIdentification.Rigidity

/-!
# Uniqueness of the geometric shapes

Two systems of lifts of the tetrahedra of an ideal triangulation for one complete hyperbolic
structure differ by elements of its group, and near a vertex both go into the horoballs at its point
at infinity.  So the points at infinity differ by the same elements, and the shapes agree.  By
Mostow–Prasad rigidity two structures of finite volume differ by an isometry, which moves the lifts
for one to lifts for the other.  If it reverses orientation the shapes are complex conjugates, which
the sign of the volume excludes.

## Main results

* `FurtherNotions.UnorderedGluing.IsLifted.exists_moebiusAtInfinity_eq`: the lifts for one structure.
* `TuraevViro.GluedTetrahedra.IsGeometricShape.unique`: the geometric shapes are unique.
-/

noncomputable section

open Hyperbolic Hyperbolic.UpperHalfSpace Hyperbolic.CompleteStructure Matrix
open FurtherNotions FurtherNotions.UnorderedGluing TuraevViro TuraevViro.GluedTetrahedra
open TuraevViro.IdealDeveloping
open scoped ComplexConjugate MatrixGroups OnePoint

namespace FurtherNotions.UnorderedGluing

variable {N : Type*} [TopologicalSpace N] {T : GluedTetrahedra N} {hI : ∀ t a, T.ideal t a}
  {S S' : CompleteStructure (InteriorSpace T)}
  {str str' : T.Tet → OpenTruncated → Hyperbolic.UpperHalfSpace}
  {q q' : T.Tet → Fin 4 → OnePoint ℂ}

/-- **Lifts for one structure** differ by elements of the group, and so do their points at
infinity. -/
theorem IsLifted.exists_moebiusAtInfinity_eq {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)}
    {a b : Fin k → ℂ} (hL : IsLifted hI S str q) (hL' : IsLifted hI S str' q') (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) (t : T.Tet) :
    ∃ A : SL(2, ℂ), ∀ i, moebiusAtInfinity A (q t i) = q' t i := by
  let _ := cuspAction hΓ
  have cov := S.proj_isQuotientCoveringMap.isCoveringMap
  have : ContractibleSpace OpenTruncated :=
    convex_openTruncated.contractibleSpace ⟨middle.1, middle.2⟩
  obtain ⟨γ, hγ, e⟩ := S.proj_eq_iff_exists_mem.1
    ((hL.proj t middle).trans (hL'.proj t middle).symm)
  have hstr : ∀ x, γ (str t x) = str' t x := congrFun (cov.eq_of_comp_eq
    (γ.continuous.comp (hL.continuous t)) (hL'.continuous t) (funext fun x =>
      (S.proj_apply_of_mem hγ _).trans ((hL.proj t x).trans (hL'.proj t x).symm)) middle e)
  refine ⟨(lift hΓ).toFun ⟨γ, hγ⟩, fun i => ?_⟩
  obtain ⟨c, hc, h₁⟩ := hL.exists_forall_mem_above hΓ h 1
  obtain ⟨c', hc', h₂⟩ := hL'.exists_forall_mem_above hΓ h 1
  obtain ⟨x, hx⟩ := exists_openTruncated_gt i (max_lt hc hc')
  obtain ⟨p, hp, hpx⟩ := h₁ t x i ((le_max_left _ _).trans_lt hx)
  obtain ⟨p', hp', hpx'⟩ := h₂ t x i ((le_max_right _ _).trans_lt hx)
  have h₃ := (h.smul_mem_above hΓ 1 ⟨γ, hγ⟩ p _).2 hpx
  rw [show (⟨γ, hγ⟩ : S.Γ) • str t x = str' t x from hstr x] at h₃
  rw [← hp, ← hp', ← h.eq_of_mem_above hΓ le_rfl le_rfl h₃ hpx']
  rfl

/-- **Lifts for a second structure** are lifts for the first one after a homeomorphism over the
identity that conjugates the groups as a Möbius transformation does. -/
theorem IsLifted.comap (hL : IsLifted hI S' str' q')
    (F : Hyperbolic.UpperHalfSpace ≃ₜ Hyperbolic.UpperHalfSpace)
    (hF : ∀ p, S'.proj (F p) = S.proj p) {B : SL(2, ℂ)}
    (hB : ∀ δ ∈ S'.Γ, ∃ γ ∈ S.Γ, δ = moebius B * γ * (moebius B)⁻¹ ∧ ∀ p, F (γ p) = δ (F p)) :
    IsLifted hI S (fun t x => F.symm (str' t x)) fun t i => moebiusAtInfinity B⁻¹ (q' t i) where
  continuous t := F.symm.continuous.comp (hL.continuous t)
  proj t x := by rw [← hF, F.apply_symm_apply, hL.proj]
  face f := by
    obtain ⟨A, hA, h₁, h₂⟩ := hL.face f
    obtain ⟨γ, hγ, e, h₃⟩ := hB _ hA
    have hγ' : moebius (B⁻¹ * A * B) = γ := by
      rw [map_mul, map_mul, map_inv, e]
      group
    refine ⟨B⁻¹ * A * B, hγ' ▸ hγ, fun x hx => ?_, fun i hi => ?_⟩
    · rw [hγ', ← h₁ x hx, Homeomorph.eq_symm_apply, h₃, F.apply_symm_apply]
    · rw [← h₂ i hi, ← moebiusAtInfinity_mul, ← moebiusAtInfinity_mul, mul_inv_cancel_right]

end FurtherNotions.UnorderedGluing

namespace TuraevViro.GluedTetrahedra

/-- Shapes with the same ideal vertices up to Möbius transformations are equal. -/
theorem eq_of_moebiusAtInfinity_idealVertices {A B : SL(2, ℂ)} {z w : ℂ}
    (h : ∀ i, moebiusAtInfinity A (idealVertices z i) = moebiusAtInfinity B (idealVertices w i)) :
    z = w := by
  rw [← crossRatio_idealVertices z, ← crossRatio_idealVertices w, ← crossRatio_moebiusAtInfinity A,
    h, h, h, h, crossRatio_moebiusAtInfinity]

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {z w : T.Tet → ℂ}

/-- **The geometric shapes are unique.** -/
theorem IsGeometricShape.unique (hz : T.IsGeometricShape z) (hw : T.IsGeometricShape w) :
    z = w := by
  obtain ⟨hT, hz0, S, x₀, ρ, hvol, hρ, hdev⟩ := hz
  obtain ⟨-, hw0, S', x₁, σ, hvol', hσ, hdev'⟩ := hw
  obtain ⟨str, g, hL⟩ := FurtherNotions.UnorderedGluing.exists_isLifted (hI := hT.1.1) hρ hdev
  obtain ⟨str', g', hL'⟩ := FurtherNotions.UnorderedGluing.exists_isLifted (hI := hT.1.1) hσ hdev'
  obtain ⟨θ, F, hF, hFθ⟩ := FurtherTheory.ChernSimons.exists_mulEquiv_lift_id S S'
  obtain ⟨K, hK⟩ := VolumeConjecture.Expansion.SmallKnots.exists_conj_of_mulEquiv S S' hvol.ne
    hvol'.ne θ
  have hΓ := hρ.isOriented
  obtain ⟨k, m, l, c, a, b, h⟩ := Checks.ChernSimonsMetric.exists_isCuspCoordinates hΓ hvol.ne
  obtain ⟨B, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection K
  · have hL₁ := hL'.comap F hF (B := B) fun δ hδ => by
      obtain ⟨γ, hγ⟩ := θ.surjective ⟨δ, hδ⟩
      have e : (θ γ).1 = δ := congrArg Subtype.val hγ
      exact ⟨γ.1, γ.2, e ▸ hK γ, fun p => e ▸ hFθ γ p⟩
    funext t
    obtain ⟨A, hA⟩ := hL.exists_moebiusAtInfinity_eq hL₁ hΓ h t
    refine eq_of_moebiusAtInfinity_idealVertices (A := A * g t) (B := B⁻¹ * g' t) fun i => ?_
    rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul, hA]
  · have hL₁ := hL'.mirror.comap (S := S) (F.trans reflection.toHomeomorph)
      (fun p => (proj_moved_apply S' _ _).trans (hF p))
      (B := SpecialLinearGroup.map (starRingEnd ℂ) B) fun δ hδ => by
        obtain ⟨δ, hδ, rfl⟩ := hδ
        obtain ⟨γ, hγ⟩ := θ.surjective ⟨δ, hδ⟩
        have e : (θ γ).1 = δ := congrArg Subtype.val hγ
        refine ⟨γ.1, γ.2, ?_, fun p => ?_⟩
        · rw [← e, hK, ← reflection_mul_moebius_mul_reflection]
          simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, _root_.mul_inv_rev, mul_assoc,
            inv_eq_of_mul_eq_one_right reflection_mul_reflection]
        · show reflection (F (γ.1 p)) = reflection (δ (reflection⁻¹ (reflection (F p))))
          rw [IsometryEquiv.inv_apply_self, hFθ, e]
    have hconj : z = fun t => conj (w t) := funext fun t => by
      obtain ⟨A, hA⟩ := hL.exists_moebiusAtInfinity_eq hL₁ hΓ h t
      refine eq_of_moebiusAtInfinity_idealVertices (A := A * g t)
        (B := (SpecialLinearGroup.map (starRingEnd ℂ) B)⁻¹ *
          SpecialLinearGroup.map (starRingEnd ℂ) (g' t)) fun i => ?_
      rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul, hA, ← Mirror.moebiusAtInfinity_conj]
      congr 2
      fin_cases i <;> simp [idealVertices]
    rw [hconj] at hz0
    simp only [KashaevVolumeConjecture.blochWigner_conj, Finset.sum_neg_distrib] at hz0
    linarith

end TuraevViro.GluedTetrahedra

end
