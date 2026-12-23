/-
Lengths of theta functions on the moduli space of flat connections.
-/
import Canon.Lemmas.Goldman.Symplectic.FundamentalChain
import Canon.Lemmas.FurtherProofs.ThetaMetric.QuotientForm
import Canon.Lemmas.FurtherProofs.ThetaMetric.TraceForm
import Canon.Lemmas.FurtherProofs.ThetaMetric.Vacua
import Canon.Lemmas.FurtherProofs.ThetaMetric.VacuumLength
import Canon.StatementNotions.PairingForm

/-!
# Lengths of theta functions

The theta function of covectors `lam`, a determinant of equations on the sections of a flat bundle,
is the value of a vacuum at a word that glues the bundle.  So the lengths of vacua give lengths of
the theta functions on the manifold of classes of representations in a compact group, for a metric
whose Chern form is a multiple of the symplectic form, by the level and the trace form of `V`.

## Main results

* `ThetaMetric.exists_isThetaLength`: the lengths of the theta functions.
-/

noncomputable section

open FlatConnection Goldman LaszloLoops LaszloRoute LaszloTheta QuantumRep.SUn StatementNotions
open UpperHalfPlane
open scoped Manifold ContDiff MatrixGroups Topology

namespace ThetaMetric

variable {g N n q r : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {xs : Fin q → ℍ}

/-- Conjugate representations have conjugate composites with `V`. -/
theorem toModuli_rep_conj {π G : Type*} [Group π] [Group G]
    {V : G →* Matrix.specialUnitaryGroup (Fin N) ℂ} {e : π ≃* SurfaceGroup g} (k : G) (φ : π →* G) :
    (rep V e ((MulAut.conj k).toMonoidHom.comp φ)).toModuli = (rep V e φ).toModuli := by
  refine Quotient.sound ⟨ConjAct.toConjAct (V k), Subtype.ext (funext fun o => ?_)⟩
  show V k * (rep V e φ).1 o * (V k)⁻¹ = _
  cases o <;> simp [rep]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {oS : Manifold.Orientation (𝓡 2) S} {x : S}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G]
  {V : G →* Matrix.specialUnitaryGroup (Fin N) ℂ}
  {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)} {m : ℕ}
  {e : (FundamentalGroup S x)ᵐᵒᵖ ≃* SurfaceGroup g} {d : ℕ} {M : Type} [TopologicalSpace M]
  [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
  {U : Set ((FundamentalGroup S x)ᵐᵒᵖ →* G)} {p : U → M}
  {J : ∀ y : M, TangentSpace (𝓡 d) y →L[ℝ] TangentSpace (𝓡 d) y}
  {w : (y : M) → TangentSpace (𝓡 d) y [⋀^Fin 2]→L[ℝ] ℝ}

/-- **The lengths of the theta functions.** -/
theorem exists_isThetaLength (hg : 2 ≤ g) (hN : 2 ≤ N) (hh : IsTeichmullerPoint h) (hr : 0 < r)
    (hn : IsGoodDegree (mirrorMarking h) N n) (hq : q = r * functionCount (mirrorMarking h) n)
    (hx : ∀ i, (xs i : ℂ) ∉ markedOrbit (mirrorMarking h)) (hV : Continuous V)
    (hm : IsTraceForm V B m) (he : IsOppositeMarking oS e)
    (hw : IsPairingForm 𝓘(ℝ, E) (𝓡 d) oS ((4 * Real.pi ^ 2)⁻¹ • B) p w)
    (hJ : IsPeriodRotation E h (fun φ : U => rep V e φ.1) p J) :
    ∃ f : (Fin q → Fin r → ℂ) → M → ℝ,
      IsThetaLength h n xs (fun φ : U => rep V e φ.1) p J (fun y => (r * m) • w y) f := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨Ψ, hΨ, hΨr⟩ := exists_thetaVacua hg hN hh hn hq hx
  obtain ⟨L, hL, hLc, hLf⟩ := exists_vacuumLength hg hN hh hr
  have hp := hw.isSmoothQuotient
  let s := Function.surjInv hp.surjective
  have hf : ∀ lam (φ : U), L (Ψ lam) (rep V e (s (p φ)).1) = L (Ψ lam) (rep V e φ.1) :=
    fun lam φ => by
      obtain ⟨k, hk⟩ := (hp.eq_iff (s (p φ)) φ).1 (Function.surjInv_eq hp.surjective _)
      refine hLc _ (hΨ lam) _ _ ?_
      rw [← hk, toModuli_rep_conj]
  refine ⟨fun lam y => L (Ψ lam) (rep V e (s y).1), fun {lam lam'} hlam hlam' {φ} hker {D} hD => ?_,
    fun {lam} hlam {φ} hker => ?_⟩
  · obtain ⟨v, hv⟩ := exists_glues hg hh (rep V e φ.1)
    obtain ⟨h0, h1⟩ := hΨr hlam hv hker
    have h2 := hL _ (hΨ lam) _ (hΨ lam') _ v hv
    rw [h1 hlam' hD, norm_mul, mul_pow, ← mul_assoc] at h2
    rw [hf, hf, mul_comm]
    exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 h0)) h2
  · obtain ⟨v, hv⟩ := exists_glues hg hh (rep V e φ.1)
    obtain ⟨h0, -⟩ := hΨr hlam hv hker
    refine eq_extDeriv_of_isLengthAt hp hV hJ (L := L (Ψ lam))
      (f := fun y => L (Ψ lam) (rep V e (s y).1)) (hf lam) (k := r) (fun hρ hρφ => ?_)
      fun a b ha0 hb0 ha hb => ?_
    · exact hLf _ (hΨ lam) hρ (hρφ ▸ hv) h0
    · obtain ⟨g', hg'⟩ := hw.isClosedSurface
      obtain ⟨c, hc⟩ := exists_isFundamentalGroupCycle (x := x) oS hg'
      have h1 := hw.apply_eq c hc φ a b ha0 hb0 ha hb
      have h2 := mul_cupPairing_eq hV hm he hc (a := fun t => (a t).1) (b := fun t => (b t).1)
        (by rw [ha0, hb0]) ha hb
      rw [ContinuousAlternatingMap.smul_apply, h1, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
      rw [ha0] at h2
      rw [h2]
      ring

end ThetaMetric

end
