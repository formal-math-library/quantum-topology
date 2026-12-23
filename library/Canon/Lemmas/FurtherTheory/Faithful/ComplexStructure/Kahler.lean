/-
The moduli space of flat SU(n)-connections is a Kähler manifold for every point of Teichmüller
space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicChart
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Compatible

/-!
# The Kähler manifolds of the points of Teichmüller space

The complex structure `-*` of a point of Teichmüller space preserves the symplectic form of Atiyah
and Bott, which is positive for it, and it has complex coordinates near every point of the
irreducible locus.

## Main results

* `FurtherTheory.Faithful.IsModuliAtlas.exists_coordinates`: the coordinates.
* `FurtherTheory.Faithful.IsModuliAtlas.exists_kahler`: the Kähler manifold.
-/

open Filter Function FlatConnection QuantumRep.SUn Disproofs
open scoped ContDiff Manifold MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

/-- An injective real linear map into `ℂ ^ N` that intertwines some map with multiplication by `i`
becomes bijective after a complex linear map. -/
theorem exists_bijective_comp {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    {D : E →ₗ[ℝ] Fin N → ℂ} (hD : Injective D) {J : E → E} (hJ : ∀ v, D (J v) = Complex.I • D v) :
    ∃ (r : ℕ) (L : (Fin N → ℂ) →ₗ[ℂ] Fin r → ℂ), Bijective fun v => L (D v) := by
  let W : Submodule ℂ (Fin N → ℂ) :=
    { LinearMap.range D with
      smul_mem' := by
        rintro c _ ⟨v, rfl⟩
        refine ⟨c.re • v + c.im • J v, ?_⟩
        rw [map_add, map_smul, map_smul, hJ]
        conv_rhs => rw [← Complex.re_add_im c]
        rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul] }
  obtain ⟨p, hp⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  have hp' : ∀ w : W, p w = w := LinearMap.congr_fun hp
  let e := (Module.finBasis ℂ W).equivFun
  refine ⟨_, e.toLinearMap ∘ₗ p, fun v v' h => hD ?_, fun y => ?_⟩
  · have h1 : p (D v) = p (D v') := e.injective h
    exact congrArg Subtype.val ((hp' ⟨D v, v, rfl⟩).symm.trans (h1.trans (hp' ⟨D v', v', rfl⟩)))
  · obtain ⟨v, hv⟩ := (e.symm y).2
    refine ⟨v, ?_⟩
    have h1 : p (D v) = e.symm y := by rw [hv, hp']
    exact (congrArg e h1).trans (e.apply_symm_apply y)

variable {g n : ℕ} {d : ZMod n}
  [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)]

namespace IsModuliAtlas

variable (hA : IsModuliAtlas g n d) (hg : 2 ≤ g) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  (hh : IsTeichmullerPoint h)
include hA hg

/-- The complex structure of a point of Teichmüller space has **complex coordinates** near every
point of the irreducible locus. -/
theorem exists_coordinates {J : irreducibleModuli g n d →
      EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hJ : ∀ m, IsRotationBy (IsHarmonicPair h hh m) (J m)) (m₀ : irreducibleModuli g n d) :
    ∃ (r : ℕ) (ζ : irreducibleModuli g n d → Fin r → ℂ),
      Bijective (rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin r → ℂ) ζ m₀) ∧
        ∀ᶠ m in 𝓝 m₀, ContMDiffAt (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin r → ℂ) ∞ ζ m ∧
          ∀ v, rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin r → ℂ) ζ m (J m v) =
            Complex.I • rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin r → ℂ) ζ m v := by
  obtain ⟨N, ζ, hζ, h0⟩ := exists_holomorphicFamily hA hg (P := ℝ) (c := fun _ => h) (q₀ := 0)
    (.of_forall fun _ => hh) (.of_forall fun _ _ _ _ => contDiffAt_const) m₀
  replace hζ := ((continuous_const.prodMk continuous_id).tendsto m₀).eventually hζ
  have hs : ∀ᶠ m in 𝓝 m₀, ContMDiffAt (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin N → ℂ) ∞
      (fun m => ζ (0, m)) m := hζ.mono fun m hm =>
    hm.1.comp m (contMDiffAt_const.prodMk contMDiffAt_id)
  obtain ⟨r, L, hL⟩ := exists_bijective_comp
    (D := (rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin N → ℂ) (fun m => ζ (0, m)) m₀).toLinearMap)
    ((injective_iff_map_eq_zero _).2 h0) (hζ.self_of_nhds.2 hh (J m₀) (hJ m₀))
  let L' : (Fin N → ℂ) →L[ℝ] Fin r → ℂ := L.toContinuousLinearMap.restrictScalars ℝ
  have h1 : ∀ᶠ m in 𝓝 m₀, ∀ v, rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin r → ℂ)
      (fun m => L (ζ (0, m))) m v =
        L (rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin N → ℂ) (fun m => ζ (0, m)) m v) :=
    hs.mono fun m hm v => congrArg
      (fun T : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] Fin r → ℂ => T v)
      (L'.hasMFDerivAt.comp m (hm.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  refine ⟨r, fun m => L (ζ (0, m)), ?_, ?_⟩
  · rwa [funext h1.self_of_nhds]
  · filter_upwards [hζ, hs, h1] with m h2 h3 h4
    exact ⟨L'.contMDiff.contMDiffAt.comp m h3, fun v => by
      rw [h4, h4, ← map_smul]
      exact congrArg L (h2.2 hh (J m) (hJ m) v)⟩

/-- **The Kähler manifold of a point of Teichmüller space**: on the irreducible locus with the form
`Ω` of Atiyah and Bott the rotation of the harmonic classes by `-*` preserves `Ω`, which is
positive for it, and has complex coordinates. -/
theorem exists_kahler {Ω : Π m : irreducibleModuli g n d, TangentSpace (𝓡 (moduliDim g n)) m →L[ℝ]
      TangentSpace (𝓡 (moduliDim g n)) m →L[ℝ] ℝ}
    (hΩ : ∀ (γ γ' : ℝ → IrreducibleRep g n d) (hγ : IsSmoothRepCurve γ)
      (hγ' : IsSmoothRepCurve γ') (h : γ 0 = γ' 0), Ω (γ 0).toModuli
        (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ))
        (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ' t).toModuli) 0 (1 : ℝ) :
          EuclideanSpace ℝ (Fin (moduliDim g n))) =
        atiyahBottPairing (hγ.velocityCocycle rfl) (hγ'.velocityCocycle h.symm)) :
    ∃ J : Π m : irreducibleModuli g n d, TangentSpace (𝓡 (moduliDim g n)) m →L[ℝ]
        TangentSpace (𝓡 (moduliDim g n)) m,
      (∀ m, IsRotationBy (IsHarmonicPair h hh m) (J m)) ∧
      (∀ m v w, Ω m (J m v) (J m w) = Ω m v w) ∧ (∀ m v, v ≠ 0 → 0 < Ω m v (J m v)) ∧
      ∀ m₀, ∃ (r : ℕ) (ζ : irreducibleModuli g n d → Fin r → ℂ),
        Bijective (rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin r → ℂ) ζ m₀) ∧
          ∀ᶠ m in 𝓝 m₀, ContMDiffAt (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin r → ℂ) ∞ ζ m ∧
            ∀ v, rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin r → ℂ) ζ m (J m v) =
              Complex.I • rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin r → ℂ) ζ m v := by
  choose J hJ using hA.exists_isRotationBy hg hh
  have hΩ' : IsAtiyahBottForm 1 Ω := fun γ γ' hγ hγ' h =>
    (hΩ γ γ' hγ hγ' h).trans (one_mul _).symm
  refine ⟨J, hJ, fun m v w => ?_, fun m v hv => ?_, hA.exists_coordinates hg hh hJ⟩ <;>
    obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_toModuli.surjective m <;>
    obtain ⟨L, hL⟩ := hA.exists_isTangentMap (two_pos.trans_le hg) ρ
  · exact symplecticForm_rotation hL hΩ' hg hh (hJ _) v w
  · exact symplecticForm_rotation_pos hL hΩ' hg one_pos hh (hJ _) hv

end IsModuliAtlas

end FurtherTheory.Faithful

end
