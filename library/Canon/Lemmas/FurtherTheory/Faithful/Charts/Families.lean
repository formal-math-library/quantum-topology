/-
Smoothness of the complex structures of a quantised moduli space in the point of Teichmüller space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.QuantumModuli
import Canon.Lemmas.FurtherTheory.Faithful.Charts.Smoothness

/-!
# The complex structures of the points of Teichmüller space are a smooth family

The complex structures of a smooth family of points of Teichmüller space have holomorphic
coordinates that are smooth in the parameter and the point of the moduli space together.  So these
complex structures depend smoothly on the parameter.

## Main definition

* `FurtherTheory.Faithful.HasHolomorphicFamilies`: the coordinates.

## Main results

* `FurtherTheory.Faithful.contMDiff_dFunction_complexStructure`: smoothness in the parameter and
  the point.
* `FurtherTheory.Faithful.contDiff_complexStructure`: smoothness in the parameter.
-/

open Filter Function FlatConnection QuantumRep.SUn Disproofs
open scoped ContDiff Manifold MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

/-- The complex structures of a smooth family of points of Teichmüller space have **holomorphic
coordinates**, near every point of the irreducible locus, that are smooth in the parameter and the
point together. -/
def HasHolomorphicFamilies (g n : ℕ) (d : ZMod n)
    [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)] : Prop :=
  ∀ (r : ℕ) (c : EuclideanSpace ℝ (Fin r) → SurfaceGroupExtension g →* SL(2, ℝ))
    (hc : ∀ t, IsTeichmullerPoint (c t)),
    (∀ x i j, ContDiff ℝ ∞ fun t => (markedGenerator (c t) x).1 i j) →
    ∀ J : EuclideanSpace ℝ (Fin r) → irreducibleModuli g n d →
      EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)),
    (∀ t m, IsRotationBy (IsHarmonicPair (c t) (hc t) m) (J t m)) → ∀ t₀ m₀,
      ∃ (N : ℕ) (ζ : EuclideanSpace ℝ (Fin r) → irreducibleModuli g n d → Fin N → ℂ),
        (∀ᶠ x in 𝓝 (t₀, m₀), ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin r)).prod
          (𝓡 (moduliDim g n))) 𝓘(ℝ, Fin N → ℂ) ∞
            (fun x : EuclideanSpace ℝ (Fin r) × irreducibleModuli g n d => ζ x.1 x.2) x) ∧
        Bijective (rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin N → ℂ) (ζ t₀) m₀) ∧
        ∀ᶠ x in 𝓝 (t₀, m₀), ∀ v,
          rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin N → ℂ) (ζ x.1) x.2 (J x.1 x.2 v) =
            Complex.I • rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin N → ℂ) (ζ x.1) x.2 v

/-- The complex structure of one point of Teichmüller space has holomorphic coordinates. -/
theorem HasHolomorphicFamilies.hasHolomorphicCoordinates {g n : ℕ} {d : ZMod n}
    [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
    (H : HasHolomorphicFamilies g n d) : HasHolomorphicCoordinates g n d := by
  intro h hh J hJ m₀
  obtain ⟨N, ζ, hζ, hb, hζJ⟩ := H 0 (fun _ => h) (fun _ => hh) (fun _ _ _ => contDiff_const)
    (fun _ => J) (fun _ => hJ) 0 m₀
  have h1 : Tendsto (fun m : irreducibleModuli g n d => ((0 : EuclideanSpace ℝ (Fin 0)), m))
      (𝓝 m₀) (𝓝 (0, m₀)) := (continuous_const.prodMk continuous_id).tendsto _
  exact ⟨N, ζ 0, (h1.eventually hζ).mono fun m hm =>
    ContMDiffAt.comp (g := fun x : EuclideanSpace ℝ (Fin 0) × irreducibleModuli g n d => ζ x.1 x.2)
      m hm (contMDiffAt_const.prodMk contMDiffAt_id), hb, h1.eventually hζJ⟩

/-- The coordinates for a family over any finite dimensional space of parameters. -/
theorem HasHolomorphicFamilies.exists_coordinates {g n : ℕ} {d : ZMod n}
    [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
    (H : HasHolomorphicFamilies g n d) {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] {c : T → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : ∀ t, IsTeichmullerPoint (c t))
    (hcs : ∀ x i j, ContDiff ℝ ∞ fun t => (markedGenerator (c t) x).1 i j)
    {J : T → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ]
      EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hJ : ∀ t m, IsRotationBy (IsHarmonicPair (c t) (hc t) m) (J t m)) (t₀ : T)
    (m₀ : irreducibleModuli g n d) :
    ∃ (N : ℕ) (ζ : T → irreducibleModuli g n d → Fin N → ℂ),
      (∀ᶠ x in 𝓝 (t₀, m₀), ContMDiffAt (𝓘(ℝ, T).prod (𝓡 (moduliDim g n))) 𝓘(ℝ, Fin N → ℂ) ∞
        (fun x : T × irreducibleModuli g n d => ζ x.1 x.2) x) ∧
      Bijective (rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin N → ℂ) (ζ t₀) m₀) ∧
      ∀ᶠ x in 𝓝 (t₀, m₀), ∀ v,
        rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin N → ℂ) (ζ x.1) x.2 (J x.1 x.2 v) =
          Complex.I • rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin N → ℂ) (ζ x.1) x.2 v := by
  set e : T ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ T)) := toEuclidean
  have he : ∀ t, e.symm (e t) = t := e.symm_apply_apply
  obtain ⟨N, ζ, hζ, hb, hζJ⟩ := H _ (fun t => c (e.symm t)) (fun t => hc _)
    (fun x i j => (hcs x i j).comp e.symm.contDiff) (fun t => J (e.symm t)) (fun t => hJ _) (e t₀)
      m₀
  have h1 : Tendsto (fun x : T × irreducibleModuli g n d => (e x.1, x.2)) (𝓝 (t₀, m₀))
      (𝓝 (e t₀, m₀)) := (e.continuous.prodMap continuous_id).tendsto _
  refine ⟨N, fun t => ζ (e t), (h1.eventually hζ).mono fun x hx => ?_, hb,
    (h1.eventually hζJ).mono fun x hx v => ?_⟩
  · exact ContMDiffAt.comp (g := fun x : EuclideanSpace ℝ (Fin (Module.finrank ℝ T)) ×
      irreducibleModuli g n d => ζ x.1 x.2) x hx
        ((e.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd x)
  · simpa only [he] using hx v

section Quantum

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}
  (H : letI := Q.charted; HasHolomorphicFamilies g n d) {T : Type*} [NormedAddCommGroup T]
  [NormedSpace ℝ T] [FiniteDimensional ℝ T] {c : T → SurfaceGroupExtension g →* SL(2, ℝ)}
  (hc : ∀ t, IsTeichmullerPoint (c t))
  (hcs : ∀ x i j, ContDiff ℝ ∞ fun t => (markedGenerator (c t) x).1 i j)

include H hcs

/-- **The complex structures of a smooth family of points of Teichmüller space are smooth** in the
parameter and the point of the moduli space together. -/
theorem contMDiff_dFunction_complexStructure {f : irreducibleModuli g n d → ℝ}
    (hf : Q.IsSmoothFunction f)
    {Y : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hY : letI := Q.charted; letI := Q.isManifold;
      ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
        fun m => (⟨m, Y m⟩ : TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d))) :
    letI := Q.charted
    ContMDiff (𝓘(ℝ, T).prod (𝓡 (moduliDim g n))) 𝓘(ℝ) ∞ fun x : T × irreducibleModuli g n d =>
      Q.dFunction f x.2 (Q.complexStructure (c x.1) (hc x.1) x.2 (Y x.2)) := by
  let := Q.charted
  have := Q.isManifold
  rintro ⟨t₀, m₀⟩
  obtain ⟨N, ζ, hζ, hb, hζJ⟩ := H.exists_coordinates hc hcs
    (J := fun t m => (Q.complexStructureData (c t) (hc t) m).1)
    (fun t m => (Q.complexStructureData (c t) (hc t) m).2) t₀ m₀
  exact contMDiffAt_rawDeriv_complexStructure
    (J := fun t m => Q.complexStructure (c t) (hc t) m) hζ hb hζJ (hf m₀) (hY m₀)

/-- The complex structures of a smooth family of points of Teichmüller space are smooth in the
parameter. -/
theorem contDiff_complexStructure (m : irreducibleModuli g n d)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    ContDiff ℝ ∞ fun t => Q.complexStructure (c t) (hc t) m v := by
  let := Q.charted
  have := Q.isManifold
  refine contDiff_iff_contDiffAt.2 fun t₀ => ?_
  obtain ⟨N, ζ, hζ, hb, hζJ⟩ := H.exists_coordinates hc hcs
    (J := fun t m => (Q.complexStructureData (c t) (hc t) m).1)
    (fun t m => (Q.complexStructureData (c t) (hc t) m).2) t₀ m
  exact contDiffAt_complexStructure (J := fun t m => Q.complexStructure (c t) (hc t) m) hζ hb hζJ v

end Quantum

end FurtherTheory.Faithful
