import Canon.Bridge.Proofs.Cluster.ThetaBases.Existence
import Canon.Lemmas.Cluster.Scattering.ClusterUnique
import Canon.Lemmas.Cluster.Scattering.Mutation.Family

/-!
# Families of wall functions and cluster scattering diagrams

The proofs describe a cluster scattering diagram by its wall functions: a series for every primitive
normal and every point, consistent and with given values far along every hyperplane
(`Cluster.IsClusterFamily`).  The official notion `Cluster.ScatteringDiagram.IsClusterDiagram` is
about a set of walls.  The families of the proofs are the rescaled wall functions of the official
cluster diagrams, up to their values at the points that lie on several hyperplanes.

## Main results

* `Published2.Links.ClusterScattering.isClusterFamily_iff`: the families, for a given diagram.
* `Published2.Links.ClusterScattering.isClusterFamily_iff_exists`: each comes from a diagram.
-/

namespace Published2.Links.ClusterScattering

open Cluster ScatteringDiagram

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {K : Type*}
  [Field K] [CharZero K] {d : ι → ℕ+} {F F' : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries K}

/-- Two cluster families of the same matrix and multipliers have the same series at every generic
point of every hyperplane. -/
theorem eq_of_isClusterFamily (hF : IsClusterFamily B d F) (hF' : IsClusterFamily B d F')
    {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {y : ι → ℝ} (hy : IsGenericOn (wallNormal n) y) :
    F n y = F' n y := by
  refine PowerSeries.ext fun j => ?_
  have hid : Units.map (RingHom.id K).toMonoidHom (1 : Kˣ) = 1 := map_one _
  refine IsConsistentFamily.map_coeff_eq (RingHom.id K) hF.consistent (hid.symm ▸ hF'.consistent)
    (fun n i => (wallExponent B n i : ℝ)) (fun n => by
      rw [intPairing_intCast, dotProduct_comm, wallExponent_dotProduct_wallNormal hF.skew,
        Int.cast_zero]) (fun n y hn _ j _ => ?_) hn hy j
  obtain ⟨T₁, hT₁⟩ := hF.far n hn y j
  obtain ⟨T₂, hT₂⟩ := hF'.far n hn y j
  refine ⟨max T₁ T₂, fun T hT hgen => ?_⟩
  rw [RingHom.id_apply, hT₁ T ((le_max_left _ _).trans hT) hgen,
    hT₂ T ((le_max_right _ _).trans hT) hgen]

/-- Series with constant coefficient one that agree with a cluster family at the generic points form
a cluster family. -/
theorem isClusterFamily_congr (hF : IsClusterFamily B d F)
    (h1 : ∀ n y, PowerSeries.constantCoeff (F' n y) = 1)
    (h : ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y : ι → ℝ, IsGenericOn (wallNormal n) y →
      F' n y = F n y) : IsClusterFamily B d F' := by
  refine ⟨hF.skew, hF.multipliers, ⟨h1, fun γ γ' hγ hγ' h0 h1' ν ts ts' n n' hts hts' m => ?_⟩,
    fun n hn y j => ?_⟩
  · have key : ∀ {γ : ℝ → ι → ℝ} (_ : IsGenericPath γ) {ts : List ℝ} {n : ℝ → ex →₀ ℕ}
        (_ : IsCrossingTimes γ ν.degree ts n),
        MvPowerSeries.coeff ν (eventProduct B (1 : Kˣ) (ts.map (crossingEvent F' γ n)) m) =
          MvPowerSeries.coeff ν (eventProduct B (1 : Kˣ) (ts.map (crossingEvent F γ n)) m) := by
      intro γ hγ ts n hts
      simpa using map_coeff_eventProduct_crossingEvent (φ := RingHom.id K) (q := (1 : Kˣ)) h1
        (fun n hn y hy j => by rw [h n hn y hy, RingHom.id_apply]) hγ hts m ν
    rw [key hγ hts, key hγ' hts']
    exact hF.consistent.2 γ γ' hγ hγ' h0 h1' ν ts ts' n n' hts hts' m
  · obtain ⟨T₀, hT₀⟩ := hF.far n hn y j
    exact ⟨T₀, fun T hT hgen => by rw [h n hn _ hgen, hT₀ T hT hgen]⟩

/-- For an official cluster diagram, the cluster families of its matrix and multipliers are the
series with constant coefficient one that agree with its rescaled wall functions at the generic
points of the hyperplanes. -/
theorem isClusterFamily_iff {𝔇 : ScatteringDiagram B K} (h : 𝔇.IsClusterDiagram d) :
    IsClusterFamily B d F ↔ (∀ n y, PowerSeries.constantCoeff (F n y) = 1) ∧
      ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y : ι → ℝ, IsGenericOn (wallNormal n) y →
        F n y = (𝔇.rescale d).wallFunctionAt n y :=
  ⟨fun hF => ⟨hF.consistent.1, fun _ hn _ hy =>
    eq_of_isClusterFamily hF (h.isClusterFamily h.skew) hn hy⟩,
    fun hF => isClusterFamily_congr (h.isClusterFamily h.skew) hF.1 hF.2⟩

/-- For an injective matrix, the cluster families are the series with constant coefficient one that
agree at the generic points with the rescaled wall functions of an official cluster diagram. -/
theorem isClusterFamily_iff_exists (hB : Function.Injective B.mulVec) :
    IsClusterFamily B d F ↔ (∀ n y, PowerSeries.constantCoeff (F n y) = 1) ∧
      ∃ 𝔇 : ScatteringDiagram B K, 𝔇.IsClusterDiagram d ∧
        ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y : ι → ℝ, IsGenericOn (wallNormal n) y →
          F n y = (𝔇.rescale d).wallFunctionAt n y := by
  constructor
  · intro hF
    obtain ⟨𝔇, h⟩ := exists_isClusterDiagram K hF.multipliers hF.skew hB
    exact ⟨hF.consistent.1, 𝔇, h, ((isClusterFamily_iff h).1 hF).2⟩
  · rintro ⟨h1, 𝔇, h, hF⟩
    exact (isClusterFamily_iff h).2 ⟨h1, hF⟩

end Published2.Links.ClusterScattering
