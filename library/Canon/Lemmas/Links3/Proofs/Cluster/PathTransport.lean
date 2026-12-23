import Canon.Lemmas.Cluster.Scattering.PathTransport
import Canon.Lemmas.Links3.Cluster.PathProduct

/-!
# The transport between two points and path-ordered products

For a consistent scattering diagram the proofs speak of the transport between two points: the
product of the crossings along some generic path. It is the path-ordered product along every generic
path from one point to the other.
-/

namespace Published3.Links.PathTransport

open _root_.Cluster

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
  {k : Type*} [CommRing k]

/-- The coefficients of the path-ordered product along a generic path are those of the product of
the crossings of the hyperplanes, with the product of the wall functions at each crossing. -/
theorem coeff_pathProduct_eq (hB : ∀ i j : ex, B i j = -B j i) (𝔇 : ScatteringDiagram B k) (q : kˣ)
    {γ : ℝ → ι → ℝ} (hγ : IsGenericPath γ) {ν : ex →₀ ℕ} {ts : List ℝ} {n : ℝ → ex →₀ ℕ}
    (hts : IsCrossingTimes γ ν.degree ts n) (m : ι → ℤ) :
    MvPowerSeries.coeff ν (Published3.Cluster.pathProduct 𝔇 q γ m) =
      MvPowerSeries.coeff ν (eventProduct B q (ts.map (crossingEvent 𝔇.wallFunctionAt γ n)) m) := by
  obtain ⟨l, hl, he⟩ := hts.exists_isCrossingList hB 𝔇 q
  rw [Published3.Cluster.coeff_pathProduct (hγ.isAdmissiblePath 𝔇) q hl le_rfl, he]
  have hn : ∀ t ∈ ts, n t ≠ 0 := fun t ht => ne_zero_of_gcd_eq_one (hts.2.1 t ht).2.1
  have hcut : ∀ F : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries k,
      (∀ n y, PowerSeries.constantCoeff (F n y) = 1) →
      MvPowerSeries.coeff ν (eventProduct B q (ts.map (crossingEvent F γ n)) m) =
        MvPowerSeries.coeff ν (eventProduct B q (ts.map
          (crossingEvent (fun n y => truncBelow (ν.degree + 1) n (F n y)) γ n)) m) := by
    intro F hF
    rw [coeff_eventProduct_congr q (l := ts.map (crossingEvent F γ n))
      (fun e he => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
        exact ⟨hn t ht, hF _ _⟩)
      (truncBelow (ν.degree + 1))
      (fun e he => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
        exact (constantCoeff_truncBelow (Nat.succ_pos _) _ _).trans (hF _ _))
      (fun e _ j hj => by rw [coeff_truncBelow, if_pos (Nat.lt_succ_iff.2 hj)]) m le_rfl,
      List.map_map]
    rfl
  refine (hcut (fun _ y => 𝔇.wallProductAt ν.degree y)
    fun _ y => 𝔇.constantCoeff_wallProductAt _ _).trans ?_
  rw [hcut _ 𝔇.constantCoeff_wallFunctionAt]
  refine congrArg (fun L => MvPowerSeries.coeff ν (eventProduct B q L m))
    (List.map_congr_left fun t ht => ?_)
  obtain ⟨⟨ht0, ht1⟩, hprim, -, hzero⟩ := hts.2.1 t ht
  have hgen := (hγ.2.2.2.2 t ⟨ht0.le, ht1.le⟩ _ (wallNormal_ne_zero (hn t ht)) hzero).1
  simp only [crossingEvent, Prod.mk.injEq, true_and, and_true]
  ext j
  rw [coeff_truncBelow, coeff_truncBelow]
  split_ifs with hj
  · rw [𝔇.coeff_wallFunctionAt hprim hgen (Nat.lt_succ_iff.1 hj)]
  · rfl

/-- **The transport is the path-ordered product.** For a consistent scattering diagram the transport
from one point to another, for the family of the wall functions of the diagram, is the path-ordered
product along every generic path between them. -/
theorem pathTransport_eq (hB : ∀ i j : ex, B i j = -B j i) (𝔇 : ScatteringDiagram B k) {q : kˣ}
    (h : 𝔇.IsQuantumConsistent q) {γ : ℝ → ι → ℝ} (hγ : IsGenericPath γ) (hne : γ 0 ≠ γ 1) :
    pathTransport B q 𝔇.wallFunctionAt (γ 0) (γ 1) = Published3.Cluster.pathProduct 𝔇 q γ := by
  funext m
  ext ν
  obtain ⟨ts, n, hts⟩ := hγ.exists_isCrossingTimes (ex := ex) ν.degree
  rw [coeff_pathProduct_eq hB 𝔇 q hγ hts,
    (𝔇.isConsistentFamily_wallFunctionAt hB h).coeff_pathTransport_eq hγ hne hts le_rfl]

end Published3.Links.PathTransport
