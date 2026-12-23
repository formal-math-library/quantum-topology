/-
Uniformising maps from the two regions of a Jordan curve.
-/
import Canon.Lemmas.Kleinian.Uniformisation.JordanDomain
import Canon.Lemmas.Kleinian.Uniformisation.Unique

/-!
# The uniformising map of a quasi-Fuchsian representation

A representation whose Jordan curve bounds two invariant regions of the plane, a map `u` of the two
half-planes onto them, intertwining a real action with it, holomorphic above the line, and the
properness of the representation give a uniformising map: the Carathéodory extension of `u` and the
convergence dynamics supply what is missing.

## Main results

* `Kleinian.Uniformisation.exists_isUniformisingMap`: the uniformising map.
-/

open OnePoint Set Filter Topology Hyperbolic Complex
open scoped MatrixGroups

noncomputable section

namespace Kleinian.Uniformisation

/-- The complement of the lower half of the sphere is the completed closed upper half-plane. -/
theorem compl_lowerSphere_eq_closedUpper : lowerSphereᶜ = closedUpper := by
  ext p
  induction p using OnePoint.rec <;> simp [infty_mem_closedUpper]

/-- **The uniformising map**: its extension to the closed upper half and the squeezing follow from
the Jordan curve and the properness of the representation. -/
theorem exists_isUniformisingMap {G : Type*} {α ρ : G → SL(2, ℂ)} {μ u : ℂ → ℂ}
    {J : Set (OnePoint ℂ)} (hJ : Surface.IsSimpleClosedCurve J) {W W' : Set ℂ}
    (hW : IsOpen W) (hW' : IsOpen W') (hdisj : Disjoint W W')
    (hcompl : (((↑) '' W : Set (OnePoint ℂ)) ∪ (↑) '' W')ᶜ = J)
    (hu : IsDilatationOn μ u offLine) (hμ : ∀ z : ℂ, 0 < z.im → μ z = 0)
    (hbij : BijOn u {z | 0 < z.im} W) (hbij' : BijOn u {z | z.im < 0} W')
    (hequiv : ∀ γ, ∀ z ∈ offLine, ∀ w : ℂ, moebiusAtInfinity (α γ) z = (w : OnePoint ℂ) →
      moebiusAtInfinity (ρ γ) (u z : ℂ) = (u w : ℂ))
    (hinv : ∀ γ p, moebiusAtInfinity (ρ γ) p ∈ ((↑) '' W : Set (OnePoint ℂ)) ↔
      p ∈ ((↑) '' W : Set (OnePoint ℂ)))
    (hinv' : ∀ γ p, moebiusAtInfinity (ρ γ) p ∈ ((↑) '' W' : Set (OnePoint ℂ)) ↔
      p ∈ ((↑) '' W' : Set (OnePoint ℂ)))
    (hproper : ∀ γ : ℕ → G, Tendsto γ atTop cofinite →
      Tendsto (fun n => ρ (γ n)) atTop (cocompact SL(2, ℂ))) :
    ∃ f, IsUniformisingMap α ρ μ u f := by
  set CW : Set (OnePoint ℂ) := (↑) '' W
  set CW' : Set (OnePoint ℂ) := (↑) '' W'
  have hCW : IsOpen CW := OnePoint.isOpen_image_coe.2 hW
  have hCW' : IsOpen CW' := OnePoint.isOpen_image_coe.2 hW'
  have hCd : Disjoint CW CW' := (disjoint_image_iff OnePoint.coe_injective).2 hdisj
  have hdW : Disjoint CW J := hcompl ▸ disjoint_compl_right.mono_left subset_union_left
  have hfr : frontier CW ⊆ J := fun p hp => by
    rw [hCW.frontier_eq] at hp
    rw [← hcompl]
    rintro (h | h)
    · exact hp.2 h
    · exact (hCd.closure_left hCW').le_bot ⟨hp.1, h⟩
  have hupper : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hR : DifferentiableOn ℂ u {z | 0 < z.im} :=
    ((hu.mono fun z (hz : 0 < z.im) => ne_of_gt hz).differentiableOn_of_eq_zero hupper hμ).1
  obtain ⟨F, hFc, hFi, hFu, -, hFim⟩ := exists_riemann_extension hJ hW
    (fun z hz h => disjoint_left.1 hdW (mem_image_of_mem _ hz) h) hfr hR hbij
  have hconn : IsConnected CW := by
    rw [show CW = (↑) '' (u '' {z : ℂ | 0 < z.im}) by rw [hbij.image_eq]]
    exact (((convex_halfSpace_im_gt 0).isConnected ⟨I, by simp⟩).image u
      hR.continuousOn).image _ OnePoint.continuous_coe.continuousOn
  obtain ⟨hfrJ, -⟩ := frontier_eq_of_frontier_subset hJ hCW hconn hdW hfr
  have hcl : closure CW = CW'ᶜ := by
    rw [closure_eq_self_union_frontier, hfrJ, ← hcompl]
    ext p
    simp only [mem_union, mem_compl_iff]
    constructor
    · rintro (h | h) h'
      exacts [disjoint_left.1 hCd h h', h (Or.inr h')]
    · tauto
  have hne : ∀ {A B : Set (OnePoint ℂ)}, Disjoint A B → B.Nontrivial → Aᶜ.Nontrivial :=
    fun hAB hB => hB.mono fun p hp hpA => disjoint_left.1 hAB hpA hp
  obtain ⟨a, ha⟩ : CW.Nonempty := hconn.nonempty
  have hJn : J.Nontrivial := by
    obtain ⟨γ, hγ, hγJ⟩ := hJ
    obtain ⟨x, y, hxy⟩ : ∃ x y : Circle, x ≠ y :=
      ⟨1, Circle.exp Real.pi, fun h => by
        have := congrArg (fun z : Circle => (z : ℂ).re) h
        norm_num at this⟩
    exact hγJ ▸ ⟨γ x, mem_range_self x, γ y, mem_range_self y, hγ.injective.ne hxy⟩
  have hdW' : Disjoint CW' J := hcompl ▸ disjoint_compl_right.mono_left subset_union_right
  have : FirstCountableTopology (OnePoint ℂ) := ⟨isCountablyGenerated_nhds⟩
  refine ⟨F, hu, fun z hz => hFu z hz, compl_lowerSphere_eq_closedUpper ▸ hFc,
    compl_lowerSphere_eq_closedUpper ▸ hFi, hbij'.injOn, ?_, hequiv, ?_⟩
  · rw [compl_lowerSphere_eq_closedUpper, hFim, hcl, hbij'.image_eq]
  · intro γ hγ L hL hLc L' hL' hL'c x y hx hy
    rw [hbij.image_eq] at hL
    rw [hbij'.image_eq] at hL'
    obtain ⟨p, φ, hφ, hp⟩ := CompactSpace.tendsto_subseq
      (fun n => moebiusAtInfinity (ρ (γ n)) (x n : OnePoint ℂ))
    refine ⟨φ, p, hφ, hp, tendsto_of_compact
      ((hproper γ hγ).comp hφ.tendsto_atTop) hCW hCW' (hne hdW hJn) (hne hdW' hJn)
      (fun n => hinv _) (fun n => hinv' _)
      (hLc.image OnePoint.continuous_coe) (hL'c.image OnePoint.continuous_coe)
      (image_mono hL) (image_mono hL') (fun n => mem_image_of_mem _ (hx (φ n)))
      (fun n => mem_image_of_mem _ (hy (φ n))) hp⟩

end Kleinian.Uniformisation
