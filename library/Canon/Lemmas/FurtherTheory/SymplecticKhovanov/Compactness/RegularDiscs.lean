/-
Charts of the spaces of discs of a path whose discs are regular.
-/
import Canon.Lemmas.FloerAnalysis.CPT.FiniteOrbits
import Canon.Lemmas.FloerAnalysis.TR.RegularManifold
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.RegularDisc
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Convergence

/-!
# The manifolds of regular discs

When every disc of a tamed path is regular, of index the difference of the degrees of its ends,
the discs between two common points form a manifold of this dimension.  A non-constant disc is not
isolated, so it lowers the degree.

## Main definitions and results

* `SeidelSmith.HasRegularDiscs p Tα Tβ J deg`: every disc is regular of the expected index.
* `SeidelSmith.IsStraightPair.exists_chart_of_regular`: the chart at a regular disc.
* `SeidelSmith.IsStraightPair.degree_lt`: a non-constant disc lowers the degree.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (StripSections IsSectionOf stripMap stripDomain chartLead chartZero
  linearisation)

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {x y : X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {deg : X → ℤ}

/-- Every disc of `J` is regular, of index the difference of the degrees of its ends. -/
def HasRegularDiscs (p : ℝ≥0∞) [Fact (1 ≤ p)] (Tα Tβ : Set X)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (deg : X → ℤ) : Prop :=
  ∀ x y u, IsDiscBetween Tα Tβ J x y u →
    ∃ n : ℕ, IsRegularOfIndex p Tα Tβ J x y u n ∧ (n : ℤ) = deg x - deg y

/-- Regular discs have Fredholm linearised equations. -/
theorem HasRegularDiscs.hasFredholmDiscs (hreg : HasRegularDiscs p Tα Tβ J deg) (hp : 2 < p)
    (hp' : p ≠ ⊤) : HasFredholmDiscs p Tα Tβ J := fun x y u hu Φ Ψ V W ρ R hΦ ξ hξ => by
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  obtain ⟨n, hn, -⟩ := hreg x y u hu
  obtain ⟨hs, hf, -⟩ := hn Φ Ψ V W ρ R hΦ ξ hξ
  have hr : (linearisation Φ J ξ).range = ⊤ := LinearMap.range_eq_top.2 hs
  refine isFredholm_of_semiFredholm hf (by rw [hr]; exact isClosed_univ) ?_
  rw [hr]
  infer_instance

/-- Translates of discs are discs. -/
theorem IsDiscBetween.translate [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsDiscBetween Tα Tβ J x y u) (τ : ℝ) :
    IsDiscBetween Tα Tβ J x y (FloerAnalysis.translate τ u) :=
  ⟨hu.left_mem, hu.right_mem, hu.isWhitneyDisk.comp_diskTranslation (abs_shiftParam_lt τ),
    isHolomorphicDisk_translate hJ.1 hu.isHolomorphicDisk τ⟩

namespace IsStraightPair

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [T2Space X] (hT : IsStraightPair (d := d) Tα Tβ)
  (hJ : IsTamedPath Tα Tβ J) (hp : 2 < p) (hp' : p ≠ ⊤)

include hT hJ hp hp'

/-- **The chart at a regular disc**, in a euclidean space of the dimension of its index. -/
theorem exists_chart_of_regular (hfred : HasFredholmDiscs p Tα Tβ J) {n : ℕ}
    (u : {u | IsDiscBetween Tα Tβ J x y u}) (hreg : IsRegularOfIndex p Tα Tβ J x y u.1 n) :
    ∃ e : OpenPartialHomeomorph {u | IsDiscBetween Tα Tβ J x y u} (EuclideanSpace ℝ (Fin n)),
      u ∈ e.source := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, h, ξ₀, hξ₀⟩ := hT.exists_sectionChart hJ p u.2.left_mem u.2.right_mem
    u.2.isWhitneyDisk u.2.isHolomorphicDisk
  obtain ⟨hsurj, hfin, hn⟩ := hreg Φ Ψ V W ρ R h ξ₀ hξ₀
  let P := EuclideanSpace ℝ (Fin 0)
  have hab := hT.isStripCoeff_const hJ h P
  set F : StripSections d p → Lp (Fin d → ℂ) p (volume.restrict strip) :=
    fun η => stripMap (p := p) (chartLead Φ fun _ : P => J) (chartZero Φ fun _ : P => J) (0, η)
  set U : Set (StripSections d p) :=
    {η | ((0 : P), η) ∈ stripDomain (d := d) (p := p) (univ : Set P) ρ}
  have hU₀ := TR.isOpen_stripDomain (d := d) hp hp' (isOpen_univ : IsOpen (univ : Set P)) ρ
  have hU : IsOpen U := hU₀.preimage (by fun_prop)
  have hsm := TR.contDiffOn_stripMap (p := p) hp hp' hab
  have hder : fderiv ℝ F ξ₀ = linearisation Φ J ξ₀ :=
    (((hsm.contDiffAt (hU₀.mem_nhds (show ((0 : P), ξ₀) ∈ _ from
      ⟨mem_univ _, hξ₀.1⟩))).differentiableAt (by simp)).hasFDerivAt.comp ξ₀
        (hasFDerivAt_prodMk_right (0 : P) ξ₀)).fderiv
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  have : FiniteDimensional ℝ (fderiv ℝ F ξ₀).ker := by rwa [hder]
  have hFsm : ContDiffOn ℝ ∞ F U :=
    hsm.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun η hη => hη
  refine exists_chart_of_sections (r := ∞) (by simp) hU hFsm
    (fun (v : {u | IsDiscBetween Tα Tβ J x y u}) ξ => IsSectionOf Φ ρ ξ v.1) hξ₀
    (fun v ξ hξ => ⟨⟨mem_univ _, hξ.1⟩,
      IsDiscBetween.stripMap_eq_zero (F := fun _ : P => J) h hJ.1 v.2 hξ⟩)
    (fun v ξ η hξ hη => TR.eq_of_isSectionOf h hp hp' hξ hη)
    (fun v w ξ hv hw => Subtype.ext (hv.disc_unique v.2.isWhitneyDisk w.2.isWhitneyDisk hw))
    isOpen_univ (mem_univ _) ?_ ?_ ?_ (by rwa [hder]) (by rwa [hder])
  · intro ξ _ hξU hzero
    obtain ⟨v, hv, hvh, hvξ⟩ := TR.exists_disc_of_stripMap_eq_zero (J := fun _ : P => J) hp
      hp' h (c := 0) hJ.1 u.2.left_mem u.2.right_mem hξU.2 hzero
    exact ⟨⟨v, u.2.left_mem, u.2.right_mem, hv, hvh⟩, hvξ⟩
  · intro v ξ hξ _ O hO
    filter_upwards [((continuous_const.prodMk continuous_subtype_val).tendsto v).eventually
      (hT.eventually_exists_section_mem hJ hfred h hp hp' v.2 hξ hO)] with w hw
    obtain ⟨⟨η, hη⟩, hall⟩ := hw hJ w.2
    exact ⟨η, hall η hη, hη⟩
  · intro v ξ hξ _ O hO
    obtain ⟨O', hO', hsub⟩ := (mem_nhds_subtype _ v O).1 hO
    filter_upwards [TR.eventually_forall_disc_mem h hp hp' v.2.isWhitneyDisk hξ hO']
      with η hη w hwη
    exact hsub (hη w.1 w.2.isWhitneyDisk hwη)

/-- **A non-constant disc lowers the degree**, as its translates are near it. -/
theorem degree_lt (hreg : HasRegularDiscs p Tα Tβ J deg) {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsDiscBetween Tα Tβ J x y u) (hne : ∃ z z', u z ≠ u z') : deg y < deg x := by
  obtain ⟨n, hn, hdeg⟩ := hreg x y u hu
  obtain rfl | hpos := n.eq_zero_or_pos
  · obtain ⟨e, he⟩ := hT.exists_chart_of_regular hJ hp hp' (hreg.hasFredholmDiscs hp hp') ⟨u, hu⟩ hn
    exact absurd (TR.isolated_of_chart e he)
      (not_isolated_of_comp_diskShift_mem (fun τ v hv => hv.translate hJ.1 τ) hu hne)
  · omega

end IsStraightPair

end SeidelSmith
