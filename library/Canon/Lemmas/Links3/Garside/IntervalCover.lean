import Canon.Lemmas.GarsideBaxter.Polyhedron.IntervalCover
import Canon.Lemmas.SimplicialComplex.Barycentric
import Canon.Published3.Garside.IntervalCover

/-!
# The cover of the interval complex and its covering map

The complex of translated chains, `GarsideBaxter.Polyhedron.intervalCover`, is the universal cover
of the interval complex as `Published3.intervalCover` has it, and the projection
`GarsideBaxter.Polyhedron.intervalCoverMap` is its covering map.

## Main results

* `Published3.Links.IntervalCover.intervalCover_eq`: the complexes agree.
* `Published3.Links.IntervalCover.isIntervalCoverMap`: the projection is the covering map.
* `Published3.Links.IntervalCover.isIntervalCoverMap_unique`: there is only one covering map.
-/

open Set GarsideBaxter GarsideBaxter.Polyhedron

namespace Published3.Links.IntervalCover

variable {B W G : Type*} [Group W] [Group G] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {w : W}

/-- The vertices over a simplex are the translates of the partial products. -/
theorem liftedVertex_eq (φ : W → G) (g : G) {d : ℕ} {x : Fin d → W} (hx : IsIntervalSimplex cs w x)
    (j : Fin (d + 1)) : liftedVertex (fun u => φ u) g hx j = g * φ (Fin.partialProd x j) := by
  simp [liftedVertex, blockProd]

/-- The complex of translated chains is the cover of the interval complex. -/
theorem intervalCover_eq (φ : W → G) : Polyhedron.intervalCover cs w φ =
    Published3.intervalCover (cs := cs) (w := w) fun u => φ u := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun s => and_congr_right fun _ => ?_)
  constructor
  · rintro ⟨τ, ⟨g, d, x, hx, hτ⟩, hs⟩
    refine ⟨g, d, x, hx, ?_⟩
    rw [funext (liftedVertex_eq φ g hx), ← hτ]
    exact hs
  · rintro ⟨g, d, x, hx, hs⟩
    rw [funext (liftedVertex_eq φ g hx)] at hs
    exact ⟨_, ⟨g, d, x, hx, (finite_range _).coe_toFinset⟩, by simpa using hs⟩

variable [DecidableEq G]

/-- A point of the standard realisation as a point of the realisation with the weak topology. -/
def toRealization {φ : W → G} (z : (Published3.intervalCover (cs := cs) (w := w)
    fun u => φ u).realization.space) : Realization (Polyhedron.intervalCover cs w φ) :=
  ⟨z.1, by
    obtain ⟨h0, h1, hs⟩ := (Geometry.SimplicialComplex.mem_space_onFinsupp_iff_support _ z.1).1 z.2
    rw [intervalCover_eq]
    refine mem_carrier.2 ⟨_, hs, h0, fun v hv => Finsupp.notMem_support_iff.1 hv, ?_⟩
    simpa [Geometry.SimplicialComplex.coordSum, Finsupp.linearCombination_apply, Finsupp.sum]
      using h1⟩

/-- The projection of the complex of chains to the interval complex is the covering map. -/
theorem isIntervalCoverMap {φ : W → G} {deg : G → ℤ} (hφ : IsGradedMap cs w φ deg) :
    IsIntervalCoverMap (fun u : reflectionInterval cs w => φ u) fun z =>
      intervalCoverMap hφ (toRealization z) := by
  intro g d x t z hz
  have h : toRealization z = chainPoint φ x.2 g t := by
    refine Realization.ext (funext fun h => ?_)
    simp only [toRealization, hz, chainPoint, chainWeight, liftedVertex_eq, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.single_apply]
    exact Finset.sum_congr rfl fun j _ => by congr
  refine (congrArg (intervalCoverMap hφ) h).trans ((Homeomorph.symm_apply_eq _).2 ?_)
  refine Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, ?_⟩)
  exact (smul_chainPoint φ x.2 g 1 t).trans (by rw [mul_one])

/-- There is only one covering map. -/
theorem isIntervalCoverMap_unique {φ : reflectionInterval cs w → G}
    {p q : (Published3.intervalCover φ).realization.space → IntervalComplex cs w}
    (hp : IsIntervalCoverMap φ p) (hq : IsIntervalCoverMap φ q) : p = q := by
  funext z
  obtain ⟨h0, h1, -, g, d, x, hx, hs⟩ :=
    (Geometry.SimplicialComplex.mem_space_onFinsupp_iff_support _ z.1).1 z.2
  choose! i hi using fun h (hh : h ∈ z.1.support) => hs hh
  let t : stdSimplex ℝ (Fin (d + 1)) := ⟨fun j => ∑ h ∈ z.1.support with i h = j, z.1 h,
    fun j => Finset.sum_nonneg fun h _ => h0 h, by
      rw [Finset.sum_fiberwise]
      simpa [Geometry.SimplicialComplex.coordSum, Finsupp.linearCombination_apply, Finsupp.sum]
        using h1⟩
  have hz : (z : G →₀ ℝ) = ∑ j, Finsupp.single (liftedVertex φ g hx j) (t j) := by
    have hj (j : Fin (d + 1)) : Finsupp.single (liftedVertex φ g hx j) (t j) =
        ∑ h ∈ z.1.support with i h = j, Finsupp.single h (z.1 h) := by
      refine (Finsupp.single_finsetSum _ _ _).trans (Finset.sum_congr rfl fun h hh => ?_)
      rw [← (Finset.mem_filter.1 hh).2, hi h (Finset.mem_filter.1 hh).1]
    rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_fiberwise]
    exact (Finsupp.sum_single z.1).symm
  exact (hp g d ⟨x, hx⟩ t z hz).trans (hq g d ⟨x, hx⟩ t z hz).symm

end Published3.Links.IntervalCover
