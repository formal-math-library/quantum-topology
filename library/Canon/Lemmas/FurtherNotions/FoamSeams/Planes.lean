/-
Sets in space-time that near a point are a plane, or half-planes along a line.
-/
import Canon.Lemmas.FurtherTheorems.DottedFoams.FacetPoints
import Canon.Lemmas.FurtherNotions.FoamSeams.LocalModels

/-!
# Planes and half-planes in space-time

A set that near a point is a plane is a smooth surface there, and one that is three half-planes
along a line has a seam there.  So the points of three half-planes that lie on no facet are those of
their common boundary.

## Main results

* `FurtherNotions.FoamSeams.hasLocalModel_facet_of_plane`: planes.
* `FurtherNotions.FoamSeams.offFacets_seamModel`: the boundary line of three half-planes.
-/

open Set Filter Topology InstantonWeb
open scoped ContDiff

noncomputable section

namespace FurtherNotions.FoamSeams

/-- The points of the set `X` in space-time that lie on no facet of it. -/
def offFacets (X : Set SpaceTime) : Set SpaceTime :=
  {p ∈ X | ¬ HasLocalModel X p facetModel}

variable {X S : Set SpaceTime} {p : SpaceTime}

/-- A local model of a set is one of its points on no facet. -/
theorem hasLocalModel_offFacets (h : HasLocalModel X p S) :
    HasLocalModel (offFacets X) p (offFacets S) := by
  obtain ⟨φ, hp, h0, hφ, hφ', hX⟩ := h
  exact ⟨φ, hp, h0, hφ, hφ', fun x hx =>
    and_congr (hX x hx) (not_congr (hasLocalModel_iff_of_chart hφ hφ' hX hx))⟩

/-- The plane that models a facet, as a subspace. -/
def facetPlane : Submodule ℝ SpaceTime where
  carrier := facetModel
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c q hq := ⟨by simp [hq.1], by simp [hq.2]⟩

/-- The span of two independent vectors has dimension two. -/
theorem finrank_span_pair {x y : SpaceTime} (h : LinearIndependent ℝ ![x, y]) :
    Module.finrank ℝ (Submodule.span ℝ {x, y}) = 2 := by
  rw [← Matrix.range_cons_cons_empty x y ![]]
  exact finrank_span_eq_card h

/-- The model of a facet has dimension two. -/
theorem finrank_facetPlane : Module.finrank ℝ facetPlane = 2 := by
  have h : LinearIndependent ℝ ![((1 : ℝ), (0 : Space)), (0, EuclideanSpace.single 0 1)] := by
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg (fun v : SpaceTime => v.2 0) hab
    simpa using And.intro h1 h2
  have e : facetPlane =
      Submodule.span ℝ {((1 : ℝ), (0 : Space)), (0, EuclideanSpace.single 0 1)} := by
    ext v
    rw [Submodule.mem_span_pair]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨v.1, v.2 0, Prod.ext (by simp) ?_⟩
      ext k
      fin_cases k <;> simp [h1, h2]
    · rintro ⟨a, b, rfl⟩
      constructor <;> simp
  rw [e, finrank_span_pair h]

/-- **Planes are facets:** a set that near `p` is the plane through `p` spanned by two independent
vectors is a smooth surface there. -/
theorem hasLocalModel_facet_of_plane {x y : SpaceTime} (hxy : LinearIndependent ℝ ![x, y])
    (h : ∀ᶠ q in 𝓝 p, q ∈ X ↔ ∃ a b : ℝ, q - p = a • x + b • y) :
    HasLocalModel X p facetModel := by
  have e : Module.finrank ℝ (Submodule.span ℝ {x, y}) = Module.finrank ℝ facetPlane := by
    rw [finrank_span_pair hxy, finrank_facetPlane]
  let f := LinearEquiv.ofFinrankEq _ _ e
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine hasLocalModel_of_eventually g.toContinuousLinearEquiv (h.mono fun q hq => hq.trans ?_)
  constructor
  · rintro ⟨a, b, hab⟩
    have hm : q - p ∈ Submodule.span ℝ {x, y} := Submodule.mem_span_pair.2 ⟨a, b, hab.symm⟩
    change g (q - p) ∈ facetPlane
    rw [← hg ⟨_, hm⟩]
    exact (f ⟨_, hm⟩).2
  · intro hm
    have hm' : g (q - p) ∈ facetPlane := hm
    have h1 : g (f.symm ⟨_, hm'⟩) = g (q - p) := by rw [← hg, f.apply_symm_apply]
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 (f.symm ⟨_, hm'⟩).2
    exact ⟨a, b, by rw [hab, g.injective h1]⟩

/-- The points near a point of a facet lie on facets. -/
theorem eventually_facet (h : HasLocalModel X p facetModel) :
    ∀ᶠ q in 𝓝 p, q ∈ X → HasLocalModel X q facetModel := by
  obtain ⟨φ, hp, -, hφ, hφ', hX⟩ := h
  filter_upwards [φ.open_source.mem_nhds hp] with q hq hqX
  refine hasLocalModel_of_chart hφ hφ' hX hq ?_
  refine hasLocalModel_of_eventually (ContinuousLinearEquiv.refl ℝ SpaceTime)
    (Eventually.of_forall fun z => ?_)
  exact ⟨fun hz => facetPlane.sub_mem hz ((hX q hq).1 hqX), fun hz => by
    have := facetPlane.add_mem hz ((hX q hq).1 hqX)
    rwa [ContinuousLinearEquiv.coe_refl', id, sub_add_cancel] at this⟩

/-- A line and a vector across it are independent. -/
theorem linearIndependent_time {u : Space} (hu : u ≠ 0) :
    LinearIndependent ℝ ![((1 : ℝ), (0 : Space)), (0, u)] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h1 := congrArg Prod.fst hab
  have h2 := congrArg Prod.snd hab
  simpa [hu] using And.intro h1 h2

/-- The points of the closed ray in the direction `u` form a closed set. -/
theorem isClosed_ray {u : Space} (hu : u ≠ 0) :
    IsClosed {x : Space | ∃ t : ℝ, 0 ≤ t ∧ x = t • u} := by
  have e : {x : Space | ∃ t : ℝ, 0 ≤ t ∧ x = t • u} = (fun t : ℝ => t • u) '' Ici 0 := by
    ext x
    simp [eq_comm]
  rw [e]
  exact (isClosedEmbedding_smul_left hu).isClosedMap _ isClosed_Ici

/-- **The boundary of half-planes:** the points of three half-planes along a line that lie on no
facet are those of the line. -/
theorem offFacets_seamModel {d : Fin 3 → Space} (hd : ∀ i, d i ≠ 0)
    (hne : ∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) :
    offFacets (seamModel d) = {q | q.2 = 0} := by
  ext q
  constructor
  · rintro ⟨⟨i, t, ht, hq⟩, hn⟩
    by_contra h0
    change q.2 ≠ 0 at h0
    have ht0 : 0 < t := lt_of_le_of_ne ht fun e => h0 (by rw [hq, ← e, zero_smul])
    refine hn (hasLocalModel_facet_of_plane (linearIndependent_time (hd i)) ?_)
    -- near the point there are no other half-planes
    have h1 : ∀ j, j ≠ i → ∀ᶠ z in 𝓝 q, ¬ ∃ r : ℝ, 0 ≤ r ∧ z.2 = r • d j := fun j hj => by
      refine ((isClosed_ray (hd j)).preimage continuous_snd).isOpen_compl.mem_nhds ?_
      rintro ⟨r, hr, e⟩
      refine hne j i hj ?_
      have hr0 : r ≠ 0 := fun h => h0 (by rw [e, h, zero_smul])
      rw [hq] at e
      have : d i = (r / t) • d j := by rw [div_eq_inv_mul, mul_smul, ← e, inv_smul_smul₀ ht0.ne']
      rw [this]
      exact SameRay.sameRay_nonneg_smul_right _ (by positivity)
    -- and the one through the point is a plane
    have h2 : ∀ᶠ z : SpaceTime in 𝓝 q, ∀ r : ℝ, r • d i = z.2 → 0 < r := by
      have hc := (isClosedEmbedding_smul_left (𝕜 := ℝ) (hd i)).isInducing.nhds_eq_comap t
      have h3 : ∀ᶠ r in comap (fun r : ℝ => r • d i) (𝓝 (t • d i)), 0 < r :=
        hc ▸ eventually_gt_nhds ht0
      rw [← hq] at h3
      exact (continuous_snd.tendsto q).eventually (eventually_comap.1 h3)
    filter_upwards [eventually_all.2 fun j => eventually_imp_distrib_left.2 (h1 j), h2] with z h1 h2
    constructor
    · rintro ⟨j, r, hr, e⟩
      by_cases hj : j = i
      · exact ⟨z.1 - q.1, r - t, Prod.ext (by simp) (by simp [e, hq, hj, sub_smul])⟩
      · exact (h1 j hj ⟨r, hr, e⟩).elim
    · rintro ⟨a, b, hab⟩
      have e : (b + t) • d i = z.2 := by
        have h := congrArg Prod.snd hab
        simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_zero, zero_add] at h
        rw [add_smul, ← h, hq, sub_add_cancel]
      exact ⟨i, b + t, (h2 _ e).le, e.symm⟩
  · intro h0
    change q.2 = 0 at h0
    refine ⟨⟨0, 0, le_rfl, by simp [h0]⟩, ?_⟩
    refine FurtherTheorems.DottedFoams.not_hasLocalModel_facet_of_seam hd hne ?_
    refine hasLocalModel_of_eventually (ContinuousLinearEquiv.refl ℝ SpaceTime)
      (Eventually.of_forall fun z => ?_)
    simp [seamModel, h0]

end FurtherNotions.FoamSeams
