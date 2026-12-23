/-
The region and the framed points of a planar handlebody, and closed bands beside an isotopy.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatCollars
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.LevelRegion
import Canon.Lemmas.Skein.Relative.IsoDiff
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Box

/-!
# The region of a planar handlebody

A planar handlebody is a region of the thickened surface which contains the surface of its graph at
level zero, and its framed points are the cables of the ends of the graph.  Closed bands stand still
beside an isotopy which misses them.

## Main results

* `FurtherTheorems.GraphLikeBasis.eqvGen_union_bandSet`: closed bands beside an isotopy.
* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.isLevelRegion`: the region.
* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.isPointCable`: the framed points.
-/

open scoped Manifold ContDiff Topology
open BordismB WRT Set Function Filter Skein FurtherTheory.ColouredRelUnique

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

section Bands

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k r : ℕ} {ξ : Fin k → ℝ → W}
  {c : Fin r → ℝ × ℝ → W}

/-- **Closed bands stand still beside an isotopy** which misses them. -/
theorem eqvGen_union_bandSet (hc : IsBandFamily I c)
    (hcN : ∀ i s t, |t| ≤ 1 → c i (s, t) ∈ interior N) {L L' : Set W}
    (h : Relation.EqvGen (Directed.RelBandIsotopic I (N \ bandSet c) ξ) L L') :
    Relation.EqvGen (Directed.RelBandIsotopic I N ξ) (L ∪ bandSet c) (L' ∪ bandSet c) := by
  have hcl : IsClosed (bandSet c) := by
    rw [bandSet_eq_iUnion]
    exact isClosed_iUnion_of_finite fun i => (hc.isCompact_band i).isClosed
  induction h with
  | rel L L' h =>
    obtain ⟨n, m, b, a, hb, ha, hp, rfl, rfl⟩ := h
    have hp' := fun u hu => (isRelLinkParam_diff_iff hcl).1 (hp u hu)
    refine .rel _ _ ⟨r + n, m, fun u => Fin.append c (b u), a,
      contMDiff_bands_append (F := fun _ => c) (contMDiff_bands_const hc) hb, ha,
      fun u hu => (hp' u hu).1.append_bands hc hcN (hp' u hu).2.symm, ?_, ?_⟩ <;>
    rw [bandSet_append, union_comm, union_assoc]
  | refl L => exact .refl _
  | symm L L' _ h => exact h.symm
  | trans L L' L'' _ _ h h' => exact h.trans _ _ _ h'

end Bands

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {nV nE : ℕ} {G : StripGraph F nV nE} {S E : ExtendedSurface}
  {P : BandedPoints S} {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ}
  {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ}

/-- The inside of the surface of a graph is inside its region. -/
theorem IsGraphRegion.pos_of_mem_interior {ρ : F → ℝ} (hρ : IsGraphRegion G ρ) {x : F}
    (hx : x ∈ interior G.pointSurface) : 0 < ρ x := by
  refine (hρ.pos_or x (interior_subset hx)).resolve_right ?_
  rintro ⟨h, hh, t, ht, rfl⟩
  have hc : ContinuousOn (fun t => G.strip h.1 (if h.2 then 1 else 0, t)) (Icc (-1 : ℝ) 1) :=
    (G.contMDiffOn_strip h.1).continuousOn.comp (Continuous.prodMk_right _).continuousOn
      fun t ht => ⟨by cases h.2 <;> simp, ht⟩
  have h1 := hc t ht (isOpen_interior.mem_nhds hx)
  have h2 : t ∈ closure (Ioo (-1 : ℝ) 1) := by rwa [closure_Ioo (by norm_num)]
  have := mem_closure_iff_nhdsWithin_neBot.1 h2
  obtain ⟨t', ht', hm⟩ := Filter.nonempty_of_mem (inter_mem (self_mem_nhdsWithin (a := t)
    (s := Ioo (-1 : ℝ) 1)) (nhdsWithin_mono t Ioo_subset_Icc_self h1))
  refine end_notMem_interior (G := G) (Finset.mem_filter.1 hh).2 ht' ?_
  rwa [show endCoord h.2 0 = if h.2 then (1 : ℝ) else 0 by cases h.2 <;> simp [endCoord]]

/-- **A planar handlebody is a region round the surface of its graph**, and remains one without a
closed set off level zero. -/
theorem IsFlatPresentation.isLevelRegion (hκ : IsFlatPresentation G o point P H κ) {A : Set (F × ℝ)}
    (hA : IsClosed A) (hA0 : ∀ q ∈ A, q.2 ≠ 0) : IsLevelRegion G (range κ \ A) := by
  obtain ⟨ρ, hρ, hr, -⟩ := hκ.exists_isGraphRegion
  have h0 : ∀ x, (x, (0 : ℝ)) ∈ interior (range κ \ A) ↔ 0 < ρ x := fun x => by
    rw [interior_sdiff_of_isClosed hA, hr]
    refine ⟨fun h => ?_, fun h => ⟨?_, fun hx => hA0 _ hx rfl⟩⟩
    · have h1 : Tendsto (fun s : ℝ => (x, s)) (𝓝[≠] 0) (𝓝 (x, 0)) :=
        ((Continuous.prodMk_right x).tendsto 0).mono_left nhdsWithin_le_nhds
      obtain ⟨s, hs, hs0⟩ := ((h1.eventually (mem_interior_iff_mem_nhds.1 h.1)).and
        self_mem_nhdsWithin).exists
      exact (sq_pos_of_ne_zero hs0).trans_le hs
    · exact mem_interior.2 ⟨{q | q.2 ^ 2 < ρ q.1}, fun q hq => (le_of_lt hq : q.2 ^ 2 ≤ ρ q.1),
        isOpen_lt (by fun_prop) (hρ.contMDiff.continuous.comp continuous_fst), by simpa using h⟩
  refine ⟨fun x hx => (h0 x).2 (hρ.pos_of_mem_interior hx), fun h hh y hy => ?_⟩
  filter_upwards [hρ.eventually_mem_strip_iff hh hy] with x hx hx0
  rw [h0, ← hx, ← openCell_strip] at hx0
  exact openCell_subset_interior (by simp) hx0

/-- The strands of a cable run backwards are its strands. -/
theorem exists_equiv_cableStrand {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {n m : ℕ} (h : n = m) :
    ∃ f : Fin n ≃ Fin m, ∀ k t, ε * cableStrand m (f k) t = cableStrand n k (ε * t) := by
  subst h
  have h1 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  choose f hf using fun k : Fin n => exists_sign_mul_cableCentre hε rfl k
  have hi : Injective f := fun k l hkl => (strictMono_cableCentre n).injective
    (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h1) ((hf k).trans ((hkl ▸ hf l).symm)))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hi), fun k t => ?_⟩
  rw [Equiv.ofBijective_apply, cableStrand, cableStrand, ← hf, mul_add, ← mul_assoc, h1, one_mul,
    mul_div_assoc]

omit [T2Space F] in
/-- **The framed points of a planar handlebody** are the cables of the ends of its graph. -/
theorem IsFlatPresentation.isPointCable (hκ : IsFlatPresentation G o point P H κ)
    {colour : Fin nE → ℕ} (hc : ∀ h ∈ G.pointEnds, colour h.1 = point (G.ends h.1 h.2)) :
    G.IsPointCable colour fun j t =>
      κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.cable j t)) := by
  choose g hg ε hε heq using fun h : G.pointEnds => hκ.exists_interval_eq h.2
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hb : ∀ b : Bool, ((if b then 1 else 0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    simp
  have hg' : Bijective g := by
    refine ⟨fun h h' hh => ?_, fun i => ?_⟩
    · have h1 := heq h 0 h0
      rw [hh, heq h' 0 h0, mul_zero, mul_zero] at h1
      obtain ⟨h2, h3⟩ := G.strip_injective _ _ _ (hb _) _ (hb _) (Prod.mk.inj h1).1
      refine Subtype.ext (Prod.ext h2.symm ?_)
      have h4 := (Prod.mk.inj h3).1
      cases hx : h.1.2 <;> cases hy : h'.1.2 <;> simp_all
    · obtain ⟨h, hh, -, ε', -, heq'⟩ := hκ.ends i
      refine ⟨⟨h, hh⟩, ?_⟩
      have h1 := heq ⟨h, hh⟩ 0 h0
      have h2 := heq' 0 h0
      rw [mul_zero] at h1 h2
      exact (P.interval_injective _ _ 0 h0 0 h0 (congrArg Prod.snd
        (H.toBordismB.isCollarMap_outCollar.injective (hκ.injective (h1.trans h2.symm))))).1
  choose F hF using fun h : G.pointEnds => exists_equiv_cableStrand (hε h) ((hc h h.2).trans (hg h))
  let φ : (Σ h : G.pointEnds, Fin (colour h.1.1)) ≃ Fin P.strandCount :=
    ((Equiv.ofBijective g hg').sigmaCongr F).trans finSigmaFinEquiv
  refine ⟨φ.symm, fun j => ?_⟩
  obtain ⟨x, rfl⟩ := φ.surjective j
  rw [φ.symm_apply_apply]
  have h1 : ∀ t, P.cable (φ x) t = P.interval (g x.1) (cableStrand _ (F x.1 x.2) t) := fun t =>
    congrArg (fun x : Σ i, Fin (P.colour i) => P.interval x.1 (cableStrand _ x.2 t))
      (finSigmaFinEquiv.symm_apply_apply _)
  refine ⟨ε x.1, hε x.1, fun t ht => ?_⟩
  beta_reduce
  rw [h1, heq _ _ (cableStrand_mem_Icc _ ht), hF]

end FurtherTheorems.GraphLikeBasis
