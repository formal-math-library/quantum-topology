import Canon.Lemmas.FurtherNotions.SingularManifold.Nested

/-!
# The neighbourhoods of the strata of a manifold with singularities

In a manifold with singularities a point near a stratum has a distance from the stratum and a
nearest point in it.  Both are continuous, so the points at small distance are open, and in a
compact manifold the points at distance at most `c` are closed together with the deeper strata.

## Main results

* `ConeMaps.IsConical.isOpen_cone`: the distance and the nearest point are continuous.
* `ConeMaps.IsConical.isOpen_cone_lt`: the open neighbourhoods.
* `ConeMaps.IsConical.exists_tendsto_cone`: the cones are proper over the strata.
* `ConeMaps.IsSingularManifold.isClosed_cone_le`: the closed neighbourhoods.
-/

open Bundle HigherBord Set Topology Filter

open scoped ContDiff Manifold

namespace CobordismSingularities

variable {n k : ℕ} {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]

/-- The parameter of a point of a glued space is continuous. -/
theorem GluedSpace.continuous_param {T : Type*} [TopologicalSpace T]
    {P : Fin (k + 1) → Set ((ℕ → ℝ) × T)} : Continuous (param (P := P)) :=
  continuous_quot_lift _ (continuous_sigma fun _ => continuous_snd.comp continuous_subtype_val)

namespace ConeMaps.IsConical

variable {S : ConeMaps X M} (hS : S.IsConical) {i : Fin k}

include hS

/-- Off the vertex a cone does not meet its stratum. -/
theorem codim_cone_lt {p : ℝ × S.Links i} (hp : p ∈ S.coneSet i) (h0 : 0 < p.1) :
    S.codim (S.cone i p) < i.succ := by
  obtain ⟨r, a⟩ := p
  obtain ⟨j, x, hx, rfl⟩ := S.exists_mem_openLinkPoints i a
  rw [hS.codim_cone i j x r hx h0 hp.2]
  exact Fin.lt_def.2 j.isLt

/-- A point of a cone that is in the stratum is its vertex. -/
theorem eq_of_codim_cone {p : ℝ × S.Links i} (hp : p ∈ S.coneSet i)
    (h : S.codim (S.cone i p) = i.succ) : p.1 = 0 ∧ S.cone i p = p.2.param := by
  have h0 : p.1 = 0 := by
    by_contra h0
    exact (hS.codim_cone_lt hp (lt_of_le_of_ne hp.1 (Ne.symm h0))).ne h
  exact ⟨h0, (congrArg (fun r => S.cone i (r, p.2)) h0).trans (hS.cone_zero i p.2)⟩

/-- The distance from the stratum and the point of the stratum are those of a point of `M`. -/
theorem eq_of_cone_eq {p p' : ℝ × S.Links i} (hp : p ∈ S.coneSet i) (hp' : p' ∈ S.coneSet i)
    (h : S.cone i p = S.cone i p') : (p.1, p.2.param) = (p'.1, p'.2.param) := by
  by_cases hc : S.codim (S.cone i p) = i.succ
  · obtain ⟨h0, h1⟩ := hS.eq_of_codim_cone hp hc
    obtain ⟨h0', h1'⟩ := hS.eq_of_codim_cone hp' (h ▸ hc)
    exact Prod.ext (h0.trans h0'.symm) (Subtype.ext (h1.symm.trans (h.trans h1')))
  · have hpos : ∀ q ∈ S.coneSet i, S.cone i q = S.cone i p → 0 < q.1 := fun q hq he =>
      lt_of_le_of_ne hq.1 fun h0 => hc <| by
        rw [← he, show q = (0, q.2) from Prod.ext h0.symm rfl, hS.cone_zero]
        exact q.2.param.2
    have := (hS.isOpenEmbedding_cone i).injective (a₁ := ⟨p, hp, hpos p hp rfl⟩)
      (a₂ := ⟨p', hp', hpos p' hp' h.symm⟩) h
    rw [Subtype.mk.inj this]

/-- The points whose distance from a stratum and nearest point in it lie in an open set are
open. -/
theorem isOpen_cone {O : Set (ℝ × S.Stratum i.succ)} (hO : IsOpen O) :
    IsOpen (Subtype.val '' {x : S.Stratum i.succ | (0, x) ∈ O} ∪
      S.cone i '' (S.coneSet i ∩ {p | (p.1, p.2.param) ∈ O})) := by
  set W := Subtype.val '' {x : S.Stratum i.succ | (0, x) ∈ O} ∪
    S.cone i '' (S.coneSet i ∩ {p | (p.1, p.2.param) ∈ O})
  have hW : W = Subtype.val '' (Subtype.val ⁻¹' W : Set (S.near i)) := by
    rw [Subtype.image_preimage_coe, eq_comm, Set.inter_eq_right]
    exact Set.union_subset_union (by rintro _ ⟨x, -, rfl⟩; exact x.2)
      (Set.image_mono Set.inter_subset_left)
  rw [hW]
  refine (hS.isOpen_near i).isOpenMap_subtype_val _ ((hS.isQuotientMap_cone i).isOpen_preimage.1 ?_)
  rw [isOpen_sum_iff]
  constructor
  · convert hO.preimage (f := fun p : S.coneSet i => (p.1.1, p.1.2.param)) ?_ using 1
    · ext p
      refine ⟨?_, fun h => Or.inr ⟨p, ⟨p.2, h⟩, rfl⟩⟩
      rintro (⟨x, hx, he⟩ | ⟨p', ⟨hp', h⟩, he⟩)
      · obtain ⟨h0, h1⟩ := hS.eq_of_codim_cone p.2 ((congrArg S.codim he).symm.trans x.2)
        exact (congrArg (· ∈ O) (Prod.ext h0.symm (Subtype.ext (he.trans h1)))).mp hx
      · exact (congrArg (· ∈ O) (hS.eq_of_cone_eq hp' p.2 he)).mp h
    · exact (continuous_fst.comp continuous_subtype_val).prodMk
        (GluedSpace.continuous_param.comp (continuous_snd.comp continuous_subtype_val))
  · convert hO.preimage (f := fun x : S.Stratum i.succ => ((0 : ℝ), x)) ?_ using 1
    · ext x
      refine ⟨?_, fun h => Or.inl ⟨x, h, rfl⟩⟩
      rintro (⟨x', hx, he⟩ | ⟨p', ⟨hp', h⟩, he⟩)
      · exact (Subtype.ext he ▸ hx :)
      · obtain ⟨h0, h1⟩ := hS.eq_of_codim_cone hp' ((congrArg S.codim he).trans x.2)
        exact (congrArg (· ∈ O) (Prod.ext h0 (Subtype.ext (h1.symm.trans he)))).mp h
    · exact continuous_const.prodMk continuous_id

/-- The distance from a stratum and the nearest point in it are continuous at the stratum. -/
theorem tendsto_of_tendsto_cone {ι : Type*} {l : Filter ι} {p : ι → ℝ × S.Links i}
    (hp : ∀ᶠ z in l, p z ∈ S.coneSet i) {s : S.Stratum i.succ}
    (hs : Tendsto (fun z => S.cone i (p z)) l (𝓝 s.1)) :
    Tendsto (fun z => ((p z).1, (p z).2.param)) l (𝓝 (0, s)) := by
  refine (nhds_basis_opens _).tendsto_right_iff.2 fun O hO => ?_
  filter_upwards [hp, hs.eventually ((hS.isOpen_cone hO.2).mem_nhds (Or.inl ⟨s, hO.1, rfl⟩))]
  rintro z hz (⟨x, hx, he⟩ | ⟨p', ⟨hp', h⟩, he⟩)
  · obtain ⟨h0, h1⟩ := hS.eq_of_codim_cone hz ((congrArg S.codim he).symm.trans x.2)
    exact (congrArg (· ∈ O) (Prod.ext h0.symm (Subtype.ext (he.trans h1)))).mp hx
  · exact (congrArg (· ∈ O) (hS.eq_of_cone_eq hp' hz he)).mp h

/-- The points at distance less than `c` from a stratum are open. -/
theorem isOpen_cone_lt (i : Fin k) (c : ℝ) (hc : 0 < c) :
    IsOpen ({x | S.codim x = i.succ} ∪ S.cone i '' (S.coneSet i ∩ {p | p.1 < c})) := by
  convert hS.isOpen_cone (i := i) (isOpen_lt continuous_fst continuous_const) (O := {q | q.1 < c})
    using 1
  refine congrArg (· ∪ _) (Set.ext fun x => ⟨fun h => ⟨⟨x, h⟩, hc, rfl⟩, ?_⟩)
  rintro ⟨x, -, rfl⟩
  exact x.2

/-- A family of points of the cones converges when its distances and its points of the stratum
do. -/
theorem exists_tendsto_cone {ι : Type*} {U : Ultrafilter ι} {p : ι → ℝ × S.Links i}
    (hp : ∀ᶠ z in U, p z ∈ S.coneSet i) {s : S.Stratum i.succ}
    (hs : Tendsto (fun z => (p z).2.param) U (𝓝 s)) {r : ℝ}
    (hr : Tendsto (fun z => (p z).1) U (𝓝 r)) (hw : r < S.width s) :
    ∃ a : S.Links i, a.param = s ∧ Tendsto (fun z => S.cone i (p z)) U (𝓝 (S.cone i (r, a))) := by
  choose g hg using fun z => Quot.exists_rep (p z).2
  obtain ⟨j, hj⟩ : ∃ j, ∀ᶠ z in U, (g z).1 = j :=
    Ultrafilter.eventually_exists_iff.1 (Eventually.of_forall fun z => ⟨_, rfl⟩)
  have hj' : Set.range (Sigma.mk j) ∈ U.map g := mem_of_superset (x := {z | (g z).1 = j}) hj
    fun z hz => ⟨(hz : (g z).1 = j) ▸ (g z).2, Sigma.ext (Eq.symm hz) (by simp)⟩
  let V : Ultrafilter (S.linkPoints i j) := (U.map g).comap sigma_mk_injective hj'
  have hV : Filter.map (Sigma.mk j) (V : Filter (S.linkPoints i j)) = Filter.map g U := by
    rw [Ultrafilter.coe_comap, Filter.map_comap_of_mem hj', Ultrafilter.coe_map]
  obtain ⟨x, rfl, hx⟩ := S.exists_tendsto_linkPoints i j V (s := s) <| by
    have h : Tendsto (fun q : Σ j, S.linkPoints i j => q.2.1.2) (Filter.map g U) (𝓝 s) :=
      tendsto_map'_iff.2 (hs.congr fun z => by rw [← hg z]; rfl)
    rw [← hV] at h
    exact tendsto_map'_iff.1 h
  refine ⟨.mk j x, rfl, ?_⟩
  have h : Tendsto g U (𝓝 ⟨j, x⟩) := by
    rw [Tendsto, ← hV]
    exact ((continuous_sigmaMk (σ := fun j => S.linkPoints i j)).tendsto x).comp hx
  have h2 : Tendsto p U (𝓝 (r, .mk j x)) :=
    (hr.prodMk_nhds (((continuous_quot_mk.tendsto _).comp h).congr hg)).congr fun z => rfl
  have hc : ContinuousOn (S.cone i) (S.coneSet i) := continuousOn_iff_continuous_domRestrict.2
    (continuous_subtype_val.comp ((hS.isQuotientMap_cone i).continuous.comp continuous_inl))
  exact (hc (r, .mk j x) ⟨ge_of_tendsto hr (hp.mono fun z hz => hz.1), hw⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨h2, hp⟩)

end ConeMaps.IsConical

namespace ConeMaps.IsSingularManifold

variable {S : ConeMaps X M} (hS : S.IsSingularManifold)

include hS

/-- With the deeper strata the points at distance at most `c` are closed. -/
theorem isClosed_cone_le [CompactSpace M] [T2Space M] (i : Fin k) (c : ℝ)
    (hc : ∀ x, c < S.width x) :
    IsClosed ({x | i.succ ≤ S.codim x} ∪ S.cone i '' (S.coneSet i ∩ {p | p.1 ≤ c})) := by
  refine isClosed_iff_ultrafilter.2 fun y U hy hU => ?_
  obtain hU | hU := Ultrafilter.union_mem_iff.1 hU
  · exact Or.inl (isClosed_iff_ultrafilter.1 (S.isClosed_le_codim i.succ) y U hy hU)
  let V := Ultrafilter.ofComapInfPrincipal hU
  have hV : ∀ᶠ p in V, p ∈ S.coneSet i ∧ p.1 ≤ c := Ultrafilter.ofComapInfPrincipal_mem hU
  have hVy : Tendsto (S.cone i) V (𝓝 y) := by
    rw [Tendsto, ← Ultrafilter.coe_map, Ultrafilter.ofComapInfPrincipal_eq_of_map hU]
    exact hy
  obtain ⟨r, hr, hVr⟩ := isCompact_Icc.ultrafilter_le_nhds (V.map Prod.fst) (s := Set.Icc 0 c)
    (le_principal_iff.2 (hV.mono fun p hp => ⟨hp.1.1, hp.2⟩))
  obtain ⟨s, -, hVs⟩ := isCompact_univ.ultrafilter_le_nhds (V.map fun p => (p.2.param : M))
    (by simp)
  have hs : i.succ ≤ S.codim s := isClosed_iff_ultrafilter.1 (S.isClosed_le_codim i.succ) s _ hVs
    (Ultrafilter.mem_map.2 (univ_mem' fun p => p.2.param.2.ge))
  replace hVs : Tendsto (fun p : ℝ × S.Links i => (p.2.param : M)) V (𝓝 s) := hVs
  obtain hs | hs := hs.eq_or_lt
  · obtain ⟨a, -, ha⟩ := hS.exists_tendsto_cone (hV.mono fun p hp => hp.1) (s := ⟨s, hs.symm⟩)
      (tendsto_subtype_rng.2 hVs) hVr (hr.2.trans_lt (hc s))
    obtain rfl := tendsto_nhds_unique hVy ha
    exact Or.inr ⟨_, ⟨⟨hr.1, hr.2.trans_lt (hc _)⟩, hr.2⟩, rfl⟩
  · obtain ⟨i', hi'⟩ := Fin.exists_succ_eq.2 ((Fin.zero_le _).trans_lt hs).ne'
    have hi : i < i' := Fin.succ_lt_succ_iff.1 (hs.trans_eq hi'.symm)
    have hn : ∀ᶠ p : ℝ × S.Links i in V, (p.2.param : M) ∈ S.near i' :=
      hVs.eventually ((hS.isOpen_near i').mem_nhds (Or.inl hi'.symm))
    obtain ⟨q, hq⟩ := ((hV.and hn).mono fun p hp =>
      hS.exists_cone_eq_cone (i := i') (i' := ⟨i, hi⟩) hp.1.1 hp.2).choice
    obtain ⟨q', hq'⟩ := (hq.mono fun p hp => hp.2).choice
    have hlim := (hS.tendsto_of_tendsto_cone (hq'.mono fun p hp => hp.1) (s := ⟨s, hi'.symm⟩)
      (hVs.congr' (hq'.mono fun p hp => hp.2.2.1))).congr'
        (hq'.mono fun p hp => Prod.mk_inj.2 ⟨hp.2.2.2.1.symm, hp.2.2.2.2.symm⟩)
    obtain ⟨a, ha, hlim'⟩ := hS.exists_tendsto_cone (hq.mono fun p hp => hp.1)
      hlim.snd_nhds hlim.fst_nhds (S.width_pos s)
    have hys := tendsto_nhds_unique hVy (hlim'.congr' (hq'.mono fun p hp => hp.2.1.symm))
    rw [hS.cone_zero, ha] at hys
    exact Or.inl (hys ▸ hs.le)

end ConeMaps.IsSingularManifold

end CobordismSingularities
