/-
The half-translation structure of a flat structure of the proofs.
-/
import Canon.Lemmas.Links2.Proofs.FlatCover.Polar
import Canon.Published2.HalfTranslation.QuarterTurn

/-!
# The half-translation structure of a flat cover

In the proofs the flat structure on the universal covering of a surface lists its special points,
the cone points and the cusps, with the quarter discs around them. Forgetting the cusps leaves a
half-translation structure.

## Main results

* `Published2.Links.FlatCover.map_polar`: the star of a cone point is a punctured neighbourhood.
* `Published2.Links.FlatCover.toFlatStructure`: the half-translation structure.
* `Published2.Links.FlatCover.toFlatStructure_rotate`: exchanging the two foliations.
-/

open Complex Filter Set Topology
open Published2.HalfTranslation Published2.Links.HalfTranslation
open scoped Real

namespace Published2.Links.FlatCover

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] (D : Surface.FlatCover G X)

/-- The cone points of a flat cover: its special points that are no cusps. -/
def singular : Set X := {x | ∃ q, D.point q = some x}

variable {D} {q : D.Special}

/-- Along polar coordinates the distance tends to zero at the end of the left half plane. -/
theorem eventually_polar {V : Set X} {s : ℝ} (hs : 0 < s)
    (h : ∀ k, ∀ z ∈ Surface.quarterDisc s, D.quarter q k z ∈ V) :
    ∀ᶠ ζ in comap re atBot, polar D q ζ ∈ V := by
  filter_upwards [preimage_mem_comap (Iio_mem_atBot (Real.log s))] with ζ hζ
  exact h _ _ (exp_mem_quarterDisc hs (by simpa using hζ) (im_sub_mem_Ico ζ)).1

/-- The star of a cusp leaves every compact set. -/
theorem eventually_polar_notMem (hq : D.point q = none) {K : Set X} (hK : IsCompact K) :
    ∀ᶠ ζ in comap re atBot, polar D q ζ ∉ K := by
  obtain ⟨s, hs, h⟩ := D.eventually_notMem_compact q hq K hK
  exact eventually_polar (V := Kᶜ) hs h

/-- The star of a cone point fills out a punctured neighbourhood. -/
theorem map_polar {x : X} (hx : D.point q = some x) :
    map (polar D q) (comap re atBot) = 𝓝[≠] x := by
  have hr := D.radius_pos
  refine le_antisymm (tendsto_nhdsWithin_iff.2 ⟨fun V hV => ?_, ?_⟩) fun T hT => ?_
  · have hp : (D.period q : ℤ) ≠ 0 := by
      rw [Nat.cast_ne_zero, Ne, D.period_eq_zero_iff, hx]
      exact Option.some_ne_none x
    have hev : ∀ᶠ z in 𝓝[Surface.quarterDisc D.radius] 0, ∀ i ∈ Finset.range (D.period q),
        D.quarter q i z ∈ V :=
      (Finset.eventually_all _).2 fun i _ => D.tendsto_point q x hx i hV
    obtain ⟨s, hs, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
    refine eventually_polar (lt_min hs hr) fun k z hz => ?_
    have hmod := Int.emod_nonneg k hp
    have hlt := Int.emod_lt_of_pos k (lt_of_le_of_ne (Nat.cast_nonneg _) hp.symm)
    have h := hsub ⟨by simpa using hz.2.2.2.trans_le (min_le_left _ _),
      Surface.quarterDisc_mono (min_le_right _ _) hz⟩ (k % D.period q).toNat
      (Finset.mem_range.2 (by omega))
    rwa [Int.toNat_of_nonneg hmod, Surface.FlatCover.quarter_eq_of_dvd q (k := k)
      (Int.dvd_sub_self_of_emod_eq rfl)] at h
  · exact eventually_polar (V := {x}ᶜ) hr fun k z hz => D.quarter_ne_point q k hz hx
  · obtain ⟨t, ht, hsub⟩ := mem_map.1 hT
    obtain ⟨b, hb⟩ := mem_atBot_sets.1 ht
    refine insert_mem_nhds_iff.1 (mem_of_superset (D.mem_nhds_point q x hx
      (min (Real.exp b) (D.radius / 2)) ⟨lt_min (Real.exp_pos b) (half_pos hr),
        (min_le_right _ _).trans_lt (half_lt_self hr)⟩)
      (insert_subset_insert (iUnion_subset fun k => ?_)))
    rintro _ ⟨z, hz, rfl⟩
    rw [quarter_eq_polar q k (Surface.quarterDisc_mono ((min_le_right _ _).trans
      (half_le_self hr.le)) hz)]
    refine hsub (hb _ ?_)
    have := (Real.log_le_iff_le_exp (norm_pos_iff.2 hz.2.2.1)).2
      (hz.2.2.2.le.trans (min_le_left (Real.exp b) (D.radius / 2)))
    simpa [log_re] using this

/-- A point of a chart is no cone point. -/
theorem notMem_singular {e : OpenPartialHomeomorph X ℂ} (he : e ∈ D.charts) {x : X}
    (hx : x ∈ e.source) : x ∉ singular D := fun ⟨q, hq⟩ => D.notMem_source q x hq e he hx

variable (D) in
/-- The half-translation structure of a flat cover. -/
def toFlatStructure [T2Space X] : FlatStructure X where
  t2Space := ‹_›
  singular := singular D
  charts := D.charts
  eventually_notMem_singular x := by
    by_cases hx : x ∈ singular D
    · obtain ⟨q, hq⟩ := hx
      rw [← map_polar hq]
      exact eventually_polar (V := (singular D)ᶜ) D.radius_pos fun k z hz ⟨q', hq'⟩ =>
        D.quarter_ne_point q k hz hq' rfl
    · obtain ⟨e, he, hxe⟩ := D.exists_chart x fun q hq => hx ⟨q, hq⟩
      exact nhdsWithin_le_nhds (mem_of_superset (e.open_source.mem_nhds hxe) fun y hy =>
        notMem_singular he hy)
  exists_chart x hx := D.exists_chart x fun q hq => hx ⟨q, hq⟩
  compatible := D.compatible
  prongs := by
    rintro x ⟨q, hq⟩
    obtain ⟨p, hp⟩ := D.even_period q
    have h6 := D.six_le_period q fun h => by simp [(D.period_eq_zero_iff q).1 h] at hq
    refine ⟨p, by omega, hasProngs_of_isPolar (j := id) D.compatible .id continuous_id
      (fun e he y hy (h : y = x) => D.notMem_source q x hq e he (h ▸ hy)) (isPolar D q) (by omega)
      (map_polar hq) (fun ζ ζ' hζ hζ' => ?_) fun ζ y _ h => ⟨_, isPolar D q, h, fun _ _ => rfl⟩⟩
    rw [id, id, polar_eq_iff hζ hζ', eq_self, true_and, hp]
    refine exists_congr fun m => ?_
    push_cast
    ring_nf

/-- **Exchanging the foliations agrees**: it is the quarter turn of the half-translation
structure. -/
theorem toFlatStructure_rotate [T2Space X] :
    toFlatStructure D.rotate = (toFlatStructure D).rotate :=
  rfl

end Published2.Links.FlatCover
