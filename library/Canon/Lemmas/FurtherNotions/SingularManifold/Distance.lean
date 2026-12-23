import Canon.Lemmas.FurtherNotions.SingularManifold.NearSets

/-!
# The distance from a stratum of a manifold with singularities

The points of the open strata near a deeper stratum have a distance from it.  Cut off at a width
less than the lengths of all cones it is a continuous function on the less deep open strata, and on
the cones of such a stratum it is constant.

## Main definitions

* `ConeMaps.distance S c i x`: the distance from the stratum of codimension `i + 1`, cut off at `c`.

## Main results

* `GluedSpace.eq_of_mk_eq`: points off the walls are not glued to each other.
* `ConeMaps.IsSingularManifold.continuous_distance`: the distance is continuous.
* `ConeMaps.IsSingularManifold.isCompact_le_distance`: the points of an open stratum at a distance
  from all deeper strata form a compact set.
* `ConeMaps.IsSingularManifold.distance_cone_cone`: it is that of the vertex on the cones of a less
  deep stratum.
-/

open Bundle HigherBord Set Topology Filter

open scoped ContDiff Manifold

namespace CobordismSingularities

namespace GluedSpace

variable {k : ℕ} {T : Type*} {P : Fin (k + 1) → Set ((ℕ → ℝ) × T)}

/-- A point off the walls is glued only to points of less deep strata. -/
theorem eq_of_mk_eq {j j' : Fin (k + 1)} {x : P j} {x' : P j'}
    (hx : ∀ i : Fin k, (j : ℕ) ≤ i → x.1.1 (radialCoord k i) ≠ 0) (hjj : (j : ℕ) ≤ j')
    (h : mk j x = mk j' x') : (⟨j, x⟩ : Σ j, P j) = ⟨j', x'⟩ := by
  -- the points glued to `x`
  let Q : (Σ j, P j) → Prop := fun b => b = ⟨j, x⟩ ∨ ∃ i : Fin k, j = i.succ ∧ (b.1 : ℕ) ≤ i ∧
    b.2.1.1 (radialCoord k i) = 0 ∧
      ((stratumCoords k ((i : ℕ) + 1)).indicator b.2.1.1, b.2.1.2) = x.1
  have hQ : ∀ b b', IsBeneath P b b' → Q b = Q b' := by
    rintro _ _ @⟨i, j₁, hj, y, z, h0, hz⟩
    refine propext ⟨?_, ?_⟩
    · rintro (hb | ⟨m, rfl, hm, hm0, hmx⟩)
      · obtain ⟨rfl, hb⟩ := Sigma.mk.inj_iff.1 hb
        obtain rfl := eq_of_heq hb
        exact absurd h0 (hx i hj)
      · rcases lt_trichotomy i m with him | rfl | him
        · refine Or.inr ⟨m, rfl, Nat.succ_le_of_lt him, ?_, ?_⟩
          · rw [hz]
            exact (indicator_of_mem ((ConeSpace.radialCoord_mem_stratumCoords_iff m _).2
              (Nat.succ_le_of_lt him)) _).trans hm0
          · rw [hz, ← hmx, indicator_indicator,
              inter_eq_left.2 (ConeSpace.stratumCoords_anti (Nat.succ_le_succ him.le))]
        · exact Or.inl (congrArg (Sigma.mk _) (Subtype.ext (hz.trans hmx)))
        · refine absurd ?_ (hx i (Nat.succ_le_of_lt him))
          rw [← hmx]
          exact (indicator_of_mem ((ConeSpace.radialCoord_mem_stratumCoords_iff i _).2
            (Nat.succ_le_of_lt him)) _).trans h0
    · rintro (hb | ⟨m, rfl, hm, hm0, hmx⟩)
      · obtain ⟨rfl, hb⟩ := Sigma.mk.inj_iff.1 hb
        obtain rfl := eq_of_heq hb
        exact Or.inr ⟨i, rfl, hj, h0, hz.symm⟩
      · have him : (i : ℕ) + 1 ≤ m := hm
        rw [hz] at hm0 hmx
        refine Or.inr ⟨m, rfl, (hj.trans (Nat.le_succ _)).trans him, ?_, ?_⟩
        · exact (indicator_of_mem ((ConeSpace.radialCoord_mem_stratumCoords_iff m _).2 him)
            _).symm.trans hm0
        · rw [← hmx, indicator_indicator,
            inter_eq_left.2 (ConeSpace.stratumCoords_anti (him.trans (Nat.le_succ _)))]
  have : Quot.lift Q hQ (mk j' x') := by
    rw [← h]
    exact Or.inl rfl
  obtain h1 | ⟨i, rfl, hi, -⟩ := this
  · exact h1.symm
  · exact absurd (hjj.trans hi) (Nat.not_succ_le_self _)

end GluedSpace

variable {n k : ℕ} {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]

namespace ConeMaps

open scoped Classical in
/-- The distance of a point from the stratum of codimension `i + 1`, cut off at `c`. -/
noncomputable def distance (S : ConeMaps X M) (c : ℝ) (i : Fin k) (x : M) : ℝ :=
  if h : ∃ p ∈ S.coneSet i, p.1 < c ∧ S.cone i p = x then h.choose.1 else c

variable {S : ConeMaps X M} {c : ℝ} {i : Fin k}

/-- The distance is cut off. -/
theorem distance_le (x : M) : S.distance c i x ≤ c := by
  unfold distance
  split_ifs with h
  · exact h.choose_spec.2.1.le
  · exact le_rfl

/-- Nearer than `c` a point is on a cone at its distance. -/
theorem exists_cone_of_distance_lt {x : M} (h : S.distance c i x < c) :
    ∃ p ∈ S.coneSet i, p.1 = S.distance c i x ∧ S.cone i p = x := by
  unfold distance at h ⊢
  split_ifs at h ⊢ with h'
  · exact ⟨_, h'.choose_spec.1, rfl, h'.choose_spec.2.2⟩
  · exact absurd h (lt_irrefl c)

/-- Off the neighbourhood of the stratum the distance is cut off. -/
theorem distance_of_notMem_near {x : M} (hx : x ∉ S.near i) : S.distance c i x = c := by
  refine (distance_le x).eq_of_not_lt fun h => hx ?_
  obtain ⟨p, hp, -, h⟩ := exists_cone_of_distance_lt h
  exact Or.inr ⟨p, hp, h⟩

namespace IsConical

variable (hS : S.IsConical)

include hS

/-- On the cones the distance is the first coordinate. -/
theorem distance_cone {p : ℝ × S.Links i} (hp : p ∈ S.coneSet i) :
    S.distance c i (S.cone i p) = min p.1 c := by
  have he : ∀ q ∈ S.coneSet i, S.cone i q = S.cone i p → q.1 = p.1 := fun q hq h =>
    (Prod.mk_inj.1 (hS.eq_of_cone_eq hq hp h)).1
  unfold distance
  split_ifs with h
  · obtain ⟨h1, h2, h3⟩ := h.choose_spec
    rw [he _ h1 h3] at h2 ⊢
    exact (min_eq_left h2.le).symm
  · exact (min_eq_right (not_lt.1 fun h0 => h ⟨p, hp, h0, rfl⟩)).symm

/-- Points of less deep strata are not at distance zero. -/
theorem distance_pos (hc : 0 < c) {x : M} (hx : S.codim x < i.succ) : 0 < S.distance c i x := by
  rcases (distance_le x).eq_or_lt with h | h
  · exact hc.trans_eq h.symm
  · obtain ⟨p, hp, h1, rfl⟩ := exists_cone_of_distance_lt h
    rw [← h1]
    refine lt_of_le_of_ne hp.1 fun h0 => hx.ne ?_
    rw [show p = (0, p.2) from Prod.ext h0.symm rfl, hS.cone_zero]
    exact p.2.param.2

/-- The points of a cone in the open stratum `j` are over the open stratum `j` of the link. -/
theorem mem_openLinkPoints {j : Fin ((i : ℕ) + 1)} {x : S.linkPoints i j} {r : ℝ} (h0 : 0 < r)
    (hr : r < S.width x.1.2) (h : S.codim (S.cone i (r, .mk j x)) = linkCodim j) :
    x ∈ S.openLinkPoints i j := by
  obtain ⟨j', x', hx', he⟩ := S.exists_mem_openLinkPoints i (.mk j x)
  have hw : (x'.1.2 : S.Stratum i.succ) = x.1.2 := (congrArg GluedSpace.param he).symm
  rw [he, hS.codim_cone i j' x' r hx' h0 (by rwa [hw])] at h
  obtain rfl : j' = j := Fin.castLE_injective _ h
  obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 (GluedSpace.eq_of_mk_eq hx' le_rfl he.symm)).2
  exact hx'

/-- Two points of the links whose cones meet off the vertex are the same. -/
theorem eq_of_cone_mk_eq {j : Fin ((i : ℕ) + 1)} {x x' : S.linkPoints i j} {r r' : ℝ}
    (hx : x ∈ S.openLinkPoints i j) (h0 : 0 < r) (hr : r < S.width x.1.2) (h0' : 0 ≤ r')
    (hr' : r' < S.width x'.1.2) (h : S.cone i (r, .mk j x) = S.cone i (r', .mk j x')) :
    r = r' ∧ x = x' := by
  have hp : (r, .mk j x) ∈ S.coneSet i := ⟨h0.le, hr⟩
  have hp' : (r', .mk j x') ∈ S.coneSet i := ⟨h0', hr'⟩
  obtain rfl : r = r' := (Prod.mk_inj.1 (hS.eq_of_cone_eq hp hp' h)).1
  have he := congrArg Subtype.val
    ((hS.isOpenEmbedding_cone i).injective (a₁ := ⟨_, hp, h0⟩) (a₂ := ⟨_, hp', h0⟩) h)
  exact ⟨rfl, eq_of_heq (Sigma.mk.inj_iff.1
    (GluedSpace.eq_of_mk_eq hx le_rfl (Prod.mk_inj.1 he).2)).2⟩

end IsConical

namespace IsSingularManifold

variable (hS : S.IsSingularManifold)

include hS

/-- Nearer than `c` a point of the open stratum `j` is on the cone over one of the link. -/
theorem exists_openLinkPoints_of_distance_lt {j : Fin ((i : ℕ) + 1)} {y : S.Stratum (linkCodim j)}
    (h : S.distance c i y < c) : ∃ x ∈ S.openLinkPoints i j, 0 < S.distance c i y ∧
      S.distance c i y < S.width x.1.2 ∧ y.1 = S.cone i (S.distance c i y, .mk j x) := by
  obtain ⟨p, hp, -, hpy⟩ := exists_cone_of_distance_lt h
  obtain ⟨x, hx, r, h0, hr, hy⟩ := hS.exists_cone (y := y) (Or.inr ⟨p, hp, hpy⟩)
  have hd : S.distance c i y = min r c := by
    rw [hy]
    exact hS.distance_cone (p := (r, .mk j x)) ⟨h0.le, hr⟩
  rw [min_eq_left ((min_lt_iff.1 (hd ▸ h)).resolve_right (lt_irrefl c)).le] at hd
  rw [hd]
  exact ⟨x, hx, h0, hr, hy⟩

/-- The distance is continuous on the less deep open strata. -/
theorem continuous_distance [CompactSpace M] [T2Space M] (hc : ∀ x, c < S.width x)
    {j : Fin (k + 1)} (hj : (j : ℕ) ≤ i) : Continuous fun y : S.Stratum j => S.distance c i y := by
  have hlt : j < i.succ := Fin.lt_def.2 (Nat.lt_succ_of_le hj)
  refine continuous_iff_lower_upperSemicontinuous.2 ⟨lowerSemicontinuous_iff_isClosed_preimage.2
    fun b => ?_, upperSemicontinuous_iff_isOpen_preimage.2 fun b => ?_⟩
  · rcases le_or_gt c b with hb | hb
    · convert isClosed_univ
      exact eq_univ_of_forall fun y => (distance_le _).trans hb
    · convert (hS.isClosed_cone_le i b fun x => hb.trans (hc x)).preimage continuous_subtype_val
        using 1
      ext y
      constructor
      · intro hy
        obtain ⟨p, hp, h1, h2⟩ := exists_cone_of_distance_lt (hy.trans_lt hb)
        exact Or.inr ⟨p, ⟨hp, h1.trans_le hy⟩, h2⟩
      · rintro (hy | ⟨p, ⟨hp, hpb⟩, hy⟩)
        · exact absurd (hy.trans_eq y.2) (not_le.2 hlt)
        · show S.distance c i y ≤ b
          rw [← hy, hS.distance_cone hp]
          exact (min_le_left _ _).trans hpb
  · rcases lt_or_ge c b with hb | hb
    · convert isOpen_univ
      exact eq_univ_of_forall fun y => (distance_le _).trans_lt hb
    rcases le_or_gt b 0 with h0 | h0
    · convert isOpen_empty
      refine eq_empty_of_forall_notMem fun y hy => ?_
      obtain ⟨p, hp, h1, -⟩ := exists_cone_of_distance_lt (lt_of_lt_of_le hy hb)
      exact absurd (hp.1.trans_eq h1) (not_le.2 (lt_of_lt_of_le hy h0))
    · convert (hS.isOpen_cone_lt i b h0).preimage continuous_subtype_val using 1
      ext y
      constructor
      · intro hy
        obtain ⟨p, hp, h1, h2⟩ := exists_cone_of_distance_lt (lt_of_lt_of_le hy hb)
        exact Or.inr ⟨p, ⟨hp, h1.trans_lt hy⟩, h2⟩
      · rintro (hy | ⟨p, ⟨hp, hpb⟩, hy⟩)
        · exact absurd (y.2.symm.trans hy) hlt.ne
        · show S.distance c i y < b
          rw [← hy, hS.distance_cone hp]
          exact (min_le_left _ _).trans_lt hpb

/-- The part of an open stratum at a distance from all deeper strata is compact. -/
theorem isCompact_le_distance [CompactSpace M] [T2Space M] (hc : ∀ x, c < S.width x)
    (j : Fin (k + 1)) {δ : ℝ} (hδ : 0 < δ) :
    IsCompact {y : S.Stratum j | ∀ i : Fin k, (j : ℕ) ≤ i → δ ≤ S.distance c i y} := by
  refine isCompact_iff_ultrafilter_le_nhds.2 fun U hU => ?_
  obtain ⟨x, -, hx⟩ := isCompact_univ.ultrafilter_le_nhds (U.map Subtype.val) (by simp)
  have hj : j ≤ S.codim x := isClosed_iff_ultrafilter.1 (S.isClosed_le_codim j) x _ hx
    (Ultrafilter.mem_map.2 (univ_mem' fun y => y.2.ge))
  replace hx : Tendsto (Subtype.val : S.Stratum j → M) U (𝓝 x) := hx
  obtain hj | hj := hj.eq_or_lt
  · have hx' : (U : Filter (S.Stratum j)) ≤ 𝓝 ⟨x, hj.symm⟩ := tendsto_subtype_rng (f := id).2 hx
    refine ⟨_, isClosed_iff_ultrafilter.1 ?_ _ U hx' (le_principal_iff.1 hU), hx'⟩
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun hi =>
      isClosed_le continuous_const (hS.continuous_distance hc hi)
  · obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 ((Fin.zero_le _).trans_lt hj).ne'
    have hji : j < i.succ := hj.trans_eq hi.symm
    obtain ⟨y, hy, hyU⟩ := ((hx.eventually ((hS.isOpen_cone_lt i δ hδ).mem_nhds
      (Or.inl hi.symm))).and (le_principal_iff.1 hU)).exists
    obtain hy | ⟨p, ⟨hp, hpδ⟩, hy⟩ := hy
    · exact absurd (y.2.symm.trans hy) hji.ne
    · refine absurd (hyU i (Nat.le_of_lt_succ (Fin.lt_def.1 hji))) (not_le.2 ?_)
      rw [← hy, hS.distance_cone hp]
      exact (min_le_left _ _).trans_lt hpδ

/-- On the cones of a less deep stratum the distance is that of the vertex. -/
theorem distance_cone_cone {i' : Fin (i : ℕ)} {p : ℝ × S.Links (i'.castLE i.isLt.le)}
    (hp : p ∈ S.coneSet (i'.castLE i.isLt.le)) :
    S.distance c i (S.cone (i'.castLE i.isLt.le) p) = S.distance c i p.2.param := by
  by_cases h : (p.2.param : M) ∈ S.near i
  · obtain ⟨q, hq, q', hq', h1, h2, h3, -⟩ := hS.exists_cone_eq_cone hp h
    rw [h1, h2, hS.distance_cone hq, hS.distance_cone hq', h3]
  · rw [distance_of_notMem_near h,
      distance_of_notMem_near fun h' => h (hS.nested_near i i' p hp h')]

end IsSingularManifold

end ConeMaps

end CobordismSingularities
