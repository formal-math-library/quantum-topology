/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.BottomWord
import Canon.Lemmas.FurtherTheorems.SLnInjective.FilledUnique
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionModel

/-!
# Webs with vertices at the standard places

A web with vertices at given places over one face is a filled web if the places are the standard
ones.  Over any row of vertices every class of tangles with the right word has a member.

## Main results

* `FurtherTheorems.SLnInjective.exists_isOver`: tangles that fit over given vertices.
* `FurtherTheorems.SLnInjective.IsPlaced.of_agreeOutside`: changes over one face in standard position.
* `FurtherTheorems.SLnInjective.IsRefilled.isFilled`, `FurtherTheorems.SLnInjective.IsFilled.isRefilled`:
  vertices at the standard places.
-/

open scoped Manifold ContDiff
open Set Skein Skein.WebPicture Skein.FramedWeb CategoryTheory TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {n : ℕ}

/-- Moving the points is injective. -/
theorem shiftPair_injective (s : Space) : Function.Injective (shiftPair s) := by
  rintro ⟨p, u⟩ ⟨q, v⟩ h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj h
  obtain rfl : p = q := add_right_cancel h1
  exact congrArg (Sigma.mk p) (eq_of_heq h2)

/-- The ends of the tangle over a face are in an interval of positive numbers. -/
theorem exists_lt_of_mem_rowPlaces {w : Fin 3 → List Bool} {P : List (ℝ × Bool)}
    (hP : IsVertexRow P) :
    ∃ W : ℝ, 0 < W ∧ ∀ a ∈ rowPlaces n w P, 0 < a.1 ∧ a.1 < W := by
  obtain ⟨B, hB⟩ := ((List.finite_toSet (rowPlaces n w P)).image Prod.fst).bddAbove
  have hpos : ∀ a ∈ rowPlaces n w P, 0 < a.1 := fun a ha => by
    rcases mem_rowPlaces.1 ha with ⟨k, j, rfl⟩ | ⟨b, hb, j, rfl⟩
    · have h1 := abs_lt.1 (abs_strandPos_lt j)
      have h2 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
      simp only [strandPlace, portPlace]
      linarith
    · have h1 := abs_lt.1 (abs_strandPos_lt j)
      have h2 := hP.le b hb
      show 0 < 3 - (b.1 + strandPos n j / 4)
      linarith
  exact ⟨max B 0 + 1, by positivity, fun a ha => ⟨hpos a ha,
    ((hB (mem_image_of_mem _ ha)).trans (le_max_left _ _)).trans_lt (lt_add_one _)⟩⟩

/-- **Tangles that fit over given vertices.**  Every class of tangles with the word of the sides of
a face and of a row of vertices has a member which continues the picture at the bottom. -/
theorem exists_isOver {w : Fin 3 → List Bool} {P : List (ℝ × Bool)} (hP : IsVertexRow P)
    (g : FT.of (portWord w ++ fans n (P.map Prod.snd)) ⟶ FT.of []) :
    ∃ (a c : ℕ) (T : FramedTangleB a c), IsPlain T ∧ FT.IsMember g T ∧ IsOver n w P T := by
  obtain ⟨W, hW0, hW⟩ := exists_lt_of_mem_rowPlaces (n := n) (w := w) hP
  obtain ⟨V, hV1, hV2, hV3, hV4, hV5⟩ :=
    exists_vertical_strands (pairwise_rowPlaces hP) hW0 one_pos hW
  rw [map_snd_rowPlaces] at hV4
  obtain ⟨a, c, T, U, h', -, hU, hT⟩ := exists_above (ι := Unit) (M := fun _ => V)
    (fun _ => hV3) (fun _ => hV4) (fun _ => hV1) (fun _ => hV2) (fun _ _ _ _ h => h) g
  obtain ⟨hT1, hT2, -, -, hT3⟩ := hT ()
  rw [Category.id_comp] at hT2
  refine ⟨_, _, T (), hT1, hT2, fun y hy => ?_⟩
  rw [hT3, hV5]
  set s : Space := !₂[1 / 8, 3, 0]
  have e : ∀ (p : ℝ × Bool) (t : ℝ), (!₂[t, -p.1, 0] + s : Space) = !₂[t + 1 / 8, 3 - p.1, 0] :=
    fun p t => by
      ext i
      fin_cases i <;> simp [s]
      ring
  have hs : (shiftPair s y).1 0 = y.1 0 + 1 / 8 := rfl
  constructor
  · rintro (h | h)
    · obtain ⟨p, hp, h⟩ := mem_iUnion₂.1 h
      obtain ⟨z, h⟩ := mem_iUnion.1 h
      have hz : y.1 0 = z := by
        rw [fst_of_mem_upRay h]
        rfl
      have h0 : 0 ≤ y.1 0 := hz ▸ z.2.1
      refine ⟨h0, (mem_rowPicture_iff (by linarith)).2 ⟨p, hp, ?_⟩⟩
      rw [hs, hz, ← e, ← shiftPair_image_upRay]
      exact mem_image_of_mem _ h
    · linarith [hU y h]
  · rintro ⟨h0, h⟩
    obtain ⟨p, hp, h⟩ := (mem_rowPicture_iff (by linarith)).1 h
    rw [hs, ← e, ← shiftPair_image_upRay] at h
    obtain ⟨z, hz, hzy⟩ := h
    obtain rfl := shiftPair_injective s hzy
    exact .inl (mem_iUnion₂.2 ⟨p, hp, mem_iUnion.2 ⟨⟨z.1 0, h0, by linarith⟩, hz⟩⟩)

/-- The strands through a port are in its window. -/
private theorem abs_sub_le_of_mem_portPicture {k : Fin 3} {l : List Bool}
    {x : TangentPair (𝓡 3) Space} (hx : x ∈ portPicture k l) : |x.1 1 - portPlace k| ≤ 1 / 4 := by
  obtain ⟨j, hx⟩ := mem_iUnion.1 hx
  rw [oriented_upLine] at hx
  obtain ⟨t, hx⟩ := mem_iUnion.1 hx
  have h1 : x.1 1 = strandPlace k l.length j := by
    rw [fst_of_mem_upRay hx]
    rfl
  have h2 := abs_strandPos_div_le j
  rwa [h1, strandPlace, add_sub_cancel_left]

/-- Near a port the picture at the bottom of a face consists of the strands through the port. -/
theorem mem_bottomPicture_iff_mem_portPicture {w : Fin 3 → List Bool} {v : List Bool} {k : Fin 3}
    {x : TangentPair (𝓡 3) Space} (hx : |x.1 1 - portPlace k| < 3 / 8) :
    x ∈ bottomPicture n w v ↔ x ∈ portPicture k (w k) := by
  refine ⟨?_, fun h => .inl (mem_iUnion.2 ⟨k, h⟩)⟩
  rw [abs_lt] at hx
  rintro (h | h)
  · obtain ⟨l, h⟩ := mem_iUnion.1 h
    have h1 := abs_le.1 (abs_sub_le_of_mem_portPicture h)
    suffices k = l from this ▸ h
    have h2 : |portPlace k - portPlace l| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    fin_cases k <;> fin_cases l <;> first | rfl | (norm_num [portPlace, abs_lt] at h2)
  · exfalso
    obtain ⟨i, h⟩ := mem_iUnion.1 h
    rw [oriented_upFan] at h
    obtain ⟨j, h⟩ := mem_iUnion.1 h
    obtain ⟨t, h⟩ := mem_iUnion.1 h
    have h1 : x.1 1 = fanGraph n (vertexPlace i) j t := by
      rw [fst_of_mem_upRay h]
      rfl
    have h2 : |strandPos n j * fan (16 * t - 1)| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ (abs_strandPos_le j) (abs_nonneg _)
        (abs_fan_le (by linarith [show (1 / 16 : ℝ) ≤ t from t.2]))
    have h3 := abs_le.1 h2
    have h4 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have h5 : ((k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ k.2
    simp only [h1, fanGraph, vertexPlace, portPlace] at hx
    linarith

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : Surface.IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S}
  {ε : F → Fin 3 → ℝ} {w : F → Fin 3 → List Bool} {W W' : FramedWeb (𝓡∂ 2) S n} {f : F}

/-- A point of an open face in the window of a port of some face is in the window of a port of its
own face. -/
theorem IsFaceCharts.exists_mem_portWindow (hk : IsFaceCharts o lam κ) {g : F} {k : Fin 3} {δ : ℝ}
    (hδ : δ ≤ 1 / 2) {p q : EuclideanSpace ℝ (Fin 2)} (hp : 0 < p 0) (hq : q ∈ portWindow k δ)
    (hb : 0 ≤ q 0 ∨ ¬ lam.IsBoundaryEdge (lam.side g k)) (h : κ f p = κ g q) :
    ∃ l, p ∈ portWindow l δ := by
  have hq1 : |q 1 - portPlace k| < 1 / 2 := hq.2.trans (by norm_num)
  rcases lt_trichotomy 0 (q 0) with h0 | h0 | h0
  · obtain ⟨-, rfl⟩ := hk.eq_of_pos hp h0 h
    exact ⟨k, hq⟩
  · exact absurd (h ▸ hk.apply_mem_edgeSet_of_eq_zero g h0.symm hq1) (hk.notMem_edgeSet f hp _)
  · obtain ⟨g', l, hne, hs⟩ := exists_second_side (hb.resolve_left (not_le.2 h0))
    have h3 := hk.glued g k g' l hne hs _ (abs_lt.1 (hq.1.trans_le hδ)) _ (abs_lt.1 hq1)
    have h4 : !₂[q 0, portPlace k + (q 1 - portPlace k)] = q := by
      ext i
      fin_cases i <;> simp
    rw [h4] at h3
    obtain ⟨-, rfl⟩ := hk.eq_of_pos hp (show 0 < -q 0 by linarith) (h.trans h3)
    refine ⟨l, ?_, ?_⟩
    · simpa using hq.1
    · simpa [abs_sub_comm] using hq.2

/-- Standard position is kept when a web is changed over one face above the distance `1/32` from the
edges, such that there is a standard picture at the bottom again. -/
theorem IsPlaced.of_agreeOutside (hk : IsFaceCharts o lam κ) {v v' : F → List Bool}
    (h : IsPlaced lam κ ε w v W) (hv : ∀ g, g ≠ f → v' g = v g)
    (hW : AgreeOutside (thickChart (κ f) (ε f) '' {p | 1 / 32 < p 0}) W W')
    (hb : W'.HasPicture (thickChart (κ f) (ε f)) {p | p 0 ∈ Ioo (0 : ℝ) (3 / 16)}
      (bottomPicture n (w f) (v' f)) (bottomVertices (v' f)) fun _ => ∅)
    (hver : ∀ p, 3 / 16 ≤ p 0 → thickChart (κ f) (ε f) p ∉ W'.vertices)
    (hr : ∀ p, 0 < p 0 → thickChart (κ f) (ε f) p ∈ W'.carrier → |p 2| < 1 ∧ p 1 < 3) :
    IsPlaced lam κ ε w v' W' := by
  set D := thickChart (κ f) (ε f) '' {p | 1 / 32 < p 0}
  have hφ := hk.injOn_thickChart f (ε f)
  have hW' : AgreeOutside D W' W := ⟨hW.1.symm, hW.2.1.symm, fun k => (hW.2.2 k).symm⟩
  have hedge : ∀ {p : S × ℝ} {e}, p.1 ∈ lam.edgeSet e → p ∉ D := by
    rintro _ e he ⟨p, hp, rfl⟩
    exact hk.notMem_edgeSet f (p := !₂[p 0, p 1]) (lt_trans (by norm_num) hp) e he
  have hbd : ∀ {p : S × ℝ}, p.1 ∈ (𝓡∂ 2).boundary S → p ∉ D := fun hp => by
    rw [lam.boundary_eq_iUnion_edgeSet] at hp
    obtain ⟨e, -, he⟩ := mem_iUnion₂.1 hp
    exact hedge he
  have hdis : ∀ {g} {p : Space}, g ≠ f → 0 < p 0 → thickChart (κ g) (ε g) p ∉ D := by
    rintro g p hg hp ⟨q, hq, h'⟩
    exact hg (hk.eq_of_apply_eq (p := !₂[p 0, p 1]) (q := !₂[q 0, q 1]) hp
      (lt_trans (by norm_num) hq) (congrArg Prod.fst h').symm)
  -- the changed region in the windows of the ports
  have hwin : ∀ {g k} {q : EuclideanSpace ℝ (Fin 2)}, q ∈ portWindow k (3 / 16) →
      (0 ≤ q 0 ∨ ¬ lam.IsBoundaryEdge (lam.side g k)) → ∀ {p : Space}, 1 / 32 < p 0 →
        κ f !₂[p 0, p 1] = κ g q → p 0 ∈ Ioo (0 : ℝ) (3 / 16) ∧ ∃ l, |p 1 - portPlace l| < 3 / 8 :=
    fun hq hb p hp he => by
      have hp0 : 0 < p 0 := lt_trans (by norm_num) hp
      obtain ⟨l, h1, h2⟩ := hk.exists_mem_portWindow (by norm_num) (p := !₂[p 0, p 1]) hp0 hq hb he
      exact ⟨⟨hp0, (abs_lt.1 h1).2⟩, l, h2⟩
  have hfr : ∀ {g k} {q : EuclideanSpace ℝ (Fin 2)}, q ∈ portWindow k (3 / 16) →
      (0 ≤ q 0 ∨ ¬ lam.IsBoundaryEdge (lam.side g k)) →
        ∀ {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}, κ g q = x.1.1 →
          (x ∈ W'.frames ↔ x ∈ W.frames) := by
    intro g k q hq hqb x hx
    by_cases hxD : x.1 ∈ D
    · obtain ⟨p, hp, hpx⟩ := hxD
      obtain ⟨hp0, l, hl⟩ := hwin hq hqb hp ((congrArg Prod.fst hpx).trans hx.symm)
      have key : ∀ {V : FramedWeb (𝓡∂ 2) S n} {u : List Bool},
          V.HasPicture (thickChart (κ f) (ε f)) {p | p 0 ∈ Ioo (0 : ℝ) (3 / 16)}
            (bottomPicture n (w f) u) (bottomVertices u) (fun _ => ∅) → (x ∈ V.frames ↔
              ∃ y ∈ portPicture l (w f l), y.1 = p ∧
                tangentPairMap (thickChart (κ f) (ε f)) y = x) := by
        intro V u hV
        constructor
        · intro hxV
          obtain ⟨y, ⟨hy, hyB⟩, rfl⟩ := hV.1.subset ⟨hxV, p, hp0, hpx⟩
          have hyp : y.1 = p := hφ hyB.1 hp0.1 hpx.symm
          exact ⟨y, (mem_bottomPicture_iff_mem_portPicture (by rwa [hyp])).1 hy, hyp, rfl⟩
        · rintro ⟨y, hy, rfl, rfl⟩
          exact (hV.1.superset ⟨y, ⟨(mem_bottomPicture_iff_mem_portPicture hl).2 hy, hp0⟩, rfl⟩).1
      exact (key hb).trans (key (h.bottom f)).symm
    · exact ⟨fun h' => (hW.1.superset ⟨h', hxD⟩).1, fun h' => (hW.1.subset ⟨h', hxD⟩).1⟩
  refine ⟨⟨fun g k hgk => ?_, fun p hp hpb => ?_⟩, ⟨fun g k hgk => ⟨?_, ?_, fun j => ?_⟩,
    fun p hp hpi => ?_⟩, fun g => ?_, fun g p hp => ?_, fun g p hp hpW => ?_⟩
  · rw [← h.boundary.picture g k hgk]
    ext x
    refine and_congr_left fun hx => ?_
    obtain ⟨p, hp, hpx⟩ := hx
    exact hfr hp (.inl p.1.2) (congrArg Prod.fst hpx)
  · exact h.boundary.ends p (hW'.mem_carrier hp (hbd hpb)) hpb
  · rw [← (h.interior.picture g k hgk).1]
    ext x
    refine and_congr_left fun hx => ?_
    obtain ⟨p, hp, hpx⟩ := hx
    exact hfr hp (.inr hgk) (congrArg Prod.fst hpx)
  · have h1 := (h.interior.picture g k hgk).2.1
    rw [empty_inter, image_empty, eq_empty_iff_forall_notMem] at h1 ⊢
    rintro _ ⟨hp, q, hq, rfl⟩
    by_cases hD : thickChart (κ g) (ε g) q ∈ D
    · obtain ⟨p, hp0, hpq⟩ := hD
      obtain ⟨h0, l, hl⟩ := hwin hq (.inr hgk) hp0 (congrArg Prod.fst hpq)
      obtain ⟨r, ⟨⟨i, -, hr⟩, hr'⟩, hrp⟩ := hb.2.1.subset ⟨hp, p, h0, hpq⟩
      obtain rfl := hφ hr'.1 h0.1 (hrp.trans hpq.symm)
      have h2 : r 1 = vertexPlace i := congrArg (fun p : Space => p 1) hr
      have h3 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      have h4 : ((l : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ l.2
      rw [h2, abs_lt, vertexPlace, portPlace] at hl
      linarith
    · exact h1 _ ⟨(hW'.2.1.subset ⟨hp, hD⟩).1, q, hq, rfl⟩
  · have h1 := (h.interior.picture g k hgk).2.2 j
    rw [empty_inter, image_empty, eq_empty_iff_forall_notMem] at h1 ⊢
    rintro _ ⟨hp, q, hq, rfl⟩
    exact h1 _ ⟨((hW'.2.2 j).subset ⟨hp, hbd (W'.states_subset hp).2⟩).1, q, hq, rfl⟩
  · obtain ⟨e, he⟩ := mem_iUnion.1 hpi
    exact h.interior.crossings p (hW'.mem_carrier hp (hedge he)) hpi
  · by_cases hg : g = f
    · subst hg
      exact hb
    · rw [hv g hg]
      refine hasPicture_of_agreeOutside (h.bottom g) hW (disjoint_left.2 ?_)
      rintro _ ⟨p, hp, rfl⟩
      exact hdis hg hp.1
  · by_cases hg : g = f
    · subst hg
      exact hver p hp
    · intro h'
      exact h.vertices g p hp (hW'.2.1.subset ⟨h', hdis hg (by linarith)⟩).1
  · by_cases hg : g = f
    · subst hg
      exact hr p hp hpW
    · exact h.region g p hp (hW'.mem_carrier hpW (hdis hg hp))

/-- The points of a tangle are strictly between the front and the back of its box. -/
private theorem abs_lt_one_of_mem_carrier {a c : ℕ} {T : TangleB a c} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ T.carrier) : |p.2.1| < 1 := by
  have h0 : |(0 : ℝ)| < 1 := by simp
  rcases hp with hp | hp
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    rcases eq_zero_or_eq_one_or_mem_Ioo ht with rfl | rfl | h
    · rwa [(T.arc_zero_mem i).2.2.1]
    · rwa [(T.arc_one_mem i).2.2.1]
    · exact abs_lt.2 ⟨(T.arc_mem_openBox i t h).2.2.1, (T.arc_mem_openBox i t h).2.2.2.1⟩
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
    exact abs_lt.2 ⟨(T.circle_mem_openBox j t).2.2.1, (T.circle_mem_openBox j t).2.2.2.1⟩

variable [DecidableEq F] {x : ∀ f, FaceTangle n (portWord (w f))}

/-- A web with vertices at the standard places over one face is filled with the class of the tangle
above them. -/
private theorem isFilled_of_isRefilled (hk : IsFaceCharts o lam κ)
    {z : FaceTangle n (portWord (w f))} {a c : ℕ} {T : FramedTangleB a c}
    (h : IsRefilled lam κ ε w x f (standardRow z.1) T W) (hg : FT.IsMember z.2 T) :
    IsFilled lam κ ε w (Function.update x f z) W := by
  obtain ⟨y, W₀, h₀, hW⟩ := h.outside
  have hb := h.bottom
  rw [rowPicture_standardRow, rowVertices_standardRow] at hb
  have hφ := hk.injective_boxChart f (ε f)
  have hW' : AgreeOutside _ W W₀ := ⟨hW.1.symm, hW.2.1.symm, fun k => (hW.2.2 k).symm⟩
  -- the points above the bottom
  have hbox : ∀ p : Space, 3 / 16 ≤ p 0 → thickChart (κ f) (ε f) p =
      boxChart (κ f) (ε f) (boxCoord (3 - p 1, -p 2, p 0 - 1 / 8)) := fun p hp => by
    rw [boxChart_of_nonneg]
    · congr 1
      ext i
      fin_cases i <;> simp [boxCoord_apply]
    · show 0 ≤ p 0 - 1 / 8
      linarith
  have hface : ∀ {g} {p : Space}, g ≠ f → 0 < p 0 →
      thickChart (κ g) (ε g) p ∉ thickChart (κ f) (ε f) '' {p | 1 / 32 < p 0} := by
    rintro g p hg hp ⟨q, hq, h'⟩
    exact hg (hk.eq_of_apply_eq (p := !₂[p 0, p 1]) (q := !₂[q 0, q 1]) hp
      (lt_trans (by norm_num) hq) (congrArg Prod.fst h').symm)
  refine ⟨h₀.placed.of_agreeOutside hk (f := f) (fun g hg => ?_) hW ?_ (fun p hp hpv => ?_)
    fun p hp hpW => ?_, fun k hk' => ?_, fun g => ?_⟩
  · simp only [Function.update_of_ne hg]
  · simpa only [Function.update_self] using hb
  · rw [hbox p hp] at hpv
    have h1 := h.plugged.2.1
    rw [empty_inter, image_empty, eq_empty_iff_forall_notMem] at h1
    exact h1 _ ⟨hpv, mem_image_of_mem _
      (h.inside _ (show 0 ≤ p 0 - 1 / 8 by linarith) (W.vertices_subset_carrier hpv))⟩
  · rcases lt_or_ge (p 0) (3 / 16) with hp' | hp'
    · obtain ⟨x, hx, hxp⟩ := hpW
      obtain ⟨y, ⟨hy, hyB⟩, rfl⟩ := hb.1.subset ⟨hx, p, ⟨hp, hp'⟩, hxp.symm⟩
      obtain rfl : y.1 = p := hk.injOn_thickChart f (ε f) hyB.1 hp hxp
      obtain ⟨h1, h2⟩ := eq_zero_of_mem_bottomPicture hy
      exact ⟨by simp [h1], h2⟩
    · rw [hbox p hp'] at hpW
      have h1 := (h.plugged.mem_carrier_iff_of_nonneg hφ h.inside
        (show 0 ≤ p 0 - 1 / 8 by linarith)).1 hpW
      obtain ⟨u, hu⟩ := T.toTangleB.mem_carrier_iff_exists.1 h1
      exact ⟨by simpa using abs_lt_one_of_mem_carrier h1,
        sub_pos.1 (T.toTangleB.fst_mem_Ioo_of_mem_orientedCarrier hu).1⟩
  · rw [eq_empty_iff_forall_notMem]
    intro p hp
    refine (h₀.highest k hk').subset ((hW'.2.2 k).subset ⟨hp, ?_⟩).1
    rintro ⟨q, hq, rfl⟩
    have h1 := (W.states_subset hp).2
    rw [lam.boundary_eq_iUnion_edgeSet] at h1
    obtain ⟨e, -, he⟩ := mem_iUnion₂.1 h1
    exact hk.notMem_edgeSet f (p := !₂[q 0, q 1]) (lt_trans (by norm_num) hq) e he
  · by_cases hgf : g = f
    · subst hgf
      rw [Function.update_self]
      exact ⟨a, c, T, hg, h.plain, h.plugged, h.inside⟩
    · have h1 := h₀.tangle g
      rw [Function.update_of_ne hgf] at h1 ⊢
      obtain ⟨a', c', T', hm, hT', hplug, hr⟩ := h1
      have hD : ∀ q, boxChart (κ g) (ε g) q ∉ thickChart (κ f) (ε f) '' {p | 1 / 32 < p 0} :=
        fun q => hface hgf (boxDistance_pos (q 0))
      refine ⟨a', c', T', hm, hT', hasPicture_of_agreeOutside hplug hW (disjoint_left.2 ?_),
        fun q hq hqW => hr q hq (hW'.mem_carrier hqW (hD q))⟩
      rintro _ ⟨q, -, rfl⟩
      exact hD q

/-- **Vertices at the standard places.**  A web with vertices at the standard places over one face
and a member of the class `g` above them is filled with this class. -/
theorem IsRefilled.isFilled (hk : IsFaceCharts o lam κ) {v : List Bool} {a c : ℕ}
    {T : FramedTangleB a c} (h : IsRefilled lam κ ε w x f (standardRow v) T W)
    {g : FT.of (portWord (w f) ++ fans n v) ⟶ FT.of []} (hg : FT.IsMember g T) :
    IsFilled lam κ ε w (Function.update x f ⟨v, g⟩) W :=
  isFilled_of_isRefilled hk (z := ⟨v, g⟩) h hg

/-- A filled web has vertices at the standard places over every face. -/
theorem IsFilled.isRefilled (h : IsFilled lam κ ε w x W) (f : F) :
    ∃ (a c : ℕ) (T : FramedTangleB a c),
      IsRefilled lam κ ε w x f (standardRow (x f).1) T W ∧ FT.IsMember (x f).2 T := by
  obtain ⟨a, c, T, hT, hT', hT'', hr⟩ := h.tangle f
  refine ⟨a, c, T, ⟨⟨x f, W, by rwa [Function.update_eq_self], rfl, rfl, fun _ => rfl⟩, ?_, hT',
    hT'', hr⟩, hT⟩
  rw [rowPicture_standardRow, rowVertices_standardRow]
  exact h.placed.bottom f

end FurtherTheorems.SLnInjective
