/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.EdgeSlab
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionDescent
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionInteriorEdge
import Canon.Lemmas.FurtherTheorems.SLnInjective.RefilledPicture
import Canon.Lemmas.FurtherTheorems.SLnInjective.WindowTangle

/-!
# Tangles with few upper ends next to an interior edge

Above the port of an interior edge, and above a vertex next to it, a web is replaced by a tangle
which stays next to the port and ends in fewer strands than there are at the port.  Then it is
pushed through the edge, and afterwards the web has fewer points on the edges.

## Main results

* `FurtherTheorems.SLnInjective.IsOver.botWord_eq`: the word of a tangle over vertices at any places.
* `FurtherTheorems.SLnInjective.IsRefilled.mk_mem_fewerPoints_of_isMember`: a tangle with few upper
  ends.
* `FurtherTheorems.SLnInjective.IsRefilled.mk_mem_fewerPoints`: a vertex next to the port.
-/

open scoped Manifold ContDiff
open Set Skein Skein.WebPicture Skein.FramedWeb TangleB CategoryTheory MonoidalCategory

noncomputable section

namespace FurtherTheorems.SLnInjective

section Row

variable {a c n : ℕ} {w : Fin 3 → List Bool} {P Q : List (ℝ × Bool)} {T : FramedTangleB a c}

/-- Vertical strands in the coordinates of a face and in those of the box above it. -/
theorem shiftPair_mem_upRay_iff {z : TangentPair (𝓡 3) Space} {t y : ℝ} {d : Space} :
    shiftPair !₂[1 / 8, 3, 0] z ∈ upRay !₂[t + 1 / 8, 3 - y, 0] d ↔ z ∈ upRay !₂[t, -y, 0] d := by
  have e : (!₂[t + 1 / 8, 3 - y, 0] : Space) = !₂[t, -y, 0] + !₂[1 / 8, 3, 0] := by
    ext i
    fin_cases i <;> simp
    ring
  rw [e, ← shiftPair_image_upRay, (bijective_shiftPair _).1.mem_set_image]

/-- The ends of a tangle over vertices. -/
theorem IsOver.mem_tanglePicture_iff (h : IsOver n w P T) {z : TangentPair (𝓡 3) Space}
    (hz : z.1 0 = 0) : z ∈ tanglePicture T ↔ ∃ p ∈ rowPlaces n w P,
      z ∈ upRay !₂[0, -p.1, 0] (dirSign (!p.2) • !₂[1, 0, 0]) := by
  have h8 : (shiftPair !₂[1 / 8, 3, 0] z).1 0 = 0 + 1 / 8 := congrArg (· + 1 / 8) hz
  rw [h z (by rw [hz]; norm_num), and_iff_right hz.ge, mem_rowPicture_iff (by rw [h8, zero_add]),
    h8]
  exact exists_congr fun p => and_congr_right fun _ => shiftPair_mem_upRay_iff

/-- The places of the ends of a tangle over vertices. -/
theorem IsOver.mem_carrier_iff (h : IsOver n w P T) {x : ℝ} :
    (x, 0, 0) ∈ T.carrier ↔ ∃ p ∈ rowPlaces n w P, p.1 = x := by
  rw [mem_carrier_iff_mem_tanglePicture]
  constructor
  · rintro ⟨z, hz, hzx⟩
    obtain ⟨p, hp, hzp⟩ := (h.mem_tanglePicture_iff (by rw [hzx]; rfl)).1 hz
    exact ⟨p, hp, (neg_injective (congrArg (fun p : Space => p 1)
      (hzx.symm.trans (fst_of_mem_upRay hzp)))).symm⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨z, hz⟩ := upRay_nonempty !₂[0, -p.1, 0] (dirSign (!p.2) • !₂[1, 0, 0])
    have hz1 := fst_of_mem_upRay hz
    exact ⟨z, (h.mem_tanglePicture_iff (by rw [hz1]; rfl)).2 ⟨p, hp, hz⟩, hz1.trans (by
      ext i
      fin_cases i <;> simp [boxCoord_apply])⟩

/-- **The word of a tangle over vertices**: the ends from left to right. -/
theorem IsOver.botWord_eq (h : IsOver n w P T) (hT : IsPlain T) {L : List (ℝ × Bool)}
    (hL : L.Pairwise fun a b => a.1 < b.1) (hm : ∀ p, p ∈ L ↔ p ∈ rowPlaces n w P) :
    T.toTangleB.botWord = L.map Prod.snd := by
  refine T.faceWord_eq_map_snd false hL fun x s => ?_
  have h1 := exists_arc_iff_mem hT.vertical false s x
  simp only [Bool.false_eq_true, if_false] at h1 ⊢
  rw [h1, mem_orientedCarrier_iff_exists, hm]
  constructor
  · intro hp
    obtain ⟨f, hf⟩ := (exists_mem_upRay_iff (x := x) (s := s)
      (v := (0, 0, if s = true then -1 else 1))).2 ⟨rfl, rfl, by cases s <;> simp⟩
    exact ⟨f, (h.mem_tanglePicture_iff rfl).2 ⟨_, hp, hf⟩⟩
  · rintro ⟨f, hf⟩
    obtain ⟨⟨x', s'⟩, hp, hf⟩ := (h.mem_tanglePicture_iff rfl).1 hf
    obtain rfl : x = x' := neg_injective (congrArg (fun p : Space => p 1) (fst_of_mem_upRay hf))
    have h2 := (exists_mem_upRay_iff.1 ⟨f, hf⟩).2.2
    suffices s' = s from this ▸ hp
    cases s <;> cases s' <;> simp at h2 ⊢ <;> linarith


/-- The ends of parallel strands are near their place. -/
theorem abs_lt_of_mem_endPlaces {N : ℕ} {a : ℝ} {g : Fin N → Bool} {p : ℝ × Bool}
    (h : p ∈ endPlaces N a g) : |3 - a - p.1| < 1 / 4 := by
  obtain ⟨j, rfl⟩ := mem_endPlaces.1 h
  have h1 := abs_lt.1 (abs_strandPos_lt j)
  rw [abs_lt]
  constructor <;> dsimp only <;> linarith

/-- The entries of three lists, seen from one of them. -/
theorem exists_flatten_ofFn_eq {α : Type*} (e : Fin 3 → List α) (k : Fin 3) :
    ∃ L R : List α, (List.ofFn e).flatten = L ++ e k ++ R ∧
      L.length = ∑ i ∈ Finset.Iio k, (e i).length ∧ (∀ p ∈ L, ∃ l < k, p ∈ e l) ∧
        ∀ p ∈ R, ∃ l > k, p ∈ e l := by
  fin_cases k
  · exact ⟨[], e 1 ++ e 2, by simp [List.ofFn_succ], rfl, by simp, fun p hp => by
      rcases List.mem_append.1 hp with h | h
      exacts [⟨1, by decide, h⟩, ⟨2, by decide, h⟩]⟩
  · exact ⟨e 0, e 2, by simp [List.ofFn_succ], rfl, fun p hp => ⟨0, by decide, hp⟩,
      fun p hp => ⟨2, by decide, hp⟩⟩
  · exact ⟨e 0 ++ e 1, [], by simp [List.ofFn_succ], List.length_append, fun p hp => by
      rcases List.mem_append.1 hp with h | h
      exacts [⟨0, by decide, h⟩, ⟨1, by decide, h⟩], by simp⟩

/-- **The ends seen from a port**: those to the left of the port of the side `k`, those at the port
and at the vertices next to it, and those to the right of them. -/
theorem exists_rowPlaces_iff (hQ : IsVertexRow Q) (hQ' : ∀ a ∈ Q, a.1 ≤ -4) {k : Fin 3}
    (hP : P.Pairwise fun a b => b.1 + 1 ≤ a.1) (hP' : ∀ a ∈ P, a.1 = portPlace k - 1) :
    ∃ L D R : List (ℝ × Bool), ((L ++ D ++ R).Pairwise fun a b => a.1 < b.1) ∧
      (∀ p, p ∈ L ++ D ++ R ↔ p ∈ rowPlaces n w (P ++ Q)) ∧
      L.length = ∑ i ∈ Finset.Iio k, (w i).length ∧ D.length = (w k).length + n * P.length ∧
      (∀ p ∈ L, 0 < p.1 ∧ p.1 < 3 - portPlace k - 3 / 2) ∧
      (∀ p ∈ D, 3 - portPlace k - 1 / 2 < p.1 ∧ p.1 < 3 - portPlace k + 11 / 8) ∧
      ∀ p ∈ R, 3 - portPlace k + 3 / 2 < p.1 := by
  obtain ⟨L, R, hLR, hlen, hL, hR⟩ := exists_flatten_ofFn_eq
    (fun l : Fin 3 => endPlaces (w l).length (portPlace l) (w l).get) k
  have hk2 : ((k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ k.2
  have hk0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlt : ∀ {i j : Fin 3}, i < j → portPlace j + 2 ≤ portPlace i := fun {i j} hij => by
    have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
    simp only [portPlace]
    linarith
  have hpk : portPlace k = 2 - 2 * ((k : ℕ) : ℝ) := rfl
  -- the places of the ends
  have bL : ∀ p ∈ L, 0 < p.1 ∧ p.1 < 3 - portPlace k - 3 / 2 := fun p hp => by
    obtain ⟨l, hl, hp⟩ := hL p hp
    have h1 := abs_lt.1 (abs_lt_of_mem_endPlaces hp)
    have h2 : portPlace l = 2 - 2 * ((l : ℕ) : ℝ) := rfl
    have h3 : (0 : ℝ) ≤ ((l : ℕ) : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith [hlt hl]
  have bD : ∀ p ∈ endPlaces (w k).length (portPlace k) (w k).get ++
      (P.map fun a => endPlaces n a.1 fun _ => !a.2).flatten,
      3 - portPlace k - 1 / 2 < p.1 ∧ p.1 < 3 - portPlace k + 11 / 8 := fun p hp => by
    rcases List.mem_append.1 hp with hp | hp
    · have h1 := abs_lt.1 (abs_lt_of_mem_endPlaces hp)
      constructor <;> linarith
    · obtain ⟨_, hl, hp⟩ := List.mem_flatten.1 hp
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hl
      have h1 := abs_lt.1 (abs_lt_of_mem_endPlaces hp)
      rw [hP' a ha] at h1
      constructor <;> linarith
  have bR : ∀ p ∈ R ++ (Q.map fun a => endPlaces n a.1 fun _ => !a.2).flatten,
      3 - portPlace k + 3 / 2 < p.1 := fun p hp => by
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨l, hl, hp⟩ := hR p hp
      have h1 := abs_lt.1 (abs_lt_of_mem_endPlaces hp)
      linarith [hlt hl]
    · obtain ⟨_, hl, hp⟩ := List.mem_flatten.1 hp
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hl
      have h1 := abs_lt.1 (abs_lt_of_mem_endPlaces hp)
      linarith [hQ' a ha]
  have hs := pairwise_rowPlaces (n := n) (w := w) hQ
  rw [rowPlaces, hLR, List.append_assoc] at hs
  refine ⟨L, _, _, List.pairwise_append.2 ⟨List.pairwise_append.2
    ⟨hs.sublist ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)),
      List.pairwise_append.2 ⟨pairwise_endPlaces, ?_, ?_⟩, fun p hp q hq => ?_⟩,
      hs.sublist (List.sublist_append_right _ _), fun p hp q hq => ?_⟩, fun p => ?_, ?_, ?_, bL, bD,
      bR⟩
  · rw [List.pairwise_flatten, List.pairwise_map]
    refine ⟨fun l hl => ?_, hP.imp fun h p hp q hq => lt_of_mem_endPlaces h hp hq⟩
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hl
    exact pairwise_endPlaces
  · intro p hp q hq
    obtain ⟨_, hl, hq⟩ := List.mem_flatten.1 hq
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hl
    exact lt_of_mem_endPlaces (by linarith [hP' a ha]) hp hq
  · linarith [(bL p hp).2, (bD q hq).1]
  · rcases List.mem_append.1 hp with hp | hp
    · linarith [(bL p hp).2, bR q hq]
    · linarith [(bD p hp).2, bR q hq]
  · rw [rowPlaces, hLR, List.map_append, List.flatten_append]
    simp only [List.mem_append]
    tauto
  · simpa [endPlaces] using hlen
  · simp [endPlaces, Function.comp_def, mul_comm]

/-- The points of the picture at the bottom are near the ports or near the vertices. -/
theorem exists_place_of_mem_rowPicture {z : TangentPair (𝓡 3) Space} (hz : z ∈ rowPicture n w P) :
    (∃ l, |z.1 1 - portPlace l| ≤ 1 / 4) ∨ 1 / 16 ≤ z.1 0 ∧ ∃ a ∈ P, |z.1 1 - a.1| ≤ 1 / 4 := by
  rcases hz with hz | hz
  · obtain ⟨l, hz⟩ := mem_iUnion.1 hz
    obtain ⟨j, hz⟩ := mem_iUnion.1 hz
    rw [oriented_upLine] at hz
    obtain ⟨t, hz⟩ := mem_iUnion.1 hz
    rw [fst_of_mem_upRay hz]
    exact .inl ⟨l, by simpa [strandPlace] using abs_strandPos_div_le j⟩
  · obtain ⟨a, ha, hz⟩ := mem_iUnion₂.1 hz
    rw [oriented_upFan] at hz
    obtain ⟨j, hz⟩ := mem_iUnion.1 hz
    obtain ⟨t, hz⟩ := mem_iUnion.1 hz
    rw [fst_of_mem_upRay hz]
    refine .inr ⟨t.2, a, ha, ?_⟩
    have h1 : |strandPos n j / 4 * fan (16 * (t : ℝ) - 1)| ≤ 1 / 4 := by
      rw [abs_mul, ← mul_one (1 / 4 : ℝ)]
      exact mul_le_mul (abs_strandPos_div_le j)
        (abs_fan_le (by linarith [show (1 / 16 : ℝ) ≤ t from t.2])) (abs_nonneg _) (by norm_num)
    simpa [fanGraph] using h1

end Row

variable {n : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {W W' : FramedWeb (𝓡∂ 2) S n} {F E : Type*}
  {o : Manifold.Orientation (𝓡∂ 2) S} {lam : Surface.IdealTriangulation S F E}
  {κ : F → EuclideanSpace ℝ (Fin 2) → S} {ε : F → Fin 3 → ℝ} {w : F → Fin 3 → List Bool}

/-- The part of a port near the edge is not in the open faces away from the edges. -/
theorem IsFaceCharts.disjoint_portWindow (hk : IsFaceCharts o lam κ) {g : F} {l : Fin 3}
    (hgl : ¬ lam.IsBoundaryEdge (lam.side g l)) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (f : F)
    (η η' : Fin 3 → ℝ) :
    Disjoint (thickChart (κ g) η '' {p | !₂[p 0, p 1] ∈ portWindow l δ})
      (thickChart (κ f) η' '' {p | δ ≤ p 0}) := by
  rw [disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
  have hp0 : |p 0| < δ := hp.1
  have hp1 : |p 1 - portPlace l| < 1 / 2 := hp.2.trans (by norm_num)
  have hq0 : 0 < q 0 := hδ.trans_le hq
  have hqp : κ f !₂[q 0, q 1] = κ g !₂[p 0, p 1] := congrArg Prod.fst h
  rcases lt_trichotomy 0 (p 0) with h0 | h0 | h0
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0)
      (hk.eq_of_pos (p := !₂[q 0, q 1]) (q := !₂[p 0, p 1]) hq0 h0 hqp).2
    exact ((le_abs_self _).trans_lt hp0).not_ge ((show δ ≤ q 0 from hq).trans_eq h1)
  · exact hk.notMem_edgeSet f (p := !₂[q 0, q 1]) hq0 _
      (hqp ▸ hk.apply_mem_edgeSet_of_eq_zero g (p := !₂[p 0, p 1]) h0.symm hp1)
  · obtain ⟨g', l', hne, hs⟩ := exists_second_side hgl
    have h3 := hk.glued g l g' l' hne hs _ (abs_lt.1 (hp0.trans_le hδ')) _ (abs_lt.1 hp1)
    rw [add_sub_cancel] at h3
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0)
      (hk.eq_of_pos (p := !₂[q 0, q 1]) hq0 (neg_pos.2 h0) (hqp.trans h3)).2
    exact ((neg_le_abs _).trans_lt hp0).not_ge ((show δ ≤ q 0 from hq).trans_eq h1)

/-- A change of the web over an open face away from the edges keeps the position at the edges. -/
theorem HasInteriorPorts.of_agreeOutside (hk : IsFaceCharts o lam κ) {δ δ' : ℝ}
    (h : HasInteriorPorts lam κ ε w δ W) (hδ : 0 < δ') (hδ' : δ' ≤ δ) (hδ2 : δ ≤ 1 / 2) {f : F}
    (hW : AgreeOutside (thickChart (κ f) (ε f) '' {p | δ' ≤ p 0}) W W') :
    HasInteriorPorts lam κ ε w δ' W' where
  picture g l hgl := by
    have hsub : portWindow l δ ⊆ {p | |p 0| < 1 / 2 ∧ |p 1 - portPlace l| < 1 / 2} := fun p hp =>
      ⟨hp.1.trans_le hδ2, hp.2.trans (by norm_num)⟩
    exact hasPicture_of_agreeOutside ((h.picture g l hgl).mono (injOn_thickChart
      ((hk.injOn_window hgl).mono hsub) (ε g)) fun p hp => ⟨hp.1.trans_le hδ', hp.2⟩) hW
        (hk.disjoint_portWindow hgl hδ (hδ'.trans hδ2) f _ _)
  crossings p hp hpi := by
    obtain ⟨x, hx, rfl⟩ := hp
    obtain ⟨e, he⟩ := mem_iUnion.1 hpi
    refine h.crossings _ (mem_image_of_mem _ (hW.1.superset ⟨hx, ?_⟩).1) hpi
    rintro ⟨q, hq, hqx⟩
    have h1 : κ f !₂[q 0, q 1] = x.1.1 := congrArg Prod.fst hqx
    exact hk.notMem_edgeSet f (p := !₂[q 0, q 1]) (hδ.trans_le hq) e.1 (h1 ▸ he)

/-- The number of points on the edges does not depend on what is over the open faces. -/
theorem sidePoints_eq_of_agreeOutside [Fintype F] (hk : IsFaceCharts o lam κ) {f : F}
    (hW : AgreeOutside (thickChart (κ f) (ε f) '' {p | 0 < p 0}) W W') :
    sidePoints lam W' = sidePoints lam W := by
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun l _ => congrArg ncard
    (hW.crossings_eq_of_notMem (A := lam.edgeSet (lam.side g l)) ?_)
  rintro _ ⟨q, hq, rfl⟩
  exact hk.notMem_edgeSet f (p := !₂[q 0, q 1]) hq _

variable {x : ∀ f, FaceTangle n (portWord (w f))} {f : F} {k : Fin 3} {P Q : List (ℝ × Bool)}
  {a c : ℕ} {T : FramedTangleB a c} {R : Type*} [CommRing R] {v : Rˣ} [DecidableEq F]

/-- The states are highest. -/
theorem IsRefilled.hasHighestStates (hk : IsFaceCharts o lam κ)
    (h : IsRefilled lam κ ε w x f P T W) : HasHighestStates W := by
  obtain ⟨y, W₀, hy, hW₀⟩ := h.outside
  intro i hi
  rw [eq_empty_iff_forall_notMem]
  intro p hp
  have hp0 : p ∉ thickChart (κ f) (ε f) '' {p | 0 < p 0} := fun h' => by
    simpa using ((h.hasPicture hk).2.2 i).subset ⟨hp, h'⟩
  have := (hW₀.2.2 i).superset ⟨hp, fun h' => hp0 (image_mono (fun q hq =>
    (by norm_num : (0 : ℝ) < 1 / 32).trans hq) h')⟩
  rw [hy.highest i hi] at this
  exact this.1

/-- **Few upper ends next to an interior edge.**  Above the strands through the port of the interior
side `k` of the face `f`, and above the vertices of `P` next to it, let there be a tangle `K` which
has fewer upper ends than there are strands through the port.  Then the class of the web is one of
webs with fewer points on the edges. -/
theorem IsRefilled.mk_mem_fewerPoints_of_isMember [T2Space S] [Fintype F]
    (hk : IsFaceCharts o lam κ) (hε : ∀ g l, ε g l ≠ 0) (hfk : ¬ lam.IsBoundaryEdge (lam.side f k))
    (hP : P.Pairwise fun a b => b.1 + 1 ≤ a.1) (hP' : ∀ a ∈ P, a.1 = portPlace k - 1)
    (hQ : IsVertexRow Q) (hQ' : ∀ a ∈ Q, a.1 ≤ -4) (h : IsRefilled lam κ ε w x f (P ++ Q) T W)
    {l r u y : List Bool} (hl : l.length = ∑ i ∈ Finset.Iio k, (w f i).length)
    (hu : u.length = (w f k).length + n * P.length) (hy : y.length < (w f k).length)
    (K : FT.of u ⟶ FT.of y) (g : FT.of ((l ++ y) ++ r) ⟶ FT.of [])
    (hg : FT.IsMember (((FT.of l ◁ K) ▷ FT.of r) ≫ g) T) :
    StatedSLnSkein.mk o R v W ∈ fewerPoints n o v lam (strandNumber w) := by
  obtain ⟨L, D, R', hs, hm, hLl, hDl, bL, bD, bR⟩ := exists_rowPlaces_iff (n := n) (w := w f)
    hQ hQ' hP hP'
  have hover := h.isOver hk
  -- the word of the tangle
  have hword : (l ++ u) ++ r = (L ++ D ++ R').map Prod.snd :=
    hg.1.1.symm.trans (hover.botWord_eq h.plain hs hm)
  rw [List.map_append, List.map_append] at hword
  obtain ⟨h1, rfl⟩ := List.append_inj hword (by simp [hl, hu, hLl, hDl])
  obtain ⟨rfl, rfl⟩ := List.append_inj h1 (by simp [hl, hLl])
  -- the tangle in the window
  have hpk : portPlace k = 2 - 2 * ((k : ℕ) : ℝ) := rfl
  have hk2 : ((k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ k.2
  have hk0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
  obtain ⟨hs1, hs2, -⟩ := List.pairwise_append.1 hs
  obtain ⟨hs3, hs4, -⟩ := List.pairwise_append.1 hs1
  obtain ⟨a', c', T', D', ht, hht, hT', hgT', hD', hD's, hD'w, hends, hwin, htop⟩ :=
    exists_windowTangle (X := 3 - portPlace k - 1 / 2) (Y := 3 - portPlace k + 11 / 8)
      (by linarith) (by linarith) hs3 hs4 hs2 (fun a ha => ⟨(bL a ha).1, by linarith [(bL a ha).2]⟩)
      bD (fun a ha => by linarith [bR a ha]) K g
  -- it replaces the given one
  obtain ⟨W', hWW', hp, hin, hst, hag⟩ := h.plugged.exists_isotopic_of_class
    (hk.isOrientedBall_boxChart f (ε f)) (hk.injective_boxChart f (ε f)) h.plain hT' hg hgT'
    (fun z => by rw [hover.mem_carrier_iff, hends]; simp only [hm]) h.inside
  rw [image_boxChart] at hag
  obtain ⟨y₀, W₀, hy₀, hW₀⟩ := h.outside
  have hag₀ : AgreeOutside (thickChart (κ f) (ε f) '' {p | 1 / 32 ≤ p 0}) W₀ W' :=
    (hW₀.trans hag).mono (union_subset (image_mono fun p (hp : 1 / 32 < p 0) => hp.le)
      (image_mono fun p (hp : 1 / 8 ≤ p 0) => (by norm_num : (1 / 32 : ℝ) ≤ 1 / 8).trans hp))
  have hinj : InjOn (thickChart (κ f) (ε f)) {p | 0 < p 0} := hk.injOn_thickChart f (ε f)
  -- the points at the bottom
  have hcar : ∀ p : Space, p 0 ∈ Ioo (0 : ℝ) (1 / 8) → thickChart (κ f) (ε f) p ∈ W'.carrier →
      ∃ z ∈ rowPicture n (w f) (P ++ Q), z.1 = p := by
    rintro p hp hpW
    obtain ⟨z, hz, hzp⟩ := hag.symm.mem_carrier hpW fun ⟨q, hq, he⟩ => by
      have hq' : 1 / 8 ≤ q 0 := hq
      rw [hinj (show 0 < q 0 by linarith) hp.1 he] at hq'
      exact hq'.not_gt hp.2
    obtain ⟨z', hz', rfl⟩ := h.bottom.1.subset ⟨hz, p, ⟨hp.1, hp.2.trans (by norm_num)⟩, hzp.symm⟩
    exact ⟨z', hz'.1, hinj hz'.2.1 hp.1 hzp⟩
  have hside : ∀ p : Space, p 0 ∈ Ioo 0 (1 / 8 : ℝ) → thickChart (κ f) (ε f) p ∈ W'.carrier →
      |p 1 - portPlace k| ∉ Icc (11 / 8 : ℝ) (3 / 2) := by
    rintro p hp hpW ⟨hp1, hp2⟩
    obtain ⟨z, hz, rfl⟩ := hcar p hp hpW
    have hp3 := abs_le.1 hp2
    rcases exists_place_of_mem_rowPicture hz with ⟨l, hl⟩ | ⟨-, a, ha, hl⟩
    · have hpl : portPlace l = 2 - 2 * ((l : ℕ) : ℝ) := rfl
      have hl' := abs_le.1 hl
      rcases lt_trichotomy l k with hlk | rfl | hlk
      · have : ((l : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast hlk
        linarith
      · linarith
      · have : ((k : ℕ) : ℝ) + 1 ≤ (l : ℕ) := by exact_mod_cast hlk
        linarith
    · have hl' := abs_le.1 hl
      rcases List.mem_append.1 ha with ha | ha
      · rw [hP' a ha] at hl'
        exact hp1.not_gt (abs_lt.2 ⟨by linarith, by linarith⟩)
      · linarith [hQ' a ha]
  obtain ⟨W'', h1, h2, h3, h4⟩ := hp.exists_isotopic_sidePoints_lt hk hfk hε (δ := 1 / 32)
    (by norm_num) (by norm_num) (hy₀.placed.interior.of_agreeOutside hk (by norm_num) (by norm_num)
      (by norm_num) hag₀) (fun p hp hpW => by
        obtain ⟨z, hz, rfl⟩ := hcar p ⟨hp.1, hp.2.trans (by norm_num)⟩ hpW
        obtain ⟨l, hl⟩ := (exists_place_of_mem_rowPicture hz).resolve_right fun h => by
          linarith [h.1, hp.2]
        exact ⟨l, hl.trans_lt (by norm_num)⟩) hside hin hht (fun p hp hph h1 => by
        have h2 := abs_le.1 h1.2
        rcases hwin p hp hph with ⟨a, ha, haq⟩ | hqw
        · rcases List.mem_append.1 ha with ha | ha
          · linarith [(bL a ha).2]
          · linarith [bR a ha]
        · exact h1.1.not_gt (abs_lt.2 ⟨by linarith [hqw.2], by linarith [hqw.1]⟩)) hD's
    (fun a ha => by
      have := hD'w a ha
      exact abs_lt.2 ⟨by linarith, by linarith⟩)
    (fun z hz hzk => by
      rw [htop z hz]
      refine exists_congr fun a => and_congr_left fun hza => ⟨fun ha => ?_, fun ha =>
        List.mem_append_left _ (List.mem_append_right _ ha)⟩
      have h1 : z.1 1 = -a.1 := by rw [fst_of_mem_upRay hza]; rfl
      have h2 := abs_lt.1 hzk
      rcases List.mem_append.1 ha with ha | ha
      · exact (List.mem_append.1 ha).resolve_left fun ha => by linarith [(bL a ha).2]
      · linarith [bR a ha]) (by rwa [← List.length_map (f := Prod.snd), hD'])
  refine Submodule.subset_span ⟨W'', ⟨h2, fun i hi => ?_, h4.trans_eq ?_⟩,
    (StatedSLnSkein.mk_eq_of_isotopic (hWW'.trans _ _ _ h1)).symm⟩
  · rw [h3, hst, h.hasHighestStates hk i hi]
  · rw [sidePoints_eq_of_agreeOutside hk (hag₀.mono (image_mono fun q hq =>
      (by norm_num : (0 : ℝ) < 1 / 32).trans_le hq)), hy₀.placed.sidePoints_eq hk]

/-- **A vertex next to an interior edge.**  Above the strands through the port of the interior side
`k` of the face `f` and the edges of a vertex next to it let there be a tangle `K` which has fewer
upper ends than there are strands through the port.  Then the class of the web is one of webs with
fewer points on the edges. -/
theorem IsRefilled.mk_mem_fewerPoints [T2Space S] [Fintype F] (hk : IsFaceCharts o lam κ)
    (hε : ∀ g l, ε g l ≠ 0) (hfk : ¬ lam.IsBoundaryEdge (lam.side f k)) {s : Bool}
    (hQ : IsVertexRow Q) (hQ' : ∀ a ∈ Q, a.1 ≤ -4)
    (h : IsRefilled lam κ ε w x f ((portPlace k - 1, s) :: Q) T W) {l r y y' : List Bool}
    (hl : l.length = ∑ i ∈ Finset.Iio k, (w f i).length) (hy : y.length = (w f k).length)
    (hy' : y'.length < (w f k).length) (K : FT.of (y ++ List.replicate n s) ⟶ FT.of y')
    (g : FT.of ((l ++ y') ++ r) ⟶ FT.of []) (hg : FT.IsMember (((FT.of l ◁ K) ▷ FT.of r) ≫ g) T) :
    StatedSLnSkein.mk o R v W ∈ fewerPoints n o v lam (strandNumber w) :=
  h.mk_mem_fewerPoints_of_isMember (P := [(portPlace k - 1, s)]) hk hε hfk
    (List.pairwise_singleton _ _) (by simp) hQ hQ' hl (by simp [hy]) hy' K g hg

end FurtherTheorems.SLnInjective
