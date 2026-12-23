/-
The points of a complex that have a neighbourhood in the plane.
-/
import Canon.Lemmas.FurtherTheory.ShadowStateSum.SimpleComplex.Weights
import Canon.Lemmas.Topology.SpineModels.PlanarPoint

/-!
# Planar points of complexes

Whether a point of a finite complex of dimension two has a neighbourhood that embeds in the plane
can be read off from the faces at it: an inner point of an edge has one when the edge is in at most
two triangles, and none when it is in three.

## Main results

* `FurtherTheory.SimpleComplex.isPlanarAt_of_star`: points on at most two triangles.
* `FurtherTheory.SimpleComplex.not_isPlanarAt_of_moves`: points where half planes branch.
* `FurtherTheory.SimpleComplex.not_isPlanarAt_of_card`: inner points of a tetrahedron.
* `FurtherTheory.SimpleComplex.isPlanarAt_apply_iff`: images under embeddings.
-/

noncomputable section

open Set Topology Geometry Geometry.SimplicialComplex SpineWitness

namespace FurtherTheory.SimpleComplex

/-- An embedding onto a neighbourhood sees whether points are planar. -/
theorem isPlanarAt_apply_iff {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {φ : Y → Z}
    (hφ : IsEmbedding φ) {y : Y} (hy : range φ ∈ 𝓝 (φ y)) : IsPlanarAt (φ y) ↔ IsPlanarAt y := by
  have := SpineWitness.isPlanarAt_iff hφ.toHomeomorph.symm (y := ⟨φ y, mem_range_self y⟩) hy
  rwa [show hφ.toHomeomorph.symm ⟨φ y, mem_range_self y⟩ = y from
    hφ.toHomeomorph.symm_apply_apply y] at this

/-- A point `x` of a set that holds a plane through `x` and a path from `x` off it is not planar. -/
theorem not_isPlanarAt_of_wing {E : Type*} [TopologicalSpace E] {X : Set E} {x : X}
    {g : ℝ × ℝ → E} {c : ℝ → E} {S : Set (ℝ × ℝ)} (hS : S ∈ 𝓝 (0 : ℝ × ℝ))
    (hg : Continuous g) (hgi : InjOn g S) (hgX : MapsTo g S X) (hg0 : g 0 = x) (hc : Continuous c)
    (hc0 : c 0 = x) {δ : ℝ} (hδ : 0 < δ) (hcX : ∀ r, 0 ≤ r → r < δ → c r ∈ X)
    (hne : ∀ r, 0 < r → r < δ → ∀ p ∈ S, g p ≠ c r) : ¬IsPlanarAt x := by
  classical
  let G : ℝ × ℝ → X := fun p => if h : g p ∈ X then ⟨g p, h⟩ else x
  let C : ℝ → X := fun r => if h : c |r| ∈ X then ⟨c |r|, h⟩ else x
  have hG : ∀ p ∈ S, (G p : E) = g p := fun p hp => by simp [G, hgX hp]
  have hC : ∀ r, |r| < δ → (C r : E) = c |r| := fun r hr => by simp [C, hcX _ (abs_nonneg r) hr]
  refine not_isPlanarAt G C hS ?_ (fun p hp q hq h => hgi hp hq ?_) ?_ ?_ ?_ hδ
    fun r h0 h1 p hp h => hne r h0 h1 p hp ?_
  · rw [IsInducing.subtypeVal.continuousOn_iff]
    exact hg.continuousOn.congr hG
  · rw [← hG p hp, ← hG q hq, h]
  · exact Subtype.ext ((hG 0 (mem_of_mem_nhds hS)).trans hg0)
  · rw [IsInducing.subtypeVal.continuousAt_iff]
    refine (hc.comp continuous_abs).continuousAt.congr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with r hr
    exact (hC r (by simpa using hr)).symm
  · exact Subtype.ext ((hC 0 (by simpa)).trans (by simpa using hc0))
  · rw [← hG p hp, h, hC r (by rwa [abs_of_pos h0]), abs_of_pos h0]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E}

/-- Moving weight at `x` between `a` and `b`, and from `a` to `c` or to `d`, sweeps out two half
planes.  If moving weight from `q` to `p` leaves them, no neighbourhood of `x` lies in the plane. -/
theorem not_isPlanarAt_of_moves {x : T.space} {a b c d p q : E}
    (ha : a ∈ (weights T x).support) (hb : b ∈ (weights T x).support)
    (hq : q ∈ (weights T x).support) (hab : a ≠ b) (hcd : c ≠ d) (hc : c ≠ a ∧ c ≠ b)
    (hd : d ≠ a ∧ d ≠ b) (hcT : insert c (weights T x).support ∈ T.faces)
    (hdT : insert d (weights T x).support ∈ T.faces)
    (hpT : insert p (weights T x).support ∈ T.faces)
    (h : q = a ∧ p ≠ a ∧ p ≠ b ∧ p ≠ c ∧ p ≠ d ∨ q = c ∧ p = a) : ¬IsPlanarAt x := by
  obtain ⟨h0, h1, -, hx⟩ := weights_spec x.2
  generalize weights T x = y at *
  have hpos : ∀ v ∈ y.support, 0 < y v := fun v hv =>
    lt_of_le_of_ne (h0 v) (Ne.symm (Finsupp.mem_support_iff.1 hv))
  obtain ⟨δ, hδ, hδa, hδb, hδq⟩ : ∃ δ > 0, 2 * δ ≤ y a ∧ δ ≤ y b ∧ δ ≤ y q :=
    ⟨min (y a / 2) (min (y b) (y q)),
      lt_min (half_pos (hpos a ha)) (lt_min (hpos b hb) (hpos q hq)),
      by linarith [min_le_left (y a / 2) (min (y b) (y q))],
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  let W : ℝ × ℝ → E →₀ ℝ := fun t => y + Finsupp.single b t.1 + Finsupp.single c (max t.2 0) +
    Finsupp.single d (max (-t.2) 0) - Finsupp.single a (t.1 + |t.2|)
  have eW : ∀ t w, W t w = y w + (if b = w then t.1 else 0) + (if c = w then max t.2 0 else 0) +
      (if d = w then max (-t.2) 0 else 0) - if a = w then t.1 + |t.2| else 0 := fun t w => by
    simp only [W, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
      Finsupp.single_apply]
  let C : ℝ → E →₀ ℝ := fun r => y + Finsupp.single p r - Finsupp.single q r
  have eC : ∀ r w, C r w = y w + (if p = w then r else 0) - if q = w then r else 0 := fun r w => by
    simp [C, Finsupp.single_apply]
  let S : Set (ℝ × ℝ) := Ioo (-δ) δ ×ˢ Ioo (-δ) δ
  have habs : ∀ r : ℝ, max r 0 + max (-r) 0 = |r| := fun r => by
    rcases le_total r 0 with hr | hr <;> simp [hr, abs_of_nonneg, abs_of_nonpos]
  have hW : ∀ t ∈ S, weightedSum E (W t) ∈ T.space ∧ weights T (weightedSum E (W t)) = W t := by
    rintro ⟨u, v⟩ ⟨⟨u1, u2⟩, v1, v2⟩
    have hv : |v| < δ := abs_lt.2 ⟨v1, v2⟩
    have hnn : ∀ w, 0 ≤ W (u, v) w := fun w => by
      have := h0 w
      have i1 := le_max_right v 0
      have i2 := le_max_right (-v) 0
      rw [eW]
      grind
    have hsum : coordSum E (W (u, v)) = 1 := by
      have := habs v
      simp only [W, map_add, map_sub, coordSum_single, h1]
      linarith
    rcases le_total 0 v with h2 | h2
    · refine weightedSum_mem hcT hnn hsum fun w hw => ?_
      rw [Finsupp.mem_support_iff, eW] at hw
      have : max (-v) 0 = 0 := max_eq_right (by linarith)
      by_contra hn
      have hw0 : y w = 0 := by grind
      grind
    · refine weightedSum_mem hdT hnn hsum fun w hw => ?_
      rw [Finsupp.mem_support_iff, eW] at hw
      have : max v 0 = 0 := max_eq_right h2
      by_contra hn
      have hw0 : y w = 0 := by grind
      grind
  have hC : ∀ r, 0 ≤ r → r < δ →
      weightedSum E (C r) ∈ T.space ∧ weights T (weightedSum E (C r)) = C r := fun r r0 r1 => by
    refine weightedSum_mem hpT (fun w => ?_) (by simp [C, h1]) fun w hw => ?_
    · have := h0 w
      rw [eC]
      grind
    · rw [Finsupp.mem_support_iff, eC] at hw
      by_contra hn
      have hw0 : y w = 0 := by grind
      grind
  refine not_isPlanarAt_of_wing (g := fun t => weightedSum E (W t))
    (c := fun r => weightedSum E (C r)) (S := S)
    ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨by simpa, by simpa⟩, by simpa, by simpa⟩) ?_
    (fun t ht t' ht' e => ?_) (fun t ht => (hW t ht).1) ?_ ?_ ?_ hδ (fun r r0 r1 => (hC r r0 r1).1)
    fun r r0 r1 t ht e => ?_
  · simp only [W, map_add, map_sub, weightedSum_single]
    fun_prop
  · replace e : weightedSum E (W t) = weightedSum E (W t') := e
    have e' : W t = W t' := by rw [← (hW t ht).2, ← (hW t' ht').2, e]
    have e1 := DFunLike.congr_fun e' b
    have e2 := DFunLike.congr_fun e' c
    have e3 := DFunLike.congr_fun e' d
    have hr : ∀ r : ℝ, max r 0 - max (-r) 0 = r := fun r => by
      rcases le_total r 0 with hr | hr <;> simp [hr]
    simp only [eW, hab, hcd, hcd.symm, hc.1.symm, hc.2, hc.2.symm, hd.1.symm, hd.2,
      hd.2.symm, if_true, if_false] at e1 e2 e3
    exact Prod.ext (by linarith) (by rw [← hr t.2, ← hr t'.2]; linarith)
  · simp [W, hx]
  · simp only [C, map_add, map_sub, weightedSum_single]
    fun_prop
  · simp [C, hx]
  · replace e : weightedSum E (W t) = weightedSum E (C r) := e
    have e' : W t = C r := by rw [← (hW t ht).2, ← (hC r r0.le r1).2, e]
    have e1 := DFunLike.congr_fun e' p
    have e2 := DFunLike.congr_fun e' q
    have i1 := le_max_right t.2 0
    simp only [eW, eC] at e1 e2
    grind

/-- A point of a complex on four vertices has no neighbourhood in the plane. -/
theorem not_isPlanarAt_of_card {x : T.space} (h : 3 < (weights T x).support.card) :
    ¬IsPlanarAt x := by
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq h.le
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 ht
  obtain ⟨d, hd, hdt⟩ := Finset.exists_mem_notMem_of_card_lt_card (ht.trans_lt h)
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hts
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hdt
  have hf := (weights_spec x.2).2.2.1
  exact not_isPlanarAt_of_moves hts.1 hts.2.1 hts.2.2 hab (Ne.symm hdt.2.2) ⟨hac.symm, hbc.symm⟩
    ⟨hdt.1, hdt.2.1⟩ (by rwa [Finset.insert_eq_self.2 hts.2.2])
    (by rwa [Finset.insert_eq_self.2 hd]) (by rwa [Finset.insert_eq_self.2 hts.1])
    (.inr ⟨rfl, rfl⟩)

/-- A point all of whose faces lie in two triangles with a common edge has a neighbourhood in the
plane. -/
theorem isPlanarAt_of_star (hT : T.faces.Finite) {x : T.space} {a b c d : E} (hab : a ≠ b)
    (hcd : c ≠ d) (hc : c ≠ a ∧ c ≠ b) (hd : d ≠ a ∧ d ≠ b)
    (h : ∀ s ∈ T.faces, (weights T x).support ⊆ s → s ⊆ {a, b, c} ∨ s ⊆ {a, b, d}) :
    IsPlanarAt x := by
  have hU := eventually_support_subset hT x.2
  rw [nhdsWithin_eq_map_subtype_coe x.2, Filter.eventually_map] at hU
  have hcont : ∀ v, Continuous fun z : T.space => weights T z v := fun v =>
    continuousOn_iff_continuous_domRestrict.1 (continuousOn_weights hT v)
  refine ⟨_, hU, fun z => (weights T z a, weights T z c - weights T z d),
    ((hcont a).prodMk ((hcont c).sub (hcont d))).continuousOn, fun z hz z' hz' e => ?_⟩
  have key : ∀ z : T.space, (weights T x).support ⊆ (weights T z).support →
      (∀ v, 0 ≤ weights T z v) ∧ (∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d → weights T z v = 0) ∧
        (weights T z c = 0 ∨ weights T z d = 0) ∧
          weights T z a + weights T z b + weights T z c + weights T z d = 1 := fun z hz => by
    obtain ⟨h0, h1, hf, -⟩ := weights_spec z.2
    have hn : ∀ v, weights T z v ≠ 0 → v ∈ (weights T z).support := fun v =>
      Finsupp.mem_support_iff.2
    have hs : ∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d → weights T z v = 0 := by
      have := h _ hf hz
      grind
    refine ⟨h0, hs, ?_, ?_⟩
    · have := h _ hf hz
      grind
    · rw [coordSum_eq_sum (s := {a, b, c, d}) fun v hv => hs v (by grind) (by grind) (by grind)
        (by grind)] at h1
      rw [← h1]
      simp [hab, hcd, hc.1.symm, hc.2.symm, hd.1.symm, hd.2.symm, add_assoc]
  obtain ⟨z0, zs, z1, z2⟩ := key z hz
  obtain ⟨y0, ys, y1, y2⟩ := key z' hz'
  simp only [Prod.mk.injEq] at e
  have e' : weights T z = weights T z' := by
    ext v
    have := zs v
    have := ys v
    have := z0 c
    have := z0 d
    have := y0 c
    have := y0 d
    grind
  exact Subtype.ext (by rw [← (weights_spec z.2).2.2.2, e', (weights_spec z'.2).2.2.2])

end FurtherTheory.SimpleComplex
