/-
Product curves for the edges of a graph without crossings.
-/
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.CurveIsotopy

/-!
# Disjoint product curves

Every edge of the graph of discs gives a product curve: its two arcs are chords of the shaded faces.
If no two edges of a subgraph cross in a shaded face, then these curves meet only in ideal vertices.

## Main definitions

* `FurtherTheory.MapSurface.chord`: the chord between two points of a disc.

## Main results

* `FurtherTheory.MapSurface.exists_disjoint_curves`: these curves.
-/

open Equiv Equiv.Perm Function Jordan Metric Set Topology

namespace FurtherTheory.MapSurface

section Chord

variable {X : Type*} (χ : closedBall (0 : ℂ) 1 → X)

/-- The **chord** between two points of a disc. -/
def chord (a b : closedBall (0 : ℂ) 1) : Set X := χ '' {z | z.1 ∈ segment ℝ a.1 b.1}

variable {χ}

/-- A chord is an arc. -/
theorem isArc_chord [TopologicalSpace X] (hχ : IsEmbedding χ) {a b : closedBall (0 : ℂ) 1}
    (hab : a ≠ b) : IsArc (chord χ a b) (χ a) (χ b) := by
  have hmem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      AffineMap.lineMap a.1 b.1 t ∈ closedBall (0 : ℂ) 1 :=
    (convex_closedBall (0 : ℂ) 1).segment_subset a.2 b.2
      (segment_eq_image_lineMap ℝ a.1 b.1 ▸ mem_image_of_mem _ ht)
  let γ : ℝ → closedBall (0 : ℂ) 1 := fun t =>
    ⟨AffineMap.lineMap a.1 b.1 (projIcc 0 1 zero_le_one t : ℝ), hmem (projIcc 0 1 _ t).2⟩
  have hγ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (γ t).1 = AffineMap.lineMap a.1 b.1 t := by
    simp only [γ, projIcc_of_mem _ ht]
  refine ⟨χ ∘ γ, (hχ.continuous.comp ?_).continuousOn, fun s hs t ht h => ?_, ?_, ?_, ?_⟩
  · exact Continuous.subtype_mk (AffineMap.lineMap_continuous.comp
      (continuous_subtype_val.comp continuous_projIcc)) _
  · have := congrArg Subtype.val (hχ.injective h)
    rw [hγ hs, hγ ht] at this
    exact AffineMap.lineMap_injective ℝ (Subtype.coe_ne_coe.2 hab) this
  · rw [image_comp, chord]
    congr 1
    ext z
    rw [mem_ofPred_eq, segment_eq_image_lineMap]
    exact ⟨fun ⟨t, ht, h⟩ => ⟨t, ht, h ▸ (hγ ht).symm⟩,
      fun ⟨t, ht, h⟩ => ⟨t, ht, Subtype.ext ((hγ ht).trans h)⟩⟩
  · exact congrArg χ (Subtype.ext ((hγ (left_mem_Icc.2 zero_le_one)).trans (by simp)))
  · exact congrArg χ (Subtype.ext ((hγ (right_mem_Icc.2 zero_le_one)).trans (by simp)))

/-- The inner points of a chord between points of the circle lie inside the disc. -/
theorem chord_diff_subset {a b : closedBall (0 : ℂ) 1} (ha : ‖a.1‖ = 1) (hb : ‖b.1‖ = 1) :
    chord χ a b \ {χ a, χ b} ⊆ χ '' {z | ‖z.1‖ < 1} := by
  rintro _ ⟨⟨z, hz, rfl⟩, hne⟩
  refine ⟨z, (mem_closedBall_zero_iff.1 z.2).lt_of_ne fun h => hne ?_, rfl⟩
  rcases Polygon.eq_or_eq_of_mem_segment ha hb h hz with h | h
  exacts [.inl (congrArg χ (Subtype.ext h)), .inr (congrArg χ (Subtype.ext h))]

end Chord

variable {IdealEdge ShadedFace IdealVertex WhiteFace : Type*} [Finite IdealEdge]
  {Q : CombinatorialMapB IdealEdge ShadedFace IdealVertex WhiteFace} {S : SimpleGraph IdealVertex}
  (hcross : ∀ e i j k, 0 < i → i < j → j < k → k < minimalPeriod Q.rot e →
    S.Adj (Q.edge e) (Q.edge ((Q.rot ^ j) e)) →
      ¬S.Adj (Q.edge ((Q.rot ^ i) e)) (Q.edge ((Q.rot ^ k) e)))

include hcross in
/-- The corners of two edges of the graph do not alternate round a shaded face. -/
theorem not_alternating (d : IdealEdge) {i j k l : ℕ} (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hl : l < minimalPeriod Q.rot d)
    (h : S.Adj (Q.edge ((Q.rot ^ i) d)) (Q.edge ((Q.rot ^ k) d))) :
    ¬S.Adj (Q.edge ((Q.rot ^ j) d)) (Q.edge ((Q.rot ^ l) d)) := by
  have hn : minimalPeriod Q.rot ((Q.rot ^ i) d) = minimalPeriod Q.rot d := by
    rw [← iterate_eq_pow]
    exact minimalPeriod_apply_iterate (Q.rot.injective.mem_periodicPts d) i
  have hpow {m : ℕ} (hm : i < m) : (Q.rot ^ (m - i)) ((Q.rot ^ i) d) = (Q.rot ^ m) d := by
    rw [← mul_apply, ← pow_add, Nat.sub_add_cancel hm.le]
  have := hcross ((Q.rot ^ i) d) (j - i) (k - i) (l - i) (by omega) (by omega) (by omega)
    (by omega)
  rw [hpow hij, hpow (hij.trans hjk), hpow (hij.trans (hjk.trans hkl))] at this
  exact this h

include hcross in
/-- Chords of a shaded face for different edges of the graph meet in ideal vertices only. -/
theorem chord_inter_chord_subset {d : IdealEdge} {χ : closedBall (0 : ℂ) 1 → Surface (medialMap Q)}
    (hχ : IsEmbedding χ)
    (h₁ : ∀ (k : ℕ) (z : closedBall (0 : ℂ) 1), z.1 = Polygon.turn (minimalPeriod Q.rot d) k →
      χ z = vertex (medialMap Q) (Q.edge ((Q.rot ^ k) d)))
    (h₂ : ∀ z v, χ z = vertex (medialMap Q) v →
      ∃ k < minimalPeriod Q.rot d, z.1 = Polygon.turn (minimalPeriod Q.rot d) k)
    {a b a' b' : closedBall (0 : ℂ) 1} {u v u' v' : IdealVertex}
    (ha : χ a = vertex (medialMap Q) u) (hb : χ b = vertex (medialMap Q) v)
    (ha' : χ a' = vertex (medialMap Q) u') (hb' : χ b' = vertex (medialMap Q) v')
    (h : S.Adj u v) (h' : S.Adj u' v') (hne : s(u, v) ≠ s(u', v')) :
    chord χ a b ∩ chord χ a' b' ⊆ range (vertex (medialMap Q)) := by
  rintro _ ⟨⟨z, hz, rfl⟩, z', hz', hzz'⟩
  obtain rfl := hχ.injective hzz'
  rw [mem_ofPred_eq] at hz hz'
  obtain ⟨i, hi, hai⟩ := h₂ a u ha
  obtain ⟨j, hj, hbj⟩ := h₂ b v hb
  obtain ⟨k, hk, hak⟩ := h₂ a' u' ha'
  obtain ⟨l, hl, hbl⟩ := h₂ b' v' hb'
  have hu : u = Q.edge ((Q.rot ^ i) d) := vertex_injective _ (ha.symm.trans (h₁ i a hai))
  have hv : v = Q.edge ((Q.rot ^ j) d) := vertex_injective _ (hb.symm.trans (h₁ j b hbj))
  have hu' : u' = Q.edge ((Q.rot ^ k) d) := vertex_injective _ (ha'.symm.trans (h₁ k a' hak))
  have hv' : v' = Q.edge ((Q.rot ^ l) d) := vertex_injective _ (hb'.symm.trans (h₁ l b' hbl))
  rw [hai, hbj] at hz
  rw [hak, hbl] at hz'
  suffices z'.1 = Polygon.turn (minimalPeriod Q.rot d) k ∨
      z'.1 = Polygon.turn (minimalPeriod Q.rot d) l from
    this.elim (fun h => ⟨_, (h₁ k z' h).symm⟩) fun h => ⟨_, (h₁ l z' h).symm⟩
  subst hu hv hu' hv'
  clear ha hb ha' hb' hai hbj hak hbl
  have hij : i ≠ j := fun hij => h.ne (by rw [hij])
  have hkl : k ≠ l := fun hkl => h'.ne (by rw [hkl])
  have key : ∀ {i j k l : ℕ}, i < j → j < minimalPeriod Q.rot d → k < l →
      l < minimalPeriod Q.rot d → S.Adj (Q.edge ((Q.rot ^ i) d)) (Q.edge ((Q.rot ^ j) d)) →
      S.Adj (Q.edge ((Q.rot ^ k) d)) (Q.edge ((Q.rot ^ l) d)) → ¬(i = k ∧ j = l) →
      z'.1 ∈ segment ℝ (Polygon.turn (minimalPeriod Q.rot d) i)
        (Polygon.turn (minimalPeriod Q.rot d) j) →
      z'.1 ∈ segment ℝ (Polygon.turn (minimalPeriod Q.rot d) k)
        (Polygon.turn (minimalPeriod Q.rot d) l) →
      z'.1 = Polygon.turn (minimalPeriod Q.rot d) k ∨
        z'.1 = Polygon.turn (minimalPeriod Q.rot d) l := fun hij hj hkl hl h h' hne hz hz' =>
    Polygon.eq_or_eq_of_mem_segments hij hj hkl hl hne
      (fun ⟨h₁, h₂, h₃⟩ => not_alternating hcross d h₁ h₂ h₃ hl h h')
      (fun ⟨h₁, h₂, h₃⟩ => not_alternating hcross d h₁ h₂ h₃ hj h' h) hz hz'
  have hz₁ := segment_symm ℝ (Polygon.turn (minimalPeriod Q.rot d) i) _ ▸ hz
  have hz₁' := segment_symm ℝ (Polygon.turn (minimalPeriod Q.rot d) k) _ ▸ hz'
  rcases hij.lt_or_gt with hij | hij <;> rcases hkl.lt_or_gt with hkl | hkl
  · exact key hij hj hkl hl h h' (fun ⟨h, h'⟩ => hne (by rw [h, h'])) hz hz'
  · exact (key hij hj hkl hk h h'.symm (fun ⟨h, h'⟩ => hne (by rw [h, h', Sym2.eq_swap])) hz
      hz₁').symm
  · exact key hij hi hkl hl h.symm h' (fun ⟨h, h'⟩ => hne (by rw [h, h', Sym2.eq_swap])) hz₁
      hz'
  · exact (key hij hi hkl hk h.symm h'.symm (fun ⟨h, h'⟩ => hne (by rw [h, h'])) hz₁ hz₁').symm

/-- **The edges of a graph without crossings give disjoint product curves**: the curves meet only in
common ideal vertices. -/
theorem exists_disjoint_curves (hne : ∀ d, Q.vert d ≠ Q.vert (Q.flip d))
    (e : Surface (medialMap Q) ≃ₜ TameDisc.Sphere) (hS : S ≤ discGraph Q)
    (hcross : ∀ e i j k, 0 < i → i < j → j < k → k < minimalPeriod Q.rot e →
      S.Adj (Q.edge e) (Q.edge ((Q.rot ^ j) e)) →
        ¬S.Adj (Q.edge ((Q.rot ^ i) e)) (Q.edge ((Q.rot ^ k) e))) :
    ∃ c : S.edgeSet → Set (Surface (medialMap Q)), (∀ s, IsProductCurve (c s) ∧ Joins (c s) s.1) ∧
      ∀ s t, s ≠ t → (c s ∩ c t).Subsingleton ∧ c s ∩ c t ⊆ range (vertex (medialMap Q)) := by
  have hchart (F : ShadedFace) := exists_faceChart hne (surjInv Q.vert_surjective F)
  simp only [surjInv_eq] at hchart
  choose χ hχ hopen hrange h₁ h₂ using hchart
  have hdata (s : S.edgeSet) : ∃ (F F' : ShadedFace) (a b a' b' : closedBall (0 : ℂ) 1)
      (u v : IdealVertex), F ≠ F' ∧ s.1 = s(u, v) ∧ χ F a = vertex (medialMap Q) u ∧
        χ F b = vertex (medialMap Q) v ∧ χ F' a' = vertex (medialMap Q) u ∧
        χ F' b' = vertex (medialMap Q) v := by
    obtain ⟨s, hs⟩ := s
    induction s with
    | _ u v =>
      obtain ⟨-, d, d', rfl, rfl, h, h', hl⟩ := hS hs
      have hd (d : IdealEdge) : ∃ a, χ (Q.vert d) a = vertex (medialMap Q) (Q.edge d) :=
        (hrange (Q.vert d)).ge ((vertex_mem_closure_iff _).2 ⟨(d, false), rfl, rfl⟩)
      obtain ⟨a, ha⟩ := hd d
      obtain ⟨b, hb⟩ := hd d'
      obtain ⟨a', ha'⟩ := hd (Q.flip d)
      obtain ⟨b', hb'⟩ := hd (Q.flip d')
      rw [edge_flip] at ha' hb'
      exact ⟨Q.vert d, Q.vert (Q.flip d), a, b, a', b', _, _, hl, rfl, ha, h ▸ hb, ha', h' ▸ hb'⟩
  choose F F' a b a' b' u v hF hs ha hb ha' hb' using hdata
  have hadj (s : S.edgeSet) : S.Adj (u s) (v s) := S.mem_edgeSet.1 (hs s ▸ s.2)
  have hnorm {G : ShadedFace} {z w} (h : χ G z = vertex (medialMap Q) w) : ‖z.1‖ = 1 := by
    obtain ⟨k, -, hk⟩ := h₂ G z w h
    rw [hk, Polygon.norm_turn]
  have harc {G : ShadedFace} {y z p q} (hy : χ G y = vertex (medialMap Q) p)
      (hz : χ G z = vertex (medialMap Q) q) (h : p ≠ q) : IsArc (chord (χ G) y z)
        (vertex (medialMap Q) p) (vertex (medialMap Q) q) ∧ chord (χ G) y z \
          {vertex (medialMap Q) p, vertex (medialMap Q) q} ⊆ openFace (medialMap Q) (.inr G) := by
    have hyz : y ≠ z := fun hyz => h (vertex_injective (medialMap Q) (by rw [← hy, ← hz, hyz]))
    rw [← hopen, ← hy, ← hz]
    exact ⟨isArc_chord (hχ G) hyz, chord_diff_subset (hnorm hy) (hnorm hz)⟩
  have hcurve (s : S.edgeSet) := isProductCurve_union e (hF s) (harc (ha s) (hb s) (hadj s).ne).1
    (harc (ha' s) (hb' s) (hadj s).ne).1 (harc (ha s) (hb s) (hadj s).ne).2
    (harc (ha' s) (hb' s) (hadj s).ne).2
  have hint {s t : S.edgeSet} (hst : s ≠ t) {G H : ShadedFace} {y z y' z'}
      (hy : χ G y = vertex (medialMap Q) (u s)) (hz : χ G z = vertex (medialMap Q) (v s))
      (hy' : χ H y' = vertex (medialMap Q) (u t)) (hz' : χ H z' = vertex (medialMap Q) (v t)) :
      chord (χ G) y z ∩ chord (χ H) y' z' ⊆ range (vertex (medialMap Q)) := by
    by_cases hGH : G = H
    · subst hGH
      exact chord_inter_chord_subset hcross (hχ G) (h₁ G) (h₂ G) hy hz hy' hz' (hadj s) (hadj t)
        fun h => hst (Subtype.ext ((hs s).trans (h.trans (hs t).symm)))
    · rintro x ⟨hx, hx'⟩
      by_contra hv
      have hx₁ := (harc hy hz (hadj s).ne).2 ⟨hx, fun h => hv ?_⟩
      · have hx₂ := (harc hy' hz' (hadj t).ne).2 ⟨hx', fun h => hv ?_⟩
        · exact Set.disjoint_left.1 (disjoint_openFace _ (Sum.inr_injective.ne hGH)) hx₁ hx₂
        · rcases h with rfl | rfl
          exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
      · rcases h with rfl | rfl
        exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  refine ⟨fun s => chord (χ (F s)) (a s) (b s) ∪ chord (χ (F' s)) (a' s) (b' s),
    fun s => hs s ▸ hcurve s, fun s t hst => ?_⟩
  have h : (chord (χ (F s)) (a s) (b s) ∪ chord (χ (F' s)) (a' s) (b' s)) ∩
      (chord (χ (F t)) (a t) (b t) ∪ chord (χ (F' t)) (a' t) (b' t)) ⊆
        range (vertex (medialMap Q)) := by
    rintro x ⟨hx | hx, hx' | hx'⟩
    exacts [hint hst (ha s) (hb s) (ha t) (hb t) ⟨hx, hx'⟩,
      hint hst (ha s) (hb s) (ha' t) (hb' t) ⟨hx, hx'⟩,
      hint hst (ha' s) (hb' s) (ha t) (hb t) ⟨hx, hx'⟩,
      hint hst (ha' s) (hb' s) (ha' t) (hb' t) ⟨hx, hx'⟩]
  refine ⟨fun x hx y hy => ?_, h⟩
  obtain ⟨p, rfl⟩ := h hx
  obtain ⟨q, rfl⟩ := h hy
  by_contra hpq
  have hpq : p ≠ q := fun h => hpq (congrArg _ h)
  refine hst (Subtype.ext ?_)
  rw [hs s, hs t, (Sym2.mem_and_mem_iff hpq).1 ⟨((hcurve s).2 p).1 hx.1, ((hcurve s).2 q).1 hy.1⟩,
    (Sym2.mem_and_mem_iff hpq).1 ⟨((hcurve t).2 p).1 hx.2, ((hcurve t).2 q).1 hy.2⟩]

end FurtherTheory.MapSurface
