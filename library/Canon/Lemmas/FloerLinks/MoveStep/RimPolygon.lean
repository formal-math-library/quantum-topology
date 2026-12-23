/-
Polygons that follow the two sides of a move and cross its circle at nodes.
-/
import Canon.Lemmas.FloerLinks.MoveStep.RimEdges

/-!
# Polygons at the rim

For the two links of a move with transversal nodal ends there are tight polygons with one number
of edges, with the same shadows outside the arcs, meeting the circle only at the ends of the arcs,
displaced from the diagrams by at most a quarter of the distance from the circle, and so fine
that the edges at a double point outside stay outside with the ball about it that holds their ends.

## Main definitions

* `FloerLinks.MoveStep.IsRimPolygon`: such polygons.

## Main results

* `FloerLinks.MoveStep.exists_isRimPolygon`.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff RealInnerProductSpace Topology

open Diagram (SameParam PlaneDiagram polygonAngle vertProj)
open Diagram.PlaneDiagram (OnArc InArc onArc_of_mem inArc_of_mem)
open FloerLinks.Picture (polygonShadows shadowCurves IsTight tightVertices step)

namespace FloerLinks.MoveStep

variable {n a : ℕ}

/-- Tight polygons of two links that differ on arcs in a disc have the same shadows off the open
arcs, meet the closed disc in the arcs and the open one in the open arcs, are displaced from the
diagrams by at most a quarter of the distance from the circle, have no edge jumping from an arc
to an arc over a gap, and within a step of a double point off the arcs stay nearer to it than the
disc is. -/
structure IsRimPolygon (D : Fin 2 → PlaneDiagram n)
    (L : Fin 2 → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (I : Fin a → Fin n) (lo hi : Fin a → ℝ) {N : ℕ}
    (v : Fin 2 → Fin n → Fin (N + 1) → EuclideanSpace ℝ (Fin 3)) : Prop where
  tight : ∀ e, ∃ m M δ ε ρ d, IsTight (fun i => L e i) (v e) m M δ ε ρ d
  node : ∀ q, (∃ z : ℤ, polygonAngle N z = lo q) ∧ ∃ z : ℤ, polygonAngle N z = hi q
  closed_iff : ∀ e j θ, dist (polygonShadows (v e) j θ) c ≤ r ↔ OnArcs I lo hi j θ
  open_iff : ∀ e j θ, dist (polygonShadows (v e) j θ) c < r ↔ InArcs I lo hi j θ
  agree : ∀ j θ, ¬ InArcs I lo hi j θ → polygonShadows (v 0) j θ = polygonShadows (v 1) j θ
  rim : ∀ e j θ, ‖D e j θ - polygonShadows (v e) j θ‖ ≤
    1 / 4 * |dist (polygonShadows (v e) j θ) c - r|
  gap : ∀ j (z : ℤ), ∀ θ ∈ Icc (polygonAngle N z) (polygonAngle N (z + 1 : ℤ)),
    OnArcs I lo hi j (polygonAngle N z) → OnArcs I lo hi j (polygonAngle N (z + 1 : ℤ)) →
      OnArcs I lo hi j θ
  outer : ∀ e i j s t, Picture.IsDoublePair (shadowCurves fun l => L e l) i j s t →
    ¬ OnArcs I lo hi i s → ∀ θ, |θ - s| ≤ step N →
      dist (polygonShadows (v e) i θ) (shadowCurves (fun l => L e l) i s) + r ≤
        dist (shadowCurves (fun l => L e l) i s) c

/-- Whole turns do not change being on the arcs. -/
theorem onArcs_add_turns {κ : Type*} (I : κ → Fin n) (lo hi : κ → ℝ) (j : Fin n) (u : ℝ) (w : ℤ) :
    (OnArcs I lo hi j (u + w * (2 * Real.pi)) ↔ OnArcs I lo hi j u) ∧
      (InArcs I lo hi j (u + w * (2 * Real.pi)) ↔ InArcs I lo hi j u) := by
  refine ⟨exists_congr fun q => and_congr_right fun _ => ⟨?_, ?_⟩,
    exists_congr fun q => and_congr_right fun _ => ⟨?_, ?_⟩⟩ <;> rintro ⟨z, hz⟩
  · exact ⟨w + z, by push_cast; convert hz using 1; ring⟩
  · exact ⟨z - w, by push_cast; convert hz using 1; ring⟩
  · exact ⟨w + z, by push_cast; convert hz using 1; ring⟩
  · exact ⟨z - w, by push_cast; convert hz using 1; ring⟩

/-- The parameters within a distance of the ends of arcs, up to periods. -/
def NearEnd (I : Fin a → Fin n) (lo hi : Fin a → ℝ) (ρ : ℝ) (j : Fin n) (θ : ℝ) : Prop :=
  ∃ q, I q = j ∧ ∃ w : ℤ, |θ + w * (2 * Real.pi) - lo q| < ρ ∨ |θ + w * (2 * Real.pi) - hi q| < ρ

/-- A parameter far from the ends has an equivalent one far from them. -/
theorem nearEnd_add_turns {I : Fin a → Fin n} {lo hi : Fin a → ℝ} {ρ : ℝ} {j : Fin n} {θ : ℝ}
    (w : ℤ) : NearEnd I lo hi ρ j (θ + w * (2 * Real.pi)) ↔ NearEnd I lo hi ρ j θ := by
  refine exists_congr fun q => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨z, hz⟩
    exact ⟨w + z, by push_cast; simpa only [add_mul, ← add_assoc] using hz⟩
  · rintro ⟨z, hz⟩
    refine ⟨z - w, ?_⟩
    push_cast
    simpa only [show θ + (w : ℝ) * (2 * Real.pi) + ((z : ℝ) - w) * (2 * Real.pi) =
      θ + z * (2 * Real.pi) by ring] using hz

variable {D : Fin 2 → PlaneDiagram n}
  {L : Fin 2 → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {I : Fin a → Fin n} {lo hi : Fin a → ℝ}

/-- A parameter at which a diagram of the pair is on the circle is that of an end. -/
theorem IsArcPair.nearEnd_of_dist_eq {f : Fin 2 → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : IsArcPair f c r I lo hi) {e : Fin 2} {j : Fin n} {θ : ℝ} (he : dist (f e j θ) c = r)
    {ρ : ℝ} (hρ : 0 < ρ) : NearEnd I lo hi ρ j θ := by
  obtain ⟨q, hj, w, h1, h2⟩ := (h.closed_iff e j θ).1 he.le
  have hnot : ¬ InArcs I lo hi j θ := fun hin => ((h.open_iff e j θ).2 hin).ne he
  refine ⟨q, hj.symm, w, ?_⟩
  rcases h1.lt_or_eq with h1 | h1
  · rcases h2.lt_or_eq with h2 | h2
    · exact absurd ⟨q, hj, w, h1, h2⟩ hnot
    · exact Or.inr (by rw [h2, sub_self, abs_zero]; exact hρ)
  · exact Or.inl (by rw [← h1, sub_self, abs_zero]; exact hρ)

/-- Windows at the ends in which the sides of the circle are known and there is no double point. -/
theorem IsMoveArcs.exists_windows (hA : IsMoveArcs D c r I lo hi) :
    ∃ δ > 0, ∀ q, ∀ t, |t| < δ →
      (OnArcs I lo hi (I q) (lo q + t) ↔ 0 ≤ t) ∧ (InArcs I lo hi (I q) (lo q + t) ↔ 0 < t) ∧
      (OnArcs I lo hi (I q) (hi q + t) ↔ t ≤ 0) ∧ (InArcs I lo hi (I q) (hi q + t) ↔ t < 0) ∧
      IsSimpleAt (fun e => ⇑(D e)) (I q) (lo q + t) ∧
      IsSimpleAt (fun e => ⇑(D e)) (I q) (hi q + t) := by
  have key : ∀ q, ∀ᶠ t in 𝓝 (0 : ℝ),
      (OnArcs I lo hi (I q) (lo q + t) ↔ 0 ≤ t) ∧ (InArcs I lo hi (I q) (lo q + t) ↔ 0 < t) ∧
      (OnArcs I lo hi (I q) (hi q + t) ↔ t ≤ 0) ∧ (InArcs I lo hi (I q) (hi q + t) ↔ t < 0) ∧
      IsSimpleAt (fun e => ⇑(D e)) (I q) (lo q + t) ∧
      IsSimpleAt (fun e => ⇑(D e)) (I q) (hi q + t) := by
    intro q
    obtain ⟨δ₁, hδ₁, hout, hlt, -⟩ := hA.pair.exists_side q
    obtain ⟨δ₂, hδ₂, hout', hlt', -⟩ := hA.pair.neg.exists_side q
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < min δ₁ δ₂ ∧
        IsSimpleAt (fun e => ⇑(D e)) (I q) (lo q + t) ∧
        IsSimpleAt (fun e => ⇑(D e)) (I q) (hi q + t) := by
      refine ((continuous_abs.continuousAt (x := (0 : ℝ))).eventually_lt continuousAt_const
        (by simpa using lt_min hδ₁ hδ₂)).and (Filter.Eventually.and ?_ ?_)
      · exact (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
          ((isOpen_isSimpleAt D _).mem_nhds (by simpa using hA.pair.lo_simple q))
      · exact (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
          ((isOpen_isSimpleAt D _).mem_nhds (by simpa using hA.pair.hi_simple q))
    filter_upwards [hev] with t ht
    obtain ⟨ht, hs1, hs2⟩ := ht
    obtain ⟨t1, t2⟩ := abs_lt.1 ht
    have m1 := min_le_left δ₁ δ₂
    have m2 := min_le_right δ₁ δ₂
    have hlo : t < 0 → ¬ OnArcs I lo hi (I q) (lo q + t) := fun h0 =>
      hout _ ⟨by linarith, by linarith⟩
    have hhi : 0 < t → ¬ OnArcs I lo hi (I q) (hi q + t) := fun h0 ⟨q', hq'⟩ => by
      refine hout' (-(hi q + t)) ⟨by linarith, by linarith⟩ ⟨q', ?_⟩
      exact Diagram.PlaneDiagram.onArc_neg.2 (by rwa [neg_neg])
    refine ⟨⟨fun h0 => not_lt.1 fun h1 => hlo h1 h0, fun h0 =>
        ⟨q, onArc_of_mem ⟨by linarith, by linarith⟩⟩⟩,
      ⟨fun ⟨q', h0⟩ => ?_, fun h0 => ⟨q, inArc_of_mem ⟨by linarith, by linarith⟩⟩⟩,
      ⟨fun h0 => not_lt.1 fun h1 => hhi h1 h0, fun h0 =>
        ⟨q, onArc_of_mem ⟨by linarith, by linarith⟩⟩⟩,
      ⟨fun ⟨q', h0⟩ => ?_, fun h0 => ⟨q, inArc_of_mem ⟨by linarith, by linarith⟩⟩⟩, hs1, hs2⟩
    · rcases lt_trichotomy t 0 with h1 | rfl | h1
      · exact absurd ⟨q', h0.onArc⟩ (hlo h1)
      · rw [add_zero] at h0
        obtain rfl := hA.pair.disjoint q' q _ _ h0.onArc (onArc_of_mem ⟨le_rfl, (hA.pair.lt q).le⟩)
        exact absurd h0 (PlaneDiagram.not_inArc_left (hA.pair.short q'))
      · exact h1
    · rcases lt_trichotomy t 0 with h1 | rfl | h1
      · exact h1
      · rw [add_zero] at h0
        obtain rfl := hA.pair.disjoint q' q _ _ h0.onArc (onArc_of_mem ⟨(hA.pair.lt q).le, le_rfl⟩)
        exact absurd h0 (PlaneDiagram.not_inArc_right (hA.pair.short q'))
      · exact absurd ⟨q', h0.onArc⟩ (hhi h1)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (Filter.eventually_all.2 key)
  exact ⟨δ, hδ, fun q t ht => h (by simpa [Real.dist_eq] using ht) q⟩

/-- The node before which a node lies on the standard interval. -/
theorem exists_turns_edgeAt (N : ℕ) (x : ℤ) : ∃ w : ℤ,
    polygonAngle N (Diagram.polygonEdgeAt N (x : ℝ) : ℕ) =
      polygonAngle N x + w * (2 * Real.pi) := by
  refine ⟨-(x / ((N : ℤ) + 1)), ?_⟩
  rw [← Diagram.polygonAngle_add_int_mul]
  congr 1
  have h1 : ((Diagram.polygonEdgeAt N (x : ℝ) : ℕ) : ℤ) = x % ((N : ℤ) + 1) := by
    rw [Diagram.polygonEdgeAt_coe, Int.floor_intCast]
  have h2 := Int.emod_add_mul_ediv x ((N : ℤ) + 1)
  have : ((Diagram.polygonEdgeAt N (x : ℝ) : ℕ) : ℤ) =
      x + -(x / ((N : ℤ) + 1)) * ((N : ℤ) + 1) := by
    rw [h1]; linarith
  exact_mod_cast this

/-- At a node the shadow of a polygon is that of its vertex. -/
theorem polygonShadows_node {N : ℕ} (v : Fin n → Fin (N + 1) → EuclideanSpace ℝ (Fin 3))
    (j : Fin n) (x : ℤ) :
    polygonShadows v j (polygonAngle N x) = vertProj (v j (Diagram.polygonEdgeAt N (x : ℝ))) := by
  show vertProj (Diagram.polygonLoop (v j) (polygonAngle N x)) = _
  rw [Diagram.polygonLoop_polygonAngle,
    Diagram.polygonRun_of_floor_le _ (x : ℝ) (by simp) (by simp), Int.floor_intCast, sub_self,
    AffineMap.lineMap_apply_zero]

/-- At a node farther than a step from all double parameters a tight polygon is exact. -/
theorem shadows_node_of_far {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} {N : ℕ} {j : Fin n} {x : ℤ}
    (hgen : Picture.IsGeneric (shadowCurves γ))
    (h : ∀ s, Picture.IsDoubleParam (shadowCurves γ) j s → step N ≤ |s - polygonAngle N x|) :
    polygonShadows (tightVertices γ N) j (polygonAngle N x) =
      shadowCurves γ j (polygonAngle N x) := by
  obtain ⟨w, hw⟩ := exists_turns_edgeAt N x
  rw [polygonShadows_node, Picture.tightVertices_of_far fun s hs l => ?_, hw]
  · exact (hgen.periodic j).int_mul w _
  · obtain ⟨o, t, hst⟩ := hs
    have := h (s + ((l - w : ℤ) : ℝ) * (2 * Real.pi))
      ⟨o, t + ((0 : ℤ) : ℝ) * (2 * Real.pi), hst.add_periods hgen (l - w) 0⟩
    rw [hw]
    push_cast at this
    calc step N ≤ _ := this
      _ = _ := by congr 1; ring

/-- Near an end, two curves with the first order behaviour there are on one side of the circle and
closer to each other than a quarter of their distance from it. -/
theorem rim_sides {X P Q c w : EuclideanSpace ℝ (Fin 2)} {r a₀ ε W t : ℝ} {b : Bool} (hr : 0 < r)
    (ha : 0 < a₀) (hon : dist X c = r) (hW : ‖w‖ ≤ W) (hw : a₀ * r ≤ |⟪X - c, w⟫|)
    (hsign : bif b then 0 < ⟪X - c, w⟫ else ⟪X - c, w⟫ < 0)
    (hP : ‖P - X - t • w‖ ≤ ε * |t|) (hQ : ‖Q - X - t • w‖ ≤ ε * |t|) (hεa : ε ≤ a₀ / 16)
    (ht : (W + ε) ^ 2 * |t| ≤ r * a₀ / 2) (ht' : a₀ * |t| ≤ 2 * r) :
    ((bif b then t ≤ 0 else 0 ≤ t) ↔ dist P c ≤ r) ∧
      ((bif b then t < 0 else 0 < t) ↔ dist P c < r) ∧ ‖Q - P‖ ≤ 1 / 4 * |dist P c - r| := by
  have hdisp : ‖Q - P‖ ≤ 2 * (ε * |t|) := by
    rw [show Q - P = (Q - X - t • w) - (P - X - t • w) by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  have hbound : 2 * (ε * |t|) ≤ 1 / 4 * (a₀ / 2 * |t|) := by
    have := mul_le_mul_of_nonneg_right hεa (abs_nonneg t)
    linarith
  rcases eq_or_ne t 0 with rfl | htne
  · have hPX : P = X := by
      rw [zero_smul, sub_zero, abs_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hP
      exact hP
    subst hPX
    refine ⟨?_, ?_, hdisp.trans (by simp [hon])⟩ <;> cases b <;> simp [hon]
  have hpos : 0 < a₀ / 2 * |t| := mul_pos (by linarith) (abs_pos.2 htne)
  have hest := rim_estimate hr ha hon hW hw hP (by linarith) ht ht'
  have hne : ⟪X - c, w⟫ ≠ 0 := by
    cases b <;> simp only [Bool.cond_false, Bool.cond_true] at hsign
    exacts [hsign.ne, hsign.ne']
  rcases lt_or_gt_of_ne (mul_ne_zero htne hne) with hneg | hout
  · have hin := hest.2 hneg
    refine ⟨iff_of_true ?_ (by linarith), iff_of_true ?_ (by linarith),
      hdisp.trans (hbound.trans ?_)⟩
    · cases b <;> simp only [Bool.cond_false, Bool.cond_true] at hsign ⊢ <;>
        by_contra hcon <;> nlinarith
    · cases b <;> simp only [Bool.cond_false, Bool.cond_true] at hsign ⊢ <;>
        by_contra hcon <;> nlinarith
    · rw [abs_of_nonpos (by linarith : dist P c - r ≤ 0)]
      linarith
  · have hout' := hest.1 hout
    refine ⟨iff_of_false ?_ (by linarith), iff_of_false ?_ (by linarith),
      hdisp.trans (hbound.trans ?_)⟩
    · cases b <;> simp only [Bool.cond_false, Bool.cond_true] at hsign ⊢ <;>
        intro hcon <;> nlinarith
    · cases b <;> simp only [Bool.cond_false, Bool.cond_true] at hsign ⊢ <;>
        intro hcon <;> nlinarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ dist P c - r)]
      linarith

/-- Off the open arcs the tight polygons of the two links have the same shadows at the nodes, if
the double points keep more than a step from the ends. -/
theorem shadows_node_agree (hA : IsMoveArcs D c r I lo hi)
    (hP : ∀ e, (D e).IsProjectionOf (L e)) {N : ℕ} {m M δ ε ρ d : Fin 2 → ℝ}
    (T : ∀ e, IsTight (fun i => L e i) (tightVertices (fun i => L e i) N) (m e) (M e) (δ e) (ε e)
      (ρ e) (d e))
    (hfree : ∀ e i s, Picture.IsDoubleParam (shadowCurves fun i => L e i) i s → ∀ q, I q = i →
      step N < |s - lo q| ∧ step N < |s - hi q|)
    (hedge : ∀ q j (z : ℤ) θ, θ ∈ Icc (polygonAngle N z) (polygonAngle N (z + 1 : ℤ)) →
      InArc (I q) (lo q) (hi q) j θ →
        ∀ x ∈ Icc (polygonAngle N z) (polygonAngle N (z + 1 : ℤ)),
          OnArc (I q) (lo q) (hi q) j x)
    (j : Fin n) (x : ℤ) (hx : ¬ InArcs I lo hi j (polygonAngle N x)) :
    polygonShadows (tightVertices (fun i => L 0 i) N) j (polygonAngle N x) =
      polygonShadows (tightVertices (fun i => L 1 i) N) j (polygonAngle N x) := by
  have hshadow : ∀ e, shadowCurves (fun i => L e i) = fun i => D e i := fun e =>
    funext fun i => funext fun t => ((hP e).1 i t).symm
  have hagree : ∀ u, ¬ InArcs I lo hi j u → D 0 j u = D 1 j u := hA.pair.agree j
  -- a double point within a step lies outside and is one of both diagrams
  have hdouble : ∀ e s, Picture.IsDoubleParam (shadowCurves fun i => L e i) j s →
      |s - polygonAngle N x| < step N → ∀ e',
        Picture.IsDoubleParam (shadowCurves fun i => L e' i) j s ∧ ¬ OnArcs I lo hi j s := by
    intro e s hs hlt e'
    have hout : ¬ OnArcs I lo hi j s := by
      rintro ⟨q, hjq, l, hl1, hl2⟩
      obtain ⟨o, t, hst⟩ := id hs
      have hb := hfree e j (s + l * (2 * Real.pi))
        ⟨o, t + ((0 : ℤ) : ℝ) * (2 * Real.pi), hst.add_periods (T e).gen l 0⟩ q hjq.symm
      have hin : ¬ (polygonAngle N x + l * (2 * Real.pi) ∈ Ioo (lo q) (hi q)) := fun h =>
        hx ⟨q, hjq, l, h⟩
      obtain ⟨a1, a2⟩ := abs_lt.1 hlt
      rcases not_and_or.1 hin with h | h
      · have h' : |s + l * (2 * Real.pi) - lo q| < step N :=
          abs_lt.2 ⟨by linarith, by linarith [not_lt.1 h]⟩
        linarith [hb.1]
      · have h' : |s + l * (2 * Real.pi) - hi q| < step N :=
          abs_lt.2 ⟨by linarith [not_lt.1 h], by linarith⟩
        linarith [hb.2]
    refine ⟨?_, hout⟩
    obtain ⟨o, t, hst, hne⟩ := hs
    rw [hshadow e] at hst
    simp only at hst
    refine ⟨o, t, ?_, hne⟩
    rw [hshadow e']
    have ho : ¬ InArcs I lo hi o t := fun h => by
      have := (hA.pair.open_iff e o t).2 h
      rw [← hst] at this
      exact hout ((hA.pair.closed_iff e j s).1 this.le)
    have hs' : ¬ InArcs I lo hi j s := fun ⟨q, hq⟩ => hout ⟨q, hq.onArc⟩
    have e1 : ∀ i u, ¬ InArcs I lo hi i u → D e' i u = D e i u := fun i u hu => by
      have h01 := hA.pair.agree i u hu
      fin_cases e <;> fin_cases e'
      exacts [rfl, h01.symm, h01, rfl]
    show D e' j s = D e' o t
    rw [e1 j s hs', e1 o t ho]
    exact hst
  by_cases hnear : ∃ e s, Picture.IsDoubleParam (shadowCurves fun i => L e i) j s ∧
      |s - polygonAngle N x| < step N
  · obtain ⟨e, s, hs, hlt⟩ := hnear
    have hkey : ∀ e', polygonShadows (tightVertices (fun i => L e' i) N) j (polygonAngle N x) =
        D e' j (polygonAngle N x) +
          (D e' j s - vertProj (Diagram.polygonLoop (Picture.sample (L e' j) N) s)) := by
      intro e'
      obtain ⟨hd, -⟩ := hdouble e s hs hlt e'
      rw [polygonShadows_node, Picture.tightVertices_edgeAt (T e').gen
        (fun i => (L e').periodic i) (T e').bounds
        (by linarith [(T e').step_lt, Picture.step_pos N]) hd hlt, ← Diagram.vertProjL_apply,
        map_add, map_sub]
      simp only [Diagram.vertProjL_apply, ← (hP e').1]
    obtain ⟨-, hout⟩ := hdouble e s hs hlt e
    obtain ⟨z, hz0, hz1⟩ := Picture.exists_node N s
    have hz1' : s ≤ polygonAngle N (z + 1 : ℤ) := by push_cast; exact hz1.le
    have hnz : ∀ y ∈ Icc (polygonAngle N z) (polygonAngle N (z + 1 : ℤ)),
        ¬ InArcs I lo hi j y := fun y hy ⟨q, hq⟩ =>
      hout ⟨q, hedge q j z y hy hq s ⟨hz0, hz1'⟩⟩
    have hle : polygonAngle N (z : ℝ) ≤ polygonAngle N (z + 1 : ℤ) :=
      (Diagram.polygonAngle_strictMono N).monotone (by simp)
    have hsample : vertProj (Diagram.polygonLoop (Picture.sample (L 0 j) N) s) =
        vertProj (Diagram.polygonLoop (Picture.sample (L 1 j) N) s) := by
      rw [Picture.polygonLoop_sample_eq ((L 0).periodic j) N z hz0 hz1.le,
        Picture.polygonLoop_sample_eq ((L 1).periodic j) N z hz0 hz1.le]
      simp only [← Diagram.vertProjL_apply, map_add, map_smul, Picture.slopeFrom, map_sub]
      simp only [Diagram.vertProjL_apply, ← (hP _).1]
      rw [show ((z : ℝ) + 1) = ((z + 1 : ℤ) : ℝ) by push_cast; rfl,
        hagree _ (hnz _ ⟨le_rfl, hle⟩), hagree _ (hnz _ ⟨hle, le_rfl⟩)]
    rw [hkey, hkey, hagree _ hx, hagree s fun ⟨q, hq⟩ => hout ⟨q, hq.onArc⟩, hsample]
  · push Not at hnear
    rw [shadows_node_of_far (T 0).gen (hnear 0), shadows_node_of_far (T 1).gen (hnear 1), hshadow,
      hshadow]
    exact hagree _ hx

/-- **Polygons at the rim.**  Two links that differ as the sides of a move with transversal nodal
ends have such polygons. -/
theorem exists_isRimPolygon (hA : IsMoveArcs D c r I lo hi)
    (hP : ∀ e, (D e).IsProjectionOf (L e))
    (htr : ∀ e q, EntersTransversally (D e (I q)) c (lo q) ∧
      LeavesTransversally (D e (I q)) c (hi q))
    {K : ℕ} (hnod : IsNodalFor D lo hi K) :
    ∃ (N : ℕ) (v : Fin 2 → Fin n → Fin (N + 1) → EuclideanSpace ℝ (Fin 3)),
      IsRimPolygon D L c r I lo hi v := by
  classical
  have hr := hA.pair.pos
  have hshadow : ∀ e, shadowCurves (fun i => L e i) = fun i => D e i := fun e =>
    funext fun i => funext fun t => ((hP e).1 i t).symm
  obtain ⟨δw, hδw, hwin⟩ := hA.exists_windows
  -- the ends, the least radial speed and the greatest speed at them
  set E : Fin a × Bool → ℝ := fun l => bif l.2 then hi l.1 else lo l.1
  set G : Fin 2 × Fin a × Bool → ℝ :=
    fun l => |⟪D l.1 (I l.2.1) (E l.2) - c, deriv (D l.1 (I l.2.1)) (E l.2)⟫| / r
  have hG : ∀ l, 0 < G l := by
    rintro ⟨e, q, _ | _⟩
    · exact div_pos (abs_pos.2 (htr e q).1.ne) hr
    · exact div_pos (abs_pos.2 (htr e q).2.ne') hr
  obtain ⟨a₀, ha₀, ha₀'⟩ : ∃ a₀ > 0, ∀ l, a₀ ≤ G l := Knot.exists_pos_forall_le_of_finite G hG
  obtain ⟨W, hW0, hW⟩ : ∃ W, 0 ≤ W ∧ ∀ l : Fin 2 × Fin a × Bool,
      ‖deriv (D l.1 (I l.2.1)) (E l.2)‖ ≤ W := by
    exact ⟨∑ l : Fin 2 × Fin a × Bool, ‖deriv (D l.1 (I l.2.1)) (E l.2)‖,
      Finset.sum_nonneg fun _ _ => norm_nonneg _, fun l => Finset.single_le_sum
        (f := fun l : Fin 2 × Fin a × Bool => ‖deriv (D l.1 (I l.2.1)) (E l.2)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ l)⟩
  obtain ⟨e₀, he₀, k1, k2, k3, k4⟩ : ∃ e₀ > 0, e₀ ≤ a₀ / 16 ∧ e₀ ≤ δw / 2 ∧
      (W + a₀) ^ 2 * e₀ ≤ r * a₀ / 2 ∧ a₀ * e₀ ≤ 2 * r := by
    refine ⟨min (min (a₀ / 16) (δw / 2)) (min (r * a₀ / 2 / (W + a₀) ^ 2) (2 * r / a₀)),
      by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), ?_, ?_⟩
    · exact (le_div_iff₀' (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
    · exact (le_div_iff₀' ha₀).1 ((min_le_right _ _).trans (min_le_right _ _))
  -- the two families of tight polygons
  have hex : ∀ e, ∃ (m M δ ε ρ d : ℝ) (N₀ : ℕ), ε ≤ e₀ ∧ ρ ≤ e₀ ∧ 0 < ρ ∧
      ∀ N, N₀ ≤ N → (∀ i j s t, Picture.IsDoublePair (shadowCurves fun i => L e i) i j s t →
        ∀ z : ℤ, s ≠ polygonAngle N z) →
      IsTight (fun i => L e i) (tightVertices (fun i => L e i) N) m M δ ε ρ d := by
    intro e
    obtain ⟨m, M, δ, ε, ρ, d, N₀, h1, h2, h3⟩ := Picture.exists_forall_isTight
      (γ := fun i => L e i) (by
        rw [hshadow e]
        exact ⟨fun i => ((D e).contDiff i).of_le (by simp), (D e).periodic', (D e).deriv_ne_zero',
          fun i j s t hp => (D e).transversal hp.1 hp.2, (D e).no_triple'⟩)
      (fun i => ((L e).contDiff i).of_le (by simp)) (fun i => (L e).periodic i)
      (fun i j s t h => (L e).injective h) he₀
    obtain ⟨N, hN, hN'⟩ : ∃ N, N₀ ≤ N ∧ K ∣ N + 1 :=
      ⟨K * (N₀ + 1) - 1, by
        have : N₀ + 1 ≤ K * (N₀ + 1) := Nat.le_mul_of_pos_left _ hnod.1
        omega,
        ⟨N₀ + 1, by
          have : 0 < K * (N₀ + 1) := Nat.mul_pos hnod.1 (by omega)
          omega⟩⟩
    have hT := h3 N hN fun i j s t hd z => (hnod.2 N hN').2 e i j s t
      (by rw [hshadow e] at hd; exact hd.1) hd.2 z
    exact ⟨m, M, δ, ε, ρ, d, N₀, h1, h2, (Picture.step_pos N).trans_le hT.step_le, h3⟩
  choose m M δ ε ρ d N₀ hεe hρe hρ0 hT using hex
  obtain ⟨ρ', hρ', hρ'le⟩ := Knot.exists_pos_forall_le_of_finite ρ hρ0
  -- away from the ends the diagrams are off the circle
  have hfar : ∀ ej : Fin 2 × Fin n, ∃ d > 0, ∀ θ, ¬ NearEnd I lo hi ρ' ej.2 θ →
      d ≤ |dist (D ej.1 ej.2 θ) c - r| := by
    rintro ⟨e, j⟩
    have hKc : IsCompact (Icc 0 (2 * Real.pi) \ {θ | NearEnd I lo hi ρ' j θ}) := by
      refine isCompact_Icc.diff ?_
      simp only [NearEnd, ofPred_exists, ofPred_and]
      refine isOpen_iUnion fun q => ?_
      by_cases hq : I q = j
      · simp only [hq, ofPred_true, univ_inter]
        refine isOpen_iUnion fun w => ?_
        exact (isOpen_lt ((continuous_id.add continuous_const).sub continuous_const).abs
          continuous_const).union (isOpen_lt
            ((continuous_id.add continuous_const).sub continuous_const).abs continuous_const)
      · simp [hq]
    obtain ⟨d, hd, hd'⟩ := hKc.exists_forall_le' (a := (0 : ℝ))
      (((((D e).contDiff j).continuous.dist continuous_const).sub 
        continuous_const).abs.continuousOn)
      fun θ hθ => abs_pos.2 (sub_ne_zero.2 fun h => hθ.2 (hA.pair.nearEnd_of_dist_eq h hρ'))
    refine ⟨d, hd, fun θ hθ => ?_⟩
    have hm := sub_toIcoDiv_zsmul_mem_Ico Real.two_pi_pos 0 θ
    rw [zsmul_eq_mul, zero_add] at hm
    set w : ℤ := -toIcoDiv Real.two_pi_pos 0 θ with hw
    have e1 : θ - (toIcoDiv Real.two_pi_pos 0 θ : ℝ) * (2 * Real.pi) =
        θ + w * (2 * Real.pi) := by
      rw [hw]; push_cast; ring
    rw [e1] at hm
    have := hd' _ ⟨Ico_subset_Icc_self hm, fun h => hθ ((nearEnd_add_turns w).1 h)⟩
    simp only [Pi.sub_apply, ((D e).periodic j).int_mul w θ] at this
    exact this
  choose df hdf hfar using hfar
  obtain ⟨d', hd', hd'le⟩ := Knot.exists_pos_forall_le_of_finite df hdf
  -- the number of edges
  obtain ⟨N, hKN, hN0, hN1, hNd, hNw, hNM⟩ : ∃ N, K ∣ N + 1 ∧ (∀ e, N₀ e ≤ N) ∧
      (step N < ρ') ∧ (∀ e, ε e * step N ≤ d' / 8) ∧ step N < δw / 4 ∧
      ∀ e, |M e| * step N ≤ d' / 8 := by
    set A := a₀ + 1 + |M 0| + |M 1| with hA'
    obtain ⟨M₁, hM₁⟩ := exists_nat_gt (2 * Real.pi / min (min ρ' (δw / 4)) (d' / 8 / A))
    refine ⟨K * (max (max (N₀ 0) (N₀ 1)) M₁ + 1) - 1, ?_, ?_, ?_⟩
    · exact ⟨max (max (N₀ 0) (N₀ 1)) M₁ + 1, by
        have : 0 < K * (max (max (N₀ 0) (N₀ 1)) M₁ + 1) := Nat.mul_pos hnod.1 (by omega)
        omega⟩
    · have hle : max (max (N₀ 0) (N₀ 1)) M₁ + 1 ≤ K * (max (max (N₀ 0) (N₀ 1)) M₁ + 1) :=
        Nat.le_mul_of_pos_left _ hnod.1
      exact Fin.forall_fin_two.2 ⟨by omega, by omega⟩
    · set N := K * (max (max (N₀ 0) (N₀ 1)) M₁ + 1) - 1
      have hle : max (max (N₀ 0) (N₀ 1)) M₁ + 1 ≤ K * (max (max (N₀ 0) (N₀ 1)) M₁ + 1) :=
        Nat.le_mul_of_pos_left _ hnod.1
      have hM : (M₁ : ℝ) ≤ N := by
        exact_mod_cast (show M₁ ≤ N by omega)
      have hs : step N < min (min ρ' (δw / 4)) (d' / 8 / A) := by
        rw [step, div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ (by positivity)] at hM₁
        nlinarith [lt_min (lt_min hρ' (by linarith : 0 < δw / 4))
          (by positivity : (0 : ℝ) < d' / 8 / A)]
      have h1 := (le_div_iff₀ (by positivity)).1 (hs.le.trans (min_le_right _ _))
      rw [hA'] at h1
      refine ⟨hs.trans_le ((min_le_left _ _).trans (min_le_left _ _)), fun e => ?_,
        hs.trans_le ((min_le_left _ _).trans (min_le_right _ _)), Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
      · nlinarith [hεe e, Picture.step_pos N, abs_nonneg (M 0), abs_nonneg (M 1)]
      all_goals nlinarith [Picture.step_pos N, abs_nonneg (M 0), abs_nonneg (M 1)]
  set v : Fin 2 → Fin n → Fin (N + 1) → EuclideanSpace ℝ (Fin 3) :=
    fun e => tightVertices (fun i => L e i) N with hv
  have hnode := (hnod.2 N hKN).1
  have T : ∀ e, IsTight (fun i => L e i) (v e) (m e) (M e) (δ e) (ε e) (ρ e) (d e) := fun e =>
    hT e N (hN0 e) fun i j s t hs z => (hnod.2 N hKN).2 e i j s t
      (by rw [hshadow e] at hs; exact hs.1) hs.2 z
  have hper : ∀ e i, Function.Periodic (polygonShadows (v e) i) (2 * Real.pi) := fun e i =>
    Picture.IsTight.periodic_shadow i
  -- an end is a node, far from the double points
  have hfree : ∀ e i s, Picture.IsDoubleParam (shadowCurves fun i => L e i) i s → ∀ q, I q = i →
      δw ≤ |s - lo q| ∧ δw ≤ |s - hi q| := by
    rintro e i s ⟨j, t, hd⟩ q rfl
    rw [hshadow e] at hd
    constructor <;> by_contra hlt
    · have := (hwin q _ (not_le.1 hlt)).2.2.2.2.1
      rw [add_sub_cancel] at this
      exact hd.2 (this e j t hd.1.symm).symm
    · have := (hwin q _ (not_le.1 hlt)).2.2.2.2.2
      rw [add_sub_cancel] at this
      exact hd.2 (this e j t hd.1.symm).symm
  have hend : ∀ e q b, polygonShadows (v e) (I q) (E (q, b)) = D e (I q) (E (q, b)) := by
    intro e q b
    obtain ⟨z, hz⟩ : ∃ z : ℤ, polygonAngle N z = E (q, b) := by
      cases b
      exacts [(hnode q).1, (hnode q).2]
    rw [← hz]
    refine (shadows_node_of_far (T e).gen fun s hs => ?_).trans (by rw [hshadow e])
    rw [hz]
    cases b <;> simp only [E, Bool.cond_false, Bool.cond_true]
    exacts [by linarith [(hfree e _ s hs q rfl).1], by linarith [(hfree e _ s hs q rfl).2]]
  -- near the ends
  have hnear : ∀ e q b t, |t| ≤ ρ' →
      let P := polygonShadows (v e) (I q) (E (q, b) + t)
      ((bif b then t ≤ 0 else 0 ≤ t) ↔ dist P c ≤ r) ∧
      ((bif b then t < 0 else 0 < t) ↔ dist P c < r) ∧
      ‖D e (I q) (E (q, b) + t) - P‖ ≤ 1 / 4 * |dist P c - r| := by
    intro e q b t ht P
    have htρ : |t| ≤ ρ e := ht.trans (hρ'le e)
    have hX : dist (D e (I q) (E (q, b))) c = r := by
      cases b
      · exact hA.pair.dist_lo e q
      · have := hA.pair.neg.dist_lo e q
        simpa [E] using this
    have hsec : ∀ f : ℝ → EuclideanSpace ℝ (Fin 2),
        Picture.IsFine (shadowCurves (fun i => L e i) (I q)) f (ε e) (ρ e) (step N) →
        f (E (q, b)) = D e (I q) (E (q, b)) →
        ‖f (E (q, b) + t) - D e (I q) (E (q, b)) - t • deriv (D e (I q)) (E (q, b))‖ ≤
          ε e * |t| := by
      intro f hf hf0
      have h1 := hf.secant (E (q, b)) (E (q, b)) (E (q, b) + t) (by simpa using (hρ0 e).le)
        (by simpa using htρ)
      rw [hshadow e, hf0, add_sub_cancel_left] at h1
      exact h1
    have h1 := hsec _ ((T e).fine (I q)) (hend e q b)
    have h2 := hsec _ ((T e).smooth (I q)) (by rw [hshadow e])
    rw [hshadow e] at h2
    have hsmall : (W + ε e) ^ 2 * |t| ≤ r * a₀ / 2 := by
      refine le_trans ?_ k3
      exact mul_le_mul (pow_le_pow_left₀ (by linarith [(T e).eps_pos]) (by linarith [hεe e]) 2)
        (htρ.trans (hρe e)) (abs_nonneg t) (by positivity)
    exact rim_sides (Q := D e (I q) (E (q, b) + t)) hr ha₀ hX (hW (e, q, b))
      ((le_div_iff₀ hr).1 (ha₀' (e, q, b)))
      (by cases b; exacts [(htr e q).1, (htr e q).2]) h1 h2 ((hεe e).trans k1) hsmall
      ((mul_le_mul_of_nonneg_left (htρ.trans (hρe e)) ha₀.le).trans k4)
  have hall : ∀ e j θ, (dist (polygonShadows (v e) j θ) c ≤ r ↔ OnArcs I lo hi j θ) ∧
      (dist (polygonShadows (v e) j θ) c < r ↔ InArcs I lo hi j θ) ∧
      ‖D e j θ - polygonShadows (v e) j θ‖ ≤ 1 / 4 * |dist (polygonShadows (v e) j θ) c - r| := by
    intro e j θ
    by_cases hne : NearEnd I lo hi ρ' j θ
    · obtain ⟨q, rfl, w, hw⟩ := hne
      rw [← (hper e (I q)).int_mul w θ, ← ((D e).periodic (I q)).int_mul w θ,
        ← (onArcs_add_turns I lo hi (I q) θ w).1, ← (onArcs_add_turns I lo hi (I q) θ w).2]
      have hδ : ρ' ≤ δw / 2 := (hρ'le 0).trans ((hρe 0).trans k2)
      rcases hw with hw | hw
      · set t := θ + w * (2 * Real.pi) - lo q with ht
        rw [show θ + w * (2 * Real.pi) = lo q + t by rw [ht]; ring]
        obtain ⟨w1, w2, -⟩ := hwin q t (by linarith)
        obtain ⟨n1, n2, n3⟩ := hnear e q false t hw.le
        exact ⟨n1.symm.trans w1.symm, n2.symm.trans w2.symm, n3⟩
      · set t := θ + w * (2 * Real.pi) - hi q with ht
        rw [show θ + w * (2 * Real.pi) = hi q + t by rw [ht]; ring]
        obtain ⟨-, -, w1, w2, -⟩ := hwin q t (by linarith)
        obtain ⟨n1, n2, n3⟩ := hnear e q true t hw.le
        exact ⟨n1.symm.trans w1.symm, n2.symm.trans w2.symm, n3⟩
    · have h1 := (hfar (e, j) θ hne).trans' (hd'le (e, j))
      have h2 : ‖D e j θ - polygonShadows (v e) j θ‖ ≤ d' / 8 := by
        rw [norm_sub_rev]
        have := ((T e).fine j).close θ
        rw [hshadow e] at this
        exact this.trans (hNd e)
      have h3 : |dist (D e j θ) c - dist (polygonShadows (v e) j θ) c| ≤ d' / 8 :=
        (abs_dist_sub_le _ _ _).trans (by rwa [dist_eq_norm])
      obtain ⟨h3a, h3b⟩ := abs_le.1 h3
      rw [← hA.pair.closed_iff e j θ, ← hA.pair.open_iff e j θ]
      rcases le_abs.1 h1 with h | h
      · exact ⟨iff_of_false (by linarith) (by linarith), iff_of_false (by linarith) (by linarith),
          h2.trans (by rw [abs_of_nonneg (by linarith)]; linarith)⟩
      · exact ⟨iff_of_true (by linarith) (by linarith), iff_of_true (by linarith) (by linarith),
          h2.trans (by rw [abs_of_nonpos (by linarith)]; linarith)⟩
  -- outside the open arcs
  have hedge : ∀ q j (z : ℤ) θ, θ ∈ Icc (polygonAngle N z) (polygonAngle N (z + 1 : ℤ)) →
      InArc (I q) (lo q) (hi q) j θ →
      (∀ x ∈ Icc (polygonAngle N z) (polygonAngle N (z + 1 : ℤ)), OnArc (I q) (lo q) (hi q) j x) ∧
        ∀ x ∈ Ioo (polygonAngle N z) (polygonAngle N (z + 1 : ℤ)),
          InArc (I q) (lo q) (hi q) j x := by
    intro q j z θ hθ h
    obtain ⟨⟨zα, hα⟩, zβ, hβ⟩ := hnode q
    exact edge_subset_arc hα hβ hθ h
  have hnd : ∀ j (x : ℤ), ¬ InArcs I lo hi j (polygonAngle N x) →
      polygonShadows (v 0) j (polygonAngle N x) = polygonShadows (v 1) j (polygonAngle N x) :=
    shadows_node_agree hA hP T
      (fun e i s hs q hq => ⟨by linarith [(hfree e i s hs q hq).1],
        by linarith [(hfree e i s hs q hq).2]⟩)
      fun q j z θ hθ h => (hedge q j z θ hθ h).1
  refine ⟨N, v, ⟨fun e => ⟨_, _, _, _, _, _, T e⟩, hnode, fun e j θ => (hall e j θ).1,
    fun e j θ => (hall e j θ).2.1, fun j θ hθ => ?_, fun e j θ => (hall e j θ).2.2,
    fun j z θ hθ h0 h1 => ?_, fun e i j s t hst hout θ hθ => ?_⟩⟩
  · obtain ⟨z, hz0, hz1⟩ := Picture.exists_node N θ
    rcases hz0.lt_or_eq with hlt | rfl
    · have hz1' : θ < polygonAngle N (z + 1 : ℤ) := by push_cast; exact hz1
      have hnz : ∀ y ∈ Icc (polygonAngle N z) (polygonAngle N (z + 1 : ℤ)),
          ¬ InArcs I lo hi j y := fun y hy ⟨q, hq⟩ =>
        hθ ⟨q, (hedge q j z y hy hq).2 θ ⟨hlt, hz1'⟩⟩
      rw [polygonShadows_edge _ _ z ⟨hz0, hz1'.le⟩, polygonShadows_edge _ _ z ⟨hz0, hz1'.le⟩,
        hnd j z (hnz _ ⟨le_rfl, hz0.trans hz1'.le⟩),
        hnd j (z + 1) (hnz _ ⟨hz0.trans hz1'.le, le_rfl⟩)]
    · exact hnd j z hθ
  · obtain ⟨q, hjq, w, hw1, hw2⟩ := h1
    rcases hw1.lt_or_eq with hlt | heq
    · -- an open arc reaches into the edge
      refine ⟨q, ?_⟩
      rcases hθ.2.lt_or_eq with hθ1 | hθ1
      swap
      · rw [hθ1]; exact ⟨hjq, w, hw1, hw2⟩
      obtain ⟨zα, hα⟩ := (hnode q).1
      have hmid : polygonAngle N z + w * (2 * Real.pi) ≥ lo q := by
        rw [polygonAngle_add_turns] at hlt ⊢
        rw [← hα] at hlt ⊢
        refine (Diagram.polygonAngle_strictMono N).monotone ?_
        have h2 : (zα : ℝ) < ((z + 1 + w * ((N : ℤ) + 1) : ℤ) : ℝ) :=
          (Diagram.polygonAngle_strictMono N).lt_iff_lt.1 hlt
        have h3 : zα < z + 1 + w * ((N : ℤ) + 1) := by exact_mod_cast h2
        exact_mod_cast (by omega : zα ≤ z + w * ((N : ℤ) + 1))
      exact ⟨hjq, w, by linarith [hθ.1], by linarith⟩
    · exfalso
      have hstep : polygonAngle N (z + 1 : ℤ) = polygonAngle N z + step N := by
        simp only [polygonAngle, step]; push_cast; ring
      have hs := Picture.step_pos N
      have h := ((hwin q (-step N) (by rw [abs_neg, abs_of_pos hs]; linarith)).1).1
        (by
          rw [show lo q + -step N = polygonAngle N z + w * (2 * Real.pi) by linarith, ← hjq]
          exact (onArcs_add_turns I lo hi j _ w).1.2 h0)
      linarith
  · -- the point is far from the circle, and the edges at it are short
    have hne : ¬ NearEnd I lo hi ρ' i s := by
      rintro ⟨q, hq, w, hw⟩
      have hd : Picture.IsDoubleParam (shadowCurves fun l => L e l) i (s + w * (2 * Real.pi)) :=
        ⟨j, t + (0 : ℤ) * (2 * Real.pi), hst.add_periods (T e).gen w 0⟩
      obtain ⟨f1, f2⟩ := hfree e i _ hd q hq
      have hδ : ρ' ≤ δw / 2 := (hρ'le 0).trans ((hρe 0).trans k2)
      rcases hw with hw | hw <;> linarith
    have hY : shadowCurves (fun l => L e l) i s = D e i s := by rw [hshadow e]
    have hout' : r < dist (D e i s) c := not_le.1 fun h => hout ((hA.pair.closed_iff e i s).1 h)
    have hd := (hfar (e, i) s hne).trans' (hd'le (e, i))
    rw [abs_of_pos (by linarith)] at hd
    have hρs : |s - s| ≤ ρ e := by simpa using (hρ0 e).le
    have h1 := ((T e).fine i).secant s s θ hρs (hθ.trans (T e).step_le)
    rw [(T e).shadow_eq_of_double hst] at h1
    have h2 : ‖(θ - s) • deriv (shadowCurves (fun l => L e l) i) s‖ ≤ |M e| * step N := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm |M e|]
      exact mul_le_mul hθ (((T e).bounds.speed i s).2.trans (le_abs_self _)) (norm_nonneg _)
        (Picture.step_pos N).le
    have h3 := norm_le_insert' (polygonShadows (v e) i θ - shadowCurves (fun l => L e l) i s)
      ((θ - s) • deriv (shadowCurves (fun l => L e l) i) s)
    have h4 := mul_le_mul_of_nonneg_left hθ (T e).eps_pos.le
    simp only [dist_eq_norm, hY] at *
    linarith [hNM e, hNd e]

end FloerLinks.MoveStep

end
