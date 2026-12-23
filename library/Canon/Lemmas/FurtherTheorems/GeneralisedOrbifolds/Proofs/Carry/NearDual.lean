/-
Compact sets in a triangulated bordism are moved near the dual graph.
-/
import Canon.Lemmas.Bordism.MorseExistence
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.Compression
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.OffEdges

/-!
# Compact sets moved near the dual graph of a triangulation

The dual graph of a triangulation of a three-manifold consists of the points at which three
barycentric coordinates are the greatest.  A compact set in a bordism that misses the edges, and
meets the boundary at barycentres of triangles only, is carried into any neighbourhood of the dual
graph by an equivalence of the bordism with itself.

## Main results

* `BordismB.exists_boundary_function`: a function that vanishes at the boundary to first order.
* `FurtherTheorems.GeneralisedOrbifolds.exists_isBordismEquiv_near_dual`: the motion.
-/

open BordismB DefectTQFT EulerVect Set
open scoped ContDiff Manifold

noncomputable section

namespace BordismB

variable {m : ℕ} {X Y : ClosedOrientedManifold m} (W : BordismB X Y)

/-- **A function that vanishes at the boundary** to first order, and nowhere else: it is small near
the ends of the collars. -/
theorem exists_boundary_function : ∃ h : W.carrier → ℝ,
    ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ h ∧ (∀ x, 0 ≤ h x) ∧
    (∀ x, h x = 0 ↔ (𝓡∂ (m + 1)).IsBoundaryPoint x) ∧
    (∀ x, h x = 0 → mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) h x ≠ 0) ∧
    (∀ p : EuclideanHalfSpace 1 × X.carrier, p.1.1 0 ≤ 1 / 8 → h (W.inCollar p) ≤ p.1.1 0) ∧
    ∀ p : EuclideanHalfSpace 1 × Y.carrier, p.1.1 0 ≤ 1 / 8 → h (W.outCollar p) ≤ p.1.1 0 := by
  have hi : ∀ p : EuclideanHalfSpace 1 × X.carrier, p.1.1 0 ≤ 1 / 8 →
      W.collarHeight (W.inCollar p) = p.1.1 0 := fun p hp => by
    rw [W.collarHeight_inCollar, collarHeightProfile_of_le hp]
  have ho : ∀ p : EuclideanHalfSpace 1 × Y.carrier, p.1.1 0 ≤ 1 / 8 →
      W.collarHeight (W.outCollar p) = 1 - p.1.1 0 := fun p hp => by
    rw [W.collarHeight_outCollar, collarHeightProfile_of_le hp]
  -- off the collars the height is between `1 / 8` and `7 / 8`
  have hoff : ∀ x, x ∉ W.collarNhd (1 / 8) → W.collarHeight x ∈ Icc (1 / 8 : ℝ) (1 - 1 / 8) :=
    fun x hx => W.collarHeight_mem_Icc_of_notMem_collarNhd (by norm_num) hx
  have h01 : ∀ x, W.collarHeight x ∈ Icc (0 : ℝ) 1 := fun x => by
    by_cases hx : x ∈ W.collarNhd (1 / 8)
    · rcases hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · rw [hi p (le_of_lt hp)]
        exact ⟨p.1.2, (le_of_lt hp).trans (by norm_num)⟩
      · rw [ho p (le_of_lt hp)]
        exact ⟨by linarith [show p.1.1 0 < 1 / 8 from hp],
          by linarith [show 0 ≤ p.1.1 0 from p.1.2]⟩
    · exact ⟨by linarith [(hoff x hx).1], by linarith [(hoff x hx).2]⟩
  have hz : ∀ x, W.collarHeight x * (1 - W.collarHeight x) = 0 →
      (𝓡∂ (m + 1)).IsBoundaryPoint x := fun x hx => by
    by_cases hn : x ∈ W.collarNhd (1 / 8)
    · refine W.boundary_eq.superset ?_
      rcases hn with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · rw [hi p (le_of_lt hp)] at hx
        exact Or.inl ⟨p, (mul_eq_zero.1 hx).resolve_right
          (by linarith [show p.1.1 0 < 1 / 8 from hp]), rfl⟩
      · rw [ho p (le_of_lt hp), sub_sub_cancel] at hx
        exact Or.inr ⟨p, (mul_eq_zero.1 hx).resolve_left
          (by linarith [show p.1.1 0 < 1 / 8 from hp]), rfl⟩
    · rcases mul_eq_zero.1 hx with h | h <;> linarith [(hoff x hn).1, (hoff x hn).2]
  refine ⟨fun x => W.collarHeight x * (1 - W.collarHeight x),
    W.contMDiff_collarHeight.mul (contMDiff_const.sub W.contMDiff_collarHeight),
    fun x => mul_nonneg (h01 x).1 (sub_nonneg.2 (h01 x).2), fun x => ⟨hz x, fun hx => ?_⟩,
    fun x hx h => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rcases W.boundary_eq.subset hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · have hp' : p.1.1 0 = 0 := hp
      simp [hi p (by rw [hp']; norm_num), hp']
    · have hp' : p.1.1 0 = 0 := hp
      simp [ho p (by rw [hp']; norm_num), hp']
  · have hH := (W.contMDiff_collarHeight x).mdifferentiableAt (by simp)
    have hφ : HasDerivAt (fun r : ℝ => r * (1 - r)) (1 - 2 * W.collarHeight x)
        (W.collarHeight x) :=
      ((hasDerivAt_id _).mul ((hasDerivAt_const _ (1 : ℝ)).sub (hasDerivAt_id _))).congr_deriv
        (by simp; ring)
    have hd := hφ.hasFDerivAt.hasMFDerivAt.comp x hH.hasMFDerivAt
    refine not_isCriticalPoint_of_mem_collarNhd W (f := W.collarHeight) (a := 0) (b := 1)
      (fun p hp => by rw [hi p (le_of_lt hp), zero_add]) (fun p hp => ho p (le_of_lt hp))
      (W.boundary_subset_collarNhd (by norm_num : (0 : ℝ) < 1 / 8) (hz x hx)) ⟨hH, ?_⟩
    have hne : 1 - 2 * W.collarHeight x ≠ 0 := fun h' => by
      rcases mul_eq_zero.1 hx with h'' | h'' <;> linarith
    refine ContinuousLinearMap.ext fun v => ?_
    let A : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
      mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) W.collarHeight x
    have h1 : A v * (1 - 2 * W.collarHeight x) = 0 :=
      congrArg (fun B : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ => B v) (hd.mfderiv.symm.trans h)
    exact (mul_eq_zero.1 h1).resolve_right hne
  · show W.collarHeight _ * (1 - W.collarHeight _) ≤ _
    rw [hi p hp]
    nlinarith [show 0 ≤ p.1.1 0 from p.1.2]
  · show W.collarHeight _ * (1 - W.collarHeight _) ≤ _
    rw [ho p hp]
    nlinarith [show 0 ≤ p.1.1 0 from p.1.2]

end BordismB

namespace FurtherTheorems.GeneralisedOrbifolds

section Third

variable {M : Type} [TopologicalSpace M] (T : TriangulationB M)

/-- The third greatest barycentric coordinate, from a set of three vertices. -/
private def third (s₀ : {s : Finset (Fin T.numVertices) // s.card = 3}) (x : M) : ℝ :=
  Finset.univ.sup' ⟨s₀, Finset.mem_univ _⟩
    fun s : {s : Finset (Fin T.numVertices) // s.card = 3} =>
      s.1.inf' (Finset.card_pos.1 (by rw [s.2]; norm_num)) (coordinates T x)

variable {T} (s₀ : {s : Finset (Fin T.numVertices) // s.card = 3})

private theorem continuous_third : Continuous (third T s₀) :=
  Continuous.finset_sup'_apply _ fun _ _ => Continuous.finset_inf'_apply _ fun v _ =>
    (continuous_apply v).comp (EulerVect.continuous_coords (T := T))

private theorem exists_third (x : M) : ∃ s : Finset (Fin T.numVertices), s.card = 3 ∧
    (∃ v ∈ s, coordinates T x v = third T s₀ x) ∧ ∀ v ∈ s, third T s₀ x ≤ coordinates T x v := by
  obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_sup' ⟨s₀, Finset.mem_univ _⟩
    fun s : {s : Finset (Fin T.numVertices) // s.card = 3} =>
      s.1.inf' (Finset.card_pos.1 (by rw [s.2]; norm_num)) (coordinates T x)
  obtain ⟨v, hv, hvs⟩ := Finset.exists_mem_eq_inf' (Finset.card_pos.1 (by rw [s.2]; norm_num))
    (coordinates T x)
  exact ⟨s.1, s.2, ⟨v, hv, (hs.trans hvs).symm⟩, fun w hw => hs.le.trans (Finset.inf'_le _ hw)⟩

private theorem le_third {x : M} {c : ℝ} {s : Finset (Fin T.numVertices)} (hs : s.card = 3)
    (h : ∀ v ∈ s, c ≤ coordinates T x v) : c ≤ third T s₀ x :=
  (Finset.le_inf' _ _ h).trans (Finset.le_sup' (fun s : {s : Finset (Fin T.numVertices) //
    s.card = 3} => s.1.inf' (Finset.card_pos.1 (by rw [s.2]; norm_num)) (coordinates T x))
    (Finset.mem_univ ⟨s, hs⟩))

end Third

/-- **A compact set off the edges is pushed near the dual graph.**  It may meet the boundary at
barycentres of triangles only. -/
theorem exists_isBordismEquiv_near_dual {X Y : ClosedOrientedManifold 2} {W : BordismB X Y}
    {T : TriangulationB W.carrier} (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) {K O : Set W.carrier}
    (hK : IsCompact K) (h3 : ∀ x ∈ K, 3 ≤ (carrier T x).card)
    (hb : ∀ x ∈ K, (𝓡∂ (2 + 1)).IsBoundaryPoint x → ∃ s, x = triangleLine (T := T) s 0)
    (hO : IsOpen O) (hdual : ∀ (x : W.carrier) (s : Finset (Fin T.numVertices)), s.card = 3 →
      (∀ v ∈ s, ∀ w, coordinates T x w ≤ coordinates T x v) → x ∈ O) :
    ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier,
      CGP.IsBordismEquiv W W ψ ∧ ∀ x ∈ K, ψ x ∈ O := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl W, fun _ hx => hx.elim⟩
  obtain ⟨t₀, -, ht₀⟩ := Finset.exists_subset_card_eq (h3 x₀ hx₀)
  let s₀ : {s : Finset (Fin T.numVertices) // s.card = 3} := ⟨t₀, ht₀⟩
  have hn : (Finset.univ : Finset (Fin T.numVertices)).Nonempty :=
    (Finset.card_pos.1 (ht₀ ▸ by norm_num)).mono (Finset.subset_univ t₀)
  let q : W.carrier → ℝ := fun x => Finset.univ.sup' hn (coordinates T x)
  have hqm : ∀ x v, coordinates T x v ≤ q x := fun x v => Finset.le_sup' _ (Finset.mem_univ v)
  obtain ⟨h, hh, h0, hz, hreg, hi, ho⟩ := W.exists_boundary_function
  obtain ⟨ψ, hψ, ⟨η, hη, hid⟩, hψK⟩ := exists_compression hT (m := third T s₀) (q := q)
    (continuous_third s₀) (Continuous.finset_sup'_apply _ fun v _ =>
      (continuous_apply v).comp (EulerVect.continuous_coords (T := T)))
    (fun x => by
      obtain ⟨s, -, ⟨v, -, hv⟩, -⟩ := exists_third s₀ x
      exact ⟨v, hv⟩)
    (fun x => by
      obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup' hn (coordinates T x)
      exact ⟨v, hv.symm⟩) hqm hh h0 (fun x hx => (hz x).2 hx) hreg hK hO
    (fun x hx => by
      obtain ⟨s, hs, hs3⟩ := Finset.exists_subset_card_eq (h3 x hx)
      have hne : s.Nonempty := Finset.card_pos.1 (by rw [hs3]; norm_num)
      exact ((Finset.lt_inf'_iff hne).2 fun v hv => mem_carrier_iff_pos.1 (hs hv)).trans_le
        (le_third s₀ hs3 fun v hv => Finset.inf'_le (coordinates T x) hv))
    (fun x hx hx0 => by
      obtain ⟨s, hs⟩ := hb x hx ((hz x).1 hx0)
      have hv : ∀ v, coordinates T x v = if v ∈ s.1 then 1 / 3 else 0 := fun v => by
        rw [hs]
        exact congrFun (coords_triangleLine_zero s) v
      refine le_antisymm ?_ ((Finset.sup'_le hn _ fun v _ => ?_).trans
        (le_third s₀ s.2.2 (c := 1 / 3) fun v hv' => by rw [hv, if_pos hv']))
      · obtain ⟨r, -, ⟨v, -, hv⟩, -⟩ := exists_third s₀ x
        exact hv ▸ hqm x v
      · rw [hv]
        split_ifs <;> norm_num)
    (fun x hx => by
      obtain ⟨s, hs, -, hs'⟩ := exists_third s₀ x
      exact hdual x s hs fun v hv w => (hqm x w).trans (hx ▸ hs' v hv))
  refine ⟨ψ, ⟨hψ _, ⟨min η (1 / 8), lt_min hη (by norm_num), fun p hp => hid _ ?_⟩,
    ⟨min η (1 / 8), lt_min hη (by norm_num), fun p hp => hid _ ?_⟩⟩, hψK⟩
  · exact (hi p (hp.le.trans (min_le_right _ _))).trans_lt (hp.trans_le (min_le_left _ _))
  · exact (ho p (hp.le.trans (min_le_right _ _))).trans_lt (hp.trans_le (min_le_left _ _))

end FurtherTheorems.GeneralisedOrbifolds

end
