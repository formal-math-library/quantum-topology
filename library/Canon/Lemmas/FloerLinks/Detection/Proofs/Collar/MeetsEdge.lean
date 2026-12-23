/-
Every component of a parallel sheet meets the edge.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.EdgeSutures
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.Flows
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Base.EdgeTopology
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Band

/-!
# A parallel sheet meets the edge

The vertical flow keeps the ledge, so the parallel sheet is the lift of the points of the edge
where the ledge is not negative.  If every component of the edge has a suture, each of these points
is joined among them to a point where the ledge is zero, so its lift is joined on the sheet to the
rim.

## Main results

* `FloerLinks.Detection.Collar.IsVertical.dist_eq`
* `FloerLinks.Detection.Collar.meetsEdge`
-/

noncomputable section

open Set Function Filter Topology Canon.Sutured
open scoped Manifold ContDiff

namespace FloerLinks.Detection.Collar

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {Φ : ℝ → N → N} {ρ a η : ℝ}

/-- The vertical flow keeps the ledge. -/
theorem IsVertical.ledge_part (h : IsVertical P Φ ρ) (ha : a ^ 2 = 1) {x : N} {τ : ℝ}
    (h1 : |P.height x| < ρ) (h2 : |P.height x + τ| < ρ) :
    ledge (part P a (Φ τ x)) = ledge (part P a x) := by
  have habs : ∀ y, |part P a y| = |P.sign y| := fun y => by
    rw [part, abs_mul, show |a| = 1 by rcases sq_eq_one_iff.1 ha with rfl | rfl <;> simp, one_mul]
  rcases le_or_gt |P.sign x| 1 with hs | hs
  · rw [part, part, h.sign x τ h1 h2 hs]
  · have hrange : ∀ r ∈ Icc (0 : ℝ) 1, |P.height x + r * τ| < ρ := fun r hr => by
      rw [abs_lt] at h1 h2 ⊢
      rcases le_total 0 τ with hτ | hτ
      · have := mul_le_of_le_one_left hτ hr.2
        have := mul_nonneg hr.1 hτ
        constructor <;> linarith
      · have := mul_nonpos_of_nonneg_of_nonpos hr.1 hτ
        have : τ ≤ r * τ := by nlinarith [hr.2]
        constructor <;> linarith
    have hbig : ∀ r ∈ Icc (0 : ℝ) 1, 1 < |part P a (Φ (r * τ) x)| := fun r hr => by
      by_contra hle
      rw [not_lt, habs] at hle
      have hback : Φ (-(r * τ)) (Φ (r * τ) x) = x := by rw [← h.add, neg_add_cancel, h.zero]
      have hh := h.height x (r * τ) h1 (hrange r hr)
      have h3 := h.sign (Φ (r * τ) x) (-(r * τ)) (hh ▸ hrange r hr)
        (by rw [hh, add_neg_cancel_right]; exact h1) hle
      rw [hback] at h3
      rw [← h3] at hle
      linarith
    let f : ℝ → ℝ := fun r => part P a (Φ (r * τ) x)
    have hf : Continuous f := contMDiff_part.continuous.comp
      (h.continuous.comp ((continuous_id.mul continuous_const).prodMk continuous_const))
    have hf0 : f 0 = part P a x := by simp [f, h.zero]
    have hf1 : f 1 = part P a (Φ τ x) := by simp [f]
    have hcross : ¬(0 : ℝ) ∈ uIcc (f 0) (f 1) := fun h0 => by
      obtain ⟨r, hr, hr0⟩ := intermediate_value_uIcc hf.continuousOn h0
      rw [uIcc_of_le zero_le_one] at hr
      have := hbig r hr
      rw [show part P a (Φ (r * τ) x) = 0 from hr0, abs_zero] at this
      linarith
    rw [← hf0, ← hf1]
    have hb0 := hbig 0 (left_mem_Icc.2 zero_le_one)
    have hb1 := hbig 1 (right_mem_Icc.2 zero_le_one)
    change 1 < |f 0| at hb0
    change 1 < |f 1| at hb1
    rcases le_or_gt 0 (f 0) with p0 | p0 <;> rcases le_or_gt 0 (f 1) with p1 | p1
    · rw [ledge_of_nonneg p0, ledge_of_nonneg p1]
    · exact absurd (mem_uIcc.2 (Or.inr ⟨p1.le, p0⟩)) hcross
    · exact absurd (mem_uIcc.2 (Or.inl ⟨p0.le, p1⟩)) hcross
    · rw [abs_of_neg p0] at hb0
      rw [abs_of_neg p1] at hb1
      rw [ledge_of_le (by linarith : f 0 ≤ -1), ledge_of_le (by linarith : f 1 ≤ -1)]

/-- Along the vertical flow the distance to the sheet grows with the height. -/
theorem IsVertical.dist_eq (h : IsVertical P Φ ρ) (ha : a ^ 2 = 1) {x : N} {τ : ℝ}
    (h1 : |P.height x| < ρ) (h2 : |P.height x + τ| < ρ) :
    dist P a η (Φ τ x) = dist P a η x + τ / η := by
  rw [dist, dist, h.height x τ h1 h2, h.ledge_part ha h1 h2]
  ring

variable [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- **Every component of a parallel sheet meets the edge.** -/
theorem meetsEdge (h : IsVertical P Φ ρ) (ha : a ^ 2 = 1) (hη : 0 < η) (hηρ : η < ρ)
    (hE : P.HasEdgeSutures) : P.MeetsEdge (collarSheet P a η) := by
  intro x hx
  have hd0 : dist P a η x = 0 := (turn_eq_one_iff ha).1 hx.2
  have hxh : P.height x = η * ledge (part P a x) := by
    rw [dist, sub_eq_zero, div_eq_iff hη.ne'] at hd0
    linarith
  have hsmall : ∀ y, |η * ledge (part P a y)| < ρ := fun y => by
    rw [abs_mul, abs_of_pos hη]
    nlinarith [abs_ledge_le (part P a y), abs_nonneg (ledge (part P a y))]
  have hxρ : |P.height x| < ρ := hxh ▸ hsmall x
  have hxb : |P.height x + -P.height x| < ρ := by simpa using h.pos
  set p := Φ (-P.height x) x
  have hp0 : P.height p = 0 := by rw [h.height x _ hxρ hxb, add_neg_cancel]
  have hpl : ledge (part P a p) = ledge (part P a x) := h.ledge_part ha hxρ hxb
  have hp2 : -1 / 2 ≤ part P a p := by
    by_contra hlt
    rw [not_le] at hlt
    have hxnn : 0 ≤ P.height x := hx.1
    rw [hxh, ← hpl] at hxnn
    have h1 : ledge (part P a p) ≤ 0 := ledge_neg_half ▸ monotone_ledge hlt.le
    have h2 := ledge_eq_zero_iff.1 (le_antisymm h1 (nonneg_of_mul_nonneg_right hxnn hη))
    linarith
  -- a point of the edge where the part function is `-1`
  obtain ⟨z, hz, hzs⟩ := hE p hp0
  obtain ⟨ℰ, hℰs, hℰ0⟩ := P.exists_band
  have ha1 : -a ∈ Icc (-1 : ℝ) 1 := by
    rcases sq_eq_one_iff.1 ha with rfl | rfl <;> norm_num
  let q : N := ℰ (⟨z, hzs⟩, ⟨-a, ha1⟩)
  have hq : part P a q = -1 := by
    show a * P.sign (ℰ (⟨z, hzs⟩, ⟨-a, ha1⟩) : N) = -1
    rw [hℰs]
    linarith [show a * a = 1 by rw [← sq]; exact ha]
  have := (Piece.hasPlaneCharts_edge P).locallyPathConnectedSpace
  have hpz : JoinedIn P.edge p z := by
    have hz' : z ∈ P.edge := hzs.1
    rw [connectedComponentIn_eq_image (show p ∈ P.edge from hp0)] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [← pathComponent_eq_connectedComponent] at hw
    exact (joinedIn_iff_joined (show p ∈ P.edge from hp0) hz').2 hw
  have hzq : JoinedIn P.edge z q := by
    have hle : (-1 : ℝ) ≤ 1 := by norm_num
    refine JoinedIn.ofLine (f := fun t => (ℰ (⟨z, hzs⟩, projIcc (-1) 1 hle (t * -a)) : N))
      (continuous_subtype_val.comp (ℰ.continuous.comp (continuous_const.prodMk
        (continuous_projIcc.comp (continuous_id.mul continuous_const))))).continuousOn ?_ ?_ ?_
    · simp only [zero_mul]
      rw [projIcc_of_mem _ (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num)]
      exact hℰ0 ⟨z, hzs⟩
    · simp only [one_mul]
      rw [projIcc_of_mem _ ha1]
    · rintro _ ⟨t, -, rfl⟩
      exact (ℰ _).2.1
  obtain ⟨γ, hγ⟩ := hpz.trans hzq
  -- the first time at which the ledge is zero
  set T : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | part P a (γ.extend t) ≤ -1 / 2}
  have hTc : IsClosed T := isClosed_Icc.inter
    (isClosed_le (contMDiff_part.continuous.comp γ.continuous_extend) continuous_const)
  have hT1 : (1 : ℝ) ∈ T := ⟨right_mem_Icc.2 zero_le_one, by
    show part P a (γ.extend 1) ≤ _
    rw [γ.extend_one, hq]
    norm_num⟩
  have hTb : BddBelow T := ⟨0, fun t ht => ht.1.1⟩
  set s₀ := sInf T
  obtain ⟨hs₀, hs₀le⟩ : s₀ ∈ T := hTc.csInf_mem ⟨1, hT1⟩ hTb
  have hbefore : ∀ t ∈ Icc (0 : ℝ) s₀, -1 / 2 ≤ part P a (γ.extend t) := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · rcases eq_or_lt_of_le hs₀.1 with h0 | h0
      · rw [← h0, γ.extend_zero]
        exact hp2
      · by_contra hneg
        rw [not_le] at hneg
        obtain ⟨t', ht', hv⟩ := intermediate_value_Icc' h0.le
          (contMDiff_part.continuous.comp γ.continuous_extend).continuousOn
          (show (-1 / 2 : ℝ) ∈ Icc (part P a (γ.extend s₀)) (part P a (γ.extend 0)) from
            ⟨hneg.le, by rw [γ.extend_zero]; exact hp2⟩)
        change part P a (γ.extend t') = -1 / 2 at hv
        have : s₀ ≤ t' := csInf_le hTb ⟨⟨ht'.1, ht'.2.trans hs₀.2⟩, hv.le⟩
        rw [le_antisymm ht'.2 this] at hv
        linarith
    · exact le_of_lt (not_le.1 fun hle => hlt.not_ge
        (csInf_le hTb ⟨⟨ht.1, hlt.le.trans hs₀.2⟩, hle⟩))
  have hend : part P a (γ.extend s₀) = -1 / 2 :=
    le_antisymm hs₀le (hbefore s₀ (right_mem_Icc.2 hs₀.1))
  -- the lift of the path
  let lift : ℝ → N := fun t => Φ (η * ledge (part P a (γ.extend t))) (γ.extend t)
  have hlift : Continuous lift := h.continuous.comp ((continuous_const.mul
    (contDiff_ledge.continuous.comp (contMDiff_part.continuous.comp γ.continuous_extend))).prodMk
      γ.continuous_extend)
  have hedge : ∀ t, P.height (γ.extend t) = 0 := fun t => by
    rw [Path.extend]
    exact hγ _
  have hheight : ∀ t, P.height (lift t) = η * ledge (part P a (γ.extend t)) := fun t => by
    have := h.height (γ.extend t) (η * ledge (part P a (γ.extend t)))
      (by rw [hedge, abs_zero]; exact h.pos) (by rw [hedge, zero_add]; exact hsmall _)
    rwa [hedge, zero_add] at this
  have hsheet : ∀ t ∈ Icc (0 : ℝ) s₀, lift t ∈ P.sheet (collarSheet P a η) := fun t ht => by
    refine ⟨?_, (turn_eq_one_iff ha).2 ?_⟩
    · rw [hheight]
      exact mul_nonneg hη.le (ledge_neg_half ▸ monotone_ledge (hbefore t ht))
    · rw [h.dist_eq ha (by rw [hedge, abs_zero]; exact h.pos)
        (by rw [hedge, zero_add]; exact hsmall _), dist, hedge]
      field_simp
      ring
  have hstart : lift 0 = x := by
    show Φ (η * ledge (part P a (γ.extend 0))) (γ.extend 0) = x
    rw [γ.extend_zero, hpl, ← hxh, ← h.add, add_neg_cancel, h.zero]
  refine ⟨lift s₀, ?_, ?_⟩
  · have hsub := (isPreconnected_Icc.image lift hlift.continuousOn).subset_connectedComponentIn
      ⟨0, left_mem_Icc.2 hs₀.1, hstart⟩ (fun _ ⟨t, ht, e⟩ => e ▸ hsheet t ht)
    exact hsub ⟨s₀, right_mem_Icc.2 hs₀.1, rfl⟩
  · show P.height (lift s₀) = 0
    rw [hheight, hend, ledge_neg_half, mul_zero]

end FloerLinks.Detection.Collar

end
