/-
The twist of a collar with connectors inside it.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Collar
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Connectors

/-!
# Pulling connectors into a collar

A homeomorphism of the plane pushes a small disc out to the disc of a collar and the connectors
into the segments that cross the collar, along which it moves points outwards.

## Main results

* `FloerLinks.MovePlacement.exists_collarTwist`: the homeomorphism.
* `FloerLinks.MovePlacement.IsConnectors.norm_strictMonoOn`,
  `FloerLinks.MovePlacement.IsCollar.dot_nonneg`: radii grow along connectors and in a collar.
-/

noncomputable section

open Real Set GlFoam FoamCat

namespace FloerLinks.MovePlacement

variable {D : DrawnDiagram} {c : ℝ × ℝ} {r R R₂ : ℝ} {a : ℕ} {L : Fin a → ℕ}
  {g : Fin a → ℕ → Fin D.numEdges} {h : IsArcIndex D (roundDisc c R) L g}
  {α : Fin a × Bool → ℝ → ℝ} {n K : ℕ} {φ ψ : ℕ → ℝ} {v : ℕ → ℕ → ℝ × ℝ} {ρ : ℕ → ℝ}
  {β : ℕ → ℝ → ℝ}

/-- The radius grows outwards along a segment of a connector. -/
theorem IsConnectors.norm_strictMonoOn (hc : IsConnectors c r R n φ ψ K v ρ β) (hr : 0 < r)
    {i s : ℕ} (hi : i ≤ n) (hs : s < K) :
    StrictMonoOn (fun τ : ℝ => ‖planeVector c (AffineMap.lineMap (v i (s + 1)) (v i s) τ)‖)
      (Icc 0 1) := by
  have hlt : ρ (s + 1) < ρ s := hc.radius_lt s hs
  have hnorm : ∀ p ≤ K, 0 < ρ p := fun p hp => hr.trans_le (hc.radius_bounds hp).1
  refine ((continuous_planeVector c).norm.comp
    AffineMap.lineMap_continuous).continuousOn.strictMonoOn_of_injOn_Icc zero_le_one ?_ ?_
  · simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
      hc.norm_vertex i s hs.le, hc.norm_vertex i (s + 1) hs]
    exact hlt.le
  · intro τ hτ τ' hτ' e
    simp only at e
    have key : ∀ τ ∈ Icc (0 : ℝ) 1, AffineMap.lineMap (v i (s + 1)) (v i s) τ =
        polarPoint c ‖planeVector c (AffineMap.lineMap (v i (s + 1)) (v i s) τ)‖
          (β i ‖planeVector c (AffineMap.lineMap (v i (s + 1)) (v i s) τ)‖) := by
      intro τ hτ
      obtain ⟨σ, hσ, e⟩ := (hc.mem_segment_iff i hi s hs _).1
        (segment_eq_image_lineMap ℝ (v i (s + 1)) (v i s) ▸ mem_image_of_mem _ hτ)
      rw [e, norm_planeVector_polarPoint c ((hnorm _ hs).le.trans hσ.1)]
    refine AffineMap.lineMap_injective ℝ ?_ ((key τ hτ).trans ((e ▸ key τ' hτ').symm))
    intro hv
    have := congrArg (fun x => ‖planeVector c x‖) hv
    simp only [hc.norm_vertex i s hs.le, hc.norm_vertex i (s + 1) hs] at this
    exact hlt.ne this

/-- Every radius between the two circles is that of a point of a connector. -/
theorem IsConnectors.exists_mem (hc : IsConnectors c r R n φ ψ K v ρ β) {i : ℕ} (hi : i ≤ n)
    {σ : ℝ} (hσ : σ ∈ Icc r R) :
    ∃ s < K, polarPoint c σ (β i σ) ∈ segment ℝ (v i (s + 1)) (v i s) := by
  classical
  have hex : ∃ t, ρ (t + 1) ≤ σ :=
    ⟨K - 1, by rw [Nat.sub_add_cancel (show 1 ≤ K from hc.pos), hc.radius_last]; exact hσ.1⟩
  have hlt : Nat.find hex < K := lt_of_le_of_lt (Nat.find_min' hex (by
    rw [Nat.sub_add_cancel (show 1 ≤ K from hc.pos), hc.radius_last]; exact hσ.1)) (Nat.sub_lt hc.pos one_pos)
  refine ⟨_, hlt, (hc.mem_segment_iff i hi _ hlt _).2 ⟨σ, ⟨Nat.find_spec hex, ?_⟩, rfl⟩⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · rw [h0, hc.radius_zero]
    exact hσ.2
  · have := Nat.find_min hex (Nat.sub_lt h0 one_pos)
    rw [Nat.sub_add_cancel (show 1 ≤ Nat.find hex from h0)] at this
    exact (not_le.1 this).le

theorem IsCollar.norm_rimPoint (hcol : IsCollar D c R R₂ h α) (hR : 0 < R) (x : Fin a × Bool) :
    ‖planeVector c (h.rimPoint x)‖ = R := by
  rw [hcol.rimPoint_eq, norm_planeVector_polarPoint c hR.le]

/-- The segments in a collar leave the circle away from the centre. -/
theorem IsCollar.dot_nonneg (hcol : IsCollar D c R R₂ h α) (hR : 0 < R) (x : Fin a × Bool) :
    0 ≤ dot2 (h.rimPoint x - c) (h.farEnd x - h.rimPoint x) := by
  by_contra hneg
  push Not at hneg
  have hP : ‖planeVector c (h.rimPoint x)‖ = R := by
    rw [hcol.rimPoint_eq, norm_planeVector_polarPoint c hR.le]
  have hPQ : h.rimPoint x ≠ h.farEnd x := fun e =>
    h.farEnd_notMem x (e ▸ h.rimPoint_mem x)
  set d := dot2 (h.rimPoint x - c) (h.farEnd x - h.rimPoint x) with hd
  have hA := dot2_pos hPQ
  set A := dot2 (h.farEnd x - h.rimPoint x) (h.farEnd x - h.rimPoint x)
  set s := min 1 (-d / A) with hs
  have hs0 : 0 < s := lt_min one_pos (div_pos (neg_pos.2 hneg) hA)
  have hsA : s * A ≤ -d := (le_div_iff₀ hA).1 (min_le_right _ _)
  have hlt : ‖planeVector c (AffineMap.lineMap (h.rimPoint x) (h.farEnd x) s)‖ < R := by
    refine (pow_lt_pow_iff_left₀ (norm_nonneg _) hR.le two_ne_zero).1 ?_
    rw [dot2_lineMap, dot2_self, hP]
    have h1 := mul_le_mul_of_nonneg_left hsA hs0.le
    have h2 := mul_neg_of_pos_of_neg hs0 hneg
    show R ^ 2 + 2 * s * d + s ^ 2 * A < R ^ 2
    linarith
  obtain ⟨σ, hσ, e⟩ := (hcol.mem_iff x _).1
    ⟨segment_eq_image_lineMap ℝ (h.rimPoint x) (h.farEnd x) ▸
      mem_image_of_mem _ ⟨hs0.le, min_le_left _ _⟩, hlt.le.trans hcol.lt.le⟩
  rw [e, norm_planeVector_polarPoint c (hR.le.trans hσ.1)] at hlt
  exact hσ.1.not_gt hlt

/-- **The twist of a collar.** -/
theorem exists_collarTwist (hr : 0 < r) (hrR : r < R) (hRR₂ : R < R₂)
    {f : Fin n → Fin a × Bool} {b : ℕ → ℝ → ℝ} (hbc : ∀ i, Continuous (b i))
    (hb : ∀ σ, IsKnots n fun i => b i σ)
    (hbα : ∀ i : Fin n, ∀ σ ∈ Icc R R₂, polarPoint c σ (b i σ) = polarPoint c σ (α (f i) σ))
    (hc : IsConnectors c r R n (fun i => b i R) ψ K v ρ β) :
    ∃ (T : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (st : ℝ → ℝ), Continuous st ∧ StrictMono st ∧ st r = R ∧
      (∀ σ, R₂ ≤ σ → st σ = σ) ∧ (∀ x, R₂ ≤ ‖planeVector c x‖ → T x = x) ∧
      T '' roundDisc c r = roundDisc c R ∧
      (∀ i : Fin n, ∀ s < K, ∀ x ∈ segment ℝ (v i (s + 1)) (v i s),
        T x = polarPoint c (st ‖planeVector c x‖) (α (f i) (st ‖planeVector c x‖))) ∧
      ∀ i : Fin n, ∀ σ ∈ Icc R R₂,
        T (polarPoint c σ (α (f i) σ)) = polarPoint c (st σ) (α (f i) (st σ)) := by
  classical
  have hrR₂ : r < R₂ := hrR.trans hRR₂
  have hR : 0 < R := hr.trans hrR
  set B : ℕ → ℝ → ℝ := fun i σ => if i ≤ n then β i σ + b i (max R σ) - b i R else b i σ with hB
  have hBin : ∀ i ≤ n, ∀ σ ≤ R, B i σ = β i σ := fun i hi σ hσ => by
    simp only [hB, if_pos hi, max_eq_left hσ]
    ring
  have hBout : ∀ i, ∀ σ, R ≤ σ → B i σ = b i σ := fun i σ hσ => by
    simp only [hB]
    split_ifs with hi
    · rw [max_eq_right hσ, hc.angle_outside i hi σ hσ]
      ring
    · rfl
  have hBc : ∀ i, Continuous (B i) := fun i => by
    have := hc.continuous_angle i
    have := hbc i
    simp only [hB]
    split_ifs <;> fun_prop
  have hBk : ∀ σ ∈ Icc r R₂, IsKnots n fun i => B i σ := by
    intro σ _
    rcases le_total σ R with hσ | hσ
    · obtain ⟨h0, hk, hl⟩ := hc.knots σ
      exact ⟨h0, fun i hi => by simpa only [hBin _ hi.le σ hσ, hBin _ hi σ hσ] using hk i hi,
        by simpa only [hBin _ le_rfl σ hσ, hBin _ (Nat.zero_le n) σ hσ] using hl⟩
    · simp only [hBout _ σ hσ]
      exact hb σ
  obtain ⟨T, hTfix, hTdisc, hT⟩ := exists_twist c hr hR hrR₂ hRR₂ hBc hbc hBk
    (fun σ _ => hb σ) fun i => (hBout i R₂ hRR₂.le).symm
  have hspec := stretch_spec hr hR hrR₂ hRR₂
  have hinj : Function.Injective (stretch r R R₂) :=
    Function.LeftInverse.injective (g := stretch R r R₂) fun σ => (hspec σ).2.2.2.2.1
  have hstr : stretch r R R₂ r = R := by
    rw [stretch, if_pos le_rfl]
    field_simp
  have hmono : StrictMono (stretch r R R₂) := by
    refine ((continuous_stretch hr hrR₂ R).strictMono_of_inj hinj).resolve_right fun hanti => ?_
    have := hanti hrR₂
    rw [(hspec R₂).2.2.2.1 le_rfl, hstr] at this
    linarith
  have hrange : ∀ σ ∈ Icc r R₂, stretch r R R₂ σ ∈ Icc R R₂ := fun σ hσ =>
    ⟨(hspec σ).2.1 hσ.1, (hspec σ).2.2.1 hσ.2⟩
  refine ⟨T, stretch r R R₂, continuous_stretch hr hrR₂ R, hmono, hstr,
    fun σ hσ => (hspec σ).2.2.2.1 hσ, hTfix, hTdisc, fun i s hs x hx => ?_, fun i σ hσ => ?_⟩
  · obtain ⟨σ, hσ, rfl⟩ := (hc.mem_segment_iff i i.isLt.le s hs x).1 hx
    have hσr : σ ∈ Icc r R :=
      ⟨(hc.radius_bounds hs).1.trans hσ.1, hσ.2.trans (hc.radius_bounds hs.le).2⟩
    rw [norm_planeVector_polarPoint c (hr.le.trans hσr.1), ← hBin i i.isLt.le σ hσr.2,
      hT σ ⟨hσr.1, hσr.2.trans hRR₂.le⟩ i i.isLt,
      hbα i _ (hrange σ ⟨hσr.1, hσr.2.trans hRR₂.le⟩)]
  · rw [← hbα i σ hσ, ← hBout i σ hσ.1, hT σ ⟨hrR.le.trans hσ.1, hσ.2⟩ i i.isLt,
      hbα i _ (hrange σ ⟨hrR.le.trans hσ.1, hσ.2⟩)]

end FloerLinks.MovePlacement

end
