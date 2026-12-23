/-
Motions of the domain of maps near buildings.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.FramedGlue.Unknowns
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MarkedMotions
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.SmallParts
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.StarMap

/-!
# Motions near buildings

A motion of glued pieces is that of the first piece away from the others, and that of such a piece,
at its scale, near it.  If the whole motion is small, so are its parts.

## Main results

* `KnotContact.Gluing.IsNest.norm_part_le`: the parts are small.
* `KnotContact.Gluing.IsNest.map_glue_of_le`, `KnotContact.Gluing.IsNest.map_glue_of_mul_le`: the
  motion away from the other pieces and near them.
* `KnotContact.Gluing.starPiece_map_of_mul_le`: motions near a lower disc of a building.
* `KnotContact.Gluing.StarMap.exists_relDist_le`: curves near the glued maps.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsSetting relDist)

section Nest

variable {ι U Q : Type*} [Fintype ι] {U' Q' : ι → Type*} {P₀ : Piece U Q}
  {P : ∀ i, Piece (U' i) (Q' i)} {x lam : ι → ℝ} {r C δ ε : ℝ} {T : Target} {u : ℂ → Phase}
  {q : U ⊕ (Σ i, U' i) → ℝ} {i : ι}

namespace IsNest

omit [Fintype ι] in
/-- Near one of the other pieces the further ones are far away. -/
theorem two_mul_le_norm_sub (h : IsNest P₀ P x r C) {z : ℂ} (hz : ‖z - x i‖ ≤ r) {j : ι}
    (hj : j ≠ i) : 2 * r ≤ ‖z - x j‖ := by
  have h1 := h.apart j (x i) (h.mem i) fun h' => hj (h.injective (Complex.ofReal_injective h')).symm
  have h2 := _root_.norm_sub_le (z - x j : ℂ) (z - x i)
  rw [sub_sub_sub_cancel_left] at h2
  linarith

/-- The parts of a small motion are small. -/
theorem norm_part_le (h : IsNest P₀ P x r C) (hr : 0 < r)
    (hl : ∀ i, 0 < lam i ∧ 2 * (C * lam i) ≤ r) (hε : 0 ≤ ε)
    (hq : ∀ z, ‖(P₀.glue P x lam δ T u).motion.part z q‖ ≤ ε) :
    (∀ z, ‖P₀.motion.part z fun j => q (.inl j)‖ ≤ ε) ∧
      ∀ i z, ‖(P i).motion.part z fun j => lam i ^ δ * q (.inr ⟨i, j⟩)‖ ≤ ε := by
  have hfar {i : ι} {z : ℂ} (hz : r ≤ ‖z - x i‖) :
      (P i).motion.part ((z - x i) / lam i) = 0 := by
    refine h.part_eq_zero_top i _ ?_
    rw [norm_div, Complex.norm_of_nonneg (hl i).1.le, le_div_iff₀ (hl i).1]
    linarith [(hl i).2]
  have hq' (z : ℂ) : ‖(P₀.motion.part z fun j => q (.inl j)) + ∑ i, (P i).motion.part
      ((z - x i) / lam i) fun j => lam i ^ δ * q (.inr ⟨i, j⟩)‖ ≤ ε :=
    (congrArg norm (Motion.glue_part_apply z q).symm).trans_le (hq z)
  refine ⟨fun z => ?_, fun i z => ?_⟩
  · by_cases hz : ∃ i, ‖z - x i‖ ≤ r
    · obtain ⟨i, hi⟩ := hz
      simpa [h.part_eq_zero i z hi] using hε
    · push Not at hz
      have h1 := hq' z
      rwa [Finset.sum_eq_zero fun i _ => by rw [hfar (hz i).le]; rfl, add_zero] at h1
  · by_cases hz : C ≤ ‖z‖
    · simpa [h.part_eq_zero_top i z hz] using hε
    have h0 : (lam i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hl i).1.ne'
    have h1 := hq' (x i + lam i * z)
    have h2 : ‖(x i + lam i * z : ℂ) - x i‖ ≤ r := by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg (hl i).1.le]
      nlinarith [(hl i).1, (hl i).2, norm_nonneg z]
    rw [h.part_eq_zero i _ h2, Finset.sum_eq_single i (fun j _ hj => by
      rw [hfar (by linarith [h.two_mul_le_norm_sub h2 hj])]; rfl) (by simp), add_sub_cancel_left,
      mul_div_cancel_left₀ _ h0] at h1
    simpa using h1

/-- Away from the other pieces a motion is that of the first one. -/
theorem map_glue_of_le (h : IsNest P₀ P x r C) (hl : ∀ i, 0 < lam i)
    (hq : ∀ i z, ‖(P i).motion.part z fun j => lam i ^ δ * q (.inr ⟨i, j⟩)‖ ≤ 1 / 4) {z : ℂ}
    (hz : ∀ i, C * lam i ≤ ‖z - x i‖) : (P₀.glue P x lam δ T u).motion.map q z =
      P₀.motion.map (fun j => q (.inl j)) z := by
  refine congrArg (P₀.motion.map fun j => q (.inl j)) ?_
  refine (congrArg (z + ·) (Finset.sum_eq_zero fun i _ => ?_)).trans (add_zero z)
  have h0 : (lam i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hl i).ne'
  rw [h.map_eq i _ (hq i), mul_div_cancel₀ _ h0]
  · ring
  · rw [norm_div, Complex.norm_of_nonneg (hl i).le, le_div_iff₀ (hl i)]
    exact hz i

/-- Near one of the other pieces a motion is that of this piece, at its scale. -/
theorem map_glue_of_mul_le (h : IsNest P₀ P x r C) (hr : 0 < r)
    (hl : ∀ i, 0 < lam i ∧ 2 * (C * lam i) ≤ r)
    (hq : ∀ i z, ‖(P i).motion.part z fun j => lam i ^ δ * q (.inr ⟨i, j⟩)‖ ≤ 1 / 4) {z : ℂ}
    (hz : lam i * ‖z‖ ≤ r) : (P₀.glue P x lam δ T u).motion.map q (x i + lam i * z) =
      P₀.motion.map (fun j => q (.inl j))
        (x i + lam i * (P i).motion.map (fun j => lam i ^ δ * q (.inr ⟨i, j⟩)) z) := by
  have h2 : ‖(x i + lam i * z : ℂ) - x i‖ ≤ r := by
    rwa [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg (hl i).1.le]
  refine congrArg (P₀.motion.map fun j => q (.inl j)) ?_
  rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp), add_sub_cancel_left,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (hl i).1.ne')]
  · ring
  · have h0 : (lam j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hl j).1.ne'
    rw [h.map_eq j _ (hq j), mul_div_cancel₀ _ h0]
    · ring
    · rw [norm_div, Complex.norm_of_nonneg (hl j).1.le, le_div_iff₀ (hl j).1]
      linarith [h.two_mul_le_norm_sub h2 hj, (hl j).2]

omit [Fintype ι] in
/-- The motions of the other pieces do not lead far away. -/
theorem mul_norm_map_le (h : IsNest P₀ P x r C) (hl : 0 < lam i ∧ 2 * (C * lam i) ≤ r)
    {Z : Finset ℝ} (hP : (P i).motion.IsMotion Z) {q : U' i → ℝ} (hq : (P i).motion.IsSmall q)
    {z : ℂ} (hz : z ∈ upperHalf) (hz' : lam i * ‖z‖ ≤ r) : lam i * ‖(P i).motion.map q z‖ ≤ r := by
  by_cases h1 : C ≤ ‖z‖
  · rwa [h.map_eq i q hq z h1]
  have h2 : (P i).motion.map q z ∈ {z : ℂ | ¬C ≤ ‖z‖} := mapsTo_inter_of_bijOn (hP.bijOn q hq)
    (fun z hz => h.map_eq i q hq z (not_not.1 hz)) ⟨hz, h1⟩
  have h3 : ‖(P i).motion.map q z‖ < C := not_le.1 h2
  nlinarith [hl.1, hl.2, norm_nonneg ((P i).motion.map q z)]

end IsNest

end Nest

section Star

variable {ι ν : Type*} [Fintype ι] [DecidableEq ι] {k n : ℕ} {k' n' : ι → ℕ} {D : MarkedDisc k n}
  {E : ∀ i, MarkedDisc (k' i) (n' i)} {p : ι → Fin k} {r C δ ε : ℝ} {lam : ι → ℝ} {T : Target}
  {u : ℂ → Phase} {q : StarParameter k k' → ℝ} {i : ι} {z : ℂ}

theorem MarkedDisc.IsSpread.isMotion_closedPiece (h : D.IsSpread) :
    D.closedPiece.motion.IsMotion (Finset.univ.image D.point) :=
  isMotion_discMotion h.radius_pos h.apart (inv_pos.2 h.radius_pos) h.abs_lt

theorem MarkedDisc.IsSpread.isMotion_openPiece (h : D.IsSpread) :
    D.openPiece.motion.IsMotion (Finset.univ.image D.point) :=
  isMotion_endMotion h.radius_pos h.apart

omit [Fintype ι] [DecidableEq ι] in
theorem starUnit_apply (hp : Function.Injective p) : starUnit p lam q (p i) =
    (1 + q (.inl (.inl (p i, 1)))) * lam i := by
  rw [starUnit, hp.extend_apply]

/-- Near a lower disc a motion is that of this disc, at its place and scale. -/
theorem starPiece_map_of_mul_le (h : IsNest D.closedPiece (fun i => (E i).openPiece)
      (fun i => D.point (p i)) r C) (hp : Function.Injective p) (hr : 0 < r) (hrD : r ≤ D.radius)
    (hD : D.IsSpread) (hE : ∀ i, (E i).IsSpread) (hl : ∀ i, 0 < lam i ∧ 2 * (C * lam i) ≤ r)
    (hq : ∀ z, ‖(starPiece D E p δ lam T u).motion.part z q‖ ≤ 1 / 4) (hz : z ∈ upperHalf)
    (hz' : lam i * ‖z‖ ≤ r) : (starPiece D E p δ lam T u).motion.map q (D.point (p i) + lam i * z) =
      starPlace D q (p i) + starUnit p lam q (p i) *
        (E i).openPiece.motion.map (fun j => lam i ^ δ * q (.inr ⟨i, j⟩)) z := by
  have h1 := (h.norm_part_le hr hl (by norm_num) hq).2
  have h2 := h.mul_norm_map_le (hl i) (hE i).isMotion_openPiece (h1 i) hz hz'
  refine (h.map_glue_of_mul_le hr hl h1 hz').trans ?_
  rw [MarkedDisc.closedPiece_map_eq (j := p i) hD, add_sub_cancel_left, starPlace,
    starUnit_apply hp]
  · push_cast
    ring
  · rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg (hl i).1.le]
    exact h2.trans hrD

/-- Curves near the glued maps are near them in the cylindrical metric. -/
theorem StarMap.exists_relDist_le {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ν}
    {N : Phase → Phase} {δ₀ : ℝ} {e : Fin k → ν} {T : ℝ → Target}
    (G : StarMap 𝒯 L N V δ δ₀ D E p e T) (hV : IsSetting 𝒯 L R V) (hN : IsRetraction L N) :
    ∃ ρ > 0, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ s in atTop, ∀ (ε : ℝ) (v : ℂ → Vec) (q : StarParameter k k' → ℝ)
      (g : ℂ → Phase), ε ≤ ρ →
      (starPiece D E p δ (G.scale s) (T s) (G.map s)).IsNearCurve L N ε v q g →
      ∀ z ∈ upperHalf \ (starPiece D E p δ (G.scale s) (T s) (G.map s)).marks,
        relDist (g ((starPiece D E p δ (G.scale s) (T s) (G.map s)).motion.map q z)) (G.map s z) ≤
          K * ε := by
  obtain ⟨m, C, M, hG⟩ := G.exists_isFramed
  obtain ⟨ρ, hρ, K, hK, hchart⟩ := hN.exists_chart hV.isFamily hV.isLagrangianCone C
  refine ⟨ρ, hρ, K, by linarith, hG.mono fun s hs ε v q g hε hg z hz => ?_⟩
  have h1 := hchart _ hs.mem _ (hs.isBoundedMap.fibre_ne_zero z hz) (hs.isBoundedMap.norm_le z hz)
  have h2 := hg.norm_le z hz
  have h3 := (h1.2.1 (v z) 0 (h2.trans hε) (by simpa using hρ.le)).2
  rw [nearby_zero, sub_zero] at h3
  rw [hg.map_eq z hz]
  exact h3.trans (mul_le_mul_of_nonneg_left h2 (by linarith))

end Star

end KnotContact.Gluing

end
