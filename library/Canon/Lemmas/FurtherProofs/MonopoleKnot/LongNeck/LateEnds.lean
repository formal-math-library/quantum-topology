/-
The ends of a four-manifold with a spin-c structure, begun later.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.LaterCuts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.BoundaryFormula
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Paths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.ShiftedEnds

/-!
# Later ends

The ends of a four-manifold may begin later.  Then the perturbations on the ends are those of the
slices from the start on.  The limits of pairs do not change, and coherent signs are coherent for
the later ends.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsCylindricalAfter P W R`: after the time `R` the
  equations are those of cylinders.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.late W hR`: the ends, begun later by the time `R`.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsAdapted.exists_isCylindricalAfter`,
  `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsCylindricalAfter.late`: cylindrical families.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.IsCoherent.late`: coherent signs.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.HasLoss.of_late`: monopoles which lose a
  trajectory.
-/

open scoped Manifold ContDiff
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*}
  {N : κ → SliceDatum} {ε : κ → ℝ} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {P : S.Family Λ}

/-- After the time `R` of the ends `W` the metrics of the family are those of the ends and the
perturbations those of the slices.  Before this time the equations do not see later times. -/
structure Family.IsCylindricalAfter (P : S.Family Λ) (W : S.Ends N ε) (R : ℝ) : Prop where
  metric_eq_one (l : Λ) {x : M} : R < W.time x → (P.metric l).toFun x = 1
  term_map (l : Λ) (v : M → PairSpace) (k : κ) (t : ℝ) (y : (N k).Slice) : R < ε k * t →
    P.term l v (W.map k (t, y)) = (W.toEnd k).term 1 v (W.map k (t, y))
  term_congr (l : Λ) {u v : M → PairSpace} : (∀ x, W.time x ≤ R → u x = v x) →
    ∀ x, W.time x ≤ R → P.term l u x = P.term l v x

/-- On a compact set the perturbation of a neck sees a compact set only. -/
private theorem exists_isCompact_eqOn_term (Q : S.NeckTerm) {K : Set M} (hK : IsCompact K) :
    ∃ K', IsCompact K' ∧ ∀ {u v : M → PairSpace}, EqOn u v K' →
      EqOn (Q.term Q.weight u) (Q.term Q.weight v) K := by
  have h1 {t : ℝ} (ht : t ∈ tsupport Q.weight) (y : Q.datum.Slice) : (t, y) ∈ Q.map.source :=
    Q.source_map ▸ ⟨Q.tsupport_weight_subset ht, trivial⟩
  let A : Set ℝ := (fun x => (Q.map.symm x).1) '' (K ∩ Q.support)
  have h2 : A ⊆ tsupport Q.weight := by
    rintro _ ⟨_, ⟨-, p, hp, rfl⟩, rfl⟩
    exact mem_of_eq_of_mem (congrArg Prod.fst (Q.map.left_inv (h1 hp.1 p.2))) hp.1
  have hA : IsCompact A := (hK.inter_right Q.isClosed_image).image_of_continuousOn
    (continuous_fst.comp_continuousOn (Q.map.continuousOn_symm.mono (by
      rintro _ ⟨-, p, hp, rfl⟩
      exact Q.map.map_source (h1 hp.1 p.2))))
  refine ⟨Q.map '' (A ×ˢ univ), (hA.prod isCompact_univ).image_of_continuousOn
    (Q.map.continuousOn.mono fun p hp => h1 (h2 hp.1) p.2), fun {u v} h x hx =>
      Q.term_congr fun hxt hw y => h ⟨(_, y), ⟨⟨x, ⟨hx, _, ⟨subset_tsupport _ hw, trivial⟩,
        Q.map.right_inv hxt⟩, rfl⟩, trivial⟩, rfl⟩⟩

/-- **Families which are adapted to the ends** are cylindrical far out. -/
theorem Family.IsAdapted.exists_isCylindricalAfter {W : S.Ends N ε} (h : P.IsAdapted W.toEnd) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ R ≥ R₀, P.IsCylindricalAfter W R := by
  have hW := W.isEndSystem.contMDiff.continuous
  obtain ⟨R₁, h1⟩ := P.isCompact_core.bddAbove_image hW.continuousOn
  obtain ⟨R₂, h2⟩ := h
  choose K hK hKm using fun m => exists_isCompact_eqOn_term (P.neckTerm m)
    (W.isEndSystem.isCompact_le (max R₂ 0))
  obtain ⟨R₃, h3⟩ := (isCompact_iUnion hK).bddAbove_image hW.continuousOn
  refine ⟨max (max R₁ R₂) (max R₃ 0), (le_max_right _ _).trans (le_max_right _ _), fun R hR => ?_⟩
  obtain ⟨⟨hR₁, hR₂⟩, hR₃, -⟩ : (R₁ ≤ R ∧ R₂ ≤ R) ∧ R₃ ≤ R ∧ 0 ≤ R := by
    simpa only [ge_iff_le, max_le_iff] using hR
  refine ⟨fun l x hx => P.metric_eq_one l fun hc => ((h1 (mem_image_of_mem _ hc)).trans hR₁).not_gt
    hx, fun l v k t y ht => h2 k l v t y (hR₂.trans_lt ht), fun l u v huv x hx => ?_⟩
  rcases le_or_gt (W.time x) (max R₂ 0) with h0 | h0
  · exact congrArg (P.form l x + ·) (Finset.sum_congr rfl fun m _ => congrArg _ (hKm m
      (fun y hy => huv y ((h3 (mem_image_of_mem _ (mem_iUnion.2 ⟨m, hy⟩))).trans hR₃)) h0))
  · obtain ⟨h4, h5⟩ := max_lt_iff.1 h0
    obtain ⟨k, ⟨t, y⟩, hp, rfl⟩ := W.isEndSystem.exists_map_eq h5
    have h6 (y' : (N k).Slice) : W.time (W.map k (t, y')) = ε k * t := W.isEndSystem.apply_map k
      (t, y') ((W.mem_source_map k _).2 ((W.mem_source_map k (t, y)).1 hp))
    have h7 : R₂ < ε k * t := h4.trans_eq (h6 y)
    refine (h2 k l u t y h7).trans (Eq.trans ?_ (h2 k l v t y h7).symm)
    refine (W.toEnd k).term_congr fun _ _ y' => huv _ ?_
    have h8 : (W.map k).symm (W.map k (t, y)) = (t, y) := (W.map k).left_inv hp
    change W.time (W.map k (((W.map k).symm (W.map k (t, y))).1, y')) ≤ R
    rw [h8]
    exact ((h6 y').trans (h6 y).symm).trans_le hx

namespace Ends

variable (W : S.Ends N ε) {R : ℝ} (hR : 0 ≤ R)

/-- The same ends, begun later by the time `R`. -/
def late : S.Ends N ε where
  sign_mul_self := W.sign_mul_self
  map k := ((W.toEnd k).toMetricEnd.later hR).map
  mem_source_map k := ((W.toEnd k).toMetricEnd.later hR).mem_source_map
  isIdentification k := ((W.toEnd k).toMetricEnd.later hR).isIdentification
  time x := W.time x - R
  isEndSystem := W.isEndSystem.later hR
  isIdentification_plus k := (W.toEnd k).toMetricEnd.isIdentification_later hR
    (fun c => (sliceSpinors (N k).isLocalFrameOn (N k).contMDiff_field
      (N k).field_ne_zero).toMetricBundle.isIdentification_translate c) (W.isIdentification_plus k)
  isIdentification_minus k := (W.toEnd k).toMetricEnd.isIdentification_later hR
    (fun c => (sliceSpinors (N k).isLocalFrameOn (N k).contMDiff_field
      (N k).field_ne_zero).toMetricBundle.isIdentification_translate c) (W.isIdentification_minus k)

theorem time_late (x : M) : (W.late hR).time x = W.time x - R := rfl

theorem late_map (k : κ) (p : ℝ × (N k).Slice) :
    (W.late hR).map k p = W.map k (p.1 + ε k * R, p.2) := rfl

theorem isShift_late : W.IsShift (W.late hR) := ⟨fun _ => R, 0, fun _ _ _ => rfl⟩

/-- The clocks of the later ends. -/
theorem clock_late {k : κ} (f : MonopoleFloer.Field (N k).Slice → ℝ) (ρ R' : ℝ)
    (v : M → PairSpace) : (W.late hR).clock f ρ R' v = W.clock f ρ (R' + R) v := by
  refine Eq.trans ?_ (clock_add ρ R' R _).symm
  refine congrArg (InstantonKnot.clock ρ R') (funext fun t => congrArg f ?_)
  exact (time_slice_eq_of_map (W := W) (W' := W.late hR) (t' := ε k * t + ε k * R) (fun _ => rfl)
    v).2.trans (congrArg ((W.toEnd k).slice v) (mul_add (ε k) t R).symm)

variable {W} in
/-- **Cylindrical families** are cylindrical from the start of the later ends on. -/
theorem _root_.FurtherProofs.MonopoleKnot.SpincBundle.Family.IsCylindricalAfter.late
    (h : P.IsCylindricalAfter W R) : P.IsCylindricalAfter (W.late hR) 0 where
  metric_eq_one l _ hx := h.metric_eq_one l (sub_pos.1 hx)
  term_map l v k t y ht := by
    have h1 : R < ε k * (t + ε k * R) := by
      rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
      exact lt_add_of_pos_left R ht
    exact (h.term_map l v k _ y h1).trans (term_one_eq_of_map (W := W) (W' := W.late hR)
      (fun _ => rfl) v ht (hR.trans_lt h1) y).symm
  term_congr l _ _ huv x hx :=
    h.term_congr l (fun y hy => huv y (sub_nonpos.2 hy)) x (sub_nonpos.1 hx)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

section Glued

variable {k : κ} {Z Z₁ Z₂ : Type*} [TopologicalSpace Z] [TopologicalSpace Z₁] [TopologicalSpace Z₂]
  {D : Z → S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume}
  {D₁ : Z₁ → S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume}
  {D₂ : Z₂ → (N k).spinc.pairs.jets →L[ℝ] Lp PairSpace 2 (N k).metric.cylinder.volume}
  {o : Orientation D} {o₁ : Orientation D₁} {o₂ : Orientation D₂}

/-- Orientations which are compatible with glueing on an end are so on the later end. -/
private theorem isGlued_late {χ : Z₁ → Z₂ → ℤ}
    (h : Orientation.IsGlued atTop (W.pieces k) (fun _ => χ) (fun _ => o) o₁ o₂) :
    Orientation.IsGlued atTop ((W.late hR).pieces k) (fun _ => χ) (fun _ => o) o₁ o₂ :=
  W.isEndSystem.isGlued_later hR
    (fun c => isIdentification_pairs ((sliceSpinors (N k).isLocalFrameOn (N k).contMDiff_field
      (N k).field_ne_zero).toMetricBundle.isIdentification_translate c))
    (isIdentification_pairs (W.isIdentification_plus k))
    (isIdentification_pairs ((W.late hR).isIdentification_plus k)) h

/-- The same with the cylinder in the first place. -/
private theorem isGlued_swap_late {χ : Z₂ → Z₁ → ℤ}
    (h : Orientation.IsGlued atTop (W.piecesSwap k) (fun _ => χ) (fun _ => o) o₂ o₁) :
    Orientation.IsGlued atTop ((W.late hR).piecesSwap k) (fun _ => χ) (fun _ => o) o₂ o₁ :=
  W.isEndSystem.isGlued_swap_later hR
    (fun c => isIdentification_pairs ((sliceSpinors (N k).isLocalFrameOn (N k).contMDiff_field
      (N k).field_ne_zero).toMetricBundle.isIdentification_translate c))
    (isIdentification_pairs (W.isIdentification_plus k))
    (isIdentification_pairs ((W.late hR).isIdentification_plus k)) h

end Glued

variable [Finite κ] {W}

open Classical in
/-- **Coherent orientations** are coherent if the ends begin later. -/
theorem IsCoherent.late {r : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}
    {o : ∀ x, P.Signs (withLimits W.toEnd x)} (h : W.IsCoherent r d o₀ P o) :
    (W.late hR).IsCoherent r d o₀ P ((W.isShift_late hR).signs o) where
  isInvariant x g z z' hz :=
    have h0 := ((W.isShift_late hR).withLimits_eq x).subset
    h.isInvariant x g ⟨z.1, z.2.1, h0 z.2.2⟩ ⟨z'.1, z'.2.1, h0 z'.2.2⟩ hz
  incoming l B {k} C hk := by
    obtain ⟨U, hU, h1⟩ := h.incoming l B C hk
    have h2 := W.isGlued_late hR h1
    have h0 (B) := ((W.isShift_late hR).near_eq B).subset
    refine ⟨U, hU, fun z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ hS₁ hS₂ => ?_⟩
    refine (h2 ⟨z₁.1, z₁.2.1, z₁.2.2.1, h0 _ z₁.2.2.2⟩ z₂ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ hS₁ hS₂).imp
      fun _ h => ⟨h.1, h.2.mono fun i h z hz => ?_⟩
    exact h ⟨z.1, z.2.1, z.2.2.1, h0 _ z.2.2.2⟩ hz
  outgoing l B {k} C hk := by
    obtain ⟨U, hU, h1⟩ := h.outgoing l B C hk
    have h2 := W.isGlued_swap_late hR h1
    have h0 (B) := ((W.isShift_late hR).near_eq B).subset
    refine ⟨U, hU, fun z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ hS₁ hS₂ => ?_⟩
    refine (h2 z₁ ⟨z₂.1, z₂.2.1, z₂.2.2.1, h0 _ z₂.2.2.2⟩ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ hS₁ hS₂).imp
      fun _ h => ⟨h.1, h.2.mono fun i h z hz => ?_⟩
    exact h ⟨z.1, z.2.1, z.2.2.1, h0 _ z.2.2.2⟩ hz

variable [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- **Monopoles which lose a trajectory** at a later end do so at the end. -/
theorem HasLoss.of_late {x : ∀ k, (N k).CriticalClass} {Q : Problem S.theory Λ Φ} {U : Set Λ}
    {sgn : Λ × (M → PairSpace) →
      (Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ × ℝ) → ℤ} {k : κ} {b : ℤ}
    (h : (W.late hR).HasLoss x Q U sgn k b) : W.HasLoss x Q U sgn k b := fun f hf hfx => by
  filter_upwards [h f hf hfx] with ρ h1
  filter_upwards [(tendsto_atTop_add_const_right atTop (-R) tendsto_id).eventually h1] with R' h2
  simp only [clock_late, (W.isShift_late hR).withLimits_eq, id, neg_add_cancel_right] at h2
  exact h2

end Ends

end FurtherProofs.MonopoleKnot.SpincBundle
