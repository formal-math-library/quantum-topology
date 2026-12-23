/-
Discs near a step at rest are counted like those near another one.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.CommonDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.RestPlaces

/-!
# Discs near steps at rest

An isometry that carries one step of a thin knot to a step of another one carries the short chords
there to each other, and the discs that stay near the step.  So the strips of these chords are
counted alike.

## Main results

* `KnotContact.Thin.KnotFamily.CarriesStep.agreesOver`: the image of the knot agrees with the other
  knot near the step.
* `KnotContact.Thin.KnotFamily.CarriesStep.wordTotal_eq`: the numbers of strips.
-/

open ComplementaryLemmas (lineWord)
open Filter Set Topology Braid

noncomputable section

namespace KnotContact.Thin.KnotFamily

open NgDGA

variable {n M q : ℕ} {T : KnotFamily n M q} {δ b ε : ℝ} {β β' : Blocks n}
  {s s' : ZMod (2 * (M * q))} {K₁ : SpaceKnot} {σ : KnotIsometry (T.knot β) K₁}

/-- The strands near the step `s`. -/
def stepPart (δ b ε : ℝ) (β : Blocks n) (s : ZMod (2 * (M * q))) : Set Space :=
  {x | ∃ (g : ℝ) (i : Fin n), |g| ≤ 2 * Real.pi / (M * q : ℕ) ∧ place δ b ε β s g i = x}

/-- The distance of the narrow slices before and after a step from its wide slice. -/
def narrowGap (m : ℕ) (v : Bool) : ℝ :=
  if v then Real.pi / (2 * m) else -(Real.pi / (2 * m))

private theorem abs_slope_mul {K : SpaceKnot} (σ : KnotIsometry K K₁) (g : ℝ) :
    |σ.slope * g| = |g| := by
  have h : |(σ.slope : ℝ)| = 1 := by
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow, sq]
    exact σ.slope_mul_slope
  rw [abs_mul, h, one_mul]

private theorem finish_chord {K : SpaceKnot} (σ : KnotIsometry K K₁) (c : ReebChord K) :
    (σ.chord c).finish.1 = σ.map c.finish.1 := by
  simp [ReebChord.finish, KnotIsometry.chord, reebFlow, KnotIsometry.lift_apply]

private theorem joins_short (hT : T.IsThin δ b ε) (hβ : β.IsClosed M) (hm : 0 < M * q)
    (s : ZMod (2 * (M * q))) (p : OffDiag (Fin n)) (v : Bool) :
    T.Joins δ b ε β (β.short q s (p, v)) (narrowGap (M * q) v) s p.1.2 s p.1.1 := by
  cases v
  · exact joins_a hT hβ s p
  · exact joins_next_a hT hβ s hm p

namespace CarriesStep

variable (h : CarriesStep δ b ε β β' σ s s') (hm : 0 < M * q)
include h hm

private theorem map_mem {x : Space} (hx : x ∈ stepPart δ b ε β s) :
    σ.map x ∈ stepPart δ b ε β' s' := by
  obtain ⟨g, i, hg, rfl⟩ := hx
  have hm' : (0 : ℝ) < (M * q : ℕ) := Nat.cast_pos.2 hm
  exact ⟨σ.slope * g, i, (abs_slope_mul σ g).trans_le hg,
    (h g i (hg.trans (by gcongr; norm_num))).symm⟩

private theorem isOver_chord {c : ReebChord (T.knot β)} (hc : c.IsOver (stepPart δ b ε β s)) :
    (σ.chord c).IsOver (stepPart δ b ε β' s') :=
  ⟨h.map_mem hm hc.1, finish_chord σ c ▸ h.map_mem hm hc.2⟩

private theorem isOver_disc {J : Phase → Phase →L[ℝ] Phase} {D : ConeDisc (T.knot β) J}
    (hD : D.IsOver (stepPart δ b ε β s)) : (σ.disc D).IsOver (stepPart δ b ε β' s') :=
  ⟨h.isOver_chord hm hD.positive, fun i => h.isOver_chord hm (hD.negative i),
    fun a ha => h.map_mem hm (hD.boundary a ha)⟩

omit hm in
/-- Chords that join the same two strands near the step are carried to each other. -/
private theorem carry_name {U : Set Space} (hA : AgreesOver U K₁ (T.knot β'))
    {y y' : SlicedChord n (M * q)} {g : ℝ} {i j : Fin n} (hg : |g| ≤ 3 * Real.pi / (M * q : ℕ))
    (hy : T.Joins δ b ε β y g s i s j) (hy' : T.Joins δ b ε β' y' (σ.slope * g) s' i s' j)
    (hc : (σ.chord (T.name β y)).IsOver U) :
    (σ.chord (T.name β y)).carry hA hc = T.name β' y' :=
  chord_ext ((congrArg σ.map hy.1).trans ((h g i hg).trans hy'.1.symm))
    ((finish_chord σ _).trans ((congrArg σ.map hy.2).trans ((h g j hg).trans hy'.2.symm)))

variable (hT : T.IsThin δ b ε) (hε : 0 < ε) (hβ : β.IsClosed M) (hβ' : β'.IsClosed M)
include hT hβ hβ'

include hε in
/-- The image of the knot agrees with the other knot near the step. -/
theorem agreesOver : AgreesOver (stepPart δ b ε β' s') K₁ (T.knot β') ∧
    AgreesOver (stepPart δ b ε β' s') (T.knot β') K₁ := by
  refine agreesOver_image (hT.isSliced β hβ).toIsConfLoop (hT.isSliced β' hβ').toIsConfLoop
    (hβ.length_eq ▸ hβ.sameCycle) (hβ'.length_eq ▸ hβ'.sameCycle) hε ⟨_, hT.knot_eq β hβ⟩
    ⟨_, hT.knot_eq β' hβ'⟩ σ ?_
  rintro _ ⟨g, i, hg, rfl⟩
  have hm' : (0 : ℝ) < (M * q : ℕ) := Nat.cast_pos.2 hm
  refine ⟨β.strandAt q s i, β'.strandAt q s' i, wideAngle s + σ.slope * g, wideAngle s' + g, rfl,
    ?_⟩
  have h1 : Tendsto (fun a : ℝ => |g + a|) (𝓝 0) (𝓝 |g|) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [h1.eventually_lt_const (hg.trans_lt (by gcongr; norm_num :
    2 * Real.pi / (M * q : ℕ) < 3 * Real.pi / (M * q : ℕ)))] with a ha
  have h2 := h (σ.slope * (g + a)) i ((abs_slope_mul σ _).trans_le ha.le)
  rw [← mul_assoc, σ.slope_mul_slope, one_mul, place, place] at h2
  rw [add_assoc, ← mul_add, h2, add_assoc]

/-- **The strips of short chords** near the two steps are counted alike. -/
theorem wordTotal_eq (hA : AgreesOver (stepPart δ b ε β' s') K₁ (T.knot β'))
    (hA' : AgreesOver (stepPart δ b ε β' s') (T.knot β') K₁) {J : Phase → Phase →L[ℝ] Phase}
    {p : OffDiag (Fin n)}
    (hD : ∀ D : ConeDisc (T.knot β) J, D.positive = T.name β (.b s p) →
      D.IsOver (stepPart δ b ε β s))
    (hD' : ∀ D : ConeDisc (T.knot β') (σ.carry J), D.positive = T.name β' (.b s' p) →
      D.IsOver (stepPart δ b ε β' s'))
    {cap : ∀ c : ReebChord (T.knot β), FramedCapping J c}
    {cap' : ∀ c : ReebChord (T.knot β'), FramedCapping (σ.carry J) c}
    (hcap : ∀ c (hc : (σ.chord c).IsOver (stepPart δ b ε β' s')),
      (cap' ((σ.chord c).carry hA hc)).toEndOperator =
        (cap c).toEndOperator.conj σ.coordinates σ.frameSigns)
    {N N' : ℝ → Space} {hN : IsSeifertNormal (T.knot β) N} {hN' : IsSeifertNormal (T.knot β') N'}
    {path : ∀ c, FramedPath (T.knot β) N c} {path' : ∀ c, FramedPath (T.knot β') N' c}
    {x : FreeAlgebra Coefficient (ReebChord (T.knot β))}
    {x' : FreeAlgebra Coefficient (ReebChord (T.knot β'))}
    (hx : IsSumOverClasses (fun D : ConeDisc (T.knot β) J =>
        D.positive = T.name β (.b s p) ∧ D.IsRigid) ConeDisc.IsSame
      (fun D s m => D.HasFramedSign cap s ∧ D.HasFramedWeight hN path m) lineWord x)
    (hx' : IsSumOverClasses (fun D : ConeDisc (T.knot β') (σ.carry J) =>
        D.positive = T.name β' (.b s' p) ∧ D.IsRigid) ConeDisc.IsSame
      (fun D s m => D.HasFramedSign cap' s ∧ D.HasFramedWeight hN' path' m) lineWord x')
    {v v' : Bool} (hv : σ.slope * narrowGap (M * q) v = narrowGap (M * q) v') :
    wordTotal [T.name β (β.short q s (p, v))] x =
      wordTotal [T.name β' (β'.short q s' (p, v'))] x' := by
  have hm' : (0 : ℝ) < (M * q : ℕ) := Nat.cast_pos.2 hm
  have hgap : |narrowGap (M * q) v| ≤ 2 * Real.pi / (M * q : ℕ) := by
    have h1 : |narrowGap (M * q) v| = Real.pi / (2 * (M * q : ℕ)) := by
      have h2 : 0 < Real.pi / (2 * (M * q : ℕ)) := div_pos Real.pi_pos (by linarith)
      cases v
      · exact (abs_neg _).trans (abs_of_pos h2)
      · exact abs_of_pos h2
    rw [h1]
    gcongr <;> linarith [Real.pi_pos]
  have hgap' : 2 * Real.pi / (M * q : ℕ) ≤ 3 * Real.pi / (M * q : ℕ) := by
    gcongr
    norm_num
  have hj := joins_b hT hβ s p
  have hj' := joins_b hT hβ' s' p
  have hs := joins_short hT hβ hm s p v
  have hs' := joins_short hT hβ' hm s' p v'
  have hc : (σ.chord (T.name β (.b s p))).IsOver (stepPart δ b ε β' s') :=
    h.isOver_chord hm ⟨⟨0, _, by rw [abs_zero]; positivity, hj.1.symm⟩,
      ⟨0, _, by rw [abs_zero]; positivity, hj.2.symm⟩⟩
  have h0 : (σ.chord (T.name β (.b s p))).carry hA hc = T.name β' (.b s' p) :=
    h.carry_name hA (by rw [abs_zero]; positivity) hj (by rwa [mul_zero]) hc
  refine σ.wordTotal_eq_of_positive hA hA' hcap (.cons ⟨h.isOver_chord hm
    ⟨⟨_, _, hgap, hs.1.symm⟩, ⟨_, _, hgap, hs.2.symm⟩⟩, h.carry_name hA (hgap.trans hgap') hs
      (hv ▸ hs') _⟩ .nil) hc (fun D h1 _ => h.isOver_disc hm (hD D h1))
    (fun D h1 _ => hD' D (h1.trans h0)) hx (h0 ▸ hx')

end CarriesStep

end KnotContact.Thin.KnotFamily

end
