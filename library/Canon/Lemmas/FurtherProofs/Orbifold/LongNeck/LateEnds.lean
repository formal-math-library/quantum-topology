/-
The ends of a four-manifold, begun later.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.LaterCuts
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Breaks
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CylindricalAfter
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LaterCuts
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.ShiftedEnds

/-!
# Later ends

The ends of a four-manifold may begin later.  Then the perturbations on the ends are those of the
slices from the start on.  The limits of connections do not change, and coherent signs are coherent
for the later ends.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.late W hR`: the ends, begun later by the time
  `R`.

## Main results

* `FurtherProofs.Orbifold.Family.IsCylindricalAfter.late`: cylindrical families.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsCoherent.late`: coherent signs.
-/

open scoped Manifold ContDiff
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (ImaginaryForm Orientation clock clock_add)

open FurtherProofs.InstantonKnot (liftForm)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

namespace QuaternionBundle.Ends

open FurtherProofs.InstantonKnot (ImaginaryForm Orientation clock clock_add)

open FurtherProofs.InstantonKnot (liftForm)

variable (W : F.Ends N ε) {R : ℝ} (hR : 0 ≤ R)

/-- The same ends, begun later by the time `R`. -/
def late : F.Ends N ε where
  endAt k :=
    { map := ((W.toEnd k).toEnd.later hR).map
      mem_source_map := ((W.toEnd k).toEnd.later hR).mem_source_map
      isIdentification := (W.toEnd k).toEnd.isIdentification_later hR
        (N k).bundle.toMetricBundle.isIdentification_translate (W.endAt k).isIdentification }
  sign_mul_self := W.sign_mul_self
  time x := W.time x - R
  isEndSystem := W.isEndSystem.later hR

theorem time_late (x : M) : (W.late hR).time x = W.time x - R := rfl

theorem late_map (k : κ) (p : ℝ × (N k).Slice) :
    ((W.late hR).endAt k).map p = (W.endAt k).map (p.1 + ε k * R, p.2) := rfl

/-- The points of an end which are on the later end. -/
theorem mem_target_late (k : κ) {y : M} :
    y ∈ ((W.late hR).endAt k).map.target ↔ y ∈ (W.endAt k).map.target ∧ R < W.time y :=
  W.isEndSystem.mem_target_later hR k

/-- The clocks of the later ends. -/
theorem clock_late {k : κ} (S : SliceTerm (N k).bundle) (ρ R' : ℝ) (A : M → FormSpace) :
    (W.late hR).clock S ρ R' A = W.clock S ρ (R' + R) A := by
  refine Eq.trans ?_ (clock_add ρ R' R _).symm
  refine congrArg (InstantonKnot.clock ρ R') (funext fun t => ?_)
  exact congrArg (fun t => S.function ((W.toEnd k).slice A t)) (mul_add (ε k) t R).symm

/-- The later ends begin at another time. -/
theorem isShift_late : W.IsShift (W.late hR) := ⟨fun _ => R, 0, fun _ _ _ => rfl⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}

variable {W} in
/-- **Cylindrical families** are cylindrical from the start of the later ends on. -/
theorem _root_.FurtherProofs.Orbifold.Family.IsCylindricalAfter.late
    (h : P.IsCylindricalAfter W R) : P.IsCylindricalAfter (W.late hR) 0 := by
  have h0 (x y : M) (hxy : max R (W.time y) = max R (W.time x)) :
      max 0 ((W.late hR).time y) = max 0 ((W.late hR).time x) := by
    rw [time_late, time_late, ← sub_self R, max_sub_sub_right, max_sub_sub_right, hxy]
  refine ⟨h.isStraight, fun hx => sub_nonpos.2 (h.time_le hx), fun k A hA t y ht => ?_,
    h.isLocalOver.mono h0, fun m => (h.isLocalOver_localTerm m).mono h0⟩
  refine h.isSliceTermAfter k A hA (t + ε k * R) y ?_
  change R < ε k * (t + ε k * R)
  rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
  exact lt_add_of_pos_left R ht

variable {W} in
/-- Families which are cylindrical after some time of later ends. -/
theorem _root_.FurtherProofs.Orbifold.Family.IsCylindricalAfter.of_late {R₁ : ℝ}
    (h : P.IsCylindricalAfter (W.late hR) R₁) : P.IsCylindricalAfter W (R₁ + R) := by
  have h1 (x : M) : max (R₁ + R) (W.time x) = max R₁ ((W.late hR).time x) + R := by
    rw [W.time_late, ← max_add_add_right, sub_add_cancel]
  have h2 (x y : M) (hxy : max R₁ ((W.late hR).time y) = max R₁ ((W.late hR).time x)) :
      max (R₁ + R) (W.time y) = max (R₁ + R) (W.time x) := by
    rw [h1, h1, hxy]
  refine ⟨h.isStraight, fun hx => sub_le_iff_le_add.1 (h.time_le hx), fun k A hA t y ht => ?_,
    h.isLocalOver.mono h2, fun m => (h.isLocalOver_localTerm m).mono h2⟩
  have ht : R₁ + R < ε k * t := ht
  have h3 : P.fixedTerm.toFun A ((W.endAt k).map (t - ε k * R + ε k * R, y)) = liftForm
      ((N k).term.toFun ((W.toEnd k).slice A (t - ε k * R + ε k * R)) y) :=
    h.isSliceTermAfter k A hA (t - ε k * R) y <| by
      change R₁ < ε k * (t - ε k * R)
      rw [mul_sub, ← mul_assoc, W.sign_mul_self, one_mul]
      linarith
  rwa [sub_add_cancel] at h3

variable {W} in
/-- **Families which are cylindrical for later ends** are so for the given ones. -/
theorem _root_.FurtherProofs.Orbifold.Family.IsCylindrical.of_late
    (h : P.IsCylindrical (W.late hR)) : P.IsCylindrical W :=
  h.eventually.exists.choose_spec.of_late.isCylindrical

variable [T2Space M]

section Glued

variable {k : κ} {Z Z₁ Z₂ : Type*} [TopologicalSpace Z] [TopologicalSpace Z₁] [TopologicalSpace Z₂]
  {D : Z → F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
  {D₁ : Z₁ → F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
  {D₂ : Z₂ → (N k).bundle.cylinder.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2
      (N k).frame.cylinder.volume}
  {o : Orientation D} {o₁ : Orientation D₁} {o₂ : Orientation D₂}

/-- Orientations which are compatible with glueing on an end are so on the later end. -/
private theorem isGlued_late {χ : Z₁ → Z₂ → ℤ}
    (h : InstantonKnot.Orientation.IsGlued atTop (W.pieces k) (fun _ => χ) (fun _ => o) o₁ o₂) :
    InstantonKnot.Orientation.IsGlued atTop ((W.late hR).pieces k) (fun _ => χ) (fun _ => o) o₁ o₂
        :=
  W.isEndSystem.isGlued_later hR
    (fun c => ((N k).bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _)
    ((W.endAt k).isIdentification.forms.restrict _ _)
    (((W.late hR).endAt k).isIdentification.forms.restrict _ _) h

/-- Orientations which are compatible with glueing on the later end are so on the end. -/
private theorem isGlued_of_late {χ : Z₁ → Z₂ → ℤ}
    (h : InstantonKnot.Orientation.IsGlued atTop ((W.late hR).pieces k) (fun _ => χ) (fun _ => o) o₁
      o₂) : InstantonKnot.Orientation.IsGlued atTop (W.pieces k) (fun _ => χ) (fun _ => o) o₁ o₂ :=
  W.isEndSystem.isGlued_of_later hR
    (fun c => ((N k).bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _)
    ((W.endAt k).isIdentification.forms.restrict _ _)
    (((W.late hR).endAt k).isIdentification.forms.restrict _ _) h

/-- The same with the cylinder in the first place. -/
private theorem isGlued_swap_late {χ : Z₂ → Z₁ → ℤ}
    (h : InstantonKnot.Orientation.IsGlued atTop (W.piecesSwap k) (fun _ => χ) (fun _ => o) o₂ o₁) :
    InstantonKnot.Orientation.IsGlued atTop ((W.late hR).piecesSwap k) (fun _ => χ) (fun _ => o) o₂
        o₁ :=
  W.isEndSystem.isGlued_swap_later hR
    (fun c => ((N k).bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _)
    ((W.endAt k).isIdentification.forms.restrict _ _)
    (((W.late hR).endAt k).isIdentification.forms.restrict _ _) h

private theorem isGlued_swap_of_late {χ : Z₂ → Z₁ → ℤ}
    (h : InstantonKnot.Orientation.IsGlued atTop ((W.late hR).piecesSwap k) (fun _ => χ)
      (fun _ => o) o₂ o₁) :
    InstantonKnot.Orientation.IsGlued atTop (W.piecesSwap k) (fun _ => χ) (fun _ => o) o₂ o₁ :=
  W.isEndSystem.isGlued_swap_of_later hR
    (fun c => ((N k).bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _)
    ((W.endAt k).isIdentification.forms.restrict _ _)
    (((W.late hR).endAt k).isIdentification.forms.restrict _ _) h

end Glued

variable [Finite κ] {W}

open Classical in
/-- **Coherent orientations** are coherent if the ends begin later. -/
theorem IsCoherent.late {r : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}
    {o : ∀ x, P.Signs (W.withLimits x)} (h : W.IsCoherent r d o₀ P o) :
    (W.late hR).IsCoherent r d o₀ P ((W.isShift_late hR).signs o) where
  isInvariant x g z z' hz hz' :=
    have h0 := ((W.isShift_late hR).withLimits_eq x).subset
    h.isInvariant x g ⟨z.1, h0 z.2⟩ ⟨z'.1, h0 z'.2⟩ hz hz'
  incoming l B {k} C hk := by
    obtain ⟨U, hU, h1⟩ := h.incoming l B C hk
    have h2 := W.isGlued_late hR h1
    have h0 (B) := ((W.isShift_late hR).near_eq B).subset
    refine ⟨U, hU, fun z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ hS₁ hS₂ => ?_⟩
    refine (h2 ⟨z₁.1, z₁.2.1, h0 _ z₁.2.2⟩ z₂ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ hS₁ hS₂).imp
      fun _ h => ⟨h.1, h.2.mono fun i h z hz => ?_⟩
    exact h ⟨z.1, z.2.1, h0 _ z.2.2⟩ hz
  outgoing l B {k} C hk := by
    obtain ⟨U, hU, h1⟩ := h.outgoing l B C hk
    have h2 := W.isGlued_swap_late hR h1
    have h0 (B) := ((W.isShift_late hR).near_eq B).subset
    refine ⟨U, hU, fun z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ hS₁ hS₂ => ?_⟩
    refine (h2 z₁ ⟨z₂.1, z₂.2.1, h0 _ z₂.2.2⟩ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ hS₁ hS₂).imp
      fun _ h => ⟨h.1, h.2.mono fun i h z hz => ?_⟩
    exact h ⟨z.1, z.2.1, h0 _ z.2.2⟩ hz

open Classical in
/-- **Orientations which are coherent for later ends** are so for the given ones. -/
theorem IsCoherent.of_late {r : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2}
    {o₀ : ∀ k, (N k).Signs} {o : ∀ x, P.Signs ((W.late hR).withLimits x)}
    (h : (W.late hR).IsCoherent r d o₀ P o) :
    W.IsCoherent r d o₀ P ((W.isShift_late hR).symm.signs o) where
  isInvariant x g z z' hz hz' :=
    have h0 := ((W.isShift_late hR).withLimits_eq x).superset
    h.isInvariant x g ⟨z.1, h0 z.2⟩ ⟨z'.1, h0 z'.2⟩ hz hz'
  incoming l B {k} C hk := by
    obtain ⟨U, hU, h1⟩ := h.incoming l B C hk
    have h2 := W.isGlued_of_late hR h1
    have h0 (B) := ((W.isShift_late hR).near_eq B).superset
    refine ⟨U, hU, fun z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ hS₁ hS₂ => ?_⟩
    refine (h2 ⟨z₁.1, z₁.2.1, h0 _ z₁.2.2⟩ z₂ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ hS₁ hS₂).imp
      fun _ h => ⟨h.1, h.2.mono fun i h z hz => ?_⟩
    exact h ⟨z.1, z.2.1, h0 _ z.2.2⟩ hz
  outgoing l B {k} C hk := by
    obtain ⟨U, hU, h1⟩ := h.outgoing l B C hk
    have h2 := W.isGlued_swap_of_late hR h1
    have h0 (B) := ((W.isShift_late hR).near_eq B).superset
    refine ⟨U, hU, fun z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ hS₁ hS₂ => ?_⟩
    refine (h2 z₁ ⟨z₂.1, z₂.2.1, h0 _ z₂.2.2⟩ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ hS₁ hS₂).imp
      fun _ h => ⟨h.1, h.2.mono fun i h z hz => ?_⟩
    exact h ⟨z.1, z.2.1, h0 _ z.2.2⟩ hz

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
