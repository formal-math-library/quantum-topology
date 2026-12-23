/-
The limits of the linearised monopole equations move to the operators of the blow-up.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.OperatorPath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceTurns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TurnedBorders

/-!
# Limits which move to the blow-up

The extended Hessian of a monopole and the operator of the point of the blow-up above it, after a
small weight, are connected by a path of operators.  So the signs over a cylinder in normal form are
continued from the linearised equations of pairs to those of the blow-up.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.ArePointPaths hn b`: the paths `b x` for all monopoles.
* `FurtherProofs.MonopoleKnot.SliceDatum.movedTerm b η s`: the limits at the time `s`.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.ArePointPaths.exists_orientsMoving`: **the normal form is
  continued**.
-/

open Set Module Filter Topology UniformSpace MeasureTheory Manifold MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open scoped Manifold ContDiff BoundedContinuousFunction unitInterval

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field)}

section Point

variable {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) {c : BlownUp D.Slice}
  (hc : c.blowDown = x) {b : I → Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
    Completion (FrameFields D.isLocalFrameOn SpinorPair)}
  (h : IsPointPath hn D.perturbation c b)

include hx hc h

private theorem exists_apply_zero_eq (v : FrameFields D.isLocalFrameOn SpinorPair) :
    ∃ w : FrameFields D.isLocalFrameOn SpinorPair, b 0 v = w ∧
      D.sectionEquiv w = D.hessian hx (D.sectionEquiv v) -
        D.isParallelSymbol_slicePairSymbol.operator (D.sectionEquiv v) := by
  refine ⟨sliceOperator hn D.isTame.isSmoothMap hx v + freeOperator hn v, h.apply_zero v _ ?_, ?_⟩
  · rw [add_sub_cancel_right, coe_sliceOperator, hc]
  · rw [map_add, sectionEquiv_freeOperator, ← sub_eq_add_neg]
    exact congrArg (fun v => D.sectionEquiv (sliceOperator hn _ hx v) - _)
      (D.sectionEquiv.symm_apply_apply v).symm

/-- The path of a point starts at the extended Hessian of the pair below it. -/
theorem termCongr_apply_zero : termCongr D.sectionEquiv (b 0) = D.limitTerm hx := by
  refine eq_of_forall_coe (D.sectionEquiv.surjective.forall.2 fun v => ?_)
  have ⟨w, h1, h2⟩ := exists_apply_zero_eq hx hc h v
  exact (congrArg _ (completionCongr_coe D.sectionEquiv v)).symm.trans
    ((termCongr_apply D.sectionEquiv (b 0) v).trans
      ((congrArg (completionCongr D.sectionEquiv) h1).trans
        ((completionCongr_coe D.sectionEquiv w).trans
          ((congrArg _ h2).trans (D.limitTerm_coe hx _).symm))))

end Point

variable {b : D.Monopole → I → Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
    Completion (FrameFields D.isLocalFrameOn SpinorPair)} {η : ℝ}

variable (hn b) in
/-- The operators `b x` connect the extended Hessian of the monopole `x` with the operator of the
point of the blow-up above it.  None has an imaginary eigenvalue, and gauge transformations carry
them along. -/
structure ArePointPaths : Prop where
  continuous (x : D.Monopole) : Continuous (b x)
  isPointPath (x : D.Monopole) : IsPointPath hn D.perturbation (blowUp D.frame x.1) (b x)
  hasGap (x : D.Monopole) (z : I) : HasGap (freeOperator hn) 0 (b x z)
  carriesTerm (g : D.turns) (x : D.Monopole) (z : I) : CarriesTerm (-freeOperator hn)
    (turnFields hn D.field_ne_zero (coe_mem_gaugeGroup g)) (b x z) (b (g • x) z)

variable (b η) in
/-- The limit at `x` moves through invertible operators. -/
def StaysInvertible (x : D.Monopole) : Prop :=
  ∀ s, (D.line (.const ℝ (limitPath D.sectionEquiv (b x) η s))).IsInvertible

open Classical in
variable (b η) in
/-- The limits at the time `s`.  At monopoles they move along the paths `b`, followed by the
weight `η`, if this goes through invertible operators. -/
def movedTerm (s : I) : D.Label → D.ZeroTerm
  | .inl x => if StaysInvertible b η x then limitPath D.sectionEquiv (b x) η s else
      D.limitTerm x.2.smooth
  | .inr β => β.1

theorem movedTerm_inl {x : D.Monopole} (h : StaysInvertible b η x) (s : I) :
    movedTerm b η s (.inl x) = limitPath D.sectionEquiv (b x) η s :=
  if_pos h

theorem movedTerm_of_not {x : D.Monopole} (h : ¬StaysInvertible b η x) (s : I) :
    movedTerm b η s (.inl x) = D.limitTerm x.2.smooth :=
  if_neg h

theorem isInvertible_movedTerm (hD : D.HasRegularLines) (s : I) (t : D.Label) :
    (D.line (.const ℝ (movedTerm b η s t))).IsInvertible := by
  match t with
  | .inl x =>
    by_cases hx : StaysInvertible b η x
    · exact movedTerm_inl hx s ▸ hx s
    · exact movedTerm_of_not hx s ▸ isInvertible_line hD (.inl x)
  | .inr β => exact β.2.2

namespace ArePointPaths

variable (h : ArePointPaths hn b)

include h

theorem movedTerm_zero (t : D.Label) : movedTerm b η 0 t = t.term := by
  match t with
  | .inl x =>
    by_cases hx : StaysInvertible b η x
    · rw [movedTerm_inl hx, limitPath, firstHalf_zero, secondHalf_zero, zero_mul, zero_smul,
        sub_zero]
      exact termCongr_apply_zero x.2.smooth
        (blowDown_blowUp D.isLocalFrameOn x.2.smooth x.2.spinor_ne_zero) (h.isPointPath x)
    · exact movedTerm_of_not hx 0
  | .inr β => rfl

theorem continuous_movedTerm (t : D.Label) : Continuous fun s => movedTerm b η s t := by
  match t with
  | .inl x =>
    by_cases hx : StaysInvertible b η x
    · simp only [movedTerm_inl hx]
      exact continuous_limitPath _ _ (h.continuous x)
    · simp only [movedTerm_of_not hx]
      exact continuous_const
  | .inr β => exact continuous_const

private theorem carriesTerm_limitPath (g : D.turns) (x : D.Monopole) (s : I) :
    CarriesTerm D.isParallelSymbol_slicePairSymbol.operator (D.turnSection g)
      (limitPath D.sectionEquiv (b x) η s) (limitPath D.sectionEquiv (b (g • x)) η s) := by
  refine (h.carriesTerm g x (firstHalf s)).termCongr (fun v => ?_)
    (fun v => (sectionEquiv_turnFields g v).symm) (secondHalf s * η)
  rw [LinearMap.neg_apply, map_neg, sectionEquiv_freeOperator, neg_neg]

private theorem staysInvertible_smul (g : D.turns) {x : D.Monopole} (hx : StaysInvertible b η x) :
    StaysInvertible b η (g • x) := fun s =>
  isInvertible_line_of_carriesTerm g (h.carriesTerm_limitPath g x s) (hx s)

/-- **Gauge transformations carry the limits along.** -/
theorem carriesTerm_movedTerm (g : D.turns) (s : I) (t : D.Label) :
    CarriesTerm D.isParallelSymbol_slicePairSymbol.operator (D.turnSection g) (movedTerm b η s t)
      (movedTerm b η s (g • t)) := by
  match t with
  | .inl x =>
    by_cases hx : StaysInvertible b η x
    · rw [movedTerm_inl hx]
      exact movedTerm_inl (h.staysInvertible_smul g hx) s ▸ h.carriesTerm_limitPath g x s
    · have h1 : ¬StaysInvertible b η (g • x) := fun h1 =>
        hx (inv_smul_smul g x ▸ h.staysInvertible_smul g⁻¹ h1)
      rw [movedTerm_of_not hx]
      exact movedTerm_of_not h1 s ▸ carriesTerm_smul g (.inl x)
  | .inr β => exact carriesTerm_smul g (.inr β)

private theorem exists_orientsMoving_of_eq (hD : D.HasRegularLines) {ε : ℝ} {hε : ε * ε = 1}
    {β₀ : D.Label → D.ZeroTerm} (h0 : β₀ = movedTerm b η 0) {ρ τ : D.Label → D.Label →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hρ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts ε hε a)
      (fun s t : D.Label => D.lines ε hε (β₀ s) (β₀ t)) D.jetTurns D.lpTurns (range .inr) τ ρ) :
    ∃ ς : I → D.Label → D.Label →
        BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume),
      (∀ z, IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts ε hε a)
        (fun s t => D.lines ε hε (movedTerm b η z s) (movedTerm b η z t)) D.jetTurns D.lpTurns
          (range .inr) τ (ς z)) ∧
      (∀ s t, IsMultiple 1 (D.lines ε hε (β₀ s) (β₀ t)) (ρ s t) (ς 0 s t)) ∧
      ∀ s t, ∃ K, OrientsMoving K
        (fun z => D.lines ε hε (movedTerm b η z s) (movedTerm b η z t)) fun z => ς z s t := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  subst h0
  have h1 := IsNormalLine.exists_lineOperators (Ψ := D.metric.cylinderEnd ε hε) (F := D.pairs)
    (F' := D.spinc.pairs) (γ := pairSymbol) (L := slicePair.toContinuousLinearEquiv)
    (L' := slicePair.symm.toContinuousLinearEquiv) (hF' := D.isIdentification_pairs)
    (β := movedTerm b η) (z₀ := 0) hρ
  exact h1 h.continuous_movedTerm (isInvertible_movedTerm hD)
    (fun z => isLineAction ε hε fun g t => h.carriesTerm_movedTerm g z t)
    (by rintro z _ ⟨β, rfl⟩; rfl)

/-- **The limits stay invertible** for small weights. -/
theorem eventually_staysInvertible (hT : SolvableOperator (freeOperator hn)) (x : D.Monopole) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), StaysInvertible b η x := by
  obtain ⟨g, hg, h1⟩ := (h.hasGap x 1).exists_pos hT.toRegularOperator
  filter_upwards [Ioo_mem_nhdsGT hg] with η hη s
  exact (isInvertible_line_iff _).2
    (isInvertible_evolution_limitPath (hT := hT) (h.hasGap x) h1 hη.1.le hη.2 s)

/-- **The normal form is continued** to the operators of the blow-up. -/
theorem exists_orientsMoving (hD : D.HasRegularLines) {ε : ℝ} {hε : ε * ε = 1}
    {ρ τ : D.Label → D.Label →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hρ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts ε hε a)
      (fun s t : D.Label => D.lines ε hε s.term t.term) D.jetTurns D.lpTurns (range .inr) τ ρ) :
    ∃ ς : I → D.Label → D.Label →
        BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume),
      (∀ z, IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts ε hε a)
        (fun s t => D.lines ε hε (movedTerm b η z s) (movedTerm b η z t)) D.jetTurns D.lpTurns
          (range .inr) τ (ς z)) ∧
      (∀ s t, IsMultiple 1 (D.lines ε hε s.term t.term) (ρ s t) (ς 0 s t)) ∧
      ∀ s t, ∃ K, OrientsMoving K
        (fun z => D.lines ε hε (movedTerm b η z s) (movedTerm b η z t)) fun z => ς z s t :=
  h.exists_orientsMoving_of_eq hD (funext fun t => (h.movedTerm_zero t).symm) hρ

end ArePointPaths

end FurtherProofs.MonopoleKnot.SliceDatum
