/-
Signs of the linearised Seiberg-Witten equations on four-manifolds with ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.EndNeck
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Coherent
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Part
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Cylinder
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.PairAction
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Equation

/-!
# Signs of monopoles on manifolds with ends

For each choice of limits at the ends of a four-manifold let the linearised Seiberg-Witten equations
be oriented at the solutions.  If a trajectory is joined to an end, the limit at this end changes.
The orientations are coherent with those of the cylinders over the ends if the signs multiply, where
the later one of the two stands first.  One more sign comes from the order of the ends.  Here the
gauge is fixed: the pairs tend to given monopoles on the slices, and a trajectory is joined to an
end where both tend to the same one.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.Signs P K`: orientations of the linearised
  equations at the solutions in `K`.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.Signs.IsInvariant`: gauge transformations keep
  the signs.
* `FurtherProofs.MonopoleKnot.SliceDatum.Signs N`: orientations on the cylinder over `N`, for all
  limits.
* `FurtherProofs.MonopoleKnot.SliceDatum.Monopole N`: the allowed monopoles on the slice.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.near W B`: the pairs which tend to the monopoles
  `B` at the ends.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.IsCoherent`: coherent orientations.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsCoherent`: coherent orientations on a cylinder.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ]

namespace SpincBundle.Family

/-- The solutions in `K` of the equations of a family. -/
abbrev solutions (P : S.Family Λ) (K : Set (M → PairSpace)) : Set (Λ × (M → PairSpace)) :=
  (P.problem fun _ _ => ()).solutions {z | z.2 ∈ K}

/-- Orientations of the linearised equations of a family at the solutions in `K`. -/
abbrev Signs (P : S.Family Λ) (K : Set (M → PairSpace)) : Type _ :=
  (P.problem fun _ _ => ()).Signs (P.solutions K)

/-- Gauge transformations keep the signs. -/
def Signs.IsInvariant [BoundarylessManifold I M] [T2Space M] {P : S.Family Λ}
    {K : Set (M → PairSpace)} (o : P.Signs K) : Prop :=
  ∀ (g : boundedGaugeGroup T) (z z' : T.FieldSpace (P.solutions K)),
    z'.1 = (z.1.1, turn g z.1.2) → ∀ {p q : ℕ}
      {L : S.pairs.jets × (Fin p → ℝ) →L[ℝ] Lp PairSpace 2 T.volume × (Fin q → ℝ)},
      corner L = (P.problem fun _ _ => ()).fieldOperator z.1 → L.IsInvertible →
        o.sign z' (carried (turnJets S g) (turnLp g).toContinuousLinearEquiv L) = o.sign z L

end SpincBundle.Family

namespace SliceDatum

/-- Orientations of the linearised equations on the cylinder over `N`, for all limits. -/
abbrev Signs (N : SliceDatum) : Type _ :=
  ∀ x, (N.family Unit).Signs (withLimits N.cylinder.toEnd x)

variable {N : SliceDatum}

/-- The limits `s` and `t` on the cylinder over `N`. -/
def limits (s t : N.CriticalClass) :
    ∀ k : Unit ⊕ Unit, (Sum.elim (fun _ => N) (fun _ => N) k).CriticalClass
  | .inl _ => s
  | .inr _ => t

variable (N) in
/-- The allowed monopoles on the slice. -/
abbrev Monopole : Type := {x : MonopoleFloer.Field N.Slice // N.IsGenerator x}

/-- The critical class of a monopole. -/
def Monopole.toClass (x : N.Monopole) : N.CriticalClass :=
  ⟨Quot.mk _ ⟨blowUp N.frame x.1, x.2.isCriticalPoint⟩, x.1, x.2.mem_allowed,
    x.2.isCriticalPoint, rfl⟩

theorem Monopole.isRepresentedBy (x : N.Monopole) : x.toClass.IsRepresentedBy x.1 :=
  ⟨x.2.isCriticalPoint, rfl⟩

end SliceDatum

namespace SpincBundle.Ends

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {κ : Type*}
  {N : κ → SliceDatum} {ε : κ → ℝ} (W : S.Ends N ε) (k : κ)

/-- Pairs are cut far out on the end `k` into pairs over the manifold and over the cylinder. -/
def pieces : Ioi (0 : ℝ) → Pieces S.pairs.jets (Lp PairSpace 2 T.volume)
    (S.pairs.jets × (N k).spinc.pairs.jets)
    (Lp PairSpace 2 T.volume × Lp PairSpace 2 (N k).metric.cylinder.volume) :=
  W.isEndSystem.pieces k PairSpace
    (fun c => isIdentification_pairs ((sliceSpinors (N k).isLocalFrameOn (N k).contMDiff_field
      (N k).field_ne_zero).toMetricBundle.isIdentification_translate c))
    (isIdentification_pairs (W.isIdentification_plus k))

/-- The same with the cylinder in the first place. -/
def piecesSwap : Ioi (0 : ℝ) → Pieces S.pairs.jets (Lp PairSpace 2 T.volume)
    ((N k).spinc.pairs.jets × S.pairs.jets)
    (Lp PairSpace 2 (N k).metric.cylinder.volume × Lp PairSpace 2 T.volume) :=
  W.isEndSystem.piecesSwap k PairSpace
    (fun c => isIdentification_pairs ((sliceSpinors (N k).isLocalFrameOn (N k).contMDiff_field
      (N k).field_ne_zero).toMetricBundle.isIdentification_translate c))
    (isIdentification_pairs (W.isIdentification_plus k))

/-- The sign of a change of the limit `x k` to `s`.  It belongs to the order `r` of the ends on each
side and to the degrees `d` of the limits. -/
def changeSign (_ : S.Ends N ε) (r : κ → ℕ) (d : ∀ k, (N k).CriticalClass → ZMod 2)
    (x : ∀ k, (N k).CriticalClass) (k : κ) (s : (N k).CriticalClass) : ℤ :=
  (-1) ^ ((d k (x k) + d k s) * ∑ᶠ (j) (_ : ε j = ε k ∧ r j < r k), d j (x j)).val

/-- The pairs near one which is constant with the slice `B k` far out on the end `k`. -/
def near (B : ∀ k, (N k).Monopole) : Set (M → PairSpace) :=
  {v | ∃ v₀ R, S.pairs.IsSmooth v₀ ∧ T.IsNear v v₀ ∧
    ∀ k t, R < ε k * t → (W.toEnd k).time v₀ t = 0 ∧ (W.toEnd k).slice v₀ t = (B k).1}

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
theorem near_subset (B : ∀ k, (N k).Monopole) :
    W.near B ⊆ withLimits W.toEnd fun k => (B k).toClass := fun v ⟨v₀, R, hv₀, h, hB⟩ =>
  ⟨v₀, v, R, hv₀, (equivalence_isGaugeEquivalent T).refl v, h,
    fun k => ⟨(B k).1, (B k).isRepresentedBy, hB k⟩⟩

/-- The orientations at the parameters in `U` and at the solutions which tend to `B`. -/
def nearSigns {P : S.Family Λ} (o : ∀ x, P.Signs (withLimits W.toEnd x)) (U : Set Λ)
    (B : ∀ k, (N k).Monopole) : (P.problem fun _ _ => ()).Signs
      ((P.problem fun _ _ => ()).solutions {z | z.1 ∈ U ∧ z.2 ∈ W.near B}) :=
  Problem.Signs.mono (o fun k => (B k).toClass) fun _ hz => ⟨hz.1, W.near_subset B hz.2.2⟩

open Classical in
/-- The orientations `o` of the linearised equations of the family `P` are **coherent** with the
orientations `o₀` over the cylinders. -/
structure IsCoherent (r : κ → ℕ) (d : ∀ k, (N k).CriticalClass → ZMod 2) (o₀ : ∀ k, (N k).Signs)
    (P : S.Family Λ) (o : ∀ x, P.Signs (withLimits W.toEnd x)) : Prop where
  isInvariant (x : ∀ k, (N k).CriticalClass) : (o x).IsInvariant
  incoming (l : Λ) (B : ∀ k, (N k).Monopole) {k : κ} (C : (N k).Monopole) : ε k = -1 → ∃ U ∈ 𝓝 l,
    Orientation.IsGlued atTop (W.pieces k)
      (fun _ _ _ => W.changeSign r d (fun j => (B j).toClass) k C.toClass)
      (fun _ => W.nearSigns o U (update B k C)) (W.nearSigns o U B)
      ((N k).cylinder.nearSigns (o₀ k) univ fun | .inl _ => C | .inr _ => B k)
  outgoing (l : Λ) (B : ∀ k, (N k).Monopole) {k : κ} (C : (N k).Monopole) : ε k = 1 → ∃ U ∈ 𝓝 l,
    Orientation.IsGlued atTop (W.piecesSwap k)
      (fun _ _ _ => W.changeSign r d (fun j => (B j).toClass) k C.toClass)
      (fun _ => W.nearSigns o U (update B k C))
      ((N k).cylinder.nearSigns (o₀ k) univ fun | .inl _ => B k | .inr _ => C)
      (W.nearSigns o U B)

end SpincBundle.Ends

/-- The orientations on the cylinder are coherent with themselves. -/
def SliceDatum.IsCoherent {N : SliceDatum} (d : N.CriticalClass → ZMod 2) (o : N.Signs) : Prop :=
  N.cylinder.IsCoherent (fun _ => 0)
    (fun | .inl _ => d | .inr _ => d) (fun | .inl _ => o | .inr _ => o) (N.family Unit) o

end FurtherProofs.MonopoleKnot
