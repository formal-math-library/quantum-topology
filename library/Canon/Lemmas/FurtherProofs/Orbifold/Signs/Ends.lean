/-
Signs of the linearised equations on four-manifolds with ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Coherent
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Turn
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationForms
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.FormAction
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.EndNeck
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Fields

/-!
# Signs on manifolds with ends

For each choice of limits at the ends of a four-manifold let the linearised equations at the
connections with these limits be oriented.  If a trajectory is joined to an end, the limit at this
end changes.  The orientations are coherent with those of the cylinders over the ends if the signs
multiply, where the later one of the two stands first.  One more sign comes from the order of the
ends.  Here the connections are gauge fixed: they tend to given critical connections, and a
trajectory is joined to an end where both tend to the same one.

## Main definitions

* `FurtherProofs.Orbifold.Family.Signs P S`: orientations of the linearised equations at the
  connections in `S`.
* `FurtherProofs.Orbifold.Family.Signs.IsInvariant`: gauge transformations keep the signs.
* `FurtherProofs.Orbifold.SliceDatum.Signs N`: orientations on the cylinder over `N`, for all
  limits.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.near W B`: the connections which tend to the
  critical connections `B` at the ends.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsCoherent`: coherent orientations.
* `FurtherProofs.Orbifold.SliceDatum.IsCoherent`: coherent orientations on a cylinder.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (ImaginaryForm Orientation Pieces carried corner)

open FurtherProofs.InstantonKnot (liftForm)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ]

namespace Problem.Signs

open FurtherProofs.InstantonKnot (ImaginaryForm Orientation Pieces carried corner)

open FurtherProofs.InstantonKnot (liftForm)

variable {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D]
  [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D} {Φ Ψ : Type*}
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ]
  {P : Problem 𝒯 Λ Φ} {K K' : Set (Λ × (M → V))}

/-- The orientations at the fields of a part of `K`. -/
def mono (o : P.Signs K) (h : K' ⊆ K) : P.Signs K' :=
  o.comap (f := fun z : T.FieldSpace K' => (⟨z.1, h z.2⟩ : T.FieldSpace K))
    (Isometry.continuous fun _ _ => rfl)

omit [I.Boundaryless] in
theorem sgn_mono [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Ψ] (o : P.Signs K) (h : K' ⊆ K)
    {z : Λ × (M → V)} (hz : z ∈ K') (L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Ψ) :
    (o.mono h).sgn z L = o.sgn z L := by
  rw [sgn, sgn, dif_pos hz, dif_pos (h hz)]
  rfl

end Problem.Signs

namespace Family

open FurtherProofs.InstantonKnot (ImaginaryForm Orientation Pieces carried corner)

open FurtherProofs.InstantonKnot (liftForm)

/-- Orientations of the linearised equations of a family at the connections in `S`. -/
abbrev Signs (P : Family F Λ) (S : Set (M → FormSpace)) : Type _ :=
  (P.problem fun _ _ => ()).Signs {z | z.2 ∈ S}

/-- Gauge transformations keep the signs. -/
def Signs.IsInvariant [T2Space M] {P : Family F Λ}
    {S : Set (M → FormSpace)} (o : P.Signs S) : Prop :=
  ∀ (g : F.boundedGaugeGroup) (z z' : T.FieldSpace {z : Λ × (M → FormSpace) | z.2 ∈ S}),
    F.theory.IsField z.1.2 → z'.1 = (z.1.1, F.gaugeTransform (fun x => (g.1.1 x)⁻¹) z.1.2) →
    ∀ {p q : ℕ} {L : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)},
      corner L = (P.problem fun _ _ => ()).fieldOperator z.1 → L.IsInvertible →
        o.sign z' (carried (QuaternionBundle.conjugateJets g)
          (QuaternionBundle.conjugateLp g.1).toContinuousLinearEquiv L) =
          o.sign z L

end Family

namespace SliceDatum

open FurtherProofs.InstantonKnot (ImaginaryForm Orientation Pieces carried corner)

open FurtherProofs.InstantonKnot (liftForm)

/-- Orientations of the linearised equations on the cylinder over `N`, for all limits. -/
abbrev Signs (N : SliceDatum J) : Type _ := ∀ x, (N.family Unit).Signs (N.cylinder.withLimits x)

variable {N : SliceDatum J}

/-- The limits `s` and `t` on the cylinder over `N`. -/
def limits (s t : N.CriticalClass) :
    ∀ k : Fin 1 ⊕ Fin 1, (Sum.elim (fun _ => N) (fun _ => N) k).CriticalClass
  | .inl _ => s
  | .inr _ => t

end SliceDatum

namespace QuaternionBundle.Ends

open FurtherProofs.InstantonKnot (ImaginaryForm Orientation Pieces carried corner)

open FurtherProofs.InstantonKnot (liftForm)

variable [SigmaCompactSpace M] [T2Space M] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  (W : F.Ends N ε) (k : κ)

/-- Forms are cut far out on the end `k` into forms over the manifold and over the cylinder. -/
def pieces : Ioi (0 : ℝ) → Pieces F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)
    (F.imaginaryForms.jets × (N k).bundle.cylinder.imaginaryForms.jets)
    (Lp (ImaginaryForm 4) 2 T.volume × Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume) :=
  W.isEndSystem.pieces k (ImaginaryForm 4)
    (fun c => ((N k).bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _)
    ((W.endAt k).isIdentification.forms.restrict _ _)

/-- The same with the cylinder in the first place. -/
def piecesSwap : Ioi (0 : ℝ) → Pieces F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)
    ((N k).bundle.cylinder.imaginaryForms.jets × F.imaginaryForms.jets)
    (Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume × Lp (ImaginaryForm 4) 2 T.volume) :=
  W.isEndSystem.piecesSwap k (ImaginaryForm 4)
    (fun c => ((N k).bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _)
    ((W.endAt k).isIdentification.forms.restrict _ _)

/-- The sign of a change of the limit `x k` to `s`.  It belongs to the order `r` of the ends on each
side and to the degrees `d` of the limits. -/
def changeSign (_ : F.Ends N ε) (r : κ → ℕ) (d : ∀ k, (N k).CriticalClass → ZMod 2)
    (x : ∀ k, (N k).CriticalClass) (k : κ) (s : (N k).CriticalClass) : ℤ :=
  (-1) ^ ((d k (x k) + d k s) * ∑ᶠ (j) (_ : ε j = ε k ∧ r k < r j), d j (x j)).val

/-- The connections near one which is equal to `B k` far out on the end `k`. -/
def near (B : ∀ k, {B // (N k).term.IsCritical B}) : Set (M → FormSpace) :=
  {A | ∃ A₀ R, F.IsConnection A₀ ∧ T.IsNear A A₀ ∧
    ∀ k t y, R < ε k * t → A₀ ((W.endAt k).map (t, y)) = liftForm ((B k).1 y)}

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem near_subset (B : ∀ k, {B // (N k).term.IsCritical B}) :
    W.near B ⊆ W.withLimits fun k => ⟦B k⟧ := fun _ ⟨A₀, R, hA₀, h, hB⟩ =>
  ⟨A₀, R, hA₀, .of_isNear h, fun k => ⟨B k, rfl, hB k⟩⟩

/-- The orientations at the parameters in `U` and at the connections which tend to `B`. -/
def nearSigns {P : Family F Λ} (o : ∀ x, P.Signs (W.withLimits x)) (U : Set Λ)
    (B : ∀ k, {B // (N k).term.IsCritical B}) :
    (P.problem fun _ _ => ()).Signs {z | z.1 ∈ U ∧ z.2 ∈ W.near B} :=
  (o fun k => ⟦B k⟧).mono fun _ hz => W.near_subset B hz.2

open Classical in
/-- The orientations `o` of the linearised equations of the family `P` are **coherent** with the
orientations `o₀` over the cylinders. -/
structure IsCoherent (r : κ → ℕ) (d : ∀ k, (N k).CriticalClass → ZMod 2) (o₀ : ∀ k, (N k).Signs)
    (P : Family F Λ) (o : ∀ x, P.Signs (W.withLimits x)) : Prop where
  isInvariant (x : ∀ k, (N k).CriticalClass) : (o x).IsInvariant
  incoming (l : Λ) (B : ∀ k, {B // (N k).term.IsCritical B}) {k : κ}
    (C : {B // (N k).term.IsCritical B}) : ε k = -1 → ∃ U ∈ 𝓝 l,
      InstantonKnot.Orientation.IsGlued atTop (W.pieces k)
        (fun _ _ _ => W.changeSign r d (fun j => ⟦B j⟧) k ⟦C⟧)
        (fun _ => W.nearSigns o U (update B k C)) (W.nearSigns o U B)
        ((N k).cylinder.nearSigns (o₀ k) univ fun | .inl _ => C | .inr _ => B k)
  outgoing (l : Λ) (B : ∀ k, {B // (N k).term.IsCritical B}) {k : κ}
    (C : {B // (N k).term.IsCritical B}) : ε k = 1 → ∃ U ∈ 𝓝 l,
      InstantonKnot.Orientation.IsGlued atTop (W.piecesSwap k)
        (fun _ _ _ => W.changeSign r d (fun j => ⟦B j⟧) k ⟦C⟧)
        (fun _ => W.nearSigns o U (update B k C))
        ((N k).cylinder.nearSigns (o₀ k) univ fun | .inl _ => B k | .inr _ => C)
        (W.nearSigns o U B)

end QuaternionBundle.Ends

/-- The orientations on the cylinder are coherent with themselves. -/
def SliceDatum.IsCoherent {N : SliceDatum J} (d : N.CriticalClass → ZMod 2) (o : N.Signs) : Prop :=
  N.cylinder.IsCoherent (fun _ => 0)
    (fun | .inl _ => d | .inr _ => d) (fun | .inl _ => o | .inr _ => o) (N.family Unit) o

end FurtherProofs.Orbifold
