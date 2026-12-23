/-
Generic parameters for which the solutions of a family of equations have no relations on the slices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.MeagreRelations
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.MeagreSolutions

/-!
# Relations on slices for generic parameters

The perturbation of a family of equations is on an end a multiple of the gradient of a slice term,
which depends on the parameters.  For generic parameters no solution has one of the relations
`SliceTerm.IsSpanned` and `SliceTerm.IsTied` at all times of an interval, if the parameters are rich
at one of these times.

## Main definition

* `FurtherProofs.Orbifold.Problem.IsRichAt`: rich parameters at a slice.

## Main result

* `FurtherProofs.Orbifold.Problem.exists_isGδ_forall_not_isRichAt`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (ImaginaryForm toForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Problem

/-- The derivative of a translate. -/
private theorem hasStrictFDerivAt_comp_sub {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W} {L : V →L[ℝ] W}
    (h : HasStrictFDerivAt f L 0) (a : V) : HasStrictFDerivAt (fun x => f (x - a)) L a :=
  HasStrictFDerivAt.comp a (by rwa [id, sub_self]) ((hasStrictFDerivAt_id a).sub_const a)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {Λ Q Φ X : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup X]
  [NormedSpace ℝ X] (P : Problem F.theory (Λ × Q) Φ)

/-- **The parameters in `Q` are rich** at the slice of the solution `z` at the time `t`, if the
perturbation of the slices is given by the values `V` at the sequence `y`: there are parameters with
given products with finitely many one-forms, which are independent up to infinitesimal gauge
transformations, and with small effect on the linearised problem. -/
def IsRichAt (e : F.End J) (V : {B : SmoothSection e.bundle.forms // e.bundle.IsConnection B} →
      X →L[ℝ] SmoothSection e.bundle.imaginaryPairs) (y : Λ × Q → X)
    (z : (Λ × Q) × (M → FormSpace)) (t : ℝ) : Prop :=
  ∀ B : {B : SmoothSection e.bundle.forms // e.bundle.IsConnection B}, ⇑B.1 = e.slice z.2 t →
    ∀ (m : ℕ) (b : Fin m → e.toEnd.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
      (hb : ∀ i, e.bundle.IsConnection (b i)), (∀ (c : Fin m → ℝ) (ξ : e.toEnd.Slice → ℍ[ℝ]),
        e.bundle.IsTest ξ → e.bundle.covForm B.1 ξ = ∑ i, c i • b i → c = 0) →
      ∀ δ > 0, ∃ q : Fin m → Q,
        (∀ j k, ⟪V B (fderiv ℝ y z.1 (0, q k)), formPair (hb j)⟫ = if j = k then 1 else 0) ∧
          ∀ k, ‖P.linearization z ((0, q k), 0)‖ ≤ δ

variable {P} [T2Space M] {K : Set ((Λ × Q) × (M → FormSpace))} [P.IsInvariant K]

/-- **No relations on slices for generic parameters**: the parameters are not rich at a slice of a
solution with parameter `l` if near this slice the gradient of the slice term `S (y l)` has one of
the relations with `R`. -/
theorem exists_isGδ_forall_not_isRichAt [SigmaCompactSpace M] [FiniteDimensional ℝ Λ]
    [CompleteSpace Q] [SecondCountableTopology Q] [CompleteSpace Φ] {κ : Type*} [Finite κ]
    {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε) [∀ k, Finite (N k).CriticalClass]
    (h : ∀ z : P.SolutionSpace K, (∃ x, z.field ∈ W.withLimits x) →
      ∃ Ψ : (Λ × Q) × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume × Φ,
        HasStrictFDerivAt Ψ (P.linearization (z.parameter, z.field)) 0 ∧
        (P.linearization (z.parameter, z.field) ∘L
          .inr ℝ (Λ × Q) F.imaginaryForms.jets).IsFredholm ∧
        ∀ U ∈ 𝓝 0, ∀ᶠ y in 𝓝 z, ∃ x ∈ U, Ψ x = 0 ∧ ∃ g : F.boundedGaugeGroup,
          F.theory.IsTranslate (z.parameter, z.field) x ((g • y).parameter, (g • y).field))
    {e : F.End J} [ConnectedSpace e.toEnd.Slice]
    {V : {B : SmoothSection e.bundle.forms // e.bundle.IsConnection B} →
      X →L[ℝ] SmoothSection e.bundle.imaginaryPairs} {C : ℝ≥0} (hV : LipschitzWith C V)
    {S : X → SliceTerm e.bundle} (hS : ∀ B x, V B x = (S x).gradientPair B.2)
    {y : Λ × Q → X} (hy : ContDiff ℝ 1 y) (R : SliceTerm e.bundle) :
    ∃ G : Set Q, IsGδ G ∧ Dense G ∧ ∀ z : P.SolutionSpace K, (∃ x, z.field ∈ W.withLimits x) →
      z.parameter.2 ∈ G → ∀ r₁ r₂ D : ℝ, (∀ t ∈ Ioo r₁ r₂, 0 < e.toEnd.sign * t ∧
        ∀ hA : e.bundle.IsConnection (e.slice z.field t),
          R.IsSpanned D (e.slice z.field t) ((S (y z.parameter)).toFun (e.slice z.field t)) ∨
            R.IsTied D hA ((S (y z.parameter)).isConnection hA)) →
        ∀ t ∈ Ioo r₁ r₂, ¬P.IsRichAt e V y (z.parameter, z.field) t := by
  -- the relations at all times of an interval
  let A (i : (ℝ × ℝ) × ℝ) : Set (P.SolutionSpace K) := {z | ∀ t ∈ Ioo i.1.1 i.1.2,
    0 < e.toEnd.sign * t ∧ ∀ hA : e.bundle.IsConnection (e.slice z.field t),
      R.IsSpanned i.2 (e.slice z.field t) ((S (y z.parameter)).toFun (e.slice z.field t)) ∨
        R.IsTied i.2 hA ((S (y z.parameter)).isConnection hA)}
  have hA (i) (g : F.boundedGaugeGroup) (z) (hz : z ∈ A i) : g • z ∈ A i := fun t ht => by
    obtain ⟨h1, h2⟩ := hz t ht
    refine ⟨h1, ?_⟩
    have h3 : e.slice (g • z).field t = e.bundle.gaugeTransform _ (e.slice z.field t) :=
      e.slice_gaugeTransform (g⁻¹).1.2.1 z.field h1
    have h4 := e.isConnection_slice z.isSolution.isField.1 h1
    have h5 := e.slice_mem_gaugeGroup (g⁻¹).1.2 h1
    rw [h3]
    exact fun hA => (h2 h4).imp (·.gaugeTransform h4 h5) (·.gaugeTransform h5)
  let C (i : (ℚ × ℚ) × ℕ) : Set (P.SolutionSpace K) := A ((i.1.1, i.1.2), i.2) ∩
    {z | ∃ g : F.boundedGaugeGroup, ∃ t ∈ Ioo (i.1.1 : ℝ) i.1.2,
      P.IsRichAt e V y (z.parameter, (g • z).field) t}
  have hC (i) (g : F.boundedGaugeGroup) (z) (hz : z ∈ C i) : g • z ∈ C i :=
    let ⟨k, t, ht, hr⟩ := hz.2
    ⟨hA _ g z hz.1, k * g⁻¹, t, ht, by rwa [smul_smul, inv_mul_cancel_right]⟩
  have hm (i) (z) (hz : z ∈ C i) (hx : ∃ x, z.field ∈ W.withLimits x) : ∃ U ∈ 𝓝 z,
      IsMeagre ((fun y : P.SolutionSpace K => y.parameter.2) '' (U ∩ C i)) := by
    obtain ⟨hz, g, t, ht, hr⟩ := hz
    obtain ⟨x, A₀, r, hA₀, hx, hr'⟩ := hx
    have ht0 := (hz t ht).1
    obtain ⟨Ψ, h1, h2, h3⟩ := h (g • z)
      ⟨x, A₀, r, hA₀, hx.of_isGaugeEquivalent ⟨_, (g⁻¹).1.2, rfl⟩, hr'⟩
    have h4 := e.isConnection_slice (g • z).isSolution.isField.1 ht0
    have h6 : ⟨.mk _ _ h4.1, h4⟩ ∈ sliceValues e (g • z).field t 0 :=
      ⟨0, .zero, congrArg (e.slice · t) (funext fun x => by simp)⟩
    obtain ⟨O, hO, hOm⟩ := SliceTerm.exists_isMeagre_of_isSpanned_or_isTied R i.2
      (hasStrictFDerivAt_comp_sub h1 (z.parameter, 0)) h2 hV (S := sliceValues e (g • z).field t) h6
      (fun _ _ _ _ => dist_le_of_mem_sliceValues ht0)
      (hy.contDiffAt.hasStrictFDerivAt one_ne_zero) (hr _ rfl)
    obtain ⟨U, hU, hUm⟩ := exists_isMeagre_of_slice (g • z) h3 ht0 (hA ((_, _), _))
      (R := fun p B => R.IsSpanned i.2 B.1 ((S (y p)).toFun B.1) ∨
        R.IsTied i.2 B.2 ((S (y p)).isConnection B.2))
      (fun w hw ⟨B, hB⟩ h7 => by
        have h8 := (hw t ht).2
        rw [← h7] at h8
        exact h8 hB)
      ⟨O, hO, by
        refine hOm.mono (image_mono ?_)
        rintro x ⟨hx, hx', B, hB, h7⟩
        exact ⟨hx, hx', B, hB, S (y x.1), hS B _, h7⟩⟩
    refine ⟨(g • ·) ⁻¹' U, (continuous_const_smul g).continuousAt.preimage_mem_nhds hU,
      hUm.mono ?_⟩
    rintro _ ⟨w, ⟨hw, hw'⟩, rfl⟩
    exact ⟨g • w, ⟨hw, hA _ g w hw'.1⟩, rfl⟩
  obtain ⟨G, hG, hGd, h1⟩ := exists_isGδ_forall_notMem W hC hm
  refine ⟨G, hG, hGd, fun z hz hzG r₁ r₂ D hD t ht hr => ?_⟩
  obtain ⟨q₁, h2, h3⟩ := exists_rat_btwn ht.1
  obtain ⟨q₂, h4, h5⟩ := exists_rat_btwn ht.2
  obtain ⟨n, hn⟩ := exists_nat_ge D
  refine h1 ((q₁, q₂), n) z ⟨fun s hs => ?_, 1, t, ⟨h3, h4⟩, by rwa [one_smul]⟩ hz hzG
  exact (hD s ⟨h2.trans hs.1, hs.2.trans h5⟩).imp_right fun h6 hA => (h6 hA).imp
    (fun ⟨p, q, hp, hq, h7⟩ => ⟨p, q, hp.trans hn, hq.trans hn, h7⟩)
    fun ⟨p, q, r, hp, hq, hr, h7⟩ => ⟨p, q, r, hp.trans hn, hq.trans hn, hr.trans hn, h7⟩

end FurtherProofs.Orbifold.Problem
