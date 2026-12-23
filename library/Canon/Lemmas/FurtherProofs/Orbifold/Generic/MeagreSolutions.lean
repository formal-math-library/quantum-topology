/-
Generic parameters for which the solutions of a family of equations avoid given sets.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.CountableClasses
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.MeagreParameters
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.SliceTrace
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.GaugeAction
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Dimension
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndSlices

/-!
# Solutions for generic parameters

A family of equations on a four-dimensional orbifold with ends depends on parameters.  If the
solutions in each of countably many gauge invariant sets locally have meagre parameters, then for
generic parameters there are no solutions in these sets.  Whether the parameters near a solution are
meagre can be seen in a slice of the gauge group.

## Main results

* `FurtherProofs.Orbifold.Problem.exists_isGδ_forall_notMem`: generic parameters.
* `FurtherProofs.Orbifold.Problem.exists_isMeagre_of_slice`: sets of solutions which are given by
  a condition on one slice of an end.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (ImaginaryForm toForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {Λ Q Φ : Type*} [NormedAddCommGroup Λ] [NormedAddCommGroup Φ] {P : Problem F.theory Λ Φ}
  {K : Set (Λ × (M → FormSpace))} [P.IsInvariant K]

/-- **Generic parameters**: there are no solutions in countably many gauge invariant sets, if the
parameters of the solutions in these sets are locally meagre. -/
theorem exists_isGδ_forall_notMem [SigmaCompactSpace M] [SecondCountableTopology Λ]
    [TopologicalSpace Q] [BaireSpace Q] {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ}
    (W : F.Ends N ε) [∀ k, Finite (N k).CriticalClass] {π : Λ → Q} {ι : Type*} [Countable ι]
    {C : ι → Set (P.SolutionSpace K)} (hC : ∀ i (g : F.boundedGaugeGroup), ∀ z ∈ C i, g • z ∈ C i)
    (h : ∀ i, ∀ z ∈ C i, (∃ x, z.field ∈ W.withLimits x) →
      ∃ U ∈ 𝓝 z, IsMeagre ((fun y : P.SolutionSpace K => π y.parameter) '' (U ∩ C i))) :
    ∃ G : Set Q, IsGδ G ∧ Dense G ∧
      ∀ i, ∀ z ∈ C i, (∃ x, z.field ∈ W.withLimits x) → π z.parameter ∉ G := by
  choose 𝒜 h𝒜 hc hA using fun x : ∀ k, (N k).CriticalClass =>
    exists_countable_inClass W.isEndSystem x
  have hx (x : ∀ k, (N k).CriticalClass) (A₀ : 𝒜 x) {A : M → FormSpace} (hA : F.IsConnection A)
      (hn : T.IsNear A A₀) : A ∈ W.withLimits x :=
    let ⟨_, R, hR⟩ := hc x A₀ A₀.2
    ⟨A₀, R, (hc x A₀ A₀.2).1, .of_isNear hn, hR⟩
  -- the solutions near one connection
  have h1 (p : Σ x, 𝒜 x) : ∃ G : Set Q, IsGδ G ∧ Dense G ∧ ∀ i, ∀ z ∈ C i,
      T.IsNear z.field p.2 → π z.parameter ∉ G := by
    have := SolutionSpace.secondCountableTopology (P := P) (K := K) p.2.1
    obtain ⟨G, hG, hGd, h2⟩ := Orbifold.exists_isGδ_forall_notMem
      (S := {z : P.SolutionSpace K // T.IsNear z.field p.2}) (π := fun z => π z.1.parameter)
      (C := fun i => Subtype.val ⁻¹' C i) fun i z hz => by
        obtain ⟨U, hU, hUC⟩ := h i z.1 hz ⟨p.1, hx _ p.2 z.1.isSolution.isField.1 z.2⟩
        refine ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt.preimage_mem_nhds hU,
          hUC.mono ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨y.1, hy, rfl⟩
    exact ⟨G, hG, hGd, fun i z hz hn => h2 i ⟨z, hn⟩ hz⟩
  choose G hG hGd h2 using h1
  have := fun x => (h𝒜 x).to_subtype
  refine ⟨⋂ p, G p, .iInter hG, dense_iInter_of_Gδ hG hGd, fun i z hz ⟨x, hzx⟩ hw => ?_⟩
  obtain ⟨A₀, hA₀, u, hu, hn⟩ := hA x _ hzx
  have hA' : F.theory.IsField (F.gaugeTransform u z.field) := by
    obtain ⟨h4, R, hR⟩ := hc x A₀ hA₀
    obtain ⟨B, hB⟩ := W.exists_norm_le h4 hR
    obtain ⟨B', hB'⟩ := hn.exists_norm_le
    exact ⟨z.isSolution.isField.1.gaugeTransform hu, B' + B, fun y =>
      (norm_le_norm_sub_add _ (A₀ y)).trans (add_le_add (hB' y) (hB y))⟩
  obtain ⟨g, hg⟩ := SolutionSpace.exists_smul_eq_iff.2 (⟨rfl, u, hu, rfl⟩ : z.parameter =
    SolutionSpace.parameter (⟨_, IsInvariant.mem_solutions z.2 hA' ⟨u, hu, rfl⟩⟩ :
      P.SolutionSpace K) ∧ _)
  exact h2 ⟨x, A₀, hA₀⟩ i (g • z) (hC i g z hz) (hg ▸ hn) (mem_iInter.1 hw _)

/-- The slices at the time `t` of the connections near `A` which are given by a variation. -/
def sliceValues (e : F.End J) (A : M → FormSpace) (t : ℝ) (K : F.imaginaryForms.jets) :
    Set {B : SmoothSection e.bundle.forms // e.bundle.IsConnection B} :=
  {B | ∃ w, F.imaginaryForms.IsJet K.1 w ∧ ⇑B.1 = e.slice (A + fun x => toForm (w x)) t}

omit [T2Space M] in
/-- The slices depend on the variation in a Lipschitz way. -/
theorem dist_le_of_mem_sliceValues {e : F.End J} {A : M → FormSpace} {t : ℝ}
    (ht : 0 < e.toEnd.sign * t) {K K' : F.imaginaryForms.jets}
    {B B' : {B : SmoothSection e.bundle.forms // e.bundle.IsConnection B}}
    (hB : B ∈ sliceValues e A t K) (hB' : B' ∈ sliceValues e A t K') :
    dist B B' ≤ (2 : ℝ≥0) * ‖K - K'‖ := by
  obtain ⟨w, hw, hwB⟩ := hB
  obtain ⟨w', hw', hwB'⟩ := hB'
  have h1 := e.eLpNorm_slice_le ht (hw.sub hw')
  have h2 : e.slice (fun x => toForm (w x - w' x)) t = ⇑(B.1 - B'.1) := by
    rw [SmoothSection.coe_sub, hwB, hwB']
    funext y
    refine PiLp.ext fun i => ?_
    show toForm (w _ - w' _) i.succ = (A _ + toForm (w _)) i.succ - (A _ + toForm (w' _)) i.succ
    simp
  rw [h2, SmoothSection.eLpNorm_eq] at h1
  have h3 : ‖B.1 - B'.1‖ₑ ≤ ((2 * ‖K - K'‖₊ : ℝ≥0) : ℝ≥0∞) := h1.trans_eq (by
    rw [ENNReal.coe_mul]
    rfl)
  exact (dist_eq_norm B.1 B'.1).trans_le (enorm_le_coe.1 h3)

/-- **Sets of solutions which are given by a condition on a slice** of an end have meagre parameters
near the solution `z`, if this holds for the zeros of the equation with gauge fixing. -/
theorem exists_isMeagre_of_slice {Λ Q : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedSpace ℝ Φ] {P : Problem F.theory (Λ × Q) Φ}
    {K : Set ((Λ × Q) × (M → FormSpace))} [P.IsInvariant K] (z : P.SolutionSpace K)
    {Ψ : (Λ × Q) × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hΨ : ∀ U ∈ 𝓝 0, ∀ᶠ y in 𝓝 z, ∃ x ∈ U, Ψ x = 0 ∧ ∃ g : F.boundedGaugeGroup,
      F.theory.IsTranslate (z.parameter, z.field) x ((g • y).parameter, (g • y).field))
    {e : F.End J} {t : ℝ} (ht : 0 < e.toEnd.sign * t) {C : Set (P.SolutionSpace K)}
    (hC : ∀ g : F.boundedGaugeGroup, ∀ y ∈ C, g • y ∈ C)
    {R : Λ × Q → {B : SmoothSection e.bundle.forms // e.bundle.IsConnection B} → Prop}
    (hR : ∀ y ∈ C, ∀ B : {B : SmoothSection e.bundle.forms // e.bundle.IsConnection B},
      ⇑B.1 = e.slice y.field t → R y.parameter B)
    (h : ∃ O ∈ 𝓝 (z.parameter, (0 : F.imaginaryForms.jets)), IsMeagre ((fun x => x.1.2) '' {x ∈ O |
      Ψ (x - (z.parameter, 0)) = 0 ∧ ∃ B ∈ sliceValues e z.field t x.2, R x.1 B})) :
    ∃ U ∈ 𝓝 z, IsMeagre ((fun y : P.SolutionSpace K => y.parameter.2) '' (U ∩ C)) := by
  obtain ⟨O, hO, hOm⟩ := h
  refine ⟨_, hΨ ((· + (z.parameter, 0)) ⁻¹' O)
    ((continuous_add_const _).continuousAt.preimage_mem_nhds (by rwa [zero_add])), hOm.mono ?_⟩
  rintro _ ⟨y, ⟨⟨x, hx, hx0, g, w, hw, hg⟩, hy⟩, rfl⟩
  have h1 : y.parameter = z.parameter + x.1 := congrArg Prod.fst hg
  have h2 : (g • y).field = z.field + fun p => toForm (w p) := congrArg Prod.snd hg
  have h3 := e.isConnection_slice (g • y).isSolution.isField.1 ht
  refine ⟨x + (z.parameter, 0), ⟨hx, by rwa [add_sub_cancel_right], ⟨.mk _ _ h3.1, h3⟩,
    ⟨w, by simpa using hw, congrArg (e.slice · t) h2⟩, ?_⟩, ?_⟩
  · have h4 := hR _ (hC g y hy) ⟨.mk _ _ h3.1, h3⟩ rfl
    rwa [SolutionSpace.parameter_smul, h1, add_comm] at h4
  · exact congrArg Prod.snd ((add_comm _ _).trans h1.symm)

end FurtherProofs.Orbifold.Problem
