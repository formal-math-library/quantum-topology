/-
Regular data with small multiples of a weight.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.StratumExtension
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.NearData
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.NearSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Count.PathEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.WeightedData

/-!
# Small weights

If a small multiple of a weight on the ends is added to regular data, then the data stay regular,
and the solutions correspond to each other.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsWeight.exists_eventually_corresponds`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {E' : Type} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type} [Finite κ]
  {N : κ → SliceDatum J} {ε : κ → ℝ} {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {W : F.Ends N ε} {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {R : ℝ} {C : Set M}
  {ν : ℕ}

omit [SigmaCompactSpace M] [Finite κ] in
/-- **Regular data** have regular solutions on the given bundle. -/
theorem Family.IsRegularBelow.isRegularOver {P : Family F Unit} (h : P.IsRegularBelow W C univ 0)
    (hP : P.IsCylindrical W) : P.IsRegularOver W (fun _ _ => ()) univ 0 := by
  have h1 (x : ∀ k, (N k).CriticalClass) (k : ℤ) (hk : k ≤ 0) :
      (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ closure univ} k :=
    fun z hz L hL hF hi => h.isRegularTo_self x z ⟨hz.1, hz.2.1, mem_univ _⟩ L hL hF (hi.trans hk)
  exact ⟨hP, F.theory.isCondition_of_contDiff (f := fun _ : Unit => ()) contDiff_const, isOpen_univ,
    (toFinite _).isCompact, fun x => h1 x _ le_rfl, fun x => h1 x _ (by norm_num),
    fun x z _ => by simp⟩

/-- **Limits of solutions** of regular data without parameters. -/
theorem Family.IsRegularBelow.hasInnerLimits_univ {P : Family F Unit}
    (h : P.IsRegularBelow W C univ 0) (hP : P.IsCylindrical W) (hν : HasIndexStep ν I M)
    (hM : OrbifoldSpace.IsSharp I M) (hM' : ∀ x : M, HasSignChart 4 I x)
    (hI : ∀ x : M, ¬IsClopenOnStrata I {x})
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hWC : ∀ U, IsClopenOnStrata I U → (U ∩ C).Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).IsMorse) : P.HasInnerLimits W univ ν := by
  rw [univ_unique, ← add_zero ν, ← Module.finrank_zero_of_subsingleton (R := ℝ) (M := Unit)]
  exact Family.IsRegularBelow.hasInnerLimits (P := P) (l₀ := ()) h hN hP h.isWithin hν hM hM' hI hW
    hWC

omit [T2Space M] [SigmaCompactSpace M] [Finite κ] in
/-- **Data whose equations agree** have the same solutions. -/
theorem Family.Corresponds.congr_left {P P' Q : Family F Unit}
    {r : (M → FormSpace) → (M → FormSpace) → Prop} (h : P.Corresponds P' W G r)
    (hQ : (P.problem fun _ _ => ()).Coincides (Q.problem fun _ _ => ())) :
    Q.Corresponds P' W G r where
  mem_withLimits_iff := h.mem_withLimits_iff
  isAsymptotic_iff := h.isAsymptotic_iff
  areSymmetric_iff := h.areSymmetric_iff
  isGaugeEquivalent_carry_iff := h.isGaugeEquivalent_carry_iff
  exists_right hA hr := h.exists_right ⟨hQ.isSolution_iff.1 hA.1, hA.2⟩
    (exists_congr (fun L => and_congr_left' (hQ.isLinearization_iff hA.1.isField)) |>.1 hr)
  exists_left hA hr := by
    obtain ⟨B, hB, hB', h1⟩ := h.exists_left hA hr
    exact ⟨B, hQ.isSolution_iff.2 hB,
      (exists_congr fun L => and_congr_left' (hQ.isLinearization_iff hB.isField)).2 hB', h1⟩

/-- **Small multiples of a weight** keep data regular, and the solutions correspond to each
other. -/
theorem QuaternionBundle.Ends.IsWeight.exists_eventually_corresponds
    {τ : ∀ k, ℝ → ((N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) →
      (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {q : Perturbation F} {R₁ R₂ : ℝ}
    (hq : W.IsWeight τ q R₁ R₂) (hν : HasIndexStep ν I M) (hν' : 0 < ν)
    (hM : OrbifoldSpace.IsSharp I M) (hM' : ∀ x : M, HasSignChart 4 I x)
    (hI : ∀ x : M, ¬IsClopenOnStrata I {x})
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hWC : ∀ U, IsClopenOnStrata I U → (U ∩ C).Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).IsMorse) (hG : ∀ k, (N k).bundle.innerAutomorphisms ≤ G k)
    (hG' : ∀ k, G k ≤ (N k).bundle.automorphisms)
    (hτ : ∀ k, ∀ u ∈ G k, ∀ c, ∀ h : (N k).bundle.IsTurn (N k).bundle u c, ∀ t, h.Keeps (τ k t))
    {Q : Family F Unit} (hQ : Q.IsCylindrical W) (hR : 0 < R) (hRR : R ≤ R₁)
    (hQR : Q.IsWithin {x | R ≤ W.time x})
    (hQG : (Q.metric (), Q.term ()) ∈ F.commutingData (W.symmetries G))
    (hr : Q.IsRegularBelow W C univ 0) :
    ∃ P : Family F ℝ, P.IsCylindrical W ∧ (∀ l, P.metric l = Q.metric ()) ∧
      (∀ l A, F.IsConnection A → P.term l A = Q.term () A + l • q.toFun A) ∧
        (∀ l, (P.metric l, P.term l) ∈ F.commutingData (W.symmetries G)) ∧
          ∀ᶠ l in 𝓝 0, (P.member l).IsRegularBelow W C univ 0 ∧
            ∃ r, Q.Corresponds (P.member l) W G r := by
  obtain ⟨P, hP, hPm, hPt, hPC⟩ := hq.exists_family hQ
  have hPG (l : ℝ) : (P.metric l, P.term l) ∈ F.commutingData (W.symmetries G) := by
    intro U hU b h A hA x
    have h1 := hQG U hU b h A hA x
    have h2 := hq.mem_commutingData hG hG' hτ (Q.metric ()) U hU b h A hA x
    show P.term l _ x = InstantonKnot.formMap 1 _ (P.term l A x)
    rw [hPt l _ (h.isConnection_carry.2 hA), hPt l A hA, Pi.add_apply, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, map_add, map_smul]
    exact congrArg₂ (fun a b => a + l • b) h1 h2
  have hPC' := hPC C hr.isWithin fun x hx => hr.mem x (hq.pos.trans_le hx)
  have hPR := hPC _ hQR fun x hx => hRR.trans hx
  have hP0 : (P.member 0).IsRegularBelow W C univ 0 := hr.congr ⟨hPC'.1, hPC'.2⟩ fun _ =>
    ⟨hPm 0, fun A hA => (hPt 0 A hA).trans (by rw [zero_smul, add_zero])⟩
  refine ⟨P, hP, hPm, hPt, hPG, ?_⟩
  filter_upwards [hP0.eventually_member hν hM hM' hI hW hWC hN hP hPC' hR hPR,
    hP0.eventually_corresponds hν hM hM' hI hW hWC hN hP hPC' hν' hG hPG] with l h1 h2
  obtain ⟨r, h2⟩ := h2
  refine ⟨h1, r, h2.congr_left ?_⟩
  exact Family.coincides fun _ => ⟨(hPm 0).symm, fun A hA => by
    rw [show (P.member 0).term () A = P.term 0 A from rfl, hPt 0 A hA, zero_smul, add_zero]⟩

end FurtherProofs.Orbifold
