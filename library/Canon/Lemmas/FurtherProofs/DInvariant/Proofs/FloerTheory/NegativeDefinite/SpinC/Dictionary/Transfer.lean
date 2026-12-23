import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Dictionary.Annulus
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Dictionary.BandValue
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Lambda.Band

/-!
# From the band to the cylinder

An annulus from the incoming to the outgoing end that lies over the orbits through a loop of the
exterior is moved along them onto the band over the loop.  So the number read on the one is the
number read on the other.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel.hasTraceValue_of_orbits`:
  the transfer. -/

open Set Metric AlgebraicTopology FloerAnalysis SingularSimplex

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel

open _root_.FloerTheory.NegativeDefinite _root_.FloerTheory.NegativeDefinite.SpinC

open FurtherProofs.DInvariant

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N}
  {D : TraceModel W.carrier M.carrier N.carrier} {l : C(Circle, M.carrier)}
  {hl : ∀ z, l z ∉ D.core} {f : C(Circle, N.carrier)}

/-- **From the band to an annulus along the orbits.** -/
theorem hasTraceValue_of_orbits
    (hfootM : ∀ y, W.inEnd y ∈ D.lower.domain ∧ D.lower.base (W.inEnd y) = y ∧
      D.lower.time (W.inEnd y) = 0)
    (htop : ∀ z, D.band l hl (1, z) = W.outEnd (f z))
    (B : C(unitInterval × Circle, W.carrier))
    (hB : ∀ x, B x ∈ D.lower.domain ∧ D.lower.base (B x) = l x.2)
    (hB₀ : ∀ z, B (0, z) = W.inEnd (l z)) (hB₁ : ∀ z, B (1, z) = W.outEnd (f z))
    {C : singularChain (unitInterval × Circle) 2}
    (hC : singularChainBoundary _ 2 C = Finsupp.single (ofPath (loopPath (annulusRim 1))) 1 -
      Finsupp.single (ofPath (loopPath (annulusRim 0))) 1)
    {s : SpinCStructure W.orientation} {Λ : ℚ}
    (h : HasTraceValue (circleLoop f) (circleLoop l) (singularChainPush 2 (D.band l hl) C) s Λ) :
    HasTraceValue (circleLoop f) (circleLoop l) (singularChainPush 2 B C) s Λ := by
  obtain ⟨S, ψ, ζM, ζN, rfl, hc, hζM, hζN, rfl⟩ := h
  refine ⟨S, ψ, ζM, ζN, rfl, hc, hζM, hζN, ?_⟩
  have hψ := mem_singularCocycles_iff.1 (rat_mem_relativeCocycles ψ).2
  -- the time along the orbits
  let L : unitInterval × Circle → ℝ := fun x => D.length (l x.2)
  let τ : unitInterval × Circle → ℝ := fun x => D.lower.time (B x)
  have hL : Continuous L := D.continuousOn_length.comp_continuous
    (l.continuous.comp continuous_snd) fun x => hl x.2
  have hτ : Continuous τ :=
    D.lower.continuousOn_time.comp_continuous B.continuous fun x => (hB x).1
  have hτL : ∀ x, τ x ∈ Icc 0 (L x) := fun x => by
    have hu : B x ∈ D.upper.domain := (D.mem_upper_iff _ (hB x).1).2 ((hB x).2.symm ▸ hl x.2)
    have h := D.time_add _ ⟨(hB x).1, hu⟩
    rw [(hB x).2] at h
    exact ⟨D.lower.time_nonneg _ (hB x).1,
      show D.lower.time (B x) ≤ D.length (l x.2) by linarith [D.upper.time_nonneg _ hu]⟩
  have hpoint : ∀ x, D.lower.point (τ x) (l x.2) = B x := fun x => by
    rw [← (hB x).2]
    exact D.lower.point_time _ (hB x).1
  -- the straight homotopy along the orbits
  let T : unitInterval × unitInterval × Circle → ℝ := fun x =>
    (1 - (x.1 : ℝ)) * ((x.2.1 : ℝ) * L x.2) + (x.1 : ℝ) * τ x.2
  have hT : ∀ x, T x ∈ Icc 0 (L x.2) := fun x => by
    have hL0 := (D.length_pos _ (hl x.2.2)).le
    have h1 : (x.2.1 : ℝ) * L x.2 ∈ Icc 0 (L x.2) :=
      ⟨mul_nonneg x.2.1.2.1 hL0, mul_le_of_le_one_left hL0 x.2.1.2.2⟩
    exact convex_Icc _ _ h1 (hτL x.2) (sub_nonneg.2 x.1.2.2) x.1.2.1 (by ring)
  let H : C(unitInterval × unitInterval × Circle, W.carrier) :=
    ⟨fun x => D.lower.point (T x) (l x.2.2), D.lower.continuousOn_point.comp_continuous
      (f := fun x : unitInterval × unitInterval × Circle => (T x, l x.2.2))
      ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).mul
          (hL.comp continuous_snd))).add ((continuous_subtype_val.comp continuous_fst).mul
            (hτ.comp continuous_snd))).prodMk
              (l.continuous.comp (continuous_snd.comp continuous_snd)))
      fun x => by
        obtain ⟨h1, h2, h3⟩ := D.point_length _ (hl x.2.2) _
          (right_mem_Icc.2 (D.length_pos _ (hl x.2.2)).le)
        exact ⟨_, h1, h2, by rw [h3]; exact hT x⟩⟩
  have hτ₀ : ∀ z, τ (0, z) = 0 := fun z => by
    show D.lower.time (B (0, z)) = 0
    rw [hB₀]
    exact (hfootM _).2.2
  have hH₀ : ∀ r z, H (r, 0, z) = W.inEnd (l z) := fun r z => by
    have e : T (r, 0, z) = τ (0, z) := by simp [T, hτ₀]
    show D.lower.point (T (r, 0, z)) _ = _
    rw [e, hpoint, hB₀]
  have hH₁ : ∀ r z, H (r, 1, z) = W.outEnd (f z) := fun r z => by
    have hb : τ (1, z) = L (1, z) := by
      obtain ⟨-, -, h3⟩ := D.point_length _ (hl z) _
        (right_mem_Icc.2 (D.length_pos _ (hl z)).le)
      show D.lower.time (B (1, z)) = D.length (l z)
      rw [hB₁, ← htop]
      show D.lower.time (D.lower.point (((1 : unitInterval) : ℝ) * _) _) = _
      rwa [Set.Icc.coe_one, one_mul]
    have e : T (r, 1, z) = τ (1, z) := by
      simp only [T, Set.Icc.coe_one, hb]
      ring
    show D.lower.point (T (r, 1, z)) _ = _
    rw [e, hpoint, hB₁]
  let fN : C(unitInterval × Circle, N.carrier) := f.comp ⟨Prod.snd, continuous_snd⟩
  let lM : C(unitInterval × Circle, M.carrier) := l.comp ⟨Prod.snd, continuous_snd⟩
  have v := value_eq_of_homotopy hψ hζM hζN H lM fN hH₀ hH₁ hC
  have e₀ : H.comp ⟨fun x => (0, x), by fun_prop⟩ = D.band l hl := ContinuousMap.ext fun x => by
    show D.lower.point (T (0, x)) _ = D.lower.point _ _
    simp [T, L]
  have e₁ : H.comp ⟨fun x => (1, x), by fun_prop⟩ = B := ContinuousMap.ext fun x => by
    show D.lower.point (T (1, x)) _ = _
    simp [T, hpoint]
  rw [e₀, e₁] at v
  simp only [seg_circleLoop]
  exact v

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel

end
