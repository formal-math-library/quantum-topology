import Canon.Lemmas.BordismPresentation.Generation.MorseGeneric
import Canon.Lemmas.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.Twist
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Loop.Proofs.Curve
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Join
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.Flow
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Raises
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.TubeExistenceCompact
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Assembly
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Proofs.SpinGluing

/-!
# One- and two-handles by the number of one-handles

A negative definite cobordism of one- and two-handles between rational homology spheres is
followed by the trace of a very negatively twisted knot.  The composite is negative definite, is
made of one- and two-handles with one one-handle fewer, and the trace attains.  So the inequality
passes back to the cobordism from one with fewer one-handles, and in the end from one made of
two-handles alone.  A cobordism without handles is likewise followed by the trace of a small knot.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_knot_tube`: every connected
  three-manifold has a knot with a tube which preserves orientation.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.raises_oneTwo_of_tubes`: the inequality,
  from the two-handles, the traces which attain and the knots which cancel a one-handle. -/

open scoped Manifold ContDiff Topology

open Set Function Filter FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

/-- **A knot with a tube** in a connected three-manifold, preserving orientation. -/
theorem exists_knot_tube (N : BordismB.ClosedOrientedManifold 3) [ConnectedSpace N.carrier] :
    ∃ (K : Knot.Link (𝓡 3) N.carrier 1) (T : Knot.Tube K),
      T.PreservesOrientation N.orientation := by
  obtain ⟨x⟩ := (inferInstance : Nonempty N.carrier)
  set E := extChartAt (𝓡 3) x
  set v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hv : v ≠ 0 := by simp [v]
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => E x + t • v
  have hγ : ∀ t, HasDerivAt γ v t := fun t => by
    simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add (E x)
  have hγc : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨a, ha, hball⟩ := Metric.mem_nhds_iff.1 (hγc.continuousAt (x := 0) |>.preimage_mem_nhds
    (t := E.target) (by simpa [γ, E] using
      (isOpen_extChartAt_target (I := 𝓡 3) x).mem_nhds (mem_extChartAt_target x)))
  have hmem : ∀ t ∈ Ioo (-a) a, γ t ∈ E.target := fun t ht =>
    hball (by simpa [Real.dist_eq, abs_lt] using ht)
  have hsm : ∀ t ∈ Ioo (-a) a, ContMDiffAt (𝓡 3) (𝓡 3) ∞ E.symm (γ t) := fun t ht =>
    (contMDiffOn_extChartAt_symm x).contMDiffAt 
      ((isOpen_extChartAt_target x).mem_nhds (hmem t ht))
  have hγd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N.carrier
  have : PathConnectedSpace N.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨K, -, -⟩ := exists_knot_through_arc (M := N.carrier) isOpen_univ
    isPathConnected_univ (c := E.symm ∘ γ) ha
    (fun t ht => (hsm t ht).comp t (hγd t)) (fun t ht => by
      rw [mfderiv_comp t ((hsm t ht).mdifferentiableAt (by simp)) (hγd.mdifferentiableAt (by simp))]
      refine Injective.comp (f := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t) ?_ ?_
      · have h := (isInvertible_mfderivWithin_extChartAt_symm (hmem t ht)).injective
        rwa [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
      · rw [mfderiv_eq_fderiv, (hγ t).hasFDerivAt.fderiv]
        exact smul_left_injective ℝ hv)
    (fun s hs t ht e => smul_left_injective ℝ hv (add_left_cancel
      (E.symm.injOn (hmem s hs) (hmem t ht) e)))
    (fun _ _ _ => mem_univ _)
  obtain ⟨T, hT⟩ := K.exists_tube_of_compactSpace N.orientation
  exact ⟨K, T, hT⟩

/-- **One- and two-handles by the number of one-handles.**  A negative definite cobordism of one-
and two-handles between rational homology spheres raises the correction terms, if those of
two-handles alone do, every very negative twist of a positive tube has a trace which attains, and
some positive tube of the outgoing end cancels a one-handle by each of its traces. -/
theorem raises_oneTwo_of_tubes {δ : CorrectionTermFamily}
    (hdef : ∀ (M : BordismB.ClosedOrientedManifold 3)
      (t : Manifold.VectorFieldClass (𝓡 3) M.carrier),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier → ∃ d, δ M t d)
    (htwo : ∀ (k : ℕ) (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
      Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
      IsNegativeDefinite W.orientation → HasTwoHandles W (k + 1) → Raises δ W)
    (hcollar : ∀ (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N)
      (F : BordismB.AdaptedMorseFunction W), ∃ (G : BordismB.AdaptedMorseFunction W) (d : ℝ),
      BordismB.IsCollaredHeight W G.toFun d ∧
      (∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) G.toFun x ↔
        Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x) ∧
      ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x →
        Manifold.morseIndexB (𝓡∂ 4) G.toFun x = Manifold.morseIndexB (𝓡∂ 4) F.toFun x)
    (hattain : ∀ (N : BordismB.ClosedOrientedManifold 3) (K : Knot.Link (𝓡 3) N.carrier 1)
      (T : Knot.Tube K), Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
      T.PreservesOrientation N.orientation → ∃ B : ℤ, ∀ n < B,
        ∃ (N' : BordismB.ClosedOrientedManifold 3) (ψ : N.carrier → N'.carrier)
          (V : BordismB N N') (F : BordismB.AdaptedMorseFunction V) (d : ℝ)
          (Z : V.carrier → EuclideanSpace ℝ (Fin 4)) (L : ℝ × N.carrier → V.carrier)
          (e : ℂ × ℂ → V.carrier) (r : ℝ),
          Trace.IsTraceFlow ((Trace.twist T n).circleTube 0) ψ V F d Z L e r ∧
          Manifold3.IsRationalHomologySphere (𝓡 3) N'.carrier ∧
            IsNegativeDefinite V.orientation ∧ Attains δ V)
    (htube : ∀ (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
      Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
      ∀ (F : BordismB.AdaptedMorseFunction W) (d : ℝ), BordismB.IsCollaredHeight W F.toFun d →
        (∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x →
          Manifold.morseIndexB (𝓡∂ 4) F.toFun x ∈ ({1, 2} : Set ℕ)) →
        (∃ x, Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x ∧
          Manifold.morseIndexB (𝓡∂ 4) F.toFun x = 1) →
      ∃ (K : Knot.Link (𝓡 3) N.carrier 1) (T : Knot.Tube K),
        T.PreservesOrientation N.orientation ∧
        ∀ (n : ℤ) (N' : BordismB.ClosedOrientedManifold 3) (ψ : N.carrier → N'.carrier)
          (V : BordismB N N') (FV : BordismB.AdaptedMorseFunction V) (dV : ℝ)
          (Z : V.carrier → EuclideanSpace ℝ (Fin 4)) (L : ℝ × N.carrier → V.carrier)
          (e : ℂ × ℂ → V.carrier) (r : ℝ),
          Trace.IsTraceFlow ((Trace.twist T n).circleTube 0) ψ V FV dV Z L e r →
          Manifold3.IsRationalHomologySphere (𝓡 3) N'.carrier →
          ∃ (U : BordismB M N') (jW : W.carrier → U.carrier) (jV : V.carrier → U.carrier)
            (G : BordismB.AdaptedMorseFunction U),
            BordismB.IsGluing W V U jW jV ∧
            (∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) G.toFun x →
              Manifold.morseIndexB (𝓡∂ 4) G.toFun x ∈ ({1, 2} : Set ℕ)) ∧
            {x | Manifold.IsCriticalPoint (𝓡∂ 4) G.toFun x ∧
                Manifold.morseIndexB (𝓡∂ 4) G.toFun x = 1}.ncard <
              {x | Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x ∧
                Manifold.morseIndexB (𝓡∂ 4) F.toFun x = 1}.ncard)
    (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hW : IsNegativeDefinite W.orientation) (h : HasHandlesIn W {1, 2}) : Raises δ W := by
  obtain ⟨F, hF⟩ := h
  induction hm : {x | Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x ∧
    Manifold.morseIndexB (𝓡∂ 4) F.toFun x = 1}.ncard using Nat.strong_induction_on
    generalizing N W F with
  | _ m ih =>
  subst hm
  obtain ⟨F', d, hd, hcrit, hidx⟩ := hcollar M N W F
  by_cases hone : ∃ x, Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x ∧
      Manifold.morseIndexB (𝓡∂ 4) F.toFun x = 1
  · -- some one-handle: follow by a trace which cancels it
    have hset : {x | Manifold.IsCriticalPoint (𝓡∂ 4) F'.toFun x ∧
        Manifold.morseIndexB (𝓡∂ 4) F'.toFun x = 1} =
        {x | Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x ∧
          Manifold.morseIndexB (𝓡∂ 4) F.toFun x = 1} := Set.ext fun x =>
      ⟨fun hx => ⟨(hcrit x).1 hx.1, (hidx x ((hcrit x).1 hx.1)).symm.trans hx.2⟩,
        fun hx => ⟨(hcrit x).2 hx.1, (hidx x hx.1).trans hx.2⟩⟩
    obtain ⟨x, hx⟩ := hone
    obtain ⟨K, T, hT, htr⟩ := htube M N W hM hN F' d hd
      (fun y hy => by rw [hidx y ((hcrit y).1 hy)]; exact hF y ((hcrit y).1 hy))
      ⟨x, hset.ge hx⟩
    obtain ⟨B, hB⟩ := hattain N K T hN hT
    obtain ⟨N', ψ, V, FV, dV, Z, L, e, r, hflow, hN', hV, hatt⟩ := hB (B - 1) (sub_one_lt B)
    obtain ⟨U, jW, jV, G, hglue, hG, hlt⟩ := htr (B - 1) N' ψ V FV dV Z L e r hflow hN'
    rw [hset] at hlt
    exact (ih _ hlt N' U hN' (isNegativeDefinite_of_isGluing hglue hN hM hN' hW hV) G hG
      rfl).of_trans hatt (hasSpinGluings_of_isGluing hglue hM hN hN') fun t => hdef N' t hN'
  · -- two-handles alone
    push Not at hone
    have htwo' : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x →
        Manifold.morseIndexB (𝓡∂ 4) F.toFun x = 2 := fun x hx =>
      ((mem_insert_iff.1 (hF x hx)).resolve_left (hone x hx) : _)
    rcases eq_or_ne {x | Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x}.ncard 0 with h0 | h0
    · -- no handle: follow by the trace of a small knot
      have : ConnectedSpace N.carrier := hN.2.2.2.2.1
      obtain ⟨K, T, hT⟩ := exists_knot_tube N
      obtain ⟨B, hB⟩ := hattain N K T hN hT
      obtain ⟨N', ψ, V, FV, dV, Z, L, e, r, hflow, hN', hV, hatt⟩ := hB (B - 1) (sub_one_lt B)
      obtain ⟨U, jW, jV, hglue⟩ := BordismB.exists_isGluing W V
      obtain ⟨G, -, -, -, -, -, -, -, -, -, hGcrit, -, hGidx⟩ :=
        exists_join hglue F' FV hd hflow.height
      have hempty : ∀ w, ¬Manifold.IsCriticalPoint (𝓡∂ 4) F'.toFun w := fun w hw =>
        ((Set.ncard_eq_zero (BordismPresentation.finite_setOf_isCriticalPoint F.contMDiff_toFun
          F.nondegenerate)).1 h0).le
          ((hcrit w).1 hw)
      have hU : HasTwoHandles U (0 + 1) := by
        have heq : ∀ y, Manifold.IsCriticalPoint (𝓡∂ 4) G.toFun y ↔ y = jV (e 0) := fun y => by
          rw [hGcrit]
          refine ⟨?_, fun hy => .inr ⟨e 0, (hflow.isCriticalPoint_iff _).2 rfl, hy.symm⟩⟩
          rintro (⟨w, hw, -⟩ | ⟨w, hw, rfl⟩)
          · exact absurd hw (hempty w)
          · rw [(hflow.isCriticalPoint_iff w).1 hw]
        refine ⟨G, fun y hy => ?_, ?_⟩
        · rw [(heq y).1 hy, hGidx _ ((hflow.isCriticalPoint_iff _).2 rfl)]
          exact hflow.morseIndexB_center
        · rw [show {y | Manifold.IsCriticalPoint (𝓡∂ 4) G.toFun y} = {jV (e 0)} from Set.ext heq]
          exact Set.ncard_singleton _
      exact (htwo 0 M N' U hM hN' (isNegativeDefinite_of_isGluing hglue hN hM hN' hW hV)
        hU).of_trans hatt (hasSpinGluings_of_isGluing hglue hM hN hN') fun t => hdef N' t hN'
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      exact htwo k M N W hM hN hW ⟨F, htwo', hk⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
