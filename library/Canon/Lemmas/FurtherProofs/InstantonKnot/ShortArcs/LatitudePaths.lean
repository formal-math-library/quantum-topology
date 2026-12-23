/-
Paths of equations along the circles of latitude and to their reflections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.DataImages
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.AllLatitudes

/-!
# Paths along the circles of latitude and to their reflections

The equations on a sum along a circle of latitude have terms far out on the ends and in the tube
about the circle.  We know the solutions of low energy on three paths: the path of all circles from
one vertex of the plane to another one, and the paths from the two ends of this path to their images
under the reflections in the lines of the plane.  Here the terms far out on the ends may begin late.

## Main result

* `FurtherProofs.InstantonKnot.LatitudeSum.IsThin.exists_paths`: the three paths.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Module Kirby
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {N : SliceDatum (𝓡 3)} {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N}

namespace LatitudeSum

variable {D : LatitudeSum W} [MeasurableSpace ProjectivePlane] [BorelSpace ProjectivePlane]

open SliceDatum (limits)

/-- **The path along the circles of latitude and the paths to the reflections of its ends.**  The
family `P` has the metrics of the circles of latitude and their terms. -/
theorem IsThin.exists_paths [ConnectedSpace N.Slice] [SigmaCompactSpace M] (hD : D.IsThin)
    (hE : finrank ℝ E = 4)
    (hN : N.term.IsRegular) (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ x ∈ U, 0 < W.time x)
    (hT : ∀ B, N.term.IsCritical B →
      N.bundle.HasTwist (D.sum.tube '' {p | ‖p.2‖ < D.sum.size 2}) B)
    (hi : ∀ B, N.term.IsCritical B → N.bundle.IsIrreducible B)
    (hd : ∀ j : Fin 2, D.HasDiscs j.castSucc) {r : Fin 2 → Equiv.Perm M}
    {U : Fin 2 → M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C : Fin 2 → Set M}
    (h : ∀ j, F.IsSymmetry (fun _ : ℝ => r j) (fun _ => U j) (C j))
    (hC : ∀ j, IsCompact (C j)) (hr : ∀ j : Fin 2, D.IsReflection j.castSucc (r j)) :
    ∃ r₀ > 0, ∃ (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ fun l : Unit × ℝ => g l.2),
      (∀ t ≤ -1 / 2, g t = g (-1)) ∧ (∀ t ≥ 1 / 2, g t = g 1) ∧
        ∀ (Q : Perturbation F) (P : Family F ℝ),
        P.IsOver W Q → P.metric = D.metric →
        (∀ s A, F.IsConnection A → P.term s A = (D.family r₀).term s A) →
        (∀ j, P.IsOff (C j)) →
          W.HasLowest ((P.comp hg).problem fun _ _ => ()) (Real.pi ^ 2 / 2)
            {x | ∃ s, x = limits s s} ∧
          ∀ j : Fin 2, ∃ R : Family F (Unit × ℝ), R.IsOver W Q ∧
            W.HasLowest (R.problem fun _ _ => ()) (Real.pi ^ 2 / 2) ∅ ∧
            (∀ l, R.term l = P.term (g (2 * (j : ℕ) - 1))) ∧ ∀ l x, (R.metric l).toFun x =
              (1 - Real.smoothTransition (2 * l.2)) • (P.metric (g (2 * (j : ℕ) - 1))).toFun x +
                Real.smoothTransition (2 * l.2) • ((h j).image (P.metric (g (2 * (j : ℕ) - 1)),
                  P.term (g (2 * (j : ℕ) - 1)))).1.toFun x := by
  obtain ⟨r₀, hr₀, g, hg, h0, h1, h2, h3⟩ := hD.exists_hasLowest hE hN hM hT hi hd
    (ρ := fun j => (h j).diffeomorph 0) hr
  refine ⟨r₀, hr₀, g, hg.comp contDiff_snd, h0, h1, fun Q P hP hPm hPt hPC => ⟨?_, fun j => ?_⟩⟩
  · exact (congrArg (fun m => W.HasLowest (⟨fun l => m (g l.2), fun l => P.term (g l.2),
      fun _ _ => ()⟩ : Problem F.theory (Unit × ℝ) Unit) (Real.pi ^ 2 / 2)
        {x | ∃ s, x = limits s s}) (hPm.trans (D.metric_family r₀).symm)).mpr
          (h2.congr_term fun l A hA => (hPt _ A hA).symm)
  · set s := g (2 * (j : ℕ) - 1)
    have h4 := (h j).comp (f := fun _ : ℝ => (0 : ℝ)) contDiff_const
    have h5 := Family.posDef_image h4 (hC j) (hPC j) s
    obtain ⟨R, hR, hRm, hRt⟩ := (hPC j).exists_path (hC j) hP s h5 fun x hx =>
      Family.metric_image_toFun (hPC j) h4 (hC j) hx (hP.posDef s x)
    have hf : ContDiff ℝ ∞ fun l : Unit × ℝ => 2 * l.2 := by fun_prop
    have hno {x : ∀ k : Fin 1 ⊕ Fin 1,
        (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum (𝓡 3)).CriticalClass}
        {z : (Unit × ℝ) × (M → FormSpace)} (hz : z ∈ ((R.comp hf).problem fun _ _ => ()).solutions
          {z | z.2 ∈ QuaternionBundle.Ends.withLimits W x})
        (he : QuaternionBundle.Ends.limitEnergy W x (F.charge z.2) ≤ Real.pi ^ 2 / 2) : False := by
      have hN' (k : Fin 1 ⊕ Fin 1) :
          (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum (𝓡 3)).term.IsRegular := by
        rcases k with k | k <;> exact hN
      have hS (k : Fin 1 ⊕ Fin 1) :
          ConnectedSpace (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum (𝓡 3)).Slice := by
        rcases k with k | k <;> exact inferInstanceAs (ConnectedSpace N.Slice)
      refine h3 j _ h5 (hPm ▸ Family.isIsometry_image (hPC j) h4 (hC j) s)
        (Real.smoothTransition (2 * z.1.2)) ⟨Real.smoothTransition.nonneg _,
          Real.smoothTransition.le_one _⟩ (R.metric (2 * z.1.2)) (fun x => hPm ▸ hRm _ x) z.2
            hz.1.isField.1 (fun x m => ?_) ((QuaternionBundle.Ends.eventually_energy_le_iff hN'
              hz.1.isField.1 hz.2 ((hR.comp hf).isAdapted.exists_isSolutionAfter hz.1.isField.1
                hz.1.equation_eq_zero)).2 he)
      have h6 := congrFun (congrArg WithLp.ofLp (congrFun hz.1.equation_eq_zero x)) m.succ
      rw [← hPt s z.2 hz.1.isField.1, ← hRt (2 * z.1.2)]
      exact h6
    refine ⟨R.comp hf, hR.comp hf, ⟨fun hz he => (hno hz he).elim, fun hx => hx.elim,
      fun hz _ he _ => (hno hz he).elim⟩, fun l => hRt _, fun l => hRm _⟩

end LatitudeSum

end FurtherProofs.InstantonKnot
