/-
The Seiberg-Witten equations where the metric does not change.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Algebra

/-!
# The equations where the metric does not change

The equations for another metric are written in its orthonormal frames.  Near points where these do
not change they are the equations for the metric of the four-manifold.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.theory_equation_eq`: the equations stay the same.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {T : MetricFrame I M 4}
  (S : SpincBundle T) {G : T.Stretch} {v : M → PairSpace} {x : M}

/-- **Where the metric does not change, the equations stay the same.** -/
theorem theory_equation_eq (hv : S.pairs.IsSmooth v) (h : ∀ᶠ y in 𝓝 x, G.toFun y = 1) :
    S.theory.equation G v x = S.equation v x := by
  have ha := (MetricBundle.isSmooth_prod.1 hv).1
  have h0 : G.components (fun y => (v y).fst) x = (v x).fst := by
    ext i
    simp [MetricFrame.Stretch.components_apply, h.self_of_nhds, Matrix.one_apply]
  have h1 (i j : Fin 4) : (S.stretch G).curvature (fun y => (stretchPair G v y).fst) i j x =
      S.curvature (fun y => (v y).fst) i j x := by
    have h2 := (S.stretch G).curvature_lineForm
      (((MetricBundle.trivial T ℝ).isSmooth_components G).2 ha) i j x
    have h3 : lineForm (G.components fun y => (v y).fst) =
        G.components (lineForm fun y => (v y).fst) := by
      funext y
      ext1 k
      simp [lineForm, MetricFrame.Stretch.components_apply, Finset.sum_smul, mul_smul]
    rw [algebra_stretch, h3, QuaternionBundle.curvature_stretch G _
      ((S.isConnection_lineForm ha).1.isSmoothAt x), h.self_of_nhds, PropertyP.rotated_one,
      curvature_lineForm S ha] at h2
    have h4 (c d : ℝ) (h : -c • (Complex.I : ℍ[ℝ]) = -d • (Complex.I : ℍ[ℝ])) : d = c := by
      have h5 := congrArg (fun q : ℍ[ℝ] => q.imI) h
      simpa using h5.symm
    exact h4 _ _ h2
  have h2 (i : Fin 4) : (S.stretch G).covariant (fun y => (stretchPair G v y).fst)
      (fun y => (stretchPair G v y).snd) i x =
        S.covariant (fun y => (v y).fst) (fun y => (v y).snd) i x := by
    refine (S.covariant_stretch h _ _ i).trans ?_
    exact congrArg (fun a : PiLp 2 fun _ : Fin 4 => ℝ => _ + a i • _) h0
  have h3 : (S.stretch G).dirac (fun y => (stretchPair G v y).fst)
      (fun y => (stretchPair G v y).snd) x = S.dirac (fun y => (v y).fst) (fun y => (v y).snd) x :=
    Finset.sum_congr rfl fun i _ => congrArg _ (h2 i)
  rw [theory_equation, equation, equation, h3]
  simp only [h1]
  rfl

end FurtherProofs.MonopoleKnot.SpincBundle
