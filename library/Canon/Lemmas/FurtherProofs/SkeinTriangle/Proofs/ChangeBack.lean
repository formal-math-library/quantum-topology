/-
One change of a crossing and the way back in a host.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.CubeHost
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.WayBack
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Proofs.MergerBack

/-!
# One change and the way back

In a host with any picture one change of a crossing may be followed by the way back, so that the map
of instanton homology is not zero.

## Main result

* `FurtherProofs.SkeinTriangle.IsAngular.exists_isHostChange_isMap`
-/

open scoped Manifold ContDiff
open Function Manifold Metric Set

noncomputable section

namespace FurtherProofs.SkeinTriangle

open SingularCube Orbifold

variable {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {ι : Type}
  {U : ι → Set (ℂ × EuclideanSpace ℝ (Fin 3))} {f : ι → ℂ × EuclideanSpace ℝ (Fin 3) → ℂ}
  {Q : SaddleEquations}

/-- **One change and the way back** in a host, with a map which is not zero.  In the ball the link
shows the picture `d - 1`.  The first change takes place at the time `a`.  Between the times `b` and
`c` it is undone. -/
theorem IsAngular.exists_isHostChange_isMap (hQ : IsAngular h U f Q) (d : ZMod 3) {m : ℝ}
    (hm : 5 ≤ m) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ (N : FloerSlice)
      (C : ConeStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (q : N.Space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Ψ : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsHost N.bundle sphereFrame C q ε m Ψ ∧ ShowsPicture Q d C ε m Ψ ∧
      ∀ {a b c s s' : ℝ}, s + 1 < a → a + 1 < b → b + 1 < c → c + 1 < s' →
        ∃ (D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
          (R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
          (G : QuaternionBundle R), IsHostChange N.bundle G sphereFrame q ε m Ψ a c ∧
          (∀ t p k, t < b → ‖p‖ ≤ m → (t, Ψ (tonguePoint ε p)) ∈ D.source k →
            IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
              (fun x => D.equation k (x.1, Ψ (tonguePoint ε x.2)))
              (fun x => Q.moving (d - 1) (x.1 - a, x.2)) (t, p)) ∧
          (∀ t p k, c < t ∨ 1 < ‖p‖ → ‖p‖ ≤ m → (t, Ψ (tonguePoint ε p)) ∈ D.source k →
            IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
              (fun x => D.equation k (x.1, Ψ (tonguePoint ε x.2)))
              (fun x => Q.still (d - 1) x.2) (t, p)) ∧
          ∃ (X : Bordism (fun _ : Unit => N) fun _ : Unit => N)
            (i : OpenPartialHomeomorph X.Space (ConeManifold D)) (n : N.homology →+ N.homology),
            i.source = univ ∧ i.target = Ioo s s' ×ˢ univ ∧
            X.bundle.AgreesAlong G.toMetricBundle i ∧
            (∀ p, p.1 < 0 → (i (X.incoming () p)).1 < s + 1) ∧
            (∀ p, 0 < p.1 → s' - 1 < (i (X.outgoing () p)).1) ∧ X.IsMap n ∧ n ≠ 0 := by
  obtain ⟨N, X, R, v, k, rfl, hv, H⟩ := exists_isMap_ne_zero Q
  obtain ⟨τ, hτ⟩ := R.exists_isRing
  obtain ⟨ε₀, hε₀, H'⟩ := R.exists_isHost hτ k (1 - d) hm
  refine ⟨ε₀, hε₀, fun ε hε hε' => ?_⟩
  obtain ⟨Ψ, r, hΨ, -, hr, -⟩ := H' ε hε hε'
  refine ⟨R.slice v, R.equations.cone v, R.homeo v, Ψ, hΨ v,
    R.showsPicture (hΨ v) hr hQ (hv.trans (add_sub_cancel d 1).symm),
    fun {a b c s s'} hsa hab hbc hcs => ?_⟩
  obtain ⟨e, hbe, hec⟩ := exists_between (show b < c - 1 by linarith)
  obtain ⟨D, n, hn, hn0, hD, hD'⟩ := H hsa (by linarith : a + 1 < e) (by linarith : e + 1 < s' - 1)
  obtain ⟨E, T, F, h1, h2, h3, B, i, h4, h5, h6, h7, h8, h9⟩ := R.exists_isHostChange_of_isMap hQ hv
    hε.ne' (by linarith) (hΨ v) hr hsa hab hbe (lt_sub_iff_add_lt.1 hec) hcs hn hD hD'
  exact ⟨E, T, F, h1, h2, h3, B, i, n, h4, h5, h6, h7, h8, h9, hn0⟩

end FurtherProofs.SkeinTriangle
