/-
Turns along the upper circles, pushed to the left.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.FieldFlows
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.PushedTurns

/-!
# Turns along the upper circles

A gradient-like field of a Heegaard diagram, reversed, is one of the diagram turned upside down.  So
along the upper circles, pushed to the left, a field that points to the left turns once against the
spinors of the gradient-like field, as along the lower circles.

## Main results

* `FloerAnalysis.TriangleSpinClass.trajectory_neg`: the reversed field has the same trajectories.
* `FloerAnalysis.TriangleSpinClass.eventually_winds_upper`: the turns.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily PoleDegree
open HeegaardFloer.IsGeneratorSpinClass
open FloerAnalysis.IND FloerAnalysis.TransverseField FloerAnalysis.SpinClass
open FloerAnalysis.SpinPairing

noncomputable section

namespace FloerAnalysis.TriangleSpinClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {w : ∀ q : M, TangentSpace (𝓡 3) q}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The reversed field has the same trajectories. -/
theorem trajectory_neg (p : M) : trajectory (fun q => -w q) p = trajectory w p := by
  have key : ∀ {w : ∀ q : M, TangentSpace (𝓡 3) q},
      trajectory w p ⊆ trajectory (fun q => -w q) p := fun {w} q ⟨γ, hγ, h0, hq⟩ =>
    ⟨fun t => γ (-t), isMIntegralCurve_comp_neg hγ, by simpa using h0, by
      rwa [show range (fun t => γ (-t)) = range γ from (Equiv.neg ℝ).surjective.range_comp γ]⟩
  refine (key.trans_eq ?_).antisymm key
  simp only [neg_neg]

variable [T2Space M] [CompactSpace M] {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] {ι : S → M} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}
  {o : Manifold.Orientation (𝓡 3) M} {g d : ℕ} {H₁ H₂ : Set M}

/-- **The turns along the upper circles.**  For a small push `r` to the left there is a closed part
`K` of the upper handlebody off the trajectories of the points of the circles and of `z` such that
against every lift of `w` over `K` to spinors the field `V` turns `-1` times along the pushed
circles. -/
theorem eventually_winds_upper (h : IsSurfaceComplexStructure o g H₁ H₂ ι)
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target, 0 < surfaceTriple ι L w (chartAt ℂ p₀) u)
    {α : Fin d → Circle → M} {b : Fin d → Circle → S}
    (hw : IsCompatibleField H₁ H₂ α (fun i => ι ∘ b i) w) (hb : IsCurveFamily b)
    (hsm : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i)) {V : S → ℂ} (hV : IsContinuousField V)
    (hPb : PointsTo b (fun _ => 1) V) {Φ : ℝ → S → S} (hΦ : IsPush Φ V) {z : S}
    (hz : ∀ i, z ∉ range (b i)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ K ⊆ H₂, IsClosed K ∧ (∀ i s, ι (Φ r (b i s)) ∈ K) ∧
      (∀ p ∈ insert z (⋃ i, range (b i)), Disjoint K (trajectory w (ι p))) ∧
      ∀ s : M → ℂ × ℂ, ContinuousOn s K → (∀ q ∈ K, IsSpinor (L q (w q)) (s q) ∧ s q ≠ 0) →
        ∀ i, Winds (fun θ => normal (s (ι (Φ r (b i (Circle.exp θ)))))
          (surfaceVel ι L (Φ r (b i (Circle.exp θ))) (V (Φ r (b i (Circle.exp θ)))))) (-1) := by
  obtain ⟨G, hGb, hGl, hGc⟩ := exists_lowerFlow (isCompatibleField_neg hw)
    ((union_comm _ _).trans h.isHeegaardSplitting.union_eq_univ)
  have hs : ∀ q, (-L q) (-w q) = L q (w q) := fun q => by simp
  have hsign' : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < surfaceTriple ι (fun q => -L q) (fun q => -w q) (chartAt ℂ p₀) u := fun p₀ u hu => by
    have e : ∀ a b c : ℝ × ℂ, triple a (-b) (-c) = triple a b c := fun a b c => by
      simp [triple]
      ring
    exact (hsign p₀ u hu).trans_eq
      ((e _ _ _).symm.trans (congrArg (triple · _ _) (hs (ι ((chartAt ℂ p₀).symm u))).symm))
  filter_upwards [eventually_winds_pushed G h.contMDiff h.isEmbedding h.injective_mfderiv
    (h.range_eq.trans ((inter_comm _ _).trans hGl.symm)) (L := fun q => -L q) hLc.neg
    (fun q u v e => hLi q (neg_injective e)) hsign' hb hsm (fun i => (hGc i).symm) hV hPb hΦ hz
    (d := 1) (.inl rfl)] with r ⟨K, hK, hKc, hKr, hKz, hKs⟩
  simp only [Int.cast_one, one_mul, trajectory_neg] at hKr hKz hKs
  refine ⟨K, hGb ▸ hK, hKc, hKr, hKz, fun s hs' hsp i => ?_⟩
  have h1 := winds_const_mul (c := -1) (by simp) (hKs s hs' (fun q hq => by
    rw [hs]
    exact hsp q hq) i)
  refine Eq.mp (congrArg (fun f => Winds f (-1)) (funext fun θ => ?_)) h1
  change -1 * normal _ (-surfaceVel ι L _ _) = _
  rw [← neg_one_smul ℝ (surfaceVel ι L _ _), normal_smul]
  simp

end FloerAnalysis.TriangleSpinClass

end
