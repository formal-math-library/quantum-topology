import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinAdmissible.ChernExists
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinPairing.DualSlab.SideLift
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinPairing.DualSlab.SurfaceDifference

/-!
# A dual map with the slab value

On the two handlebodies of the flows take the maps with the slab values, and multiply the upper
one by the exponential of the difference of the lifts less the domain.  The result is dual to the
domain; smoothed away from the points which reach the level from below within given times, it
keeps the slab value there.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.SpinPairing.exists_dual_slab`
-/

open scoped Manifold ContDiff Topology Real

open Set Filter Function HeegaardFloer HeegaardFloer.HasChernPairing FloerAnalysis.SpinClass
  FloerAnalysis.SpinClass.LowerFlow

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.SpinPairing

open _root_.FloerAnalysis.SpinPairing

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A periodic domain has a smooth dual map which near the level below it is the slab value. -/
theorem exists_dual_slab {n : ℕ} {H₁ H₂ : Set M} {α β : Fin (n + 1 - 1) → Circle → M}
    {z : Fin 1 → M} (hD : Manifold3.IsPointedHeegaardDiagram n 1 H₁ H₂ α β z)
    {w : ∀ q : M, TangentSpace (𝓡 3) q} (F : LowerFlow w (n + 1 - 1))
    (hFb : F.below = H₁) (hFl : F.level = H₁ ∩ H₂) (hFc : ∀ i, F.circle i = range (α i))
    (G : LowerFlow (fun q => -w q) (n + 1 - 1))
    (hGb : G.below = H₂) (hGl : G.level = H₁ ∩ H₂) (hGc : ∀ j, G.circle j = range (β j))
    {L L' : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} (B : F.Bands L) (B' : G.Bands L')
    {φ : M → ℤ}
    (hφ : Manifold3.IsPeriodicDomain (H₁ ∩ H₂) (Manifold3.circleSet α) (Manifold3.circleSet β)
      (range z) φ)
    {a b : Fin (n + 1 - 1) → ℤ}
    (ha : ∀ i θ, B.param i (0, θ) ∉ Manifold3.circleSet β →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), φ (B.param i (δ, θ)) - φ (B.param i (-δ, θ)) = a i)
    (hb : ∀ j θ, B'.param j (0, θ) ∉ Manifold3.circleSet α →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), φ (B'.param j (δ, θ)) - φ (B'.param j (-δ, θ)) = b j)
    (T : ℝ) :
    ∃ θ : M → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ ∧ (∀ x, ‖θ x‖ = 1) ∧
      IsDual H₁ H₂ α β φ θ ∧
      ∀ q ∈ F.crossing, F.time q ∈ Icc (1 / 2) T → θ q = slabValue B (-a) (F.exit q) := by
  classical
  obtain ⟨D₁, f₁, V, hD₁, hf₁, hθ₁, hlev₁, hVo, hVH, hKV, hVc, hV⟩ :=
    exists_side_lift B hFb hFl hD.lower_isEmbedding hFc a T
  obtain ⟨D₂, f₂, -, hD₂, hf₂, hθ₂, hlev₂, -⟩ :=
    exists_side_lift B' hGb (hGl.trans (inter_comm H₁ H₂)) hD.upper_isEmbedding hGc (-b) T
  obtain ⟨h, hh, hdense, hhA⟩ := exists_surface_difference hD.lower_isEmbedding
    hD.upper_isEmbedding hD.transverse hFl hFc hGl hGc B B' hφ.1 ha hb
  set e : (M → ℝ) → M → ℂ := fun f q => (Circle.exp (2 * π * f q) : ℂ)
  set f₂' : M → ℝ := fun q => f₂ q + h q
  have hθ₂' : ContinuousOn (e f₂') H₂ := by
    have he : e f₂' = fun q => e f₂ q * e h q := funext fun q => by
      simp only [e, f₂', mul_add, Circle.exp_add, Circle.coe_mul]
    rw [he]
    exact hθ₂.mul (continuous_subtype_val.comp (Circle.exp.continuous.comp
      (continuous_const.mul hh))).continuousOn
  have hdiff : ∀ q ∈ (H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β),
      f₁ q - f₂' q = φ q := fun q hq => by
    simp only [f₂']
    rw [hlev₁ q (hFl.ge hq.1), hlev₂ q (hGl.ge hq.1), hhA q hq]
    ring
  have hagree : EqOn (e f₁) (e f₂') (H₁ ∩ H₂) := by
    refine (show EqOn (e f₁) (e f₂')
      ((H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β)) from fun q hq => ?_
      ).of_subset_closure (hθ₁.mono inter_subset_left) (hθ₂'.mono inter_subset_right)
        sdiff_subset hdense
    refine congrArg Subtype.val (Circle.exp_eq_exp.2 ⟨φ q, ?_⟩)
    rw [← hdiff q hq]
    ring
  set θ : M → ℂ := fun q => if q ∈ H₁ then e f₁ q else e f₂' q
  have hθe₁ : EqOn θ (e f₁) H₁ := fun q hq => if_pos hq
  have hθe₂ : EqOn θ (e f₂') H₂ := fun q hq => by
    by_cases h' : q ∈ H₁
    · exact (if_pos h').trans (hagree ⟨h', hq⟩)
    · exact if_neg h'
  have hθ : Continuous θ := by
    rw [← continuousOn_univ, ← hD.isHeegaardSplitting.union_eq_univ]
    exact (hθ₁.congr hθe₁).union_of_isClosed (hθ₂'.congr hθe₂)
      (hFb ▸ F.isClosed_below) (hGb ▸ G.isClosed_below)
  have hθ1 : ∀ x, ‖θ x‖ = 1 := fun x => by
    simp only [θ, e]
    split_ifs <;> exact Circle.norm_coe _
  have hdual : IsDual H₁ H₂ α β φ θ :=
    ⟨D₁, D₂, f₁, f₂', hD₁, hD₂, hf₁, hf₂.add hh.continuousOn, fun y hy => hθe₁ hy.1,
      fun y hy => hθe₂ hy.1, hdiff⟩
  have hslab : ∀ q ∈ V, θ q = slabValue B (-a) (F.exit q) := fun q hq =>
    (hθe₁ (hVH hq)).trans (hV q hq)
  obtain ⟨θ', hθ's, hθ'1, hd, heq⟩ := SpinAdmissible.exists_contMDiff_isDual_eqOn hθ hθ1 hdual
    (isClosed_timeWindow F (1 / 2) T) (hVo.mem_nhdsSet.2 hKV) fun q hq =>
      ((contMDiffAt_slabValue_exit B (-a) (hVc hq)).congr_of_eventuallyEq
        (mem_of_superset (hVo.mem_nhds hq) hslab)).contMDiffWithinAt
  exact ⟨θ', hθ's, hθ'1, hd, fun q hq ht =>
    (heq ⟨hq, ht⟩).trans (hslab q (hKV ⟨hq, ht⟩))⟩

end FurtherProofs.DInvariant.FloerAnalysis.SpinPairing
