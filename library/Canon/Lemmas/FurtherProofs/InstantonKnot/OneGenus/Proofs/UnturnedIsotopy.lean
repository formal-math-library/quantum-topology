/-
Isotopies of a surface of genus at least two make no turns about a curve.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.OneGenus.CircleLoops
import Canon.Lemmas.FurtherProofs.InstantonKnot.OneGenus.Proofs.TurnedLogarithms
import Canon.Lemmas.Surface.NormalCurve.ReverseHomotopy

/-!
# Isotopies that make no turns

A homotopy of maps of a surface along which a map to the circle changes by a factor with a logarithm
moves the curves with a logarithm.  If the genus is at least two and the homotopy brings a curve
that is not null-homotopic back to itself, then it makes no full turns.

## Main results

* `InstantonKnot.eq_zero_of_homotopy`: the number of the turns is zero.
-/

open Set Function Topology
open scoped Manifold ContDiff unitInterval
open Surface (LoopHomotopic)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S : Type} [TopologicalSpace S]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

/-- **On a surface of genus at least two an isotopy makes no turns.** -/
theorem eq_zero_of_homotopy {g : ℕ} (hg : 2 ≤ g) (s : Surface.ClosedOriented S g)
    {v : C(S, Circle)} {φ f : C(S, S)} (H : φ.Homotopy f) {V : C(I × S, ℝ)}
    (hV : ∀ x, v (H x) = v x.2 * Circle.exp (V x)) {k : ℤ}
    (hk : ∀ p, V (1, p) = k * (2 * Real.pi)) {c x : C(Circle, S)} (hc : ¬c.Nullhomotopic)
    (hcx : c.Homotopic x) (hx : ∀ z, f (x z) = x z) {κ : C(Circle, ℝ)}
    (hκ : ∀ z, v (c z) = Circle.exp (κ z)) {ρ : Circle ≃ₜ Circle}
    (L : (φ.comp c).Homotopy (c.comp (ρ : C(Circle, Circle)))) {w : C(I × Circle, ℝ)}
    (hw : ∀ x, v (L x) = Circle.exp (w x)) (hw0 : ∀ z, w (0, z) = κ z + V (0, c z))
    (hw1 : ∀ z, w (1, z) = κ (ρ z)) : k = 0 := by
  obtain ⟨G⟩ := hcx
  have h0 (z) : v (G (0, z)) = Circle.exp (κ z) := by rw [G.apply_zero, hκ]
  let l := Circle.isCoveringMap_exp.liftHomotopy (v.comp G.toContinuousMap) κ h0
  have hl (q) : v (G q) = Circle.exp (l q) :=
    (congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts (v.comp G.toContinuousMap) κ h0) q).symm
  have hl0 (z) : l (0, z) = κ z := Circle.isCoveringMap_exp.liftHomotopy_zero _ _ h0 z
  let c' : C(Circle, LogSpace v) := ⟨fun z => ⟨(c z, κ z), hκ z⟩, by fun_prop⟩
  let x' : C(Circle, LogSpace v) := ⟨fun z => ⟨(x z, l (1, z)), by rw [← hl, G.apply_one]⟩,
    by fun_prop⟩
  have hcx' : c'.Homotopic x' := ⟨⟨fun q => ⟨(G q, l q), hl q⟩, by fun_prop⟩,
    fun z => Subtype.ext (Prod.ext (G.apply_zero z) (hl0 z)),
    fun z => Subtype.ext (Prod.ext (G.apply_one z) rfl)⟩
  -- the two ends of the homotopy
  let Φ := LogSpace.map (v := v) φ ⟨fun p => V (0, p), by fun_prop⟩ fun p => by
    rw [← H.apply_zero, hV]
    rfl
  let F := LogSpace.map (v := v) f ⟨fun p => V (1, p), by fun_prop⟩ fun p => by
    rw [← H.apply_one, hV]
    rfl
  have hΦF : Φ.Homotopic F := ⟨⟨fun q => ⟨(H (q.1, q.2.1.1), q.2.1.2 + V (q.1, q.2.1.1)), by
      rw [hV, q.2.2, Circle.exp_add]⟩, by fun_prop⟩,
    fun q => Subtype.ext (Prod.ext (H.apply_zero _) rfl),
    fun q => Subtype.ext (Prod.ext (H.apply_one _) rfl)⟩
  have hΦ : (Φ.comp c').Homotopic (c'.comp (ρ : C(Circle, Circle))) :=
    ⟨⟨fun q => ⟨(L q, w q), hw q⟩, by fun_prop⟩,
      fun z => Subtype.ext (Prod.ext (L.apply_zero z) (hw0 z)),
      fun z => Subtype.ext (Prod.ext (L.apply_one z) (hw1 z))⟩
  have hF : F.comp x' = (LogSpace.turn k).comp x' := ContinuousMap.ext fun z =>
    Subtype.ext (Prod.ext (hx z) (congrArg (l (1, z) + ·) (hk _)))
  have h1 : ((LogSpace.turn k).comp c').Homotopic (c'.comp (ρ : C(Circle, Circle))) := by
    refine (ContinuousMap.Homotopic.comp (.refl _) hcx').trans ?_
    rw [← hF]
    exact ((ContinuousMap.Homotopic.comp (.refl F) hcx'.symm).trans
      (hΦF.symm.comp (.refl c'))).trans hΦ
  -- after two rounds the direction is the old one
  obtain ⟨ε, hε, h2⟩ := exists_sign_loopHomotopic_circle ρ
  let γ (t : ℝ) : LogSpace v := c' (Circle.exp (2 * Real.pi * t))
  have h3 : LoopHomotopic (LogSpace.turn k ∘ γ) fun t => γ (ε * t) :=
    (loopHomotopic_circle h1).trans (h2.comp c'.continuous)
  have h4 := (h3.comp (LogSpace.turn k).continuous).trans (h3.comp_mul hε)
  have h5 : LogSpace.turn k ∘ LogSpace.turn k ∘ γ = LogSpace.turn (2 * k) ∘ γ := by
    refine funext fun t => Subtype.ext (Prod.ext rfl ?_)
    show κ _ + k * (2 * Real.pi) + k * (2 * Real.pi) = κ _ + (2 * k : ℤ) * (2 * Real.pi)
    push_cast
    ring
  have h6 (t : ℝ) : ε * (ε * t) = t := by
    rcases hε with rfl | rfl <;> ring
  simp only [h6, h5] at h4
  have h7 := eq_zero_of_loopHomotopic_turn hg s (γ := γ) (by fun_prop) (fun t => by
    simp [γ, mul_add, Circle.exp_add, Circle.exp_two_pi]) (fun _ hz =>
      hc (nullhomotopic_of_loopHomotopic hz)) h4.symm
  omega

end FurtherProofs.InstantonKnot
