/-
The products along a seam.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SeamFamilies
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepJoined
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepProductSeam

/-!
# The products along a seam

Every step of a seam, the last onto the twisted curve included, keeps the radius of the longitude
out of the gaps of its strands at `w`, and in a filling of its slope both its families bound
discs.  So on any common data, at generic paths near the complex structure, a crossing of the
strands of its residue and the corners through these strands on the core are cycles at `(w, w, z)`
and the product of the crossing and the lower corner is the upper one.

## Main results

* `KnotFloer.SurgeryFormula.SurgeryGeometry.IsSeamChain.exists_product`: the products.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Weighted
  HeegaardFloer
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SurgeryGeometry.IsSeamChain

open FurtherProofs.RationalSurgery

variable {q : ℕ} {n : ℤ} {K₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {T : Knot.Tube K₀} {G : SurgeryGeometry T q n} {m a : ℕ} {c ξ : ℝ} {r : ℤ} {v : ℕ → ℝ × ℝ}
  {γ : ℕ → Circle → G.S} {b : ℕ → ℝ} {L : ℕ → ℤ → ℝ → ℝ}
  (h : G.IsSeamChain m a c ξ r v γ b L) (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
  {B : Set G.S} {V : Set (SymmetricProductSpace G.S (G.t + 1))}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : G.S => TangentSpace 𝓘(ℝ, ℂ) p}

include h ho

/-- **The product of a step of a seam** on common data, in the shape that the step at generic
choices takes, at the corners through the strands of its residue. -/
theorem exists_product [Fact (1 ≤ (3 : ℝ≥0∞))] {p : ℕ} (hp : p ≤ a * q)
    (hns : ∀ i j : Fin 4, ∃ J, IsNearlySymmetric
      (range ∘ stepFamilies G.F (v (p + 1)) (v p) (γ (p + 1)) (γ p) i)
      (range ∘ stepFamilies G.F (v (p + 1)) (v p) (γ (p + 1)) (γ p) j) B V g J)
    (Δ : MultiAnalyticData ((h.step p hp).quadruple G.F.wPoint fun i => (h.points_notMem hp i).1))
    (hB : Δ.marked = B) (hV : Δ.nearDiagonal = V) (hg : Δ.metric = g)
    (I : MinusParity.SystemInputs) (Im : BP.MoveInputs)
    {θ' : Gen (waveFamily G.F (v (p + 1)) (γ (p + 1))) G.F.core}
    {θ'' : Gen (waveFamily G.F (v p) (γ p)) G.F.core}
    (hθ' : θ'.1 = moveTuple G.F (v (p + 1)) 0
      (G.F.band G.F.μ (L (p + 1) (r + p + seamShift q a p) 0, 0)))
    (hθ'' : θ''.1 = moveTuple G.F (v p) 0 (G.F.band G.F.μ (L p (r + p) 0, 0))) :
    ∃ μ : Gen (waveFamily G.F (v (p + 1)) (γ (p + 1))) (waveFamily G.F (v p) (γ p)), ∀ N : ℕ,
      ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace G.S (G.t + 1))),
      ∃ P₁₂ P₂₃ P₁₃ : (ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
        TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ]
          TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x) → Prop,
      HoldsForGenericPath (hns 1 2) P₁₂ ∧ HoldsForGenericPath (hns 2 3) P₂₃ ∧
      HoldsForGenericPath (hns 1 3) P₁₃ ∧
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₁ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₂ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₃ →
        P₁₂ J₁ → P₂₃ J₂ → P₁₃ J₃ →
        (∀ y, discSum (twistedValue N 0) (waveFamily G.F (v (p + 1)) (γ (p + 1)))
          (waveFamily G.F (v p) (γ p)) ![G.F.wPoint, G.F.wPoint, G.F.zPoint] J₁ μ y = 0) ∧
        (∀ y, discSum (twistedValue N 0) (waveFamily G.F (v (p + 1)) (γ (p + 1))) G.F.core
          ![G.F.wPoint, G.F.wPoint, G.F.zPoint] J₃ θ' y = 0) ∧
        (∀ y, discSum (twistedValue N 0) (waveFamily G.F (v p) (γ p)) G.F.core
          ![G.F.wPoint, G.F.wPoint, G.F.zPoint] J₂ θ'' y = 0) ∧
        ∀ Q, HoldsForGenericTriangleFamily (range ∘ waveFamily G.F (v (p + 1)) (γ (p + 1)))
            (range ∘ waveFamily G.F (v p) (γ p)) (range ∘ G.F.core) B V g J₁ J₂ J₃ Q →
          ∃ L, Q L ∧ ∀ [DecidableEq (Gen (waveFamily G.F (v (p + 1)) (γ (p + 1))) G.F.core)] u,
            triangleSum (twistedValue N 0) (waveFamily G.F (v (p + 1)) (γ (p + 1)))
              (waveFamily G.F (v p) (γ p)) G.F.core ![G.F.wPoint, G.F.wPoint, G.F.zPoint]
              L μ θ'' u = if u = θ' then 1 else 0 := by
  subst hB hV hg
  obtain ⟨M, _, _, _, oM, hM⟩ := Manifold3.exists_isOrientedDehnSurgery_sphere T ho
    (p := fun _ => n + q * m) (q := fun _ => (q : ℤ))
    fun _ => (h.step p hp).lower.strands.coprime.symm
  have := hM.1
  have := G.F.isOfType.connectedSpace
  have hp' : p ≤ a * q + 1 := hp.trans (Nat.le_succ _)
  have hhat := (h.step p hp).holdsForGenericPath_hatDifferential_eq_zero G.isCollar G.isTunnel
    G.isHandlebody hM Im (fun i => (h.points_notMem hp i).1) (h.admissible p hp) Δ
  obtain ⟨μ, z, y, hz, hy, hprod⟩ :=
    (h.step p hp).exists_generic_seamProduct (h.radius_ne _ (Nat.succ_le_succ hp))
      (h.radius_ne p hp') (by norm_num) (by norm_num) (i := r + p) (by simp)
      (h.gap p hp _) (h.admissible p hp) Δ I hhat
  obtain rfl : z = θ' := Subtype.ext (hz.trans hθ'.symm)
  obtain rfl : y = θ'' := Subtype.ext (hy.trans hθ''.symm)
  exact ⟨μ, fun N => hprod N 0⟩

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SurgeryGeometry.IsSeamChain

end
