/-
The surgery on a doubly primitive knot with the framing of the surface.
-/
import Canon.Knot.DoublyPrimitive.Proofs.LensRecognition
import Canon.Lemmas.FloerLinks.Greene.Recognition.SurfaceSurgery
import Canon.Lemmas.FloerLinks.Greene.Recognition.SurfaceTube
import Canon.Lemmas.FurtherTheorems.BergeKnots.Proofs.SurfaceCarriesGroup
import Canon.Lemmas.FurtherProofs.LensRecognition.Proofs.SolidTorus
import Canon.Lemmas.Surgery.SolidTorusLensSpace

/-!
# The surgery with the framing of the surface

Let a knot on a Heegaard surface of genus two of the sphere be primitive in both handlebodies.  The
surgery with the framing of the surface attaches a two-handle to each of them along the knot, which
makes two solid tori.  So its result is a lens space or the product of a sphere and a circle.

## Main results

* `lensSpace_or_product_of_solidTori`: two solid tori glued along their boundaries.
* `lensSpace_or_product_of_isPrimitiveCurve`: the surgery with the framing of the surface.
-/

open Metric Set Topology Manifold3 FloerLinks.Greene
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherTheorems.BergeKnots

/-- Two solid tori glued along their boundaries make a lens space or the product of the sphere and
the circle. -/
theorem lensSpace_or_product_of_solidTori {X : Type*} [TopologicalSpace X]
    {j g : closedBall (0 : ℂ) 1 × Circle → X} (hj : IsClosedEmbedding j) (hg : IsClosedEmbedding g)
    (hcov : range j ∪ range g = univ)
    (hint : range j ∩ range g = j '' {x | ‖(x.1 : ℂ)‖ = 1})
    (hbd : g '' {x | ‖(x.1 : ℂ)‖ = 1} = j '' {x | ‖(x.1 : ℂ)‖ = 1}) :
    (∃ (p : ℕ) (q : ℤ), 0 < p ∧ IsCoprime (p : ℤ) q ∧ Nonempty (X ≃ₜ LensSpace p q)) ∨
      Nonempty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := by
  -- the curve of the meridian of the second torus
  obtain ⟨γ, hγ⟩ : ∃ γ : C(Circle, Circle × Circle),
      ∀ v, g (solidTorusMeridian v) = j (torusToSolidTorus (γ v)) := by
    obtain ⟨h, hh⟩ := exists_homeomorph_of_range_eq_image
      (hg.isEmbedding.comp isEmbedding_torusToSolidTorus)
      (hj.isEmbedding.comp isEmbedding_torusToSolidTorus) (T := univ) (by
        rw [range_comp, range_torusToSolidTorus, hbd, image_univ, range_comp,
          range_torusToSolidTorus])
    refine ⟨⟨fun v => ((h (v, 1)) : Circle × Circle), by fun_prop⟩, fun v => ?_⟩
    exact (congrArg g (torusToSolidTorus_one v).symm).trans (hh (v, 1)).symm
  obtain ⟨U, g', hg', hr, hint', hbd', hglue, -⟩ := exists_linear_gluing hj hg hint hbd γ hγ
  have h : IsDehnFilling (closedBall (0 : ℂ) 1 × Circle) (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ u => (⟨((u ^ (U : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : Circle) : ℂ),
        mem_closedBall_zero_iff.2 (u ^ (U : Matrix (Fin 2) (Fin 2) ℤ) 0 0).norm_coe.le⟩,
          u ^ (U : Matrix (Fin 2) (Fin 2) ℤ) 1 0)) X := by
    refine IsDehnFillingGluing.isDehnFilling_solidTorus (j := j) (g := fun _ => g')
      ⟨hj, fun _ => hg', fun i k hik => absurd (Subsingleton.elim i k) hik, ?_, fun _ => hint',
        fun _ => hbd', fun _ u => ?_⟩
    · rw [iUnion_const, hr, hcov]
    · show g' (solidTorusMeridian u) = j _
      rw [← torusToSolidTorus_one, hglue, Torus.monomialMap_apply]
      simp only [one_zpow, mul_one]
      rfl
  generalize (U : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = a at h
  generalize (U : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = b at h
  have hco := Surgery.Unknot.isCoprime_of_isDehnFilling_solidTorus h
  rcases eq_or_ne b 0 with rfl | hb
  · exact Or.inr (Surgery.Unknot.nonempty_homeomorph_sphere_prod_circle_of_isDehnFilling h)
  obtain ⟨p, rfl | rfl⟩ := Int.eq_nat_or_neg b
  · have hp : 0 < p := by omega
    exact Or.inl ⟨p, -a, hp, hco.symm.neg_right,
      Surgery.Unknot.nonempty_homeomorph_lensSpace_of_isDehnFilling p hp h⟩
  · have hp : 0 < p := by omega
    have h' := Surgery.Unknot.isDehnFilling_solidTorus_neg h
    rw [neg_neg] at h'
    exact Or.inl ⟨p, - -a, hp, by simpa using hco.symm.neg_left,
      Surgery.Unknot.nonempty_homeomorph_lensSpace_of_isDehnFilling p hp h'⟩

variable {H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {k : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {U : Knot.Tube k}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- **The surgery with the framing of the surface** on a knot that is primitive in both handlebodies
is a lens space or the product of the sphere and the circle. -/
theorem lensSpace_or_product_of_isPrimitiveCurve (hs : IsSmoothHeegaardSplitting 2 H₁ H₂)
    (h₁ : IsPrimitiveCurve H₁ k) (h₂ : IsPrimitiveCurve H₂ k) (hU : IsSurfaceTube H₁ H₂ U)
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![0] ![1] oM) :
    (∃ (p : ℕ) (q : ℤ), 0 < p ∧ IsCoprime (p : ℤ) q ∧ Nonempty (M ≃ₜ LensSpace p q)) ∨
      Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := by
  have : T2Space M := hM.1
  have hk₁ : ∀ t, k 0 t ∈ H₁ := h₁.choose
  have hk₂ : ∀ t, k 0 t ∈ H₂ := h₂.choose
  -- the surgery as two pieces with two-handles
  obtain ⟨C, V, r, s, Φ, -, hdet, hglue⟩ := exists_isSurgeryCore hM
  obtain rfl : r = -1 := by linarith
  obtain ⟨g₁, d₁, g₂, d₂, hP₁, hP₂, hcov, hint, hbd, -⟩ :=
    exists_handlePieces (V := V) (s := s) (Φ := Φ) hs hU fun y t u θ hy =>
      hglue y t u θ (hy.trans (by push_cast; simp))
  -- the pieces are solid tori
  obtain ⟨U', hU', -⟩ := exists_isSurfaceTube
    (M := ⟨sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Manifold.sphereOrientation 3⟩)
    hs.symm k hk₂ hk₁ isOpen_univ fun _ => trivial
  obtain ⟨τ₁, hτ₁, hτ₁r, hτ₁b⟩ := FurtherProofs.LensRecognition.exists_solidTorus_of_primitive oM
    hs.isSmoothHandlebody_fst (fun t => hs.inter_eq_frontier_fst ▸ ⟨hk₁ t, hk₂ t⟩) h₁
    (exists_surjective_map_compl_curve hs h₁ hU) (Or.inl fun t w => (hU t w).1) hP₁
  obtain ⟨τ₂, hτ₂, hτ₂r, hτ₂b⟩ := FurtherProofs.LensRecognition.exists_solidTorus_of_primitive oM
    hs.isSmoothHandlebody_snd (fun t => hs.inter_eq_frontier_snd ▸ ⟨hk₁ t, hk₂ t⟩) h₂
    (exists_surjective_map_compl_curve hs.symm h₂ hU') (Or.inr fun t w => (hU t w).2) hP₂
  exact lensSpace_or_product_of_solidTori hτ₁ hτ₂ (by rw [hτ₁r, hτ₂r, hcov])
    (by rw [hτ₁r, hτ₂r, hint, hτ₁b]) (by rw [hτ₂b, hbd, hτ₁b])

end FurtherTheorems.BergeKnots
