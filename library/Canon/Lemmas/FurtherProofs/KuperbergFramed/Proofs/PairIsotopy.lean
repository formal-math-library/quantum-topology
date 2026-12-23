/-
The scalars of two families of circles on a stage while one family moves by an isotopy.
-/
import Canon.Lemmas.FloerAnalysis.ISO.TransverseLift
import Canon.Lemmas.FloerAnalysis.MOV.Systems
import Canon.Lemmas.FurtherProofs.ContactClass.Tether.Proofs.IsotopyOff
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Isotopy.FingerValue

/-!
# Isotopies keep the scalar

An isotopy of circles beside a fixed system is a chain of diffeotopies which keep the system and of
small fingers at tangencies. Both keep the scalar.

## Main definitions

* `IsPartner K a b`: the circles `b` are embedded, disjoint and off `K`, and cross the circles `a`.

## Main results

* `HasPairValue.isotopy`: the scalar stays when the second family moves by an isotopy.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory Manifold
open FloerAnalysis FloerAnalysis.Isotopy FloerAnalysis.MOV
open scoped Manifold ContDiff Real

universe v u

namespace FurtherProofs.KuperbergFramed

/-- The circles `b` are embedded, disjoint and off the set `K`, and cross the circles `a`
transversally. -/
structure IsPartner {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n : ℕ} (K : Set S)
    (a b : Fin n → Circle → S) : Prop where
  isSmoothEmbedding : ∀ i, IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i)
  disjoint : Pairwise fun i j => Disjoint (range (b i)) (range (b j))
  disjoint_avoid : ∀ i, Disjoint (range (b i)) K
  crosses : HeegaardFloer.CurveFamily.Crosses a b

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H] {P : Kuperberg.TypedIntegrals H L}
  {X : Canon.ClosedOrientedManifold 3}
  {F : (p : X.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {A : Stage X}
  {H₁ H₂ : Set X.carrier} {z : End (𝟙_ C)} {n : ℕ} {a b b' : Fin n → Circle → A.diagram.Surface}

/-- **The scalar stays when the second family moves by an isotopy** off the marked point. -/
theorem HasPairValue.isotopy (hside : IsSide A.side) (ha : IsSystem (range A.diagram.w) a)
    (hb : IsPartner (range A.diagram.w) a b) (hb' : IsPartner (range A.diagram.w) a b')
    (hiso : IsSmoothCircleIsotopy (range A.diagram.w) b b')
    (hz : HasPairValue P F A H₁ H₂ (fun i => range (a i)) (fun i => range (b i)) z) :
    HasPairValue P F A H₁ H₂ (fun i => range (a i)) (fun i => range (b' i)) z := by
  have hα := isCircleSystem_comp_exp ha.isSmoothEmbedding ha.disjoint ha.disjoint_avoid
  refine (ContactClass.rel_of_isotopy (finite_range A.diagram.w).isClosed ha.isSmoothEmbedding
    ha.disjoint (N := IsPartner (range A.diagram.w) a) (R := fun b b' => ∀ z : End (𝟙_ C),
      HasPairValue P F A H₁ H₂ (fun i => range (a i)) (fun i => range (b i)) z ↔
        HasPairValue P F A H₁ H₂ (fun i => range (a i)) (fun i => range (b' i)) z)
    (fun b hb => ⟨hb.1, hb.2, hb.3, hb.4⟩) (fun b b' hb hi h1 h2 h3 => ⟨h1, h2, ?_, h3⟩)
    (fun b b' h z => (h z).symm) (fun _ _ _ _ _ _ h h' z => (h z).trans (h' z)) ?_ ?_ hb hb' hiso
    z).1 hz
  · -- the new circles are off the marked point
    obtain ⟨E, -, -, hE, hE'⟩ := hi
    intro i
    obtain ⟨j, hj⟩ := hE.ge (mem_range_self i)
    exact (show (range fun u => E j (1, u)) = range (b' i) from hj) ▸ ((hE' 1 (by simp)).1 j).2
  · intro b b' Φ _ _ hΦ hΦ' hΦ0 hΦK hΦa hΦb z
    have hsymm : ∀ c : Set A.diagram.Surface, (Φ 1).symm '' (Φ 1 '' c) = c := fun c => by
      rw [← image_comp, show (Φ 1).symm ∘ Φ 1 = id from funext (Φ 1).symm_apply_apply, image_id]
    have hK : ∀ x ∈ range A.diagram.w, (Φ 1).symm x = x := fun x hx => by
      conv_lhs => rw [← hΦK 1 x hx, (Φ 1).symm_apply_apply]
    refine ⟨fun h => (h.diffeotopy hside hΦ hΦ' hΦ0 (hΦK 1)).congr
      (congrArg range (funext fun i => (hΦa 1 i).symm)) hΦb.symm, fun h =>
        (h.diffeotopy hside (Φ := fun t => (Φ t).symm) hΦ' hΦ (fun x => ?_) hK).congr
          (congrArg range (funext fun i => ?_)) ?_⟩
    · conv_lhs => rw [← hΦ0 x, (Φ 0).symm_apply_apply]
    · rw [← hΦa 1 i, hsymm, hΦa]
    · have h1 : (fun i => (Φ 1).symm '' range (b' i)) = image (Φ 1).symm ∘ (range ∘ b') := rfl
      rw [h1, range_comp, ← hΦb, ← range_comp]
      exact congrArg range (funext fun i => (hsymm _).symm)
  · intro G r i₀ u₀ q ρ hG htan
    have h1 := HasPairValue.eventually_finger (P := P) (F := F) (H₁ := H₁) (H₂ := H₂)
      hside hα hG htan
    have h2 : ∀ᶠ c in 𝓝 (0 : ℝ), _ := (show Tendsto (fun c : ℝ => -c) (𝓝 0) (𝓝 0) by
      simpa using (continuous_neg (G := ℝ)).tendsto 0).eventually h1
    have hexp : ∀ c : ℝ, (fun i => bandCurve G (c * r, 0) i ∘ Circle.exp) =
        fun i u => G i (u, c * (r * Real.sin u)) := fun c => funext₂ fun i u => by
      rw [Function.comp_apply, bandCurve, circleDescent_exp (γ := waveGraph G (c * r, 0) i)
        (fun t => by simp only [waveGraph, periodic_wave _ t, (hG.isBand i).periodic])]
      simp [waveGraph, wave, mul_assoc]
    have hrange : ∀ (c : ℝ) (i : Fin n), range (bandCurve G (c * r, 0) i) =
        range fun u => G i (u, c * (r * Real.sin u)) := fun c i => by
      rw [hG.range_bandCurve]
      simp [wave, mul_assoc]
    have htr : ∀ c : ℝ, IsPartner (range A.diagram.w) a (bandCurve G (c * r, 0)) →
        IsTransverse (fun i => a i ∘ Circle.exp) fun i u => G i (u, c * (r * Real.sin u)) :=
      fun c hc => hexp c ▸ isTransverse_comp_exp ha.isSmoothEmbedding hc.1 hc.4
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2] with c hc hc' hN hN' z
    rw [← neg_mul] at hN
    have hlow : ∀ i, range (a i ∘ Circle.exp) = range (a i) := fun i =>
      Circle.exp_surjective.range_comp _
    simp only [← neg_mul, hrange]
    simp only [hlow] at hc hc'
    refine ⟨hc z (htr c hN') (htr (-c) hN), fun h => hc' z (htr (-c) hN) ?_ ?_⟩
    · simpa only [neg_neg] using htr c hN'
    · simpa only [neg_neg] using h

end FurtherProofs.KuperbergFramed
