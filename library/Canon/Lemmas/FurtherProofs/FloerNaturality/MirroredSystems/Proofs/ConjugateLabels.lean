/-
Labels of generators under diffeomorphisms that reverse the orientation.
-/
import Canon.Lemmas.HeegaardFloer.Reversal.ReflectedTriple
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.MovedLabels
import Canon.Lemmas.FurtherProofs.FloerNaturality.MirroredSystems.Proofs.MirroredPaths

/-!
# Labels on the conjugate surface

On the conjugate surface the two families of circles of a diagram change places, and the domains of
discs jump by the opposite numbers.  As the turns along both families have sum zero, the conjugate
of a point has the same label.  So a diffeomorphism that reverses the orientation carries the points
with the label of a pulled back class to those with the label of the class.

## Main results

* `FurtherProofs.FloerNaturality.hasLabel_conjDiagram_iff`: the conjugate diagram.
* `FurtherProofs.FloerNaturality.mem_chernTuples_mirror_iff`: the image under a diffeomorphism.
-/

open Set Filter Function Topology HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis Bruschlinsky
open FloerTheory.AbsoluteGrading (circleSum)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

section Jumps

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The two sides of a circle change places on the conjugate surface. -/
theorem sidePoint_toConj (c : Circle → S) (θ ε : ℝ) :
    sidePoint (toConj S ∘ c) θ ε = toConj S (sidePoint c θ (-ε)) := by
  refine Eq.trans ?_ (Reflection.chartAt_symm_side c (Circle.exp θ) _)
  unfold sidePoint
  rw [velocity_toConj]
  simp

/-- Jumps change their signs on the conjugate surface. -/
theorem hasJump_toConj_iff {f : ConjSurface S → ℤ} {c : Circle → S} {θ : ℝ} {n : ℤ} :
    HasJump f (toConj S ∘ c) θ n ↔ HasJump (f ∘ toConj S) c θ (-n) := by
  refine eventually_congr (.of_forall fun ε => ?_)
  rw [sidePoint_toConj, sidePoint_toConj, neg_neg]
  simp only [comp_apply]
  omega

/-- Turns change their signs on the conjugate surface. -/
theorem hasTurns_toConj_iff {d : ℕ} {a b : Fin d → Circle → S} {f : ConjSurface S → ℤ}
    {p : Fin d → ℤ} : HasTurns (fun i => toConj S ∘ a i) (fun i => toConj S ∘ b i) f p ↔
      HasTurns a b (f ∘ toConj S) (-p) :=
  forall₂_congr fun k t => imp_congr (forall_congr' fun j => not_congr <| by
    rw [range_comp (toConj S) (b j)]
    exact (toConj S).injective.mem_set_image) hasJump_toConj_iff

end Jumps

/-- **Labels are carried to the conjugate surface**, where the two families change places. -/
theorem hasLabel_conjDiagram_iff {D : PointedDiagram} (m : Fin D.k)
    (κ : H1 (ConjSurface D.Surface)) (x : D.Generator) :
    HasLabel κ (conjDiagram D).lower (conjDiagram D).upper ((conjDiagram D).w m)
        (symHomeomorph (toConj D.Surface) D.d x.1) ↔
      HasLabel (pullback (toConj D.Surface : C(D.Surface, ConjSurface D.Surface)) κ) D.lower
        D.upper (D.w m) x.1 := by
  have := D.isOfType.compactSpace
  have H := isConjugateCurves_conjDiagram D
  have hl := D.isCurveFamily_lower
  have hu := D.isCurveFamily_upper
  have hoff : ∀ w, toConj D.Surface w ∈ offCurves (range ∘ (conjDiagram D).lower)
      (range ∘ (conjDiagram D).upper) ↔ w ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := by
    intro w
    have e : ∀ c : Fin D.d → Circle → D.Surface, toConj D.Surface w ∈
        ⋃ i, range (toConj D.Surface ∘ c i) ↔ w ∈ ⋃ i, range (c i) := fun c => by
      simp only [range_comp, ← image_iUnion]
      exact (toConj D.Surface).injective.mem_set_image
    exact not_congr ((or_congr (e _) (e _)).trans or_comm)
  have key : ∀ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1)
      (f : ConjSurface D.Surface → ℤ), IsDomain (range ∘ (conjDiagram D).lower)
        (range ∘ (conjDiagram D).upper) (H.classEquiv x.1 x.1 φ) f ↔
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (f ∘ toConj D.Surface) := fun φ f =>
    ⟨fun h w hw n => (hasClassMultiplicity_classEquiv_iff H w φ n).symm.trans
      (h _ ((hoff w).2 hw) n), fun h w hw n => by
        obtain ⟨w, rfl⟩ := (toConj D.Surface).surjective w
        exact (hasClassMultiplicity_classEquiv_iff H w φ n).trans (h w ((hoff w).1 hw) n)⟩
  have sum : ∀ {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1}
      {f : ConjSurface D.Surface → ℤ} {p q : Fin D.d → ℤ}, IsDomain (range ∘ D.lower)
        (range ∘ D.upper) φ (f ∘ toConj D.Surface) →
      HasTurns D.lower D.upper (f ∘ toConj D.Surface) p →
      HasTurns (conjDiagram D).lower (conjDiagram D).upper f q →
      ∀ h, circleSum (conjDiagram D).lower h q κ = circleSum D.lower hl.continuous p
        (pullback (toConj D.Surface : C(D.Surface, ConjSurface D.Surface)) κ) := by
    intro φ f p q hf hp hq h
    have e := LinearMap.congr_fun (hp.circleSum_add_eq_zero hl hu D.crosses
      (fun w hw => hf.eventually_eq hl hu hw) (hasTurns_toConj_iff.1 hq)) (pullback
        (toConj D.Surface : C(D.Surface, ConjSurface D.Surface)) κ)
    rw [LinearMap.add_apply, LinearMap.zero_apply] at e
    rw [eq_neg_of_add_eq_zero_left e, circleSum_pullback hu.continuous]
    simp only [circleSum, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, LinearMap.neg_apply,
      neg_neg]
    rfl
  constructor
  · intro h φ μ f p ha hμ hf hp
    have hf' := (key φ (f ∘ (toConj D.Surface).symm)).2 hf
    obtain ⟨q, -, hq, -⟩ := exists_hasTurns (conjDiagram D).isCurveFamily_lower
      (conjDiagram D).isCurveFamily_upper hf'
    exact (h _ μ _ q (conjDiagram D).isCurveFamily_lower.continuous
      ((hasClassMaslovIndex_classEquiv_iff H φ μ).2 hμ) hf' hq).trans (sum hf hp hq _)
  · intro h φ' μ f q ha hμ hf hq
    obtain ⟨φ, rfl⟩ := (H.classEquiv x.1 x.1).surjective φ'
    have hf' := (key φ f).1 hf
    obtain ⟨p, -, hp, -⟩ := exists_hasTurns hl hu hf'
    exact (h φ μ _ p hl.continuous ((hasClassMaslovIndex_classEquiv_iff H φ μ).1 hμ) hf' hp).trans
      (sum hf' hp hq _).symm

/-- **Labels are carried by diffeomorphisms that reverse the orientation**, where the two families
change places. -/
theorem mem_chernTuples_mirror_iff {E : PointedDiagram} {S' : Type} [TopologicalSpace S']
    [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
    (ρ : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')
    (hρ : ∀ p, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ρ p : ℂ →L[ℝ] ℂ).det < 0) {a b : CircleFamily E}
    (ha : Isotopy.IsDiagramFamily E a) (hb : Isotopy.IsDiagramFamily E b)
    (hab : CurveFamily.Crosses a b) (m : Fin E.k) (κ : H1 S')
    {x : SymmetricProductSpace E.Surface E.d} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) :
    SymFamily.symmetricHomeomorph ρ x ∈ chernTuples (E := mirrorDiagram E ρ hρ) m κ
        (fun k => ρ ∘ b k) (fun k => ρ ∘ a k) ↔
      x ∈ chernTuples m (pullback (ρ.toHomeomorph : C(E.Surface, S')) κ) a b := by
  let D := Isotopy.withCircles ha hb hab
  let g : ConjSurface E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S' := (conjDiffeo E.Surface).symm.trans ρ
  have h := hasLabel_pushforward_iff (D := conjDiagram D) g
    (conjMarking (S := E.Surface) ρ hρ).isOrientationPreservingOn m κ
    ⟨symHomeomorph (toConj E.Surface) E.d x, (mem_torus_lower_iff D x).2 hx.2,
      (mem_torus_upper_iff D x).2 hx.1⟩
  have h' := hasLabel_conjDiagram_iff (D := D) m
    (pullback (g.toHomeomorph : C(ConjSurface E.Surface, S')) κ) ⟨x, hx⟩
  rw [← pullback_comp] at h'
  refine Iff.trans (iff_of_eq ?_) (h.trans h')
  refine congrArg (HasLabel κ (fun k => ρ ∘ b k) (fun k => ρ ∘ a k) (ρ (E.w m))) ?_
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  exact (SymFamily.symmetricMap_mk _ p).trans ((congrArg (SymFamily.symmetricMap g)
    (symHomeomorph_mk (toConj E.Surface) p)).trans (SymFamily.symmetricMap_mk g _)).symm

end FurtherProofs.FloerNaturality
