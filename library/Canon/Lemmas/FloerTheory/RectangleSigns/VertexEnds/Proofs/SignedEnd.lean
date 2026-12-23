/-
The signed end of rectangles at one configuration with a disc at an infinite end.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexEnds.Evaluations
import Canon.Lemmas.FloerTheory.SignedRectangles.Proofs.EvaluatedEnds

/-!
# The signed end at a rectangle with a disc at an infinite end

The rectangles spliced at late lengths with centred disc form a path in the length.  Along it the
value of a form at the disc falls, so a coordinate that this value directs near the spliced
sections by `σ` makes the neighbourhoods of the configuration in the frame an end of sign `σ`
(Ozsváth and Szabó, proof of Theorem 8.16, with signs).

## Main results

* `FloerTheory.RectangleSigns.isSignedEnd_frameEndSet`: the signed end.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Filter
open HeegaardFloer (strip IsWhitneyDisk)
open FloerAnalysis FloerAnalysis.Punctured
open FloerTheory.SignedRectangles (IsSignedEnd)
open GLUB (stripPointIn)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {X : Type*} [MetricSpace X] {j : Bool}

/-- The two infinite vertices of a rectangle in the frame. -/
theorem frameTurn_rectangle_vertices {Ta Tb Tc Td : Set X} {x y z v : X}
    {u : C(closedBall (0 : ℂ) 1, X)} {ℓ : ℝ}
    (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * ℓ)) Ta Tb Tc Td x y z v) u) :
    frameTurn j u (vertexPoint 2) = (bif j then v else x) ∧
      frameTurn j u (vertexPoint 0) = (bif j then x else v) := by
  have h₀ := apply_rectangleVertex hu 0
  have h₃ := apply_rectangleVertex hu 3
  cases j
  · exact ⟨(congrArg u
        (Subtype.ext (by simp [vertexPoint, rectangleVertex, endVertex]))).trans h₀,
      (congrArg u (Subtype.ext (by simp [vertexPoint, rectangleVertex, endVertex]))).trans h₃⟩
  · exact ⟨(congrArg u (Subtype.ext
        (by simp [Duality.negDisk, vertexPoint, rectangleVertex, endVertex]))).trans h₃,
      (congrArg u (Subtype.ext
        (by simp [Duality.negDisk, vertexPoint, rectangleVertex, endVertex]))).trans h₀⟩

/-- The two vertices of a disc in the frame. -/
theorem frameTurn_disc_vertices {T₀ T₁ : Set X} {x v w : X} {D : C(closedBall (0 : ℂ) 1, X)}
    (hD : IsWhitneyDisk T₀ T₁ (bif j then w else v) (bif j then x else w) D) :
    frameTurn j D (vertexPoint 2) = (bif j then x else v) ∧
      frameTurn j D (vertexPoint 0) = w := by
  cases j
  · exact ⟨hD.1 _ (by simp [vertexPoint]), hD.2.1 _ (by simp [vertexPoint])⟩
  · exact ⟨hD.2.1 _ (by simp [Duality.negDisk, vertexPoint]),
      hD.1 _ (by simp [Duality.negDisk, vertexPoint])⟩

/-- A map that is not constant is not so in the frame. -/
theorem exists_frameTurn_ne {u : C(closedBall (0 : ℂ) 1, X)} {c : X} (hu : ∃ a, u a ≠ c) :
    ∃ s t, frameTurn j u (stripPointIn s t) ≠ c := by
  obtain ⟨a, ha⟩ := hu
  by_contra hall
  push Not at hall
  have e : frameTurn j u = ContinuousMap.const _ c := GLUB.eq_of_forall_stripPointIn hall
  refine ha ?_
  rw [← frameTurn_frameTurn j u, e]
  cases j <;> rfl

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] [ChartedSpace (Fin d → ℂ) X] {Ta Tb Tc Td : Set X}
  {h ρ R r c₀ : ℝ} {x y z v w : X}
  {Φ : Bool → (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : Bool → (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Bool → Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Bool → Set ((ℝ × ℝ) × X)}
  {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)} {G : Bool → Type*}
  [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  {P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)}
  {U D : C(closedBall (0 : ℂ) 1, X)}
  {J : ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
  {k : RectangleClass Ta Tb Tc Td (bif j then w else x) y z (bif j then v else w)}
  {Φc : rectangleModuli J k → ℝ → ℝ}
  {𝒞 : Set (Set ↥(rectangleModuli J k) × (↥(rectangleModuli J k) → ℝ))} {σ : ℤ}

/-- **The signed end at one configuration in the frame of the rectangle.**  With existence and
uniqueness of centred members, near zeros near in norm and a value of a form at the disc that
`σ` times a coordinate follows downwards near the spliced sections, the neighbourhoods of the
configuration form an end of sign `σ`. -/
theorem isSignedEnd_frameEndSet
    (H : IsJoinedRectangleVertex j Ta Tb Tc Td h x y z v w Φ Ψ V W ρ R) (hr : r < ρ)
    (hCj : C j = {0, h}) (hC₀ : C (!j) = ∅) (hrad : ∀ k, (P k).coeff.radius = r)
    (hU : ∀ q ∈ rectangleStrip h, stripForm U (bandPoint h c₀ q) = Φ j (q, rep (P j).sol q))
    (hD : ∀ q ∈ strip, stripForm D q = Φ (!j) (q, rep (P !j).sol q))
    (hp : 2 < p) (hp' : p ≠ ⊤) (hc : |c₀| < bandRadius h)
    (hWU : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * (h + c₀))) Ta Tb Tc Td x y z v) U)
    (hWD : IsWhitneyDisk Ta (bif j then Tb else Td) (bif j then w else v) (bif j then x else w) D)
    (hneU : ∃ a, U a ≠ bif j then v else x) (hneD : ∃ a, D a ≠ w)
    (hchart : ∀ a : rectangleModuli J k,
      ∃ e : OpenPartialHomeomorph ↥(rectangleModuli J k) ℝ, a ∈ e.source)
    (hΦc : GLUB.IsCentre (fun (a : rectangleModuli J k) s t => frameTurn j a.1.2 (stripPointIn s t))
      (fun s t => frameTurn j U (stripPointIn s t))
      (fun s t => frameTurn j D (stripPointIn s t)) (fun _ b => b) Φc)
    (hex : ∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ a : rectangleModuli J k, |a.1.1 - (h + c₀)| ≤ ε ∧
      GLUB.IsSplicedAt (fun s t => frameTurn j U (stripPointIn s t))
        (fun s t => frameTurn j D (stripPointIn s t)) ε 0 T
          (fun s t => frameTurn j a.1.2 (stripPointIn s t)) ∧
      Φc a T = 0)
    (huniq : ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ a a' : rectangleModuli J k,
      |a.1.1 - (h + c₀)| ≤ ε → |a'.1.1 - (h + c₀)| ≤ ε →
      GLUB.IsSplicedAt (fun s t => frameTurn j U (stripPointIn s t))
          (fun s t => frameTurn j D (stripPointIn s t)) ε 0 T
            (fun s t => frameTurn j a.1.2 (stripPointIn s t)) →
        Φc a T = 0 →
      GLUB.IsSplicedAt (fun s t => frameTurn j U (stripPointIn s t))
          (fun s t => frameTurn j D (stripPointIn s t)) ε 0 T
            (fun s t => frameTurn j a'.1.2 (stripPointIn s t)) →
        Φc a' T = 0 → a = a')
    (hsec : ∀ T, |h| + R + 1 ≤ T → ∀ a : rectangleModuli J k, |a.1.1 - h| < bandRadius h →
      (∀ q ∈ rectangleStrip h,
        (q, stripForm a.1.2 (bandPoint h (a.1.1 - h) q)) ∈ glueVertexSet j T R W ∧
        ‖glueVertex j T Ψ (q, stripForm a.1.2 (bandPoint h (a.1.1 - h) q))‖ ≤ r) →
      ∃ ξ : PuncturedSections d (hC j) p,
        EqOn (rep ξ) (fun q => glueVertex j T Ψ (q, stripForm a.1.2 (bandPoint h (a.1.1 - h) q)))
          (rectangleStrip h) ∧
        rectangleEquation h (glueVertex j T Φ) (fun _ : EuclideanSpace ℝ (Fin 0) => J)
          ((0, a.1.1 - h), ξ) = 0)
    (hprior : ∀ δ > 0, ∃ m > 0, ∀ᶠ T in atTop, ∀ (hN : IsLongNeck C T) (t : ℝ)
      (ζ : PuncturedSections d (hN.isSpaced hC) p), |t - c₀| ≤ m →
      rectangleEquation h (glueVertex j T Φ) (fun _ : EuclideanSpace ℝ (Fin 0) => J)
        ((0, t), frameSections hC hC₀ hN (gluedSection P hN + ζ)) = 0 →
      (∀ q, ‖rep ζ q‖ ≤ m) → ‖ζ‖ ≤ δ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ strip) (hp₀W : (p₀, stripForm D p₀) ∈ W !j)
    {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} {w₀ : ℝ} (hw₀ : 0 < w₀)
    (hder : HasDerivAt
      (fun s => ℓ (Ψ (!j) (p₀, stripForm D (frameMove j (frameMove j p₀ + (0, s)))))) w₀ 0)
    (hσ : σ = 1 ∨ σ = -1)
    (hsign : ∃ δ > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (hN : IsLongNeck C T) (a : rectangleModuli J k)
      (ζ : PuncturedSections d (hN.isSpaced hC) p), |a.1.1 - (h + c₀)| ≤ δ → ‖ζ‖ ≤ δ →
      EqOn (rep (frameSections hC hC₀ hN (gluedSection P hN + ζ)))
        (fun q => glueVertex j T Ψ (q, stripForm a.1.2 (bandPoint h (a.1.1 - h) q)))
        (rectangleStrip h) →
      IsBandSection h (glueVertex j T Φ) ρ (a.1.1 - h)
        (rep (frameSections hC hC₀ hN (gluedSection P hN + ζ))) a.1.2 →
      rectangleEquation h (glueVertex j T Φ) (fun _ : EuclideanSpace ℝ (Fin 0) => J)
        ((0, a.1.1 - h), frameSections hC hC₀ hN (gluedSection P hN + ζ)) = 0 →
      ∃ c ∈ 𝒞, a ∈ c.1 ∧ ∃ N ∈ 𝓝 a,
        ContinuousOn (fun b : rectangleModuli J k => frameValue j T (Ψ !j) p₀ ℓ b.1.2) N ∧
        InjOn (fun b : rectangleModuli J k => frameValue j T (Ψ !j) p₀ ℓ b.1.2) N ∧
        ∀ b ∈ N, ∀ b' ∈ N,
          frameValue j T (Ψ !j) p₀ ℓ b'.1.2 < frameValue j T (Ψ !j) p₀ ℓ b.1.2 →
          (σ : ℝ) * c.2 b < σ * c.2 b') :
    IsSignedEnd 𝒞 (frameEndSet (fun a : rectangleModuli J k => a.1.2) (fun a => a.1.1) j (h + c₀)
      U D) σ := by
  obtain ⟨hU₂, hU₀⟩ := frameTurn_rectangle_vertices (j := j) hWU
  obtain ⟨hD₂, hD₀⟩ := frameTurn_disc_vertices hWD
  have hlim := fun u : C(closedBall (0 : ℂ) 1, X) =>
    FloerAnalysis.hasLimits_stripPointIn (frameTurn j u)
  refine SignedRectangles.isSignedEnd_of_evaluations
    (ev := fun a : rectangleModuli J k => frameTurn j a.1.2)
    ((continuous_frameTurn j).comp (continuous_snd.comp continuous_subtype_val))
    continuous_height (x := bif j then v else x) (y := bif j then x else v) (z := w)
    (hU₀ ▸ hU₂ ▸ hlim U) (hD₀ ▸ hD₂ ▸ hlim D) (fun a => ?_) (exists_frameTurn_ne hneU)
    (exists_frameTurn_ne hneD) ((frameTurn j U).continuous.comp GLUB.continuous_stripPointIn)
    ((frameTurn j D).continuous.comp GLUB.continuous_stripPointIn) hchart hΦc hex huniq hσ
    (exists_frame_evaluations H hr hCj hC₀ hrad hU hD hp hp' hc (hD₂.trans hU₀.symm) hsec hprior
      hp₀ hp₀W hw₀ hder hsign)
  obtain ⟨⟨ℓ', u⟩, -, hu, -⟩ := a
  obtain ⟨e₂, e₀⟩ := frameTurn_rectangle_vertices (j := j) hu
  have h' := hlim u
  rw [e₂, e₀] at h'
  show GLUB.HasLimits (fun s t => frameTurn j u (stripPointIn s t)) _ _
  cases j <;> exact h'

end FloerTheory.RectangleSigns

end
