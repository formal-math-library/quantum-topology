/-
Regularity of glued triangles for data of multi-diagrams.
-/
import Canon.Lemmas.FloerApplications.Based.TRI.HomotopyGluedTop
import Canon.Lemmas.FloerApplications.Based.TRI.DiagramTriangleCharts
import Canon.Lemmas.FloerApplications.Based.TRI.TriangleFredholm
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.TriangleRegular
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Renumber

/-!
# Regular glued triangles of multi-diagrams

In data of a multi-diagram the structures of a family have coefficients, the linearised equation
at a triangle has the index of the class and a chart family that reads a triangle inside its
radius has it as a section.  So for a split triple of multi-diagrams, the circles and places
renumbered, a triangle of index zero made of a regular one of the piece and thin triangles is
regular.

## Main results

* `FloerTheory.BorderedUniqueness.exists_section_of_reading`: the sections.
* `FloerTheory.BorderedUniqueness.IsTriangleBlock.isRegularTriangle_of_data`: regularity.
-/

open Set Metric Filter SymmetricProductSpace HeegaardFloer FarFloer.Based
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerTheory.BorderedUniqueness

section Data

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {P : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P k))
  {T : ℝ}
  {F : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hF : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric (P 0) (P 1) (P 2) T F)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

include hij hjl hil hP hF in
/-- A chart family that reads a holomorphic triangle of the data inside its radius has it as a
section. -/
theorem exists_section_of_reading (hp' : p ≠ ⊤) {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} {c : D.TriClass x y v}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F c)
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Θ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R r : ℝ}
    (h : IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 Φ Θ V W ρ R) (hr : r < ρ)
    (hread : ∀ q ∈ triangleStrip, (q, stripForm u q) ∈ W ∧ ‖Θ (q, stripForm u q)‖ ≤ r) :
    ∃ ξ : Punctured.PuncturedSections D.d isSpaced_zero p,
      IsTriangleSection Φ ρ (Punctured.rep ξ) u := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨hsm, K, hK, hpc⟩ := Δ.exists_isPieceTriangle_of_mem hij hjl hil (hP 0) (hP 1) (hP 2)
    (he i l hil) hF hu
  obtain ⟨hW, -, -, -⟩ := id hu
  obtain ⟨K', hK', hdecay⟩ := h.exists_piece_decay (he i l hil) hK hr
  obtain ⟨ξ, hξ⟩ := Punctured.exists_section_of_decay (hC := isSpaced_zero) (p := p) hp' hK'
    (one_div_pos.2 hK) (hdecay u hW hsm hpc hread)
  rw [puncturedStrip_zero] at hξ
  exact ⟨ξ, ⟨r, hr, fun q hq => (hξ hq).symm ▸ (hread q hq).2⟩,
    fun q hq => by rw [hξ hq]; exact (h.right_inv _ (hread q hq).1).2.symm⟩

include hij hjl hil hP hF in
/-- At a holomorphic triangle of index zero of the data, in every chart family with it as a
section the linearised equation is Fredholm of index zero. -/
theorem isFredholm_index_zero (hp : 2 < p) (hp' : p ≠ ⊤)
    {x y v : SymmetricProductSpace D.Surface D.d}
    {c : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v}
    (hc : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F c) :
    ∀ Φ Θ V W ρ R (ξ : Punctured.PuncturedSections D.d isSpaced_zero p),
      IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x y v Φ Θ V W ρ R →
      IsTriangleSection Φ ρ (Punctured.rep ξ) u →
      let L := (fderiv ℝ (Punctured.puncturedMap
          (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => F)
          (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => F)) (0, ξ)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) _)
      L.IsFredholm ∧ L.toLinearMap.index = 0 := fun Φ Θ V W ρ R ξ h hξ => by
  have hs := Δ.isSmoothTriangle_of_mem hij hjl hil (hP 0) (hP 1) (hP 2) (J := ⟨F, hF⟩) hu
  obtain ⟨hW, hq, -⟩ := id hu
  obtain ⟨h₁, h₂⟩ :=
    Δ.isFredholm_index_triangle hij hjl hil (hP 0) (hP 1) (hP 2) hp hp' ⟨F, hF⟩ hs h hξ
  exact ⟨h₁, h₂ hW 0 (hq.symm ▸ hc)⟩

end Data

section Cast

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
  [Nonempty S'] [CompactSpace S'] {d m : ℕ} {e : OpenPartialHomeomorph S S'} {U : Set S'}
  {a b c : Fin d → Circle → S} {k' : ℕ} {wR : Fin k' → S}
  {A B C : Fin (d + m) → Circle → S'} {k : ℕ} {w : Fin k → S'}
  {α β γ : Fin m → Circle → S'} {xL yL vL : Fin m → S'}
  {Ψ : Fin m → C(closedBall (0 : ℂ) 1, S')}
  {KR : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {J : ℂ → ∀ x : SymmetricProductSpace S' (d + m),
      TangentSpace 𝓘(ℝ, Fin (d + m) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + m) → ℂ) x}
  {xR yR vR : SymmetricProductSpace S d} {uR : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Renumbering circles and places keeps the regularity of a glued triangle. -/
theorem IsTriangleBlock.isRegularTriangle_castTuple
    (h : IsTriangleBlock e U a b c wR A B C w α β γ xL yL vL Ψ KR J) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hs : ∀ z, ∀ r ∈ points (uR z), r ∈ e.source)
    (hW : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) xR yR vR uR)
    {n : ℕ} (hn : d + m = n) {A' B' C' : Fin n → Circle → S'}
    (hA : ∃ σ : Fin n ≃ Fin (d + m), ∀ o, range (A' o) = range (A (σ o)))
    (hB : ∃ σ : Fin n ≃ Fin (d + m), ∀ o, range (B' o) = range (B (σ o)))
    (hC : ∃ σ : Fin n ≃ Fin (d + m), ∀ o, range (C' o) = range (C (σ o)))
    {x y v : SymmetricProductSpace S' n}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' n)}
    (hval : ∀ z, u z = castTuple hn (glueTriangle e Ψ uR z))
    (hW' : IsWhitneyTriangle (torus (range ∘ A')) (torus (range ∘ B')) (torus (range ∘ C')) x y v u)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ (diskExtension u) puncturedTriangle)
    {F : EndomorphismFamily 𝓘(ℝ, Fin n → ℂ) (SymmetricProductSpace S' n)}
    (hF : F = fun z => castStructure hn (J z))
    (hcoeffR : ∀ Φ Θ V W ρ R,
      IsTriangleChart (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) xR yR vR
        Φ Θ V W ρ R →
      ∃ R₁, Punctured.IsPuncturedCoeff {0} (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R₁
        (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => KR)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => KR))
    (hcoeff : ∀ Φ Θ V W ρ R,
      IsTriangleChart (torus (range ∘ A')) (torus (range ∘ B')) (torus (range ∘ C')) x y v
        Φ Θ V W ρ R →
      ∃ R₁, Punctured.IsPuncturedCoeff {0} (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R₁
        (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => F)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => F))
    (hfredR : ∀ Φ Θ V W ρ R (ξ : Punctured.PuncturedSections d isSpaced_zero p),
      IsTriangleChart (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) xR yR vR
        Φ Θ V W ρ R → IsTriangleSection Φ ρ (Punctured.rep ξ) uR →
      let L := (fderiv ℝ (Punctured.puncturedMap
          (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => KR)
          (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => KR)) (0, ξ)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) _)
      L.IsFredholm ∧ L.toLinearMap.index = 0)
    (hfred : ∀ Φ Θ V W ρ R (ξ : Punctured.PuncturedSections n isSpaced_zero p),
      IsTriangleChart (torus (range ∘ A')) (torus (range ∘ B')) (torus (range ∘ C')) x y v
        Φ Θ V W ρ R → IsTriangleSection Φ ρ (Punctured.rep ξ) u →
      let L := (fderiv ℝ (Punctured.puncturedMap
          (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => F)
          (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => F)) (0, ξ)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) _)
      L.IsFredholm ∧ L.toLinearMap.index = 0)
    (hsec : ∀ Φ Θ V W ρ R r,
      IsTriangleChart (torus (range ∘ A')) (torus (range ∘ B')) (torus (range ∘ C')) x y v
        Φ Θ V W ρ R → r < ρ →
      (∀ q ∈ triangleStrip, (q, stripForm u q) ∈ W ∧ ‖Θ (q, stripForm u q)‖ ≤ r) →
      ∃ ξ : Punctured.PuncturedSections n isSpaced_zero p,
        IsTriangleSection Φ ρ (Punctured.rep ξ) u)
    (hreg : IsRegularTriangle p KR (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      xR yR vR uR) :
    IsRegularTriangle p F (torus (range ∘ A')) (torus (range ∘ B')) (torus (range ∘ C')) x y v
      u := by
  subst hn
  obtain rfl : u = glueTriangle e Ψ uR := ContinuousMap.ext hval
  obtain rfl : F = J := hF
  have htor : ∀ {A A' : Fin (d + m) → Circle → S'},
      (∃ σ : Fin (d + m) ≃ Fin (d + m), ∀ o, range (A' o) = range (A (σ o))) →
      torus (range ∘ A') = torus (range ∘ A) := fun {A A'} ⟨σ, hσ⟩ =>
    (congrArg torus (funext hσ : range ∘ A' = (range ∘ A) ∘ σ)).trans (torus_comp_perm _ σ)
  rw [htor hA, htor hB, htor hC] at hW' hcoeff hfred hsec ⊢
  obtain ⟨tx, ty, tv, -⟩ := h.thin.isWhitneyTriangle_thinPart
  obtain rfl : x = gluePair e (xR, SymmetricProductSpace.mk xL) := by
    rw [← hW'.1 ⟨-Complex.I, by simp⟩ rfl, glueTriangle_apply hs, hW.1 _ rfl, tx _ rfl]
  obtain rfl : y = gluePair e (yR, SymmetricProductSpace.mk yL) := by
    rw [← hW'.2.1 ⟨-1, by simp⟩ rfl, glueTriangle_apply hs, hW.2.1 _ rfl, ty _ rfl]
  obtain rfl : v = gluePair e (vR, SymmetricProductSpace.mk vL) := by
    rw [← hW'.2.2.1 ⟨Complex.I, by simp⟩ rfl, glueTriangle_apply hs, hW.2.2.1 _ rfl, tv _ rfl]
  exact h.isRegularTriangle_glueTriangle hp hp' hs hW hsm hcoeffR hcoeff hfredR hfred hsec hreg

end Cast

variable {N N' : ℕ} {DR : MultiDiagram N} (ΔR : MultiAnalyticData DR) {iR jR lR : Fin N}
  (hijR : iR ≠ jR) (hjlR : jR ≠ lR) (hilR : iR ≠ lR)
  {PR : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin DR.d → ℂ) (SymmetricProductSpace DR.Surface DR.d)}
  (hPR : ∀ o, IsNearlySymmetricPathFor SymmetricProductSpace.mk ΔR.nearDiagonal ΔR.metric (PR o))
  {TR₀ : ℝ}
  {KR : EndomorphismFamily 𝓘(ℝ, Fin DR.d → ℂ) (SymmetricProductSpace DR.Surface DR.d)}
  (hKR : IsTriangleFamily (range ∘ DR.curve iR) (range ∘ DR.curve jR) (range ∘ DR.curve lR)
    ΔR.marked ΔR.nearDiagonal ΔR.metric (PR 0) (PR 1) (PR 2) TR₀ KR)
  {D : MultiDiagram N'} (Δ : MultiAnalyticData D) {i j l : Fin N'}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {P : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ o, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P o))
  {T : ℝ}
  {F : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hF : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric (P 0) (P 1) (P 2) T F)
  {m : ℕ} {e : OpenPartialHomeomorph DR.Surface D.Surface} {U : Set D.Surface} {k' : ℕ}
  {wR : Fin k' → DR.Surface} {A B C : Fin (DR.d + m) → Circle → D.Surface} {k : ℕ}
  {w : Fin k → D.Surface} {α β γ : Fin m → Circle → D.Surface} {xL yL vL : Fin m → D.Surface}
  {Ψ : Fin m → C(closedBall (0 : ℂ) 1, D.Surface)}
  {J : ℂ → ∀ x : SymmetricProductSpace D.Surface (DR.d + m),
      TangentSpace 𝓘(ℝ, Fin (DR.d + m) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (DR.d + m) → ℂ) x}

include hijR hjlR hilR hPR hKR hij hjl hil hP hF in
/-- **Glued triangles of index zero are regular**, for data of a piece and of a glued diagram whose
circles and places are those of a split triple, renumbered, and a triangle of the piece of index
zero that is regular. -/
theorem IsTriangleBlock.isRegularTriangle_of_data
    (h : IsTriangleBlock e U (DR.curve iR) (DR.curve jR) (DR.curve lR) wR A B C w α β γ xL yL vL Ψ
      KR J) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) (hn : DR.d + m = D.d)
    (hA : ∃ σ : Fin D.d ≃ Fin (DR.d + m), ∀ o, range (D.curve i o) = range (A (σ o)))
    (hB : ∃ σ : Fin D.d ≃ Fin (DR.d + m), ∀ o, range (D.curve j o) = range (B (σ o)))
    (hC : ∃ σ : Fin D.d ≃ Fin (DR.d + m), ∀ o, range (D.curve l o) = range (C (σ o)))
    (hFJ : F = fun z => castStructure hn (J z))
    {xR : DR.Generator iR jR} {yR : DR.Generator jR lR} {vR : DR.Generator iR lR}
    {cR : DR.TriClass xR yR vR}
    (hcR : IsTriangleIndex (range ∘ DR.curve iR) (range ∘ DR.curve jR) (range ∘ DR.curve lR) cR 0)
    {uR : C(closedBall (0 : ℂ) 1, SymmetricProductSpace DR.Surface DR.d)}
    (huR : uR ∈ triangleModuli 𝓘(ℝ, Fin DR.d → ℂ) KR cR)
    (hs : ∀ z, ∀ r ∈ points (uR z), r ∈ e.source)
    (hreg : IsRegularTriangle p KR (torus (range ∘ DR.curve iR)) (torus (range ∘ DR.curve jR))
      (torus (range ∘ DR.curve lR)) xR.1 yR.1 vR.1 uR)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {c : D.TriClass x y v}
    (hc : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F c)
    (hval : ∀ z, u z = castTuple hn (glueTriangle e Ψ uR z)) :
    IsRegularTriangle p F (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 u :=
  h.isRegularTriangle_castTuple hp hp' hs huR.1 hn hA hB hC hval hu.1
    (Δ.isSmoothTriangle_of_mem hij hjl hil (hP 0) (hP 1) (hP 2) (J := ⟨F, hF⟩) hu).2.1 hFJ
    (fun _ _ _ _ _ _ hΦ => (ΔR.hasTriangleCoefficients hijR hjlR (PR 0) (PR 1) (PR 2) TR₀
      ).exists_const hΦ ⟨KR, hKR⟩ 0)
    (fun _ _ _ _ _ _ hΦ => (Δ.hasTriangleCoefficients hij hjl (P 0) (P 1) (P 2) T
      ).exists_const hΦ ⟨F, hF⟩ 0)
    (isFredholm_index_zero ΔR hijR hjlR hilR hPR hKR hp hp' hcR huR)
    (isFredholm_index_zero Δ hij hjl hil hP hF hp hp' hc hu)
    (fun _ _ _ _ _ _ _ hΦ hr hread =>
      exists_section_of_reading Δ hij hjl hil hP hF hp' hu hΦ hr hread) hreg

end FloerTheory.BorderedUniqueness

end
