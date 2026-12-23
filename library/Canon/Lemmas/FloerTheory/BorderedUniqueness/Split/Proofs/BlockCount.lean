/-
The triangles of a renumbered split triple: splitting, regularity and counts.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.TriangleBijection
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.TriangleRegularData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.TriangleStability

/-!
# Counts of a renumbered block

Let a triple of a multi-diagram be a split triple with the circles and places renumbered, with the
structures of the block, and let the triangles of index at most zero of the piece be regular.  Then
from starts with the first two tuples of the thin triangles the triangles avoiding the test points
are regular, and the rigid ones are as many as those of the piece when the third vertex ends in
the third tuple of the thin triangles, and none otherwise.

## Main results

* `FloerTheory.BorderedUniqueness.IsTriangleBlock.exists_eq_castTuple`: the splitting.
* `FloerTheory.BorderedUniqueness.IsTriangleBlock.isRegularTriangle_of_start`: regularity.
* `FloerTheory.BorderedUniqueness.IsTriangleBlock.ncard_rigidTriangles_castTuple`,
  `FloerTheory.BorderedUniqueness.IsTriangleBlock.exists_eq_of_rigid`: the counts.
-/

open Set Metric Filter SymmetricProductSpace HeegaardFloer FarFloer.Based
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerTheory.BorderedUniqueness

section Cast

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {d m : ℕ} {e : OpenPartialHomeomorph S S'} {U : Set S'}
  {a b c : Fin d → Circle → S} {k' : ℕ} {wR : Fin k' → S}
  {A B C : Fin (d + m) → Circle → S'} {k : ℕ} {w : Fin k → S'}
  {α β γ : Fin m → Circle → S'} {xL yL vL : Fin m → S'}
  {Ψ : Fin m → C(closedBall (0 : ℂ) 1, S')}
  {KR : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {J : ℂ → ∀ x : SymmetricProductSpace S' (d + m),
      TangentSpace 𝓘(ℝ, Fin (d + m) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + m) → ℂ) x}
  {xR yR : SymmetricProductSpace S d}
  (h : IsTriangleBlock e U a b c wR A B C w α β γ xL yL vL Ψ KR J)
  {n : ℕ} (hn : d + m = n) {A' B' C' : Fin n → Circle → S'}
  (hA : ∃ σ : Fin n ≃ Fin (d + m), ∀ o, range (A' o) = range (A (σ o)))
  (hB : ∃ σ : Fin n ≃ Fin (d + m), ∀ o, range (B' o) = range (B (σ o)))
  (hC : ∃ σ : Fin n ≃ Fin (d + m), ∀ o, range (C' o) = range (C (σ o)))
  (hx : ∀ r ∈ points xR, r ∈ e.source) (hy : ∀ r ∈ points yR, r ∈ e.source)

include h hA hB hC hx hy in
/-- **Splitting, renumbered.**  A holomorphic triangle of a class avoiding the test points from
the given starts is a triangle of the piece with the thin triangles. -/
theorem IsTriangleBlock.exists_eq_castTuple {v : SymmetricProductSpace S' n}
    {ψ : TriangleClass (torus (range ∘ A')) (torus (range ∘ B')) (torus (range ∘ C'))
      (castTuple hn (gluePair e (xR, SymmetricProductSpace.mk xL)))
      (castTuple hn (gluePair e (yR, SymmetricProductSpace.mk yL))) v}
    (hψ : IsWFreeTriangle w ψ) {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' n)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin n → ℂ) (fun z => castStructure hn (J z)) ψ) :
    ∃ (vR : SymmetricProductSpace S d)
      (uR : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
      (φ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) xR yR vR),
      (∀ z, ∀ r ∈ points (uR z), r ∈ e.source) ∧
        v = castTuple hn (gluePair e (vR, SymmetricProductSpace.mk vL)) ∧
        (∀ z, u z = castTuple hn (glueTriangle e Ψ uR z)) ∧
        IsWFreeTriangle wR φ ∧ uR ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) KR φ ∧
        ∀ μ, IsTriangleIndex (range ∘ A') (range ∘ B') (range ∘ C') ψ μ →
          IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) φ μ := by
  subst hn
  obtain ⟨σa, ha⟩ := hA
  obtain ⟨σb, hb⟩ := hB
  obtain ⟨σc, hc⟩ := hC
  have ea : range ∘ A' = (range ∘ A) ∘ σa := funext ha
  have eb : range ∘ B' = (range ∘ B) ∘ σb := funext hb
  have ec : range ∘ C' = (range ∘ C) ∘ σc := funext hc
  have hTA : torus (range ∘ A') = torus (range ∘ A) := ea ▸ torus_comp_perm _ σa
  have hTB : torus (range ∘ B') = torus (range ∘ B) := eb ▸ torus_comp_perm _ σb
  have hTC : torus (range ∘ C') = torus (range ∘ C) := ec ▸ torus_comp_perm _ σc
  obtain ⟨ψ', hψ'⟩ := exists_class_of_eq hTA hTB hTC ψ
  obtain ⟨hW, hq, hsm, hhol⟩ := hu
  have hiff : ∀ {u'}, IsWhitneyTriangle (torus (range ∘ A')) (torus (range ∘ B'))
      (torus (range ∘ C')) (gluePair e (xR, SymmetricProductSpace.mk xL))
      (gluePair e (yR, SymmetricProductSpace.mk yL)) v u' ↔
      IsWhitneyTriangle (torus (range ∘ A)) (torus (range ∘ B)) (torus (range ∘ C))
      (gluePair e (xR, SymmetricProductSpace.mk xL))
      (gluePair e (yR, SymmetricProductSpace.mk yL)) v u' := fun {u'} => by rw [hTA, hTB, hTC]
  have hfree : IsWFreeTriangle w ψ' := fun i o =>
    ⟨fun ⟨u', h', he, hm⟩ => (hψ i o).1 ⟨u', hiff.2 h', (hψ' u' _ h').2 he, hm⟩, fun ho => by
      obtain ⟨u', h', he, hm⟩ := (hψ i o).2 ho
      exact ⟨u', hiff.1 h', (hψ' u' h' _).1 he, hm⟩⟩
  obtain ⟨vR, uR, φ, hs, hv, hg, hφ, hmem, hind⟩ := h.exists_eq_glueTriangle hx hy hfree
    (u := u) ⟨hiff.1 hW, (hψ' u hW _).1 hq, hsm, hhol⟩
  refine ⟨vR, uR, φ, hs, hv, fun z => (congrArg (fun f => f z) hg).symm, hφ, hmem,
    fun μ ⟨u', h', he, hm⟩ => (hind μ).1 ⟨u', hiff.1 h', (hψ' u' h' _).1 he, ?_⟩⟩
  have hm' := hasTriangleIndex_renumber σa.symm σb.symm σc.symm hm
  rw [ea, eb, ec] at hm'
  simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at hm'
  exact hm'

include h hA hB hC hx hy in
/-- **Counts, renumbered.**  At a third vertex ending in the third tuple of the thin triangles
there are as many rigid triangles as in the piece. -/
theorem IsTriangleBlock.ncard_rigidTriangles_castTuple {vR : SymmetricProductSpace S d}
    (hv : ∀ r ∈ points vR, r ∈ e.source) :
    (rigidTriangles (range ∘ A') (range ∘ B') (range ∘ C') w (fun z => castStructure hn (J z))
        (castTuple hn (gluePair e (xR, SymmetricProductSpace.mk xL)))
        (castTuple hn (gluePair e (yR, SymmetricProductSpace.mk yL)))
        (castTuple hn (gluePair e (vR, SymmetricProductSpace.mk vL)))).ncard =
      (rigidTriangles (range ∘ a) (range ∘ b) (range ∘ c) wR KR xR yR vR).ncard :=
  (ncard_rigidTriangles_renumber hn hA hB hC w J _ _ _).trans
    (h.ncard_rigidTriangles hx hy hv).2

include h hA hB hC hx hy in
/-- A rigid triangle from the given starts ends in the third tuple of the thin triangles. -/
theorem IsTriangleBlock.exists_eq_of_rigid {v : SymmetricProductSpace S' n}
    (hne : (rigidTriangles (range ∘ A') (range ∘ B') (range ∘ C') w
      (fun z => castStructure hn (J z))
      (castTuple hn (gluePair e (xR, SymmetricProductSpace.mk xL)))
      (castTuple hn (gluePair e (yR, SymmetricProductSpace.mk yL))) v).Nonempty) :
    ∃ vR, vR ∈ torus (range ∘ a) ∩ torus (range ∘ c) ∧ (∀ r ∈ points vR, r ∈ e.source) ∧
      v = castTuple hn (gluePair e (vR, SymmetricProductSpace.mk vL)) := by
  obtain ⟨u, ψ, hψ, -, hu⟩ := hne
  obtain ⟨vR, uR, φ, hs, hv, -, -, hmem, -⟩ := h.exists_eq_castTuple hn hA hB hC hx hy hψ hu
  obtain ⟨hW, -⟩ := id hmem
  obtain ⟨-, -, hI, hlow, -, hup⟩ := hW
  have hI' : uR ⟨Complex.I, by simp⟩ = vR := hI _ rfl
  exact ⟨vR, ⟨hI' ▸ hlow _ (by simp) (by simp), hI' ▸ hup _ (by simp) (by simp) (by simp)⟩,
    hI' ▸ hs _, hv⟩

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
/-- **Regularity from the starts.**  Triangles of classes of index at most zero avoiding the test
points from the starts are regular, where those of the piece are. -/
theorem IsTriangleBlock.isRegularTriangle_of_start
    (h : IsTriangleBlock e U (DR.curve iR) (DR.curve jR) (DR.curve lR) wR A B C w α β γ xL yL vL Ψ
      KR J) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) (hn : DR.d + m = D.d)
    (hA : ∃ σ : Fin D.d ≃ Fin (DR.d + m), ∀ o, range (D.curve i o) = range (A (σ o)))
    (hB : ∃ σ : Fin D.d ≃ Fin (DR.d + m), ∀ o, range (D.curve j o) = range (B (σ o)))
    (hC : ∃ σ : Fin D.d ≃ Fin (DR.d + m), ∀ o, range (D.curve l o) = range (C (σ o)))
    (hFJ : F = fun z => castStructure hn (J z))
    (hregR : ∀ (x : DR.Generator iR jR) (y : DR.Generator jR lR) (v : DR.Generator iR lR)
      (c : DR.TriClass x y v) (μ : ℤ), μ ≤ 0 → IsWFreeTriangle wR c →
      IsTriangleIndex (range ∘ DR.curve iR) (range ∘ DR.curve jR) (range ∘ DR.curve lR) c μ →
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin DR.d → ℂ) KR c,
        IsRegularTriangle p KR (torus (range ∘ DR.curve iR)) (torus (range ∘ DR.curve jR))
          (torus (range ∘ DR.curve lR)) x.1 y.1 v.1 u)
    {xR : DR.Generator iR jR} {yR : DR.Generator jR lR}
    (hxR : ∀ r ∈ points xR.1, r ∈ e.source) (hyR : ∀ r ∈ points yR.1, r ∈ e.source)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    (hx : x.1 = castTuple hn (gluePair e (xR.1, SymmetricProductSpace.mk xL)))
    (hy : y.1 = castTuple hn (gluePair e (yR.1, SymmetricProductSpace.mk yL)))
    {c : D.TriClass x y v} (hc : IsWFreeTriangle w c) {μ : ℤ} (hμ0 : μ ≤ 0)
    (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c μ)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F c) :
    IsRegularTriangle p F (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 u := by
  obtain ⟨x, hxm⟩ := x
  obtain ⟨y, hym⟩ := y
  subst hx hy
  obtain ⟨vR, uR, φ, hs, -, hval, hφ, huR, hind⟩ :=
    h.exists_eq_castTuple hn hA hB hC hxR hyR hc (hFJ ▸ hu)
  obtain ⟨hWR, -⟩ := id huR
  obtain ⟨-, -, hI, hlow, -, hup⟩ := hWR
  have hI' : uR ⟨Complex.I, by simp⟩ = vR := hI _ rfl
  let vR' : DR.Generator iR lR := ⟨vR, hI' ▸ hlow _ (by simp) (by simp),
    hI' ▸ hup _ (by simp) (by simp) (by simp)⟩
  have h0 : 0 ≤ μ := zero_le_triangleIndex ΔR hijR hjlR hilR hp hp' hPR hKR
    (Start := fun _ _ => True) (fun x y v c μ _ => hregR x y v c μ) (v := vR') trivial hφ
    (hind μ hμ) huR
  obtain rfl : μ = 0 := le_antisymm hμ0 h0
  exact h.isRegularTriangle_of_data ΔR hijR hjlR hilR hPR hKR Δ hij hjl hil hP hF hp hp' hn hA hB
    hC hFJ (vR := vR') (hind 0 hμ) huR hs
    (hregR xR yR vR' φ 0 le_rfl hφ (hind 0 hμ) uR huR) hμ hu hval

end FloerTheory.BorderedUniqueness

end
