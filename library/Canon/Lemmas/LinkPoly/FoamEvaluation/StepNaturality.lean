/-
Maps of local cycle steps commute with the steps at other crossings.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepEuler
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamMap
import Canon.Lemmas.LinkPoly.FoamEvaluation.SquareCycle

/-!
# Naturality of local maps

Between dual webs the maps of steps round cycles without common point commute.  A step of the
complex at a crossing is such a map, so a step round a cycle that misses the square of the
crossing, taken before or after, gives the same composite, and so do composites of such steps
through further webs.  These are the naturality of the maps that a move puts between its local
states.

* `GlFoam.IsCycleStep.map_comm`: far steps commute as maps.
* `GlFoam.DrawnDiagram.map_squareCycle`: the map of a step at a crossing.
* `GlFoam.DrawnDiagram.map_comm_squareCycle`: one link of a chain of local steps.
* `GlFoam.DrawnDiagram.foamMap_slab_stepFoam_comm₂`: a composite of two local steps commutes with
  the steps elsewhere.
-/

namespace GlFoam

variable {n k : ℕ} [NeZero n] [NeZero k] {N : ℕ} {m l : ℕ}

/-- **Far steps commute as maps.** -/
theorem IsCycleStep.map_comm {Γ₀ Γ₁ Δ₀ Δ₁ : PlaneWeb} {P : Fin n → ℝ × ℝ} {Q : Fin k → ℝ × ℝ}
    {a a' b b' : Bool} (h₀ : IsCycleStep Γ₀ Δ₀ m P a) (h₁ : IsCycleStep Γ₁ Δ₁ m P a')
    (k₀ : IsCycleStep Γ₀ Γ₁ l Q b) (k₁ : IsCycleStep Δ₀ Δ₁ l Q b')
    (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ)
    (E : MvPolynomial.symmetricSubalgebra (Fin l) ℤ) (hPQ : ∀ i j, P i ≠ Q j)
    (eP : HasExits Γ₀ Δ₀ P) (eQ : HasExits Δ₀ Δ₁ Q) (hΓ₀ : IsDualWeb N Γ₀)
    (hΓ₁ : IsDualWeb N Γ₁) (hΔ₀ : IsDualWeb N Δ₀) (hΔ₁ : IsDualWeb N Δ₁) :
    ((k₁.slab E).map hΔ₀ hΔ₁).comp ((h₀.slab D).map hΓ₀ hΔ₀) =
      ((h₁.slab D).map hΓ₁ hΔ₁).comp ((k₀.slab E).map hΓ₀ hΓ₁) :=
  SlabFoam.map_comp_eq_map_comp hΓ₀ hΔ₀ hΔ₁ hΓ₁
    (h₀.colourMatrix_mul_comm k₁ k₀ h₁ D E hPQ eP eQ hΔ₀.isFillable hΓ₁.isFillable)

/-- The map of a decorated cycle step shifts the parts by its weight degree. -/
theorem IsCycleStep.map_mem_part {Γ Δ : PlaneWeb} {P : Fin n → ℝ × ℝ} {a : Bool}
    (h : IsCycleStep Γ Δ m P a) (hΓ : IsDualWeb N Γ) (hΔ : IsDualWeb N Δ)
    {D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ} {e : ℕ} (hD : D.1.IsHomogeneous e) {d : ℤ}
    (hd : 2 * d = 4 * (e : ℤ) - 2 * ((m : ℤ) * ((N : ℤ) - m)) +
      ∑ i, legWeight N m (Γ.netFlow (P (i - 1)) (P i)) (Γ.netFlow (P i) (P (i + 1))))
    {j : ℤ} {x : StateSpace N ℤ Γ} (hx : x ∈ StateSpace.part N ℤ Γ j) :
    (h.slab D).map hΓ hΔ x ∈ StateSpace.part N ℤ Δ (j + d) :=
  SlabFoam.map_mem_part hΓ hΔ (h.hasWeightDegree D hD hd) hx

namespace DrawnDiagram

variable {D : DrawnDiagram} {r r' s s' : D.State} {c : Fin D.numCrossings}

/-- The map of any cycle step round the square of a crossing is the map of the step there. -/
theorem map_squareCycle {left : Bool} (u : D.IsStepAt c r r')
    (h : IsCycleStep (D.resolution r) (D.resolution r') 1 (D.squareCycle c) left)
    (hr : IsDualWeb N (D.resolution r)) (hr' : IsDualWeb N (D.resolution r')) :
    (h.slab 1).map hr hr' = StateSpace.foamMap N ℤ (D.stepFoam u) := by
  rw [← SlabFoam.map_toSlab hr hr' (D.stepFoam u)]
  exact SlabFoam.map_congr hr hr' fun γ γ' _ _ => by rw [colourMatrix_stepFoam u h]

omit [NeZero n] in
/-- Cycles that miss the inner points of a crossing miss its square. -/
theorem ne_squareCycle {P : Fin n → ℝ × ℝ}
    (hP : ∀ i (j : Fin 8), 4 ≤ j → P i ≠ D.node c j) (i : Fin n) (j : Fin 4) :
    P i ≠ D.squareCycle c j := by
  obtain ⟨l, hl, e⟩ := D.exists_node_squareCycle c j
  exact e ▸ hP i l hl

variable {P : Fin n → ℝ × ℝ} {a a' : Bool}

/-- The flows on the square are those of the step of the resolutions. -/
theorem isCycleStep_squareCycle (u : D.IsStepAt c r r') {g g' : D.Piece → ℕ}
    (hg : D.IsThinning r g) (hg' : D.IsThinning r' g')
    (hflow : ∀ x, (g' x : ℤ) - g x = (D.pieceThickness r' x : ℤ) - D.pieceThickness r x) :
    ∃ left, IsCycleStep (D.pieceWeb hg) (D.pieceWeb hg') 1 (D.squareCycle c) left := by
  obtain ⟨hsq, -⟩ := D.exists_isSquareStep_stepFoam u
  obtain ⟨left, h⟩ := hsq.exists_isCycleStep
  exact ⟨left, h.pieceWeb one_pos hg hg' fun x => by rw [hflow x]⟩

variable {p p' q q' : D.State} {g g' f f' : D.Piece → ℕ} {hg : D.IsThinning p g}
  {hg' : D.IsThinning p' g'} {hf : D.IsThinning q f} {hf' : D.IsThinning q' f'}

/-- **One link of a chain.**  A step between webs on the pieces commutes with the steps round the
square of a crossing that it misses.  As resolutions are such webs, and the map of a step of the
complex is that of its square, chains of any length follow link by link. -/
theorem map_comm_squareCycle {b b' : Bool}
    (h : IsCycleStep (D.pieceWeb hg) (D.pieceWeb hf) m P a)
    (h' : IsCycleStep (D.pieceWeb hg') (D.pieceWeb hf') m P a')
    (k₀ : IsCycleStep (D.pieceWeb hg) (D.pieceWeb hg') 1 (D.squareCycle c) b)
    (k₁ : IsCycleStep (D.pieceWeb hf) (D.pieceWeb hf') 1 (D.squareCycle c) b')
    (E : MvPolynomial.symmetricSubalgebra (Fin m) ℤ)
    (hP : ∀ i (j : Fin 8), 4 ≤ j → P i ≠ D.node c j)
    (eP : HasExits (D.pieceWeb hg) (D.pieceWeb hf) P) (h₀ : IsDualWeb N (D.pieceWeb hg))
    (h₁ : IsDualWeb N (D.pieceWeb hg')) (i₀ : IsDualWeb N (D.pieceWeb hf))
    (i₁ : IsDualWeb N (D.pieceWeb hf')) (x : StateSpace N ℤ (D.pieceWeb hg)) :
    (k₁.slab 1).map i₀ i₁ ((h.slab E).map h₀ i₀ x) =
      (h'.slab E).map h₁ i₁ ((k₀.slab 1).map h₀ h₁ x) :=
  LinearMap.congr_fun (h.map_comm h' k₀ k₁ E 1 (ne_squareCycle hP) eP
    (hasExits_squareCycle c hf hf') h₀ h₁ i₀ i₁) x

variable {Q : Fin k → ℝ × ℝ} {b b' : Bool} {t t' : D.State} {hg : D.IsThinning t g}
  {hg' : D.IsThinning t' g'}

/-- **A local composite of two steps through a web on the pieces commutes with the steps
elsewhere**, if the web changes with these as the resolutions do. -/
theorem foamMap_slab_stepFoam_comm₂ (u : D.IsStepAt c r r') (u' : D.IsStepAt c s s')
    (v : D.IsStepAt c t t')
    (hflow : ∀ x, (g' x : ℤ) - g x = (D.pieceThickness t' x : ℤ) - D.pieceThickness t x)
    (h : IsCycleStep (D.resolution r) (D.pieceWeb hg) m P a)
    (h' : IsCycleStep (D.resolution r') (D.pieceWeb hg') m P a')
    (i : IsCycleStep (D.pieceWeb hg) (D.resolution s) l Q b)
    (i' : IsCycleStep (D.pieceWeb hg') (D.resolution s') l Q b')
    (E : MvPolynomial.symmetricSubalgebra (Fin m) ℤ)
    (F : MvPolynomial.symmetricSubalgebra (Fin l) ℤ)
    (hP : ∀ i (j : Fin 8), 4 ≤ j → P i ≠ D.node c j)
    (hQ : ∀ i (j : Fin 8), 4 ≤ j → Q i ≠ D.node c j)
    (eP : HasExits (D.resolution r) (D.pieceWeb hg) P)
    (eQ : HasExits (D.pieceWeb hg) (D.resolution s) Q) (hr : IsDualWeb N (D.resolution r))
    (hr' : IsDualWeb N (D.resolution r')) (hw : IsDualWeb N (D.pieceWeb hg))
    (hw' : IsDualWeb N (D.pieceWeb hg')) (hs : IsDualWeb N (D.resolution s))
    (hs' : IsDualWeb N (D.resolution s')) (x : StateSpace N ℤ (D.resolution r)) :
    StateSpace.foamMap N ℤ (D.stepFoam u') ((i.slab F).map hw hs ((h.slab E).map hr hw x)) =
      (i'.slab F).map hw' hs' ((h'.slab E).map hr' hw'
        (StateSpace.foamMap N ℤ (D.stepFoam u) x)) := by
  obtain ⟨hsq, -⟩ := D.exists_isSquareStep_stepFoam u
  obtain ⟨_, k₀⟩ := hsq.exists_isCycleStep
  obtain ⟨hsq', -⟩ := D.exists_isSquareStep_stepFoam u'
  obtain ⟨_, k₂⟩ := hsq'.exists_isCycleStep
  obtain ⟨_, k₁⟩ := isCycleStep_squareCycle v hg hg' hflow
  have e₁ := h.map_comm h' k₀ k₁ E 1 (ne_squareCycle hP) eP (hasExits_squareCycle c hg hg')
    hr hr' hw hw'
  have e₂ := i.map_comm i' k₁ k₂ F 1 (ne_squareCycle hQ) eQ
    (hasExits_squareCycle c (D.isThinning_pieceThickness s) (D.isThinning_pieceThickness s'))
    hw hw' hs hs'
  rw [map_squareCycle u k₀] at e₁
  rw [map_squareCycle u' k₂] at e₂
  have := LinearMap.congr_fun e₂ ((h.slab E).map hr hw x)
  have := LinearMap.congr_fun e₁ x
  simp only [LinearMap.comp_apply] at *
  simp only [*]

end DrawnDiagram

end GlFoam
