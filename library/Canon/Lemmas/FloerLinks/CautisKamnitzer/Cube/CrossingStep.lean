/-
A crossing carries a tower on to one with twice as many pieces.
-/
import Canon.Lemmas.FloerLinks.CautisKamnitzer.Cube.Renumber
import Canon.Lemmas.FloerLinks.CautisKamnitzer.Cube.RepresentedStep
import Canon.Lemmas.FloerLinks.CautisKamnitzer.Cube.RunEdges

/-!
# A crossing carries a tower on

The map of the kernels of the two resolutions of a crossing, represented by a map of complexes,
gives a step of functors.  The step of a tower over runs has the runs through either resolution as
pieces, the new components being the map of the crossing at each old piece, and filters the
transform of the kernel of the crossing.

## Main results

* `FloerLinks.LayerCube.crossing_append_app`, `FloerLinks.LayerCube.crossingTower`
* `FloerLinks.LayerCube.Built.crossing`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram Diagram

open CautisKamnitzer

namespace FloerLinks.LayerCube

open StateLayers FlatResolution

variable {w : Fin 2 → ℤ} {N : ℕ} (hN : 0 < N) {δ : ResolutionMaps w N}

/-- The evaluation of a map carried over a resolution of a crossing. -/
theorem crossing_append_app {W W' : List LayerStep} {m : ℕ} {hW : lastRow afterLayer W 0 = m + 2}
    {hW' : lastRow afterLayer W' 0 = m + 2}
    (f : pointRun (w := w) hN W (m + 2) hW ⟶ pointRun hN W' (m + 2) hW') {i : ℕ} (hi : i < m + 1)
    (b e : Bool) (hm : m + 2 < N) :
    (crossingObjIso hN hW hi b e hm).inv ≫
        ((selfTransform hm.le 2 w).obj (resolutionKernel w hm.le b e ⟨i, hi⟩)).map (f ⟨hm⟩) ≫
          (crossingObjIso hN hW' hi b e hm).hom =
      appendMap hN f (.inr ((b, e), i)) ⟨hm⟩ :=
  conj_of_comparison ((rowEval w N (m + 2) hm).mapIso (runIso hN hW (.inr ((b, e), i))))
    ((rowEval w N (m + 2) hm).mapIso (runIso hN hW' (.inr ((b, e), i)))) _ _ _ _
    ((crossingStepEvalIso w hi b e hm).hom.naturality f)

/-- The layer of the smoothing `s` of a crossing whose first resolution turns back if `b`. -/
abbrev smoothingStep (b : Bool) (i : ℕ) (s : Bool) : LayerStep :=
  .inr ((bif s then !b else b, s), i)

/-- The kernel of a crossing after a kernel. -/
abbrev crossed {m : ℕ} (hm : m + 2 ≤ N) (K : Valued (N := N) w (m + 2)) (b : Bool)
    (i : Fin (m + 1)) : Valued (N := N) w (m + 2) :=
  fun ha hc =>
    kernelComp (unorientedCrossingKernel w hc (crossingType false false (!b)) i) (K ha hm)

section Step

variable {m : ℕ} {hm : m + 2 < N} {i : ℕ} {b : Bool}
  (S : DerivedStep (chartDiagram hm.le 2 w).Modules (chartDiagram hm.le 2 w).Modules)

/-- What a step of functors must induce at the runs to be that of a crossing. -/
structure IsCrossingStep (δ : ResolutionMaps w N) (i : ℕ) (b : Bool) where
  /-- The first functor leads to the runs through the first resolution. -/
  ψ₀ : ∀ {W : List LayerStep} (hW : lastRow afterLayer W 0 = m + 2),
    S.F₀.obj (pointRun (w := w) hN W (m + 2) hW ⟨hm⟩) ≅ pointRun hN (W ++ [.inr ((b, false), i)])
      (m + 2) (lastRow_append_singleton hW (.inr ((b, false), i))) ⟨hm⟩
  /-- The second functor leads to the runs through the second resolution. -/
  ψ₁ : ∀ {W : List LayerStep} (hW : lastRow afterLayer W 0 = m + 2),
    S.F₁.obj (pointRun (w := w) hN W (m + 2) hW ⟨hm⟩) ≅ pointRun hN (W ++ [.inr ((!b, true), i)])
      (m + 2) (lastRow_append_singleton hW (.inr ((!b, true), i))) ⟨hm⟩
  natural₀ : ∀ {W W' : List LayerStep} (hW : lastRow afterLayer W 0 = m + 2)
    (hW' : lastRow afterLayer W' 0 = m + 2)
    (f : pointRun (w := w) hN W (m + 2) hW ⟶ pointRun hN W' (m + 2) hW'),
    (ψ₀ hW).inv ≫ S.F₀.map (f ⟨hm⟩) ≫ (ψ₀ hW').hom = appendMap hN f (.inr ((b, false), i)) ⟨hm⟩
  natural₁ : ∀ {W W' : List LayerStep} (hW : lastRow afterLayer W 0 = m + 2)
    (hW' : lastRow afterLayer W' 0 = m + 2)
    (f : pointRun (w := w) hN W (m + 2) hW ⟶ pointRun hN W' (m + 2) hW'),
    (ψ₁ hW).inv ≫ S.F₁.map (f ⟨hm⟩) ≫ (ψ₁ hW').hom = appendMap hN f (.inr ((!b, true), i)) ⟨hm⟩
  crossing : ∀ {W : List LayerStep} (hW : lastRow afterLayer W 0 = m + 2),
    (ψ₀ hW).inv ≫ S.θ.app (pointRun (w := w) hN W (m + 2) hW ⟨hm⟩) ≫ (ψ₁ hW).hom =
      crossingMap hN δ hW i b ⟨hm⟩

/-- Adjacency of the pieces of a step. -/
def stepAdjacent {n : ℕ} :
    (Fin n → Bool) ⊕ (Fin n → Bool) → (Fin n → Bool) ⊕ (Fin n → Bool) → Prop
  | .inl x, .inl y => Adjacent x y
  | .inr x, .inr y => Adjacent x y
  | .inl x, .inr y => y = x
  | .inr _, .inl _ => False

variable {S hN} {n : ℕ} {word : (Fin n → Bool) → List LayerStep}
  {B : CochainComplex (chartDiagram hm.le 2 w).Modules ℤ}

/-- The pieces through either resolution. -/
def crossingPieceIso (D : IsCrossingStep (hm := hm) hN S δ i b)
    (T : WordTower hN δ hm height word Adjacent B) :
    ∀ z : (Fin n → Bool) ⊕ (Fin n → Bool),
      DerivedCategory.Q.obj ((T.tower.step S.step).piece z) ≅
        (pointRun hN (Sum.elim (fun x => word x ++ [.inr ((b, false), i)])
            (fun x => word x ++ [.inr ((!b, true), i)]) z) (m + 2)
          (by rcases z with x | x <;> exact lastRow_append_singleton (T.last x) _)
          ⟨hm⟩)⟦-SplitTower.stepHeight height z⟧
  | .inl x => S.firstPiece T.tower (T.pieceIso x) (D.ψ₀ (T.last x))
  | .inr x => S.secondPiece T.tower (T.pieceIso x) (D.ψ₁ (T.last x))
      (show -height x + -1 = -(height x + 1) by ring)

/-- **The tower of a crossing.** -/
def crossingTower (D : IsCrossingStep (hm := hm) hN S δ i b)
    (T : WordTower hN δ hm height word Adjacent B) :
    WordTower hN δ hm (SplitTower.stepHeight height)
      (Sum.elim (fun x => word x ++ [.inr ((b, false), i)])
        fun x => word x ++ [.inr ((!b, true), i)])
      stepAdjacent (S.step.GX.obj B) where
  tower := T.tower.step S.step
  last z := by rcases z with x | x <;> exact lastRow_append_singleton (T.last x) _
  pieceIso := crossingPieceIso D T
  support := by
    rintro (x | x) (y | y) hxy
    · exact T.support x y fun h => hxy (S.component_first_eq_zero T.tower h)
    · by_contra hne
      exact hxy (T.tower.component_step_inl_inr_ne _ (Ne.symm hne))
    · exact hxy (T.tower.component_step_inr_inl _ x y)
    · exact T.support x y fun h => hxy (S.component_second_eq_zero T.tower h)
  edge := by
    rintro (x | x) (y | y) hxy heq
    · obtain ⟨r, f, hf, hc⟩ := T.edge x y hxy heq
      exact ⟨r, appendMap hN f (.inr ((b, false), i)), hf.append hN _,
        S.component_first T.tower (T.pieceIso x) (T.pieceIso y) _ _
          (D.natural₀ (T.last x) (T.last y) f) hc⟩
    · obtain rfl : y = x := hxy
      refine ⟨1, crossingMap hN δ (T.last y) i b, isRunEdge_crossing hN (T.last y) i b, ?_⟩
      rw [Units.val_one, one_smul]
      exact S.component_cross T.tower (T.pieceIso y) _ _ _ (D.crossing (T.last y))
    · exact hxy.elim
    · obtain ⟨r, f, hf, hc⟩ := T.edge x y hxy (by
        change -(height y + 1) + 1 = -(height x + 1) at heq
        omega)
      refine ⟨(-1 : ℤ).negOnePow * r, appendMap hN f (.inr ((!b, true), i)), hf.append hN _, ?_⟩
      rw [Units.val_mul]
      exact S.component_second T.tower (T.pieceIso x) (T.pieceIso y) _ _ _ _
        (D.natural₁ (T.last x) (T.last y) f) hc

end Step

variable {hN}

/-- **A crossing carries a tower on.** -/
theorem Built.crossing {n m : ℕ} {word : (Fin n → Bool) → List LayerStep}
    {K : Valued (N := N) w (m + 2)} (h : Built hN δ n word K) (hm : m + 2 < N)
    (hδ : δ.HasCrossingCones) (b : Bool) (i : Fin (m + 1)) :
    Built hN δ (n + 1) (fun σ => word (Fin.init σ) ++ [smoothingStep b i (σ (Fin.last n))])
      (crossed hm.le K b i) := by
  intro hm'
  let _ := wordOrder (m + 2)
  let _ := wordOrder 0
  let X := chartDiagram hm.le 2 w
  obtain ⟨B, ⟨T⟩, ⟨v⟩⟩ := h hm
  obtain ⟨P₀, P₁, e₀, e₁, φ, hφ⟩ := exists_complexes_map (δ m hm.le b i)
  let S := representedStep X X e₀ e₁ φ hφ
  let D : IsCrossingStep (hm := hm) hN S δ i.val b :=
    { ψ₀ := fun hW => crossingObjIso hN hW i.2 b false hm
      ψ₁ := fun hW => crossingObjIso hN hW i.2 (!b) true hm
      natural₀ := fun _ _ f => crossing_append_app hN f i.2 b false hm
      natural₁ := fun _ _ f => crossing_append_app hN f i.2 (!b) true hm
      crossing := fun hW => crossing_app hN hW i.2 b hm }
  refine ⟨S.step.GX.obj B, ⟨(crossingTower D T).renumber (stateSum n) ?_ ?_ ?_⟩, ?_⟩
  · intro σ
    obtain ⟨τ, s, rfl⟩ : ∃ τ s, σ = Fin.snoc τ s := ⟨_, _, (Fin.snoc_init_self σ).symm⟩
    cases s <;> simp [stateSum, height_snoc]
  · intro σ
    cases hσ : σ (Fin.last n) <;> simp [stateSum, hσ]
  · intro σ σ'
    obtain ⟨τ, s, rfl⟩ : ∃ τ s, σ = Fin.snoc τ s := ⟨_, _, (Fin.snoc_init_self σ).symm⟩
    obtain ⟨τ', s', rfl⟩ : ∃ τ' s', σ' = Fin.snoc τ' s' :=
      ⟨_, _, (Fin.snoc_init_self σ').symm⟩
    rw [adjacent_snoc_iff]
    cases s <;> cases s' <;> simp [stateSum, stepAdjacent]
  · obtain ⟨c⟩ := nonempty_representedStep_iso X X e₀ e₁ φ hφ (hδ m hm.le b i) B
    exact ⟨c ≪≫ ((fourierMukai X X).obj _).mapIso v ≪≫
      ((fourierMukaiConvolutionObjIso (chartDiagram (Nat.zero_le N) 2 w) X X _
        (K (Nat.zero_le N) hm.le)).app _).symm⟩

end FloerLinks.LayerCube

end
