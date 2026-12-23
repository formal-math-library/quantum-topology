/-
The tower over the states of a diagram.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.StateEdges
import Canon.Lemmas.FloerLinks.CautisKamnitzer.Cube.CrossingStep
import Canon.Lemmas.FloerLinks.CautisKamnitzer.Cube.FlatStep
import Canon.Lemmas.FloerLinks.Homology.SplitTowerSingle

/-!
# The tower over the states of a diagram

Layer by layer from the top, the value of the unoriented kernel of a diagram is filtered by a
tower over the words of the layers of its states: the empty diagram has one piece, a cap or a cup
carries a tower on and a crossing doubles it.

## Main results

* `FloerLinks.LayerCube.built_layersKernel`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram Diagram Diagram.Layered

open CautisKamnitzer

namespace FloerLinks.LayerCube

open StateLayers FlatResolution

variable {w : Fin 2 → ℤ} {N : ℕ} (hN : 0 < N) {δ : ResolutionMaps w N}

/-- The empty diagram has one piece. -/
theorem built_nil :
    Built hN δ 0 (fun _ => [])
      (fun ha _ => (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf ha 2 w)) := by
  intro hm
  let _ := wordOrder 0
  obtain ⟨e⟩ := nonempty_transform_flatKernel_nil w (N := N)
  let B := DerivedCategory.Q.objPreimage (pointUnit w N)
  let π : DerivedCategory.Q.obj B ≅ pointUnit w N := DerivedCategory.Q.objObjPreimageIso _
  refine ⟨B, ⟨{ tower := FloerLinks.SplitTower.single (Fin 0 → Bool) B
                last := fun _ => rfl
                pieceIso := fun x => π ≪≫
                  ((shiftFunctorZero' _ (-height x) (by simp [height])).app _).symm
                support := fun x y h => (h (FloerLinks.SplitTower.component_single _ B x y)).elim
                edge := fun _ _ h _ => h.choose.elim0 }⟩, ⟨π ≪≫ e.symm⟩⟩

variable {hN} in
/-- Renaming both rows of a value keeps what it does to towers. -/
theorem built_convolved_cast {n n' : ℕ} {word : (Fin n → Bool) → List LayerStep}
    {word' : (Fin n' → Bool) → List LayerStep} {a a' b b' : ℕ} (ea : a = a') (eb : b = b')
    {y : ∀ (ha : a ≤ N) (hb : b ≤ N),
      DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules}
    (hy : ∀ K : Valued (N := N) w a, Built hN δ n word K → ∀ ha : a < N,
      Built hN δ n' word' (convolved ha.le K y))
    {K : Valued (N := N) w a'} (h : Built hN δ n word K) (ha : a' < N) :
    Built hN δ n' word' (convolved ha.le K
      (_root_.cast (congrArg₂ (fun a b => ∀ (ha : a ≤ N) (hb : b ≤ N),
        DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules) ea eb) y)) := by
  subst ea eb
  exact hy K h ha

/-- The smoothing of a crossing is the layer of its state. -/
theorem smoothingStep_not (i : ℕ) (s x y o : Bool) :
    smoothingStep (!o) i s = layerStep i s (.inr (.inr (.inr (x, y, o)))) := by
  cases s <;> cases o <;> rfl

/-- **The tower over the states of a sequence of layers.** -/
theorem built_layersKernel (hδ : δ.HasCrossingCones) :
    ∀ (u : List Bool) (ls : List TangleLayer) (h : IsTanglePath u ls []),
      (∀ l ∈ ls, (l.cod opposite PEmpty.elim).length < N) →
        Built (m := u.length) hN δ (crossings ls) (fun σ => stateWord ls (bit σ))
          (layersKernel w (fun l _ ha₂ i => unorientedCrossingKernel (N := N) w ha₂ l i) u ls [] h)
  | u, [], h, _ => by
    obtain rfl : u = [] := h
    exact built_nil hN
  | _, l :: ls, h, hw => by
    simp only [layersKernel, TangleDiagram.pathValue]
    refine Built.cast hN (congrArg List.length h.1).symm ?_
    have hm : (l.cod opposite PEmpty.elim).length < N := hw l (by simp)
    have hK := built_layersKernel hδ _ ls h.2 fun l' hl' => hw l' (by simp [hl'])
    simp only [dif_pos hm.le]
    obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
    · exact f.elim
    · have e : crossings ((p, .inr (.inl x), q) :: ls) = crossings ls := by
        simp [crossings]
      refine Built.congr hN e (fun σ => ?_) (built_convolved_cast
        (TangleDiagram.length_append_nil p q).symm
        (TangleDiagram.length_append_pair p q (opposite x) x).symm
        (fun K hK ha => hK.flat hN (.inl (false, p.length)) ha _ fun hn hc =>
          ⟨eqToIso (layerKernel_cap w (Nat.le_add_right _ _) hn hc)⟩) hK hm)
      simp only [stateWord, layerStep]
      rw [stateWord_congr ls fun k hk => ?_]
      simp [bit, hk, e]
    · have e : crossings ((p, .inr (.inr (.inl x)), q) :: ls) = crossings ls := by
        simp [crossings]
      refine Built.congr hN e (fun σ => ?_) (built_convolved_cast
        (TangleDiagram.length_append_pair p q x (opposite x)).symm
        (TangleDiagram.length_append_nil p q).symm
        (fun K hK ha => hK.flat hN (.inl (true, p.length)) ha _ fun hn hc =>
          ⟨eqToIso (layerKernel_cup w (Nat.le_add_right _ _) hn hc)⟩) hK hm)
      simp only [stateWord, layerStep]
      rw [stateWord_congr ls fun k hk => ?_]
      simp [bit, hk, e]
    · have e : crossings ((p, .inr (.inr (.inr (x, y, o))), q) :: ls) = crossings ls + 1 := by
        simp [crossings]
      refine Built.congr hN e (fun σ => ?_) (built_convolved_cast
        (TangleDiagram.length_append_pair p q y x).symm
        (TangleDiagram.length_append_pair p q x y).symm
        (fun K hK ha => by
          convert hK.crossing ha hδ (!o) ⟨p.length, by omega⟩ using 1
          funext ha' hc
          simp only [convolved, crossed, unorientedCrossingKernel_crossingType, Bool.not_not]) hK hm)
      simp only [stateWord, smoothingStep_not (x := x) (y := y)]
      rw [stateWord_congr ls fun k hk => ?_]
      · congr 2
        simp [bit, e, Fin.last]
      · simp [bit, hk, e, hk.trans (Nat.lt_succ_self _), Fin.init]

/-- **The tower over the states of a diagram without ends.** -/
theorem built_unorientedKernel (hδ : δ.HasCrossingCones) (D : TangleDiagram [] [])
    (hD : D.width < N) :
    Built hN δ (crossings D.1) (fun σ => stateWord D.1 (bit σ))
      (fun ha hb => unorientedKernel (u := []) w D N ha hb : Valued (N := N) w 0) := by
  refine built_layersKernel hN hδ [] D.1 D.2 fun l hl => lt_of_le_of_lt ?_ hD
  exact le_max_of_le_right (List.le_max_of_le (List.mem_map_of_mem hl) le_rfl)

end FloerLinks.LayerCube

end
