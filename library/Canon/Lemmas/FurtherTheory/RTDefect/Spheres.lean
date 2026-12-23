/-
The spheres of the labels of theories with surface defects are decorated spheres.
-/
import Canon.DefectTQFT.RTDefect.Data.Points
import Canon.Lemmas.DefectTQFT.Bord.MapLabel
import Canon.Lemmas.FurtherTheory.RTDefect.HigherData

/-!
# The spheres of the labels

The adjacency of the labels of regions, walls, lines and points reverses with the sign and gives
decorated spheres, as defect data require.

## Main results

* `FurtherTheory.RTDefect.exists_isDefectSphere_drawnAdjacency`
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.StratifiedComplex

noncomputable section

universe v

namespace FurtherTheory.RTDefect

open DefectTQFT

variable {L L' : Fin 4 → Type v} (f : ∀ i, L i → L' i)

/-- A change of labels of a two-point sphere changes its two labels. -/
theorem mapLabel_twoPointSphere (a b : L 3) :
    (twoPointSphere a b).mapLabel f = twoPointSphere (f 3 a) (f 3 b) := by
  simp only [mapLabel, twoPointSphere, StratifiedComplex.mk.injEq, and_true]
  funext s
  split_ifs <;> rfl

/-- A change of labels of a circle changes the labels of its walls and regions. -/
theorem mapLabel_circleSphere {n : ℕ} (wall : Fin n → L 2 × ℤˣ) (region : ℕ → L 3) :
    (circleSphere wall region).mapLabel f =
      circleSphere (fun i => (f 2 (wall i).1, (wall i).2)) fun j => f 3 (region j) := by
  have hl : ∀ s, (circleLabel wall region s).map (fun x => (⟨x.1, f x.1 x.2⟩ : Σ i, L' i)) =
      circleLabel (fun i => (f 2 (wall i).1, (wall i).2)) (fun j => f 3 (region j)) s := fun s => by
    simp only [circleLabel, circleVertexLabel]
    split_ifs <;> rfl
  simp only [mapLabel, circleSphere, StratifiedComplex.mk.injEq]
  refine ⟨funext hl, ?_⟩
  funext s
  rw [← funext hl]
  exact (topOrient_map f _ _ _ s).symm

open DefectTQFT.RTDefect

section Labels

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  (P : ∀ i j, FoldedProduct k (θ i) (θ j))
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

variable {Q : Type (v + 1)} (draw : Q → SphereDrawing P E)

/-- The negative sign reverses the spheres. -/
theorem adjacency_neg_drawnAdjacency (i : Fin 3) (x : rtLabels P E Q i.castSucc) :
    drawnAdjacency P E draw i x (-1) = (drawnAdjacency P E draw i x 1).reverse := by
  fin_cases i
  · rfl
  · exact congrArg Class.mk (reverse_reverse _).symm
  · rfl

/-- Every sphere of the labels is represented by a decorated sphere. -/
theorem exists_isDefectSphere_drawnAdjacency (i : Fin 3) (x : rtLabels P E Q i.castSucc)
    (ε : ℤˣ) : ∃ S : StratifiedComplex (rtLabels P E Q) (i + 1),
      Class.mk S = drawnAdjacency P E draw i x ε ∧
        IsDefectSphere (drawnAdjacency P E draw) (i := i) S := by
  have key : ∀ (i : Fin 3) (S : StratifiedComplex (rtLabels P E Q) (i + 1)),
      IsDefectSphere (drawnAdjacency P E draw) (i := i) S →
      ∀ ε : ℤˣ, ∃ S' : StratifiedComplex (rtLabels P E Q) (i + 1),
        Class.mk S' = (if ε = 1 then Class.mk S else Class.mk S.reverse) ∧
          IsDefectSphere (drawnAdjacency P E draw) (i := i) S' := fun i S hS ε => by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact ⟨S, (if_pos rfl).symm, hS⟩
    · exact ⟨S.reverse, (if_neg (by decide)).symm, hS.reverse⟩
  match i, x with
  | 2, x => exact key 2 _ (isDefectSphere_twoPointSphere (L := rtLabels P E Q) _ _ _) ε
  | 1, x =>
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact ⟨_, rfl, (isDefectSphere_lineCircle P E _ x).reverse⟩
    · exact ⟨_, rfl, isDefectSphere_lineCircle P E _ x⟩
  | 0, x =>
    let f := higherLabelIn P E Q
    obtain ⟨T, hT, hdef⟩ := (draw x).mem_defectSpheres
    have hx : drawnAdjacency P E draw 0 x ε = if ε = 1 then Class.mk (T.mapLabel f)
        else Class.mk (T.mapLabel f).reverse := by
      have h := congrArg (Quot.map (fun K : StratifiedComplex (HigherLabel P E) 1 => K.mapLabel f)
        fun _ _ h => h.mapLabel f) hT
      exact (congrArg (fun c => if ε = 1 then c else Class.reverse c) h).symm
    refine Exists.elim (key 0 _ (hdef.mapLabel f fun j y δ S hS => ?_) ε)
      fun S' h => ⟨S', h.1.trans hx.symm, h.2⟩
    have hc := congrArg (Quot.map (fun K => K.mapLabel f) fun _ _ h => h.mapLabel f) hS
    refine hc.trans ?_
    match j, y with
    | 2, y =>
      rcases Int.units_eq_one_or δ with rfl | rfl
      · exact congrArg Class.mk (mapLabel_twoPointSphere _ _ _)
      · exact congrArg Class.mk ((StratifiedComplex.mapLabel_reverse _ _).trans
          (congrArg StratifiedComplex.reverse (mapLabel_twoPointSphere _ _ _)))
    | 1, y =>
      rcases Int.units_eq_one_or δ with rfl | rfl
      · exact congrArg Class.mk ((StratifiedComplex.mapLabel_reverse _ _).trans
          (congrArg StratifiedComplex.reverse (mapLabel_circleSphere _ _ _)))
      · exact congrArg Class.mk (mapLabel_circleSphere _ _ _)
    | 0, y => exact y.elim

end Labels

end FurtherTheory.RTDefect

end
