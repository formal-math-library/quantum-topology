/-
Down from both crossings thick at a standard antiparallel bigon, by the saddle and the circle.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.AntiTraces

/-!
# The normal form of the antiparallel second move at a standard bigon

Going from the straight strands to both crossings thick and down at one crossing is the same as
making the saddle, putting in the circle and going up at the other crossing: the two chains of steps
round cycles of the frame have the same colour matrix.  The membranes at the crossings are such
steps round their squares.

* `FloerLinks.StandardAntiBigon.fallMap_comp_straightUp`,
  `FloerLinks.StandardAntiBigon.fallMap_comp_straightUp_lower`: **the normal form**, down at the
  upper and at the lower crossing.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.Witness

namespace FloerLinks

open FoamCat

namespace StandardAntiBigon

open FoamCat.StandardBigon (disc)

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-- A step numbered by an equal length, with its colour matrices. -/
theorem exists_cast_step {n n' N m : ℕ} [NeZero n] [NeZero n'] {Γ Γ' : PlaneWeb}
    {P : Fin n → ℝ × ℝ} {Q : Fin n' → ℝ × ℝ} {left : Bool} (e : n = n')
    (hP : ∀ j, P j = Q (Fin.cast e j)) (h : IsCycleStep Γ Γ' m P left) :
    ∃ h' : IsCycleStep Γ Γ' m Q left, ∀ D,
      SlabFoam.colourMatrix N (h.slab D) = SlabFoam.colourMatrix N (h'.slab D) := by
  subst e
  obtain rfl : P = Q := funext hP
  exact ⟨h, fun _ => rfl⟩

/-- The squares of the two crossings are cycles of the frame: down at one, up at the other. -/
theorem square_table : ∀ up l : Bool, (chainCycle up l 1).length = 4 ∧
    (chainCycle up l 4).length = 4 ∧ ∀ j : Fin 4,
      (chainCycle up l 1)[(j : ℕ)]? =
          some (bigonNodes l (bif up then 0 else 1) (![6, 7, 4, 5] j)) ∧
        (chainCycle up l 4)[(j : ℕ)]? =
          some (bigonNodes l (bif up then 1 else 0) (![5, 4, 7, 6] j)) := by
  decide +kernel

/-- The square of a crossing, run through either way. -/
theorem square_eq (D : DrawnDiagram) (c : Fin D.numCrossings) :
    (![D.node c 6, D.node c 7, D.node c 4, D.node c 5] = D.squareCycle c ∨
      ![D.node c 6, D.node c 7, D.node c 4, D.node c 5] = D.squareCycle c ∘ Fin.rev) ∧
    (![D.node c 5, D.node c 4, D.node c 7, D.node c 6] = D.squareCycle c ∨
      ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] = D.squareCycle c ∘ Fin.rev) := by
  unfold squareCycle
  split_ifs
  exacts [⟨.inl rfl, .inr (funext fun j => by fin_cases j <;> rfl)⟩,
    ⟨.inr (funext fun j => by fin_cases j <;> rfl), .inl rfl⟩]

variable {E E' : DrawnDiagram} {m N : ℕ} {up l : Bool}
  (hA : AgreeOutside E E' disc m) (hs : SameInside (strands l) E disc 0 m)
  (hs' : SameInside (bigon l false) E' disc 0 m)

include hs' in
/-- The membrane at a crossing of the bigon is the step round a square of the frame. -/
theorem exists_square_step {r r' : E'.State} {c : Fin E'.numCrossings} {d : Fin 2} {s : Fin 5}
    {P : Fin 4 → ℝ × ℝ} (hc : c = crossingAt hs' d)
    (hsq : IsSquareStep (E'.resolution r) (E'.resolution r') P)
    (hP : P = E'.squareCycle c ∨ P = E'.squareCycle c ∘ Fin.rev)
    {g : Fin 4 → Fin 8} (hg : ∀ j, P j = E'.node c (g j)) (hlen : (chainCycle up l s).length = 4)
    (hcyc : ∀ j : Fin 4, (chainCycle up l s)[(j : ℕ)]? = some (bigonNodes l d (g j))) :
    ∃ (left : Bool) (k : IsCycleStep (E'.resolution r) (E'.resolution r') 1
        (fun j => intPoint ((chainCycle up l s).get j)) left),
      SlabFoam.colourMatrix N (FoamBetween.membrane hsq).toSlab =
        SlabFoam.colourMatrix N (k.slab 1) := by
  obtain ⟨left, k⟩ := hsq.exists_isCycleStep
  have ex : HasExits (E'.resolution r) (E'.resolution r') P := by
    have h := fun r r' => E'.hasExits_squareCycle c (E'.isThinning_pieceThickness r)
      (E'.isThinning_pieceThickness r')
    rcases hP with rfl | rfl
    exacts [h r r', (h r' r).rev]
  have hnode : ∀ j, P j = intPoint ((chainCycle up l s).get (Fin.cast hlen.symm j)) := fun j => by
    rw [hg, hc, (exists_crossing hs' d).1]
    have h := hcyc j
    rw [List.getElem?_eq_getElem (hlen.symm ▸ j.isLt), Option.some.injEq] at h
    exact congrArg intPoint h.symm
  obtain ⟨k', hk⟩ := exists_cast_step (N := N)
    (Q := fun j => intPoint ((chainCycle up l s).get j)) hlen.symm hnode k
  exact ⟨left, k', (k.colourMatrix_membrane hsq (fun _ _ => rfl) ex).trans (hk 1)⟩

/-- A step round a cycle of the bigon is one round a cycle of the frame. -/
theorem exists_loop_step {Γ Γ' : PlaneWeb} {μ : ℕ} {left thick : Bool} {s : Fin 5}
    (hs₀ : chainCycle up l s = loopPoints l thick) (hconv : Convex ℝ disc)
    (hint : (interior disc).Nonempty) (hf : FitsDisc E' disc m)
    (h : IsCycleStep Γ Γ' μ
      (E'.bigonLoop l thick (crossingAt hs' 0) (crossingAt hs' 1)) left) :
    ∃ k : IsCycleStep Γ Γ' μ (fun j => intPoint ((chainCycle up l s).get j)) left, ∀ D,
      SlabFoam.colourMatrix N (h.slab D) = SlabFoam.colourMatrix N (k.slab D) := by
  refine exists_cast_step ((length_bigonPieces hs' hconv hint hf thick).trans (by rw [hs₀])) ?_ h
  intro j
  rw [bigonLoop_eq hs' hconv hint hf thick j]
  simp [List.get_eq_getElem, hs₀]

/-- From the straight strands up to both crossings thick and down at one is the saddle, the circle
put in and up at the other. -/
theorem fallMap_comp_straightUp_aux (up : Bool) (o : Fin E.numCrossings → Fin 2)
    {μ : Fin 2 → Fin 2}
    (hfall : (∀ d, d ≠ (straightening hA hs hs').split (.inr (bif up then 0 else 1)) →
        AntiSquare.choice (straightening hA hs hs') hA.2.2.2.2.1 o ![1, 1] d =
          AntiSquare.choice (straightening hA hs hs') hA.2.2.2.2.1 o μ d) ∧
      (AntiSquare.choice (straightening hA hs hs') hA.2.2.2.2.1 o ![1, 1]
          ((straightening hA hs hs').split (.inr (bif up then 0 else 1))) : ℕ) =
        AntiSquare.choice (straightening hA hs hs') hA.2.2.2.2.1 o μ
          ((straightening hA hs hs').split (.inr (bif up then 0 else 1))) + 1)
    (hrise : (∀ d, d ≠ (straightening hA hs hs').split (.inr (bif up then 1 else 0)) →
        AntiSquare.choice (straightening hA hs hs') hA.2.2.2.2.1 o μ d =
          AntiSquare.choice (straightening hA hs hs') hA.2.2.2.2.1 o ![0, 0] d) ∧
      (AntiSquare.choice (straightening hA hs hs') hA.2.2.2.2.1 o μ
          ((straightening hA hs hs').split (.inr (bif up then 1 else 0))) : ℕ) =
        AntiSquare.choice (straightening hA hs hs') hA.2.2.2.2.1 o ![0, 0]
          ((straightening hA hs hs').split (.inr (bif up then 1 else 0))) + 1) :
    (fallMap N hfall.1 hfall.2).comp
      (AntiSquare.straightUp N (straightening hA hs hs') hA.2.2.2.2.1
        (fun r R => isCycleStep_thick hA hs hs' r R) o) =
    (riseMap N hrise.1 hrise.2).comp
      ((AntiSquare.circleCup N (straightening hA hs hs') hA.2.2.2.2.1 0 o).comp
        (((isCycleStep_saddle hA hs hs' o).slab 1).map (E.isDualWeb_resolution N _)
          (isDualWeb_pieceWeb _ N))) := by
  set S := straightening hA hs hs'
  have hu : E'.IsUncoloured := hA.2.2.2.2.1
  have hf := hA.2.2.2.2.2.2.1
  have hconv := hA.1.convex
  have hint := hA.2.2.1
  have hstraight := AntiSquare.isCycleStep_straightChoice S hu
    (fun r R => isCycleStep_thick hA hs hs' r R) o
  obtain ⟨k₀, e₀⟩ := exists_loop_step (N := N) (up := up) (s := 0) hs' rfl hconv hint hf hstraight
  obtain ⟨k₃, e₃⟩ := exists_loop_step (N := N) (up := up) (s := 3) hs' rfl hconv hint hf
    (AntiSquare.isCycleStep_circleWeb S hu o)
  obtain ⟨len₁, len₄, hcyc⟩ := square_table up l
  have crossing : ∀ d : Fin 2, S.split (.inr d) = crossingAt hs' d := fun d => by
    fin_cases d <;> rfl
  obtain ⟨b₁, k₁, e₁⟩ := exists_square_step (N := N) (up := up) (s := 1) hs' (crossing _)
    (E'.isSquareStep_resolution_symm hfall.1 hfall.2) (square_eq E' _).1 (g := ![6, 7, 4, 5])
    (fun j => by fin_cases j <;> rfl) len₁ fun j => (hcyc j).1
  obtain ⟨b₄, k₄, e₄⟩ := exists_square_step (N := N) (up := up) (s := 4) hs' (crossing _)
    (E'.isSquareStep_resolution hrise.1 hrise.2) (square_eq E' _).2 (g := ![5, 4, 7, 6])
    (fun j => by fin_cases j <;> rfl) len₄ fun j => (hcyc j).2
  have hd₀ : dotPower 0 = 1 := Subtype.ext (by simp [dotPower])
  have main := colourMatrix_chains (N := N) k₀ k₁ (isCycleStep_saddle hA hs hs' o) k₃ k₄
    (fun x hx q => netFlow_strands_corner hs hA.2.2.2.2.2.1 hA.2.2.2.1 _ hx q)
  have hΓ₁ := (E'.isDualWeb_resolution N (AntiSquare.choice S hu o ![1, 1])).isFillable
  have hΓ₃ : ∀ γ, (AntiSquare.circleWeb S hu o).IsColouring γ → FoamBetween.IsFillable γ :=
    (isDualWeb_pieceWeb (S.bigon.isThinning_circle hu (AntiSquare.val_choice S hu o ![0, 0] 0)
      (AntiSquare.val_choice S hu o ![0, 0] 1)) N).isFillable
  have hΓ₄ := (E'.isDualWeb_resolution N (AntiSquare.choice S hu o ![0, 0])).isFillable
  rw [SlabFoam.colourMatrix_stack _ _ hΓ₁, SlabFoam.colourMatrix_stack _ _ hΓ₃,
    SlabFoam.colourMatrix_stack _ _ hΓ₄, ← e₀, ← e₁, ← e₃, ← e₄] at main
  unfold fallMap riseMap AntiSquare.straightUp AntiSquare.circleCup
  rw [hd₀, ← SlabFoam.map_toSlab (E'.isDualWeb_resolution N _) (E'.isDualWeb_resolution N _),
    ← SlabFoam.map_toSlab (E'.isDualWeb_resolution N _) (E'.isDualWeb_resolution N _),
    ← SlabFoam.map_stack, ← SlabFoam.map_stack, ← SlabFoam.map_stack]
  refine SlabFoam.map_congr _ _ fun γ γ' _ _ => ?_
  rw [SlabFoam.colourMatrix_stack _ _ hΓ₁, SlabFoam.colourMatrix_stack _ _ hΓ₄,
    SlabFoam.colourMatrix_stack _ _ hΓ₃, main, Matrix.mul_assoc]
  rfl

/-- **The normal form.**  From the straight strands up to both crossings thick and down at the
upper one is the saddle, the circle put in and up at the lower one. -/
theorem fallMap_comp_straightUp (o : Fin E.numCrossings → Fin 2) :
    (fallMap N (AntiSquare.choice_thick (straightening hA hs hs') hA.2.2.2.2.1 o).2.1
        (AntiSquare.choice_thick (straightening hA hs hs') hA.2.2.2.2.1 o).2.2).comp
      (AntiSquare.straightUp N (straightening hA hs hs') hA.2.2.2.2.1
        (fun r R => isCycleStep_thick hA hs hs' r R) o) =
    (riseMap N
        (AntiSquare.choice_corner (straightening hA hs hs') hA.2.2.2.2.1
          IsAntiBigon.corner_negative o).1
        (AntiSquare.choice_corner (straightening hA hs hs') hA.2.2.2.2.1
          IsAntiBigon.corner_negative o).2).comp
      ((AntiSquare.circleCup N (straightening hA hs hs') hA.2.2.2.2.1 0 o).comp
        (((isCycleStep_saddle hA hs hs' o).slab 1).map (E.isDualWeb_resolution N _)
          (isDualWeb_pieceWeb _ N))) :=
  fallMap_comp_straightUp_aux hA hs hs' false o (AntiSquare.choice_thick _ _ o).2
    (AntiSquare.choice_corner _ _ IsAntiBigon.corner_negative o)

/-- **The normal form at the lower crossing**: down there is the saddle, the circle put in and up at
the upper one. -/
theorem fallMap_comp_straightUp_lower (o : Fin E.numCrossings → Fin 2) :
    (fallMap N (AntiSquare.choice_thick (straightening hA hs hs') hA.2.2.2.2.1 o).1.1
        (AntiSquare.choice_thick (straightening hA hs hs') hA.2.2.2.2.1 o).1.2).comp
      (AntiSquare.straightUp N (straightening hA hs hs') hA.2.2.2.2.1
        (fun r R => isCycleStep_thick hA hs hs' r R) o) =
    (riseMap N
        (AntiSquare.choice_corner (straightening hA hs hs') hA.2.2.2.2.1
          IsAntiBigon.corner_positive o).1
        (AntiSquare.choice_corner (straightening hA hs hs') hA.2.2.2.2.1
          IsAntiBigon.corner_positive o).2).comp
      ((AntiSquare.circleCup N (straightening hA hs hs') hA.2.2.2.2.1 0 o).comp
        (((isCycleStep_saddle hA hs hs' o).slab 1).map (E.isDualWeb_resolution N _)
          (isDualWeb_pieceWeb _ N))) :=
  fallMap_comp_straightUp_aux hA hs hs' true o (AntiSquare.choice_thick _ _ o).1
    (AntiSquare.choice_corner _ _ IsAntiBigon.corner_positive o)

end StandardAntiBigon

end FloerLinks
