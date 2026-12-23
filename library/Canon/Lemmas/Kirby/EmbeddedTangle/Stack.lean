/-
Kirby tangles in the cube can be stacked.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Pieces
import Canon.Lemmas.StatementNotions.KirbyOperations
import Canon.Lemmas.Tangle.Ribbon.WordReverse
import Canon.Lemmas.Tangle.WidenBox

/-!
# Stacks of Kirby tangles

For any two Kirby tangles in the cube, the second of which starts where the first one ends, there is
a Kirby tangle in the cube which consists of the first one and of the second one on top of it.  If
the directions of their arcs match, then diagrams that draw them can be put on top of each other,
too.

## Main definitions

* `Kirby.CubeTangle.reverse`: some arcs are reversed.

## Main results

* `Kirby.CubeTangle.exists_isStack`.
* `Kirby.CubeTangle.exists_isStack_of_match`: the diagram of a stack.
-/

open Function Metric Set StatementNotions StatementNotions.KirbyDrawing TangleB
open scoped ContDiff

noncomputable section

namespace Kirby.CubeTangle

variable {X Y Z : Finset ℝ}

/-- A Kirby tangle in the cube with some arcs reversed. -/
def reverse (K : CubeTangle X Y) (s : Fin K.arcs → Bool) : CubeTangle X Y where
  toKirbyTangle := K.toKirbyTangle.reverse s fun _ => false
  width_eq := K.width_eq
  height_eq := K.height_eq
  source_eq := Finset.ext fun x => by
    rw [KirbyTangle.mem_source_iff, K.mem_source_iff]
    exact iff_of_eq (congrArg (_ ∈ ·) (K.toKirbyTangle.toTangleB.carrier_reverse _ _))
  target_eq := Finset.ext fun x => by
    rw [KirbyTangle.mem_target_iff, K.mem_target_iff, ← K.height_eq]
    exact iff_of_eq (congrArg (_ ∈ ·) (K.toKirbyTangle.toTangleB.carrier_reverse _ _))
  hasVerticalEnds := K.hasVerticalEnds.reverse _ _

/-- **Stacks of Kirby tangles whose directions match**, and their diagrams. -/
theorem exists_isStack_of_match (K : CubeTangle X Y) (K' : CubeTangle Y Z)
    (hm : ∀ (x : ℝ) (s : Bool),
      (∃ i, K'.toKirbyTangle.arc i (if s = false then 0 else 1) = (x, 0, 0)) ↔
        ∃ i, K.toKirbyTangle.arc i (if s = true then 0 else 1) = (x, 0, 1)) :
    ∃ K'' : CubeTangle X Z, K.IsStack K' K'' ∧
      K''.toKirbyTangle.botWord = K.toKirbyTangle.botWord ∧
      K''.toKirbyTangle.topWord = K'.toKirbyTangle.topWord ∧
      ∀ {p q r : ℕ} {D : KirbyDiagram p q} {E : KirbyDiagram q r}, Draws D K.toKirbyTangle →
        Draws E K'.toKirbyTangle → Draws (D.comp E) K''.toKirbyTangle := by
  let L := K.toKirbyTangle
  let L' := K'.toKirbyTangle
  have hh : L.height = 1 := K.height_eq
  have hh' : L'.height = 1 := K'.height_eq
  -- the ends are made straight
  obtain ⟨S₁, hS₁, hs₁, hvS₁, hbS₁, hi₁⟩ :=
    L.exists_isReparam_hasStraightEnds K.hasVerticalEnds L.isBlackboard.hasBlackboardEnds
  obtain ⟨S₂, hS₂, hs₂, hvS₂, hbS₂, hi₂⟩ :=
    L'.exists_isReparam_hasStraightEnds K'.hasVerticalEnds L'.isBlackboard.hasBlackboardEnds
  have h₁ : S₁.height = 1 := hS₁.toTangleB.height_eq.symm.trans hh
  have h₂ : S₂.height = 1 := hS₂.toTangleB.height_eq.symm.trans hh'
  have hw : S₂.width = S₁.width := hS₂.toTangleB.width_eq.symm.trans
    ((K'.width_eq.trans K.width_eq.symm).trans hS₁.toTangleB.width_eq)
  have hends := ends_iff_of_hasStraightEnds hs₂ hs₁ hvS₂.deriv_ends hvS₁.deriv_ends
    (fun x => by
      simp only [fun i => (hi₂ i).1, fun i => (hi₁ i).2, h₁]
      exact hm x false)
    (fun x => by
      simp only [fun i => (hi₂ i).2, fun i => (hi₁ i).1, h₁]
      exact hm x true)
  obtain ⟨a, c, T, -, -, hP⟩ := FramedTangleB.exists_isProduct hw hends hs₂ hs₁ hbS₂ hbS₁
  have hP' : (L'.reparam hS₂).toFramedTangleB.IsProduct (L.reparam hS₁).toFramedTangleB T := hP
  have hg := FramedTangleB.isIncrDiffeo_const_mul (show (0 : ℝ) < 1 / 2 by norm_num)
  have hg0 : (1 / 2 : ℝ) * 0 = 0 := mul_zero _
  let U := KirbyTangle.stack hP'
  let V := U.rescale isIncrDiffeo_id hg rfl hg0
  have hUV : U.IsRescaling V := U.isRescaling_rescale isIncrDiffeo_id hg rfl hg0
  have hR : U.toTangleB.IsRescaling V.toTangleB := hUV.imp fun _ => Exists.imp fun _ => And.left
  have hVh : V.height = 1 := by
    change 1 / 2 * T.height = 1
    rw [hP.1.height_eq, h₁, h₂]
    norm_num
  -- the points and the disks
  have hc₁ : S₁.carrier = K.undotted := hS₁.toTangleB.carrier_eq.symm
  have hc₂ : S₂.carrier = K'.undotted := hS₂.toTangleB.carrier_eq.symm
  have e₁ : (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, 1 / 2 * q.2.2)) =
      fun q => (q.1, q.2.1, q.2.2 / 2) := by
    ext1 q
    rw [one_div_mul_eq_div]
  have e₂ : (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2 / 2)) ∘ (fun q => q + (0, 0, 1)) =
      fun q => (q.1, q.2.1, (q.2.2 + 1) / 2) := by
    ext1 q
    simp
  have hV : V.carrier = (fun q => (q.1, q.2.1, q.2.2 / 2)) '' K.undotted ∪
      (fun q => (q.1, q.2.1, (q.2.2 + 1) / 2)) '' K'.undotted := by
    have hU : U.carrier = _ := hP.1.carrier_eq
    have e : V.carrier = _ := U.toTangleB.image_carrier_rescale isIncrDiffeo_id hg rfl hg0
    rw [e, hU, e₁, image_union, ← image_comp, hc₁, hc₂, h₁, e₂]
  have hd : (range fun i => V.disk i '' closedBall 0 1) =
      ((fun q => (q.1, q.2.1, q.2.2 / 2)) '' ·) '' K.disks ∪
        ((fun q => (q.1, q.2.1, (q.2.2 + 1) / 2)) '' ·) '' K'.disks := by
    have hh₁ : (L.reparam hS₁).height = 1 := h₁
    rw [U.range_image_disk_rescale, KirbyTangle.range_image_disk_stack, hh₁, e₁, image_union,
      image_image]
    simp only [← image_comp, e₂]
    rfl
  refine ⟨⟨V, hP.1.2.1.trans (hS₁.toTangleB.width_eq.symm.trans K.width_eq), hVh,
    Finset.ext fun x => ?_, Finset.ext fun x => ?_,
    (hP.1.hasVerticalEnds hvS₂ hvS₁).rescale isIncrDiffeo_id hg rfl hg0⟩, ⟨hV, hd⟩, ?_, ?_,
    fun {p q r D E} hD hE => ?_⟩
  · rw [V.mem_source_iff, K.mem_source_iff, hV]
    constructor
    · rintro (⟨q, hq, e⟩ | ⟨q, hq, e⟩)
      · obtain ⟨h1, h2, h3⟩ : q.1 = x ∧ q.2.1 = 0 ∧ q.2.2 = 0 := by simpa using e
        rwa [show (x, 0, 0) = q from Prod.ext h1.symm (Prod.ext h2.symm h3.symm)]
      · have h3 : (q.2.2 + 1) / 2 = 0 := congrArg (fun q => q.2.2) e
        have := (mem_Icc_of_mem_undotted hq).1
        linarith
    · exact fun h => Or.inl ⟨_, h, by simp⟩
  · rw [V.mem_target_iff, K'.mem_target_iff, hV, hVh]
    constructor
    · rintro (⟨q, hq, e⟩ | ⟨q, hq, e⟩)
      · have h3 : q.2.2 / 2 = 1 := congrArg (fun q => q.2.2) e
        have := (mem_Icc_of_mem_undotted hq).2
        linarith
      · obtain ⟨h1, h2, h3⟩ : q.1 = x ∧ q.2.1 = 0 ∧ (q.2.2 + 1) / 2 = 1 := by simpa using e
        rwa [show (x, 0, 1) = q from Prod.ext h1.symm (Prod.ext h2.symm (by linarith))]
    · exact fun h => Or.inr ⟨_, h, by norm_num⟩
  -- the diagram
  · exact (hR.botWord_eq.symm.trans hP.1.botWord_eq).trans
      hS₁.toTangleB.botWord_eq.symm
  · exact (hR.topWord_eq.symm.trans hP.1.topWord_eq).trans
      hS₂.toTangleB.topWord_eq.symm
  · have i₁ : L.IsPlanarIsotopic (L.reparam hS₁) := isPlanarIsotopic_of_isReparam
      (hasRegularProjection_of_draws hD) (isRescaling_refl L) hS₁ rfl
    have i₂ : L'.IsPlanarIsotopic (L'.reparam hS₂) := isPlanarIsotopic_of_isReparam
      (hasRegularProjection_of_draws hE) (isRescaling_refl L') hS₂ rfl
    have hd := KirbyTangle.range_disk_stack hP'
    have h : Draws (D.comp E) U := (hD.planarIsotopy i₁).comp (hE.planarIsotopy i₂) hP.1 hd
      (hasRegularProjection_of_isProduct (hasRegularProjection_of_isPlanarIsotopic i₁)
        (hasRegularProjection_of_isPlanarIsotopic i₂) hP.1 hd)
    exact h.planarIsotopy
      (isPlanarIsotopic_of_isReparam (hasRegularProjection_of_draws h) hUV (.refl _) rfl)

/-- **Kirby tangles in the cube can be stacked.** -/
theorem exists_isStack (K : CubeTangle X Y) (K' : CubeTangle Y Z) :
    ∃ K'' : CubeTangle X Z, K.IsStack K' K'' := by
  obtain ⟨s, s', hm⟩ := exists_reverse_match K.toKirbyTangle.toTangleB K'.toKirbyTangle.toTangleB
    fun x => K.height_eq.symm ▸ (K.mem_target_iff x).symm.trans (K'.mem_source_iff x)
  obtain ⟨K'', ⟨h, hd⟩, -⟩ := (K.reverse s).exists_isStack_of_match (K'.reverse s') fun x b => by
    have h := hm (fun _ => false) (fun _ => false) x
    rw [K.height_eq] at h
    cases b
    exacts [h.1, h.2]
  refine ⟨K'', h.trans ?_, hd⟩
  have e : (K.reverse s).undotted = K.undotted :=
    K.toKirbyTangle.toTangleB.carrier_reverse _ _
  have e' : (K'.reverse s').undotted = K'.undotted :=
    K'.toKirbyTangle.toTangleB.carrier_reverse _ _
  rw [e, e']

end Kirby.CubeTangle

end
