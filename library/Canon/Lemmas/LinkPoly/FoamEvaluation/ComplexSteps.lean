/-
Two successive steps at one crossing compose to zero.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexReduce
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStepPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStepsSign
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStepsSphereEuler
import Canon.LinkPoly.FoamEvaluation.Complex

/-!
# Two successive steps at one crossing compose to zero

The two membranes of successive steps round one quadrilateral have different pigments in every
colouring of a closed foam through them.  Exchanging these pigments on the sphere that the
membranes bound with the walls between them is an involution of the colourings that negates their
values, so the foam evaluates to zero.

* `GlFoam.StateSpace.foamMap_membrane_comp`: two successive membrane maps compose to zero.
* `GlFoam.DrawnDiagram.foamMap_stepFoam_comp`: two steps at one crossing compose to zero.
-/

namespace GlFoam

open Triangulation

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb} {P : Fin 4 → ℝ × ℝ} (h₁ : IsSquareStep Γ₀ Γ₁ P)
  (h₂ : IsSquareStep Γ₁ Γ₂ P) (F : FoamBetween PlaneWeb.empty Γ₀)
  (G : FoamBetween Γ₂ PlaneWeb.empty) {N : ℕ}

/-- The colouring of the foam below the two steps. -/
noncomputable def belowColouring (c : Colouring N (twoStepFoam h₁ h₂ F G).toFoam) :
    Colouring N F.toFoam :=
  F.lowerColouring (FoamBetween.membrane h₁)
    ((F.stack (FoamBetween.membrane h₁)).lowerColouring (FoamBetween.membrane h₂)
      (((F.stack (FoamBetween.membrane h₁)).stack (FoamBetween.membrane h₂)).lowerColouring G c))

/-- The colouring of the foam above the two steps. -/
noncomputable def aboveColouring (c : Colouring N (twoStepFoam h₁ h₂ F G).toFoam) :
    Colouring N G.toFoam :=
  ((F.stack (FoamBetween.membrane h₁)).stack (FoamBetween.membrane h₂)).upperColouring G c

/-- The numerator of the foam through two steps is that of the foams below and above. -/
theorem numerator_twoStepFoam (c : Colouring N (twoStepFoam h₁ h₂ F G).toFoam) :
    (twoStepFoam h₁ h₂ F G).numerator c =
      F.numerator (belowColouring h₁ h₂ F G c) * G.numerator (aboveColouring h₁ h₂ F G c) := by
  unfold belowColouring aboveColouring
  rw [FoamBetween.numerator_stack, FoamBetween.numerator_stack, FoamBetween.numerator_stack,
    show ∀ d, (FoamBetween.membrane h₁).numerator (N := N) d = 1 from numerator_membrane h₁,
    show ∀ d, (FoamBetween.membrane h₂).numerator (N := N) d = 1 from numerator_membrane h₂,
    mul_one, mul_one]

/-- The bichrome surfaces of the foam through two steps. -/
theorem eulerChar_bichrome_twoStepFoam (c : Colouring N (twoStepFoam h₁ h₂ F G).toFoam)
    (i j : Fin N) :
    eulerChar (twoStepFoam h₁ h₂ F G).vertex (c.bichrome i j) =
      eulerChar F.vertex ((belowColouring h₁ h₂ F G c).bichrome i j) +
        (eulerChar (membraneVertex Γ₀ Γ₁ P) ((firstStepColouring h₁ h₂ F G c).bichrome i j) +
          eulerChar (membraneVertex Γ₁ Γ₂ P) ((secondStepColouring h₁ h₂ F G c).bichrome i j)) +
        eulerChar G.vertex ((aboveColouring h₁ h₂ F G c).bichrome i j) := by
  rw [FoamBetween.eulerChar_bichrome_stack, FoamBetween.eulerChar_bichrome_stack,
    FoamBetween.eulerChar_bichrome_stack,
    PlaneWeb.eulerOf_bichrome (FoamBetween.isColouring_topPigments _ _),
    PlaneWeb.eulerOf_bichrome (FoamBetween.isColouring_topPigments _ _),
    PlaneWeb.eulerOf_bichrome (FoamBetween.isColouring_topPigments _ _)]
  simp only [sub_zero]
  unfold belowColouring aboveColouring firstStepColouring secondStepColouring
  ring!

variable (hdir : ∀ a b, ¬ (Γ₀.tail a = Γ₂.head b ∧ Γ₀.head a = Γ₂.tail b))
include hdir

/-- **A closed foam through two successive membranes evaluates to zero.** -/
theorem evaluation_twoStepFoam :
    (twoStepFoam h₁ h₂ F G).toDecoratedFoam.evaluation N = 0 := by
  classical
  choose π₁ hπ₁ using fun c : Colouring N (twoStepFoam h₁ h₂ F G).toFoam =>
    exists_membranePigment h₁ (firstStepColouring h₁ h₂ F G c)
  choose π₂ hπ₂ using fun c : Colouring N (twoStepFoam h₁ h₂ F G).toFoam =>
    exists_membranePigment h₂ (secondStepColouring h₁ h₂ F G c)
  have hK := fun c : Colouring N (twoStepFoam h₁ h₂ F G).toFoam =>
    isKempeClosed_stepSphere h₁ h₂ F G c (hπ₁ c) (hπ₂ c) hdir
  have hne := fun c : Colouring N (twoStepFoam h₁ h₂ F G).toFoam => (pigmentFlow_two_steps h₁ h₂ _ _
    (topPigments_firstStepColouring h₁ h₂ F G c) (hπ₁ c) (hπ₂ c) hdir).1
  let g := fun c : Colouring N (twoStepFoam h₁ h₂ F G).toFoam => c.kempe (hK c)
  have hstep : ∀ c x j, (g c).pigments (stepTriangle h₁ h₂ F G x j) =
      if x ∈ sphereFans Γ₀ Γ₁ Γ₂ P then
        (c.pigments (stepTriangle h₁ h₂ F G x j)).map (Equiv.swap (π₁ c) (π₂ c)).toEmbedding
      else c.pigments (stepTriangle h₁ h₂ F G x j) := fun c x j => by
    rw [Colouring.pigments_kempe]
    simp only [stepTriangle_mem_stepSphere]
  have hout : ∀ c t, (∀ x j, t ≠ stepTriangle h₁ h₂ F G x j) →
      (g c).pigments t = c.pigments t := fun c t ht => by
    rw [Colouring.pigments_kempe, if_neg]
    intro hm
    obtain ⟨⟨x, j⟩, -, e⟩ := Finset.mem_image.1 hm
    exact ht x j e.symm
  have hbelow : ∀ c, belowColouring h₁ h₂ F G (g c) = belowColouring h₁ h₂ F G c := fun c =>
    Colouring.ext_pigments fun u => by
      refine hout c (Fin.castAdd _ (Fin.castAdd _ (Fin.castAdd _ u))) fun x j e => ?_
      have := u.isLt
      rcases x with f | f
      · have hv : (u : ℕ) = F.numTriangles + (membraneFan Γ₀ Γ₁ f j : ℕ) := congrArg Fin.val e
        omega
      · have hv : (u : ℕ) = F.numTriangles + membraneSize Γ₀ Γ₁ + (membraneFan Γ₁ Γ₂ f j : ℕ) :=
          congrArg Fin.val e
        omega
  have habove : ∀ c, aboveColouring h₁ h₂ F G (g c) = aboveColouring h₁ h₂ F G c := fun c =>
    Colouring.ext_pigments fun u => by
      refine hout c (Fin.natAdd _ u) fun x j e => ?_
      rcases x with f | f
      · have := (membraneFan Γ₀ Γ₁ f j).isLt
        have hv : F.numTriangles + membraneSize Γ₀ Γ₁ + membraneSize Γ₁ Γ₂ + (u : ℕ) =
            F.numTriangles + (membraneFan Γ₀ Γ₁ f j : ℕ) := congrArg Fin.val e
        omega
      · have := (membraneFan Γ₁ Γ₂ f j).isLt
        have hv : F.numTriangles + membraneSize Γ₀ Γ₁ + membraneSize Γ₁ Γ₂ + (u : ℕ) =
            F.numTriangles + membraneSize Γ₀ Γ₁ + (membraneFan Γ₁ Γ₂ f j : ℕ) := congrArg Fin.val e
        omega
  have hbottom : ∀ c, (FoamBetween.membrane h₁).bottomPigments (firstStepColouring h₁ h₂ F G (g c))
      = (FoamBetween.membrane h₁).bottomPigments (firstStepColouring h₁ h₂ F G c) := fun c =>
    funext fun e => by
      rw [bottomPigments_membrane, bottomPigments_membrane,
        ← pigments_stepTriangle_inl _ _ _ _ _ _ 0,
        ← pigments_stepTriangle_inl _ _ _ _ _ _ 0, hstep, if_neg]
      simp [sphereFans]
  have htop : ∀ c, (FoamBetween.membrane h₂).topPigments (secondStepColouring h₁ h₂ F G (g c)) =
      (FoamBetween.membrane h₂).topPigments (secondStepColouring h₁ h₂ F G c) := fun c =>
    funext fun e => by
      rw [topPigments_membrane, topPigments_membrane, ← pigments_stepTriangle_inr _ _ _ _ _ _ 0,
        ← pigments_stepTriangle_inr _ _ _ _ _ _ 0, hstep, if_neg]
      simp [sphereFans]
  have hfirst : ∀ c, π₁ (g c) = π₂ c := fun c => Finset.singleton_injective <| by
    rw [← hπ₁ (g c), ← pigments_stepTriangle_inl _ _ _ _ _ _ 0, hstep, if_pos,
      pigments_stepTriangle_inl, hπ₁ c]
    · simp
    · simp [sphereFans]
  have hsecond : ∀ c, π₂ (g c) = π₁ c := fun c => Finset.singleton_injective <| by
    rw [← hπ₂ (g c), ← pigments_stepTriangle_inr _ _ _ _ _ _ 0, hstep, if_pos,
      pigments_stepTriangle_inr, hπ₂ c]
    · simp
    · simp [sphereFans]
  have hneg : ∀ c, (twoStepFoam h₁ h₂ F G).toDecoratedFoam.colourValue (g c) =
      -(twoStepFoam h₁ h₂ F G).toDecoratedFoam.colourValue c := fun c => by
    refine DecoratedFoam.colourValue_kempe_eq_neg _ (FoamBetween.isClosed_stack _ G) (hne c)
      (hK c) (eulerChar_stepSphere h₁ h₂ F G c (hπ₁ c) (hπ₂ c) hdir) ?_ fun i j => ?_
    · show (twoStepFoam h₁ h₂ F G).numerator (g c) = (twoStepFoam h₁ h₂ F G).numerator c
      rw [numerator_twoStepFoam, numerator_twoStepFoam, hbelow, habove]
    show eulerChar (twoStepFoam h₁ h₂ F G).vertex ((g c).bichrome i j) = _
    by_cases hij : (i = π₁ c ∧ j = π₂ c) ∨ (i = π₂ c ∧ j = π₁ c)
    · rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [Colouring.bichrome_kempe]
      · rw [Colouring.bichrome_comm (a := π₂ c), Colouring.bichrome_kempe,
          Colouring.bichrome_comm (a := π₁ c)]
    have hs := eulerChar_bichrome_two_steps h₁ h₂ _ _
      (topPigments_firstStepColouring h₁ h₂ F G (g c)) (hπ₁ (g c)) (hπ₂ (g c)) (hne (g c))
      (i := i) (j := j) (by rw [hfirst, hsecond]; tauto)
    rw [hfirst, hsecond, hbottom, htop] at hs
    rw [eulerChar_bichrome_twoStepFoam, eulerChar_bichrome_twoStepFoam, hbelow, habove, hs,
      eulerChar_bichrome_two_steps h₁ h₂ _ _ (topPigments_firstStepColouring h₁ h₂ F G c) (hπ₁ c)
        (hπ₂ c) (hne c) hij]
    simp only [or_comm]
  refine Finset.sum_involution (fun c _ => g c) (fun c _ => by rw [hneg, add_neg_cancel])
    (fun c _ _ e => hne c (((hfirst c).symm.trans (congrArg π₁ e)).symm))
    (fun c _ => Finset.mem_univ _) fun c _ => Colouring.ext_pigments fun t => ?_
  show ((g c).kempe (hK (g c))).pigments t = _
  rw [Colouring.pigments_kempe, hfirst, hsecond, Colouring.pigments_kempe]
  split_ifs
  · ext i
    simp [Equiv.swap_comm (π₂ c) (π₁ c)]
  · rfl

omit hdir in
/-- The evaluation of a closed stack is that of its polynomial value. -/
theorem StateSpace.foamClass_eq_zero_of_evaluation (k : Type) [CommRing k] {Γ : PlaneWeb}
    {X : FoamBetween PlaneWeb.empty Γ}
    (h : ∀ Y : FoamBetween Γ PlaneWeb.empty,
      (X.stack Y).toDecoratedFoam.evaluation N = 0) :
    StateSpace.foamClass N k X = 0 := by
  rw [StateSpace.foamClass, Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
  refine Finsupp.lhom_ext fun Y b => ?_
  have e : (X.stack Y).toDecoratedFoam.integralValue N = 0 :=
    DecoratedFoam.integralValue_eq _ N (FoamBetween.isClosed_stack X Y) 0
      (by rw [ZeroMemClass.coe_zero, map_zero, h])
  have e' : (X.stack Y).toDecoratedFoam.polynomialValue N k = 0 := Subtype.ext (by
    show MvPolynomial.map (Int.castRingHom k) _ = 0
    rw [e, ZeroMemClass.coe_zero, map_zero])
  simp [foamPairing, e']

/-- **The maps of two successive membranes round one quadrilateral compose to zero.** -/
theorem StateSpace.foamMap_membrane_comp (k : Type) [CommRing k] :
    (StateSpace.foamMap N k (FoamBetween.membrane h₂)).comp
      (StateSpace.foamMap N k (FoamBetween.membrane h₁)) = 0 :=
  StateSpace.linearMap_ext fun X => by
    simp only [LinearMap.comp_apply, StateSpace.foamMap_foamClass, LinearMap.zero_apply]
    exact StateSpace.foamClass_eq_zero_of_evaluation k fun Y =>
      evaluation_twoStepFoam h₁ h₂ X Y hdir

namespace DrawnDiagram

variable (D : DrawnDiagram)

omit hdir in
/-- No segment of one resolution runs against one of another. -/
theorem resolution_not_against (r r' : D.State) (a : Fin (D.resolution r).numEdges)
    (b : Fin (D.resolution r').numEdges) :
    ¬ ((D.resolution r).tail a = (D.resolution r').head b ∧
      (D.resolution r).head a = (D.resolution r').tail b) := by
  obtain ⟨x, hx, hxt, hxh⟩ := D.exists_piece_of_union r r' (Sum.inl a)
  obtain ⟨y, hy, hyt, hyh⟩ := D.exists_piece_of_union r r' (Sum.inr b)
  simp only [unionTail, unionHead, Sum.elim_inl, Sum.elim_inr] at hxt hxh hyt hyh
  rw [hxt, hxh, hyt, hyh]
  rintro ⟨e₁, e₂⟩
  have hne := D.pieceTail_ne_pieceHead x
  have hxy : x ≠ y := fun e => hne (e ▸ e₁)
  set m := (1 / 2 : ℝ) • D.pieceTail x + (1 / 2 : ℝ) • D.pieceHead x with hdef
  have hm : m ∈ segment ℝ (D.pieceTail x) (D.pieceHead x) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hm' : m ∈ segment ℝ (D.pieceTail y) (D.pieceHead y) := by
    rw [← e₁, ← e₂, segment_symm]
    exact hm
  rcases (D.piece_meet_of_isPlain hxy hx hy ⟨hm, hm'⟩).1 with h | h
  all_goals
    simp only [Set.mem_singleton_iff, hdef] at h
    refine hne (smul_right_injective _ (show (1 / 2 : ℝ) ≠ 0 by norm_num) ?_)
  · linear_combination (norm := module) -h
  · linear_combination (norm := module) h

omit hdir in
/-- **Two successive steps at one crossing compose to zero.** -/
theorem foamMap_stepFoam_comp (k : Type) [CommRing k] {c : Fin D.numCrossings}
    {r r' r'' : D.State} (h : D.IsStepAt c r r') (h' : D.IsStepAt c r' r'') :
    (StateSpace.foamMap N k (D.stepFoam h')).comp (StateSpace.foamMap N k (D.stepFoam h)) = 0 := by
  by_cases hp : D.IsPositive c
  · rw [stepFoam, stepFoam, dif_pos hp, dif_pos hp]
    exact StateSpace.foamMap_membrane_comp _ _ (D.resolution_not_against r r'') k
  · rw [stepFoam, stepFoam, dif_neg hp, dif_neg hp]
    exact StateSpace.foamMap_membrane_comp _ _ (D.resolution_not_against r r'') k

end DrawnDiagram

end GlFoam
