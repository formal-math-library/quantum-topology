/-
Values of diagrams without circles and of a clasp between them.
-/
import Canon.Lemmas.FurtherTheory.CylinderValues.ClaspTangles

/-!
# A clasp between two diagrams without circles

A diagram without circles has a surgery value, a top-substantial series.  When a clasp stands
between two such diagrams of genus one, the value of the stack, which has two circles, is the
composite of the two values and the series of the normalisation.

## Main results

* `FurtherTheory.CylinderValues.chordCount_of_writhe`.
* `FurtherTheory.CylinderValues.exists_value_of_writhe`.
* `FurtherTheory.CylinderValues.exists_composite_value`.
-/

noncomputable section

namespace FurtherTheory.CylinderValues

open FiniteTypeFoundations CompositeKernel Jacobi TangleB StrandChord Matrix
open Autonomous.WordCat (Slab IsPath)

variable {g f k : ℕ} {Φ : CompletedChordAlgebra ℚ (Fin 3)}

/-- The chords in degree one of a diagram without circles read the writhes. -/
theorem chordCount_of_writhe (hA : IsAssociator ℚ Φ) (hG : IsGroupLike Φ)
    {D : QTangleDecomposition (ArcIndex g f ⊕ Fin 0)} {L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ}
    (hW : ∀ a b, D.writhe (.inl a) (.inl b) = (if a = b then 1 else 2) * L a b)
    (x y : ArcIndex g f ⊕ Fin 0) :
    TangleSpace.chordCount ℚ (skeletonKinds D.closed) x y ((D.integralNu Φ Sum.isRight).1 1) =
      (if x = y then (1 / 2 : ℚ) else 1) * fromBlocks (L.map (↑))
        (0 : Matrix (ArcIndex g f) (Fin 0) ℚ) (0 : Matrix (ArcIndex g f) (Fin 0) ℚ)ᵀ
          ((0 : Matrix (Fin 0) (Fin 0) ℤ).map (↑)) x y := by
  rcases x with a | a
  · rcases y with b | b
    · rw [D.chordCount_integralNu hA hG, hW]
      by_cases h : a = b
      · simp [h]
        ring
      · simp [h]
    · exact b.elim0
  · exact a.elim0

/-- **A diagram without circles has a value**, a top-substantial series when the writhes between top
arcs vanish. -/
theorem exists_value_of_writhe (hA : IsAssociator ℚ Φ) (hG : IsGroupLike Φ)
    {D : QTangleDecomposition (ArcIndex g f ⊕ Fin 0)} {L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ}
    (hL : L.IsSymm) (htop : ∀ i j, L (.inl i) (.inl j) = 0)
    (hW : ∀ a b, D.writhe (.inl a) (.inl b) = (if a = b then 1 else 2) * L a b) :
    ∃ z : TsA ℚ g f, IsSurgeryValue Φ D 0 z.1 :=
  exists_isSurgeryValue hG (hL.map _) isSymm_zero (by simp) (chordCount_of_writhe hA hG hW)
    fun i j => by simp [htop]

/-- **The value of a clasp between two diagrams** without circles is the composite of their values
and the series of the normalisation. -/
theorem exists_composite_value (hA : IsAssociator ℚ Φ) (hG : IsGroupLike Φ)
    {DM DN : QTangleDecomposition (ArcIndex 1 1 ⊕ Fin 0)} (hM : HasStandardPlaces DM)
    (hN : HasStandardPlaces DN) (hMt : DM.top = bulletWord (NonAssocWord.of ()))
    (hNb : DN.bottom = bulletWord (NonAssocWord.of ()))
    {LM LN : Matrix (ArcIndex 1 1) (ArcIndex 1 1) ℤ} (hLM : LM.IsSymm) (hLN : LN.IsSymm)
    (htM : ∀ i j, LM (.inl i) (.inl j) = 0) (htN : ∀ i j, LN (.inl i) (.inl j) = 0)
    (hWM : ∀ a b, DM.writhe (.inl a) (.inl b) = (if a = b then 1 else 2) * LM a b)
    (hWN : ∀ a b, DN.writhe (.inl a) (.inl b) = (if a = b then 1 else 2) * LN a b)
    {u v t : TsA ℚ 1 1} (hu : IsSurgeryValue Φ DM 0 u.1) (hv : IsSurgeryValue Φ DN 0 v.1)
    (ht : t.1 = tGenus Φ 1) :
    ∃ D : QTangleDecomposition (ArcIndex 1 1 ⊕ Fin 2), HasStandardPlaces D ∧
      D.slabWord = DM.slabWord ++ claspWord true true true ++ DN.slabWord ∧ D.top = DN.top ∧
      D.bottom = DM.bottom ∧ ∃ Lk, IsSurgeryValue Φ D Lk (TsA.comp (TsA.comp u t) v).1 := by
  let e : Fin 2 ≃ (Fin 2 × Fin 1) ⊕ (Fin 0 ⊕ Fin 0) :=
    (Equiv.prodUnique (Fin 2) (Fin 1)).symm.trans (Equiv.sumEmpty _ _).symm
  obtain ⟨D, D₂, c, c₂, hD, hw, hs, hs₂, hp⟩ := exists_stack_claspRow hN (fun _ => rfl)
    (fun a => (claspRowOne_places a).1) (fun a => (claspRowOne_places a).2) hM hNb hMt.symm e
  obtain ⟨GT, hGT, hT⟩ := exists_lift_claspRowOne Φ
  have hZM := DM.isComulSquare_withNu hG.component_zero hG.comul_component
    fun y => DM.numMinima y + if Sum.isRight y then 1 else 0
  have hZN := DN.isComulSquare_withNu hG.component_zero hG.comul_component
    fun y => DN.numMinima y + if Sum.isRight y then 1 else 0
  have h1M := chordCount_of_writhe hA hG hWM
  have h1N := chordCount_of_writhe hA hG hWN
  have h0M : ∀ i j, ((LM.map ((↑) : ℤ → ℚ)) - (0 : Matrix (ArcIndex 1 1) (Fin 0) ℚ) *
      ((0 : Matrix (Fin 0) (Fin 0) ℤ).map ((↑) : ℤ → ℚ))⁻¹ *
        (0 : Matrix (ArcIndex 1 1) (Fin 0) ℚ)ᵀ) (.inl i) (.inl j) = 0 := fun i j => by simp [htM]
  have h0N : ∀ i j, ((LN.map ((↑) : ℤ → ℚ)) - (0 : Matrix (ArcIndex 1 1) (Fin 0) ℚ) *
      ((0 : Matrix (Fin 0) (Fin 0) ℤ).map ((↑) : ℤ → ℚ))⁻¹ *
        (0 : Matrix (ArcIndex 1 1) (Fin 0) ℚ)ᵀ) (.inl i) (.inl j) = 0 := fun i j => by simp [htN]
  let iM : TsA ℚ 1 1 := ⟨_, gaussianIntegralAlong_mem_topSubstantial hZM (hLM.map _) isSymm_zero
    DM.closed h1M h0M⟩
  let iN : TsA ℚ 1 1 := ⟨_, gaussianIntegralAlong_mem_topSubstantial hZN (hLN.map _) isSymm_zero
    DN.closed h1N h0N⟩
  have huM : u.1 = JacobiSeries.recolour ℚ Empty.elim (signatureFactor Φ 0) * iM.1 :=
    IsSurgeryValue.eq (funext hM.closed) hu ⟨hu.1, _, isSymmetrizedLift_canonicalLift _ _,
      isGaussianAlong_link hZM (hLM.map _) isSymm_zero DM.closed h1M, rfl⟩
  have hvN : v.1 = JacobiSeries.recolour ℚ Empty.elim (signatureFactor Φ 0) * iN.1 :=
    IsSurgeryValue.eq (funext hN.closed) hv ⟨hv.1, _, isSymmetrizedLift_canonicalLift _ _,
      isGaussianAlong_link hZN (hLN.map _) isSymm_zero DN.closed h1N, rfl⟩
  obtain ⟨S, -, hS⟩ := QTangleDecomposition.exists_presents_standard hD.closed hD.entry hD.exit
  let Lk : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j =>
    if i = j then D.writhe (.inr i) (.inr j) else D.writhe (.inr i) (.inr j) / 2
  have hLk : ∀ a b, TangleSpace.chordCount ℚ (skeletonKinds D.closed) (Sum.inr a) (Sum.inr b)
      ((D.integralNu Φ Sum.isRight).1 1) = (if a = b then (1 / 2 : ℚ) else 1) * Lk a b :=
    fun a b => by
      rw [D.chordCount_integralNu hA hG]
      by_cases hab : a = b
      · subst hab
        simp only [Lk, Matrix.of_apply, if_true]
        ring
      · obtain ⟨m, hm⟩ := hS.even_writhe_circles (x := .inr a) (y := .inr b) (by simp [hab])
          (hD.closed _) (hD.closed _)
        simp only [Lk, Matrix.of_apply, if_neg hab]
        rw [hm, show (m + m) / 2 = m by omega]
        push_cast
        ring
  refine ⟨D, hD, hw, hs.top, hs.bottom.trans hs₂.bottom, Lk,
    isSurgeryValue_composite (TKernel.isGaussianAlong_claspSeries hA hG) hs hs₂ e hp
      (isSymmetrizedLift_canonicalLift _ _) hGT (isSymmetrizedLift_canonicalLift _ _) hT
      (isGaussianAlong_lowerColours hZM (hLM.map _) isSymm_zero DM.closed h1M)
      (isGaussianAlong_upperColours hZN (hLN.map _) isSymm_zero DN.closed h1N) hu.1 hv.1 ?_
      hG.component_zero hLk (u := iM) (u' := u) t (v := iN) (v' := v) ht rfl rfl huM hvN⟩
  ext i j
  simp [htM]

end FurtherTheory.CylinderValues

end
