/-
Exchanging the first steps of two coloured stacks of local walks.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.LocalWalkChains
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamComposite

/-!
# Exchanging the first steps

A history is known from one end and the pigments of the walks.  Two colourings of a stack whose
histories agree after the first walk can exchange their first steps, and the product of their
transfer weights stays the same.

* `GlFoam.DrawnDiagram.IsPigmentHistory.eq_upward`,
  `GlFoam.DrawnDiagram.IsPigmentHistory.eq_downward`: histories from one end.
* `GlFoam.DrawnDiagram.IsChainFoam.exists_cross`: the exchange.
-/

namespace GlFoam

open Triangulation ChainStep LocalStep

namespace DrawnDiagram

variable {D : DrawnDiagram} {N : ℕ} {ι : Type*} {c : ι → Fin D.numCrossings}
  {g : D.Piece → ℕ} {P : List (ChainStep ι)} {A A' : List (Fin N)}
  {κ κ' : ℕ → D.Piece → Finset (Fin N)}

/-- Histories with the same lower end and the same first pigments agree so far. -/
theorem IsPigmentHistory.eq_upward (h : IsPigmentHistory c g P A κ)
    (h' : IsPigmentHistory c g P A' κ') (e : κ 0 = κ' 0) :
    ∀ l, l ≤ P.length → A.take l = A'.take l → κ l = κ' l
  | 0, _, _ => e
  | l + 1, hl, hA => by
    have ih := h.eq_upward h' e l (by omega) (by
      simpa [List.take_take] using congrArg (List.take l) hA)
    have hlt : l < A.length := by have := h.length_eq; omega
    have ha : A[l]? = some A[l] := List.getElem?_eq_getElem hlt
    have ha' : A'[l]? = some A[l] := by
      rw [← ha, ← List.getElem?_take_of_lt (l.lt_succ_self), ← hA,
        List.getElem?_take_of_lt (l.lt_succ_self)]
    exact (ih ▸ h.change l A[l] ha).unique (h'.change l A[l] ha')

/-- Histories with the same upper end and the same last pigments agree above. -/
theorem IsPigmentHistory.eq_downward (h : IsPigmentHistory c g P A κ)
    (h' : IsPigmentHistory c g P A' κ') (e : κ P.length = κ' P.length) :
    ∀ n l, l + n = P.length → A.drop l = A'.drop l → κ l = κ' l
  | 0, l, hl, _ => by simpa [← hl] using e
  | n + 1, l, hl, hA => by
    have ih := h.eq_downward h' e n (l + 1) (by omega) (by
      simpa [List.drop_drop] using congrArg (List.drop 1) hA)
    have hlt : l < A.length := by have := h.length_eq; omega
    have ha : A[l]? = some A[l] := List.getElem?_eq_getElem hlt
    have ha' : A'[l]? = some A[l] := by
      rw [← ha]
      have := congrArg (fun L => L[0]?) hA.symm
      simpa only [List.getElem?_drop, Nat.add_zero] using this
    exact (ih ▸ (h.change l A[l] ha).symm).unique (h'.change l A[l] ha').symm

variable [DecidableEq ι] {next : ι × Bool → ι × Bool} {inner : List (ι × Bool)}
  {θ : ι → Fin 8 → ℕ} {r r' : D.State} {g' : D.Piece → ℕ} {hg : D.IsThinning r g}
  {hg' : D.IsThinning r' g'} {W : SlabFoam (D.pieceWeb hg) (D.pieceWeb hg')}

/-- **Exchange of first steps.**  If all histories of two colourings agree after the first walk,
the colourings have crossed partners with the same product of transfer weights. -/
theorem IsChainFoam.exists_cross (hF : IsArcFrame c next inner) (hW : IsChainFoam c hg hg' P W)
    (hP : IsProgram next inner P θ) (hθ : ∀ i k, g (.inr (c i, k)) = θ i k)
    (hlen : 1 < P.length) (y y' : Colouring N W.toFoam)
    (hagree : ∀ A A' κ κ', IsPigmentHistory c g P A κ → IsPigmentHistory c g P A' κ' →
      κ 0 = D.webColour g (W.bottomPigments y) → κ' 0 = D.webColour g (W.bottomPigments y') →
      κ P.length = D.webColour g' (W.topPigments y) →
      κ' P.length = D.webColour g' (W.topPigments y') → κ 1 = κ' 1) :
    ∃ z z' : Colouring N W.toFoam,
      (W.bottomPigments z = W.bottomPigments y ∧ W.topPigments z = W.topPigments y') ∧
      (W.bottomPigments z' = W.bottomPigments y' ∧ W.topPigments z' = W.topPigments y) ∧
      SlabFoam.transferWeight W z * SlabFoam.transferWeight W z' =
        SlabFoam.transferWeight W y * SlabFoam.transferWeight W y' := by
  cases hW with
  | single => simp at hlen
  | @cons r r₁ r₂ g g₂ hg s _ hg₁ hg₂ hs P W hW =>
    have hθ₁ : ∀ i k, D.shiftThickness g 1 (D.localWalk c s.walk) (.inr (c i, k)) =
        nextThickness s.walk θ i k := fun i k => by
      rw [shiftThickness_local hF.injective hP.1.1 hθ, nextThickness, Nat.cast_one, one_mul]
    have hdata : ∀ z : Colouring N ((hs.slab 1).stack W).toFoam, ∃ A κ,
        IsPigmentHistory c g (s :: P) A κ ∧
          κ 0 = D.webColour g (((hs.slab 1).stack W).bottomPigments z) ∧
          κ (s :: P).length = D.webColour g' (((hs.slab 1).stack W).topPigments z) ∧
          κ 1 = D.webColour _ ((hs.slab 1).topPigments ((hs.slab 1).lowerColouring W z)) := by
      intro z
      obtain ⟨a, ha, -⟩ := exists_slab_data hF hP hg hθ hg₁ hs ((hs.slab 1).lowerColouring W z)
      obtain ⟨A, κ, hκ, h₀, h₁, -⟩ :=
        hW.exists_history hF hP.2 hθ₁ ((hs.slab 1).upperColouring W z)
      have hmid : D.webColour _ ((hs.slab 1).topPigments ((hs.slab 1).lowerColouring W z)) = κ 0 :=
        (congrArg _ ((hs.slab 1).topPigments_lowerColouring W z)).trans h₀.symm
      rw [hmid] at ha
      refine ⟨a :: A, _, hκ.cons ((isPieceColouring_webColour_iff hg).2
        ((hs.slab 1).isColouring_bottomPigments _)) ha, ?_, ?_, hmid.symm⟩
      · rw [SlabFoam.bottomPigments_stack]
        rfl
      · rw [SlabFoam.topPigments_stack]
        exact h₁
    obtain ⟨A, κ, hκ, h₀, h₁, e⟩ := hdata y
    obtain ⟨A', κ', hκ', h₀', h₁', e'⟩ := hdata y'
    have hmid := webColour_injective
      (e.symm.trans ((hagree A A' κ κ' hκ hκ' h₀ h₀' h₁ h₁').trans e'))
    have hz : (hs.slab 1).topPigments ((hs.slab 1).lowerColouring W y) =
        W.bottomPigments ((hs.slab 1).upperColouring W y') :=
      hmid.trans ((hs.slab 1).topPigments_lowerColouring W y')
    have hz' : (hs.slab 1).topPigments ((hs.slab 1).lowerColouring W y') =
        W.bottomPigments ((hs.slab 1).upperColouring W y) :=
      hmid.symm.trans ((hs.slab 1).topPigments_lowerColouring W y)
    obtain ⟨zl, zu⟩ := SlabFoam.restrict_glueColouring (hs.slab 1) W _ _ hz
    obtain ⟨zl', zu'⟩ := SlabFoam.restrict_glueColouring (hs.slab 1) W _ _ hz'
    refine ⟨(hs.slab 1).glueColouring W _ _ hz, (hs.slab 1).glueColouring W _ _ hz', ?_, ?_, ?_⟩
    · simp only [SlabFoam.bottomPigments_stack, SlabFoam.topPigments_stack, zl, zu, and_self]
    · simp only [SlabFoam.bottomPigments_stack, SlabFoam.topPigments_stack, zl', zu', and_self]
    have hf : ∀ z : Colouring N ((hs.slab 1).stack W).toFoam,
        FoamBetween.IsFillable ((hs.slab 1).topPigments ((hs.slab 1).lowerColouring W z)) :=
      fun z => hg₁.isFillable _ ((hs.slab 1).isColouring_topPigments _)
    rw [SlabFoam.transferWeight_stack _ _ _ (hf _), SlabFoam.transferWeight_stack _ _ _ (hf _),
      SlabFoam.transferWeight_stack _ _ _ (hf _), SlabFoam.transferWeight_stack _ _ _ (hf _),
      zl, zu, zl', zu']
    ring

end DrawnDiagram

end GlFoam
