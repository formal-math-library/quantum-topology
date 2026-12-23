import Canon.Kontsevich.LogTreePart.Logarithm
import Canon.Lemmas.Kontsevich.Bracketed.ConnectedDegree
import Canon.Lemmas.Kontsevich.Bracketed.LogTreePart
import Canon.Lemmas.Kontsevich.Bracketed.Logarithm
import Canon.Lemmas.Kontsevich.Bracketed.Stacked

/-!
# The logarithm of the Kontsevich integral of a framed string link

The logarithm is that of the integral of any diagram of the string link with its parentheses. It is
multiplicative under the product of string links, after taking exponentials, and its tree parts are
those of the logarithm of the integral over the chords and determine the Milnor invariants.

## Main results

* `FurtherNotions.BracketedIntegral.stringLinkIntegralLog_eq`: the logarithm, from a diagram.
* `FurtherNotions.BracketedIntegral.eq_stringLinkIntegralLog_iff`: it is the only series of connected
  diagrams whose exponential is the integral.
* `FurtherNotions.BracketedIntegral.isDiagramOf_of_freeEndIsotopic`: deformations keep the diagrams.
* `FurtherNotions.BracketedIntegral.parenthesizedIntegral_eq_mul`: products of string links.
* `FurtherNotions.BracketedIntegral.treeMap_component_stringLinkIntegralLog`: the first tree part is the
  value of the Milnor map.
* `FurtherNotions.BracketedIntegral.forall_component_stringLinkIntegralLog_sub_mem_cyclePart_iff`: tree
  parts and Milnor invariants of two string links.
-/

open FiniteTypeFoundations Jacobi Jacobi.TangleSpace Jacobi.Forest Kontsevich StrandChord
open GradedCompletion
open FreeAlgebra (gradedPart)

noncomputable section

namespace FurtherNotions.BracketedIntegral

variable {K : Type*} [Field K] [Algebra ℚ K] {Φ : CompletedChordAlgebra K (Fin 3)} {m : ℕ}
  {T T' : FramedParenthesizedTangleB m 0} {D : QTangleDecomposition (Fin m)}

/-- The two readings of the integral of a diagram in the completed algebra of diagrams on the
strands agree. -/
theorem strandIntegral_eq (Φ : CompletedChordAlgebra K (Fin 3)) (D : QTangleDecomposition (Fin m))
    (hD : D.closed = fun _ => false) : strandIntegral Φ D hD = diagramIntegral Φ D := by
  obtain ⟨levels, top, bottom, joins, closed, _, _, _, _, _, _⟩ := D
  obtain rfl : closed = fun _ => false := hD
  rfl

/-- **The integral of a parenthesized tangle** is that of any of its diagrams. -/
theorem parenthesizedIntegral_eq (hΦ : IsAssociator K Φ) (hG : IsGroupLike Φ)
    (hD : IsDiagramOf D T) : parenthesizedIntegral hΦ hG T = diagramIntegral Φ D := by
  have hc : D.closed = fun _ => false := funext (let ⟨_, _, _, hT, _⟩ := hD.1; hT.1)
  rw [← strandIntegral_eq Φ D hc]
  exact ((existsUnique_strandIntegral_eq hΦ hG T).choose_spec.1 D hc hD).symm

/-- **The logarithm** is that of the integral of any diagram. -/
theorem stringLinkIntegralLog_eq (hΦ : IsAssociator K Φ) (hG : IsGroupLike Φ)
    (hD : IsDiagramOf D T) : stringLinkIntegralLog hΦ hG T = log (diagramIntegral Φ D) :=
  congrArg log (parenthesizedIntegral_eq hΦ hG hD)

/-- **The logarithm is the only series of connected diagrams** whose exponential is the integral. -/
theorem eq_stringLinkIntegralLog_iff (hΦ : IsAssociator K Φ) (hG : IsGroupLike Φ)
    {C : GradedCompletion (degreePart K (fun _ : Fin m => SiteKind.interval))} :
    C = stringLinkIntegralLog hΦ hG T ↔ (∀ n, component _ n C ∈ FurtherTheory.connectedPart K _) ∧
      exp C = parenthesizedIntegral hΦ hG T := by
  obtain ⟨D, hD⟩ := exists_isDiagramOf T
  rw [stringLinkIntegralLog_eq hΦ hG hD, parenthesizedIntegral_eq hΦ hG hD]
  refine ⟨?_, fun ⟨hC, h⟩ => ?_⟩
  · rintro rfl
    exact ⟨component_log_diagramIntegral_mem_connectedPart hG D,
      exp_log (component_zero_diagramIntegral hG D)⟩
  · rw [← h, log_exp (eq_zero_of_mem_connectedPart (hC 0) (component_mem 0 C))]

variable {p p' : Fin m → ℝ}

/-- **Deformations keep the diagrams** of a string link, also when the ends slide along their lines
without passing each other. -/
theorem isDiagramOf_of_freeEndIsotopic (hT : T.toTangleB.IsStringLink p)
    (hT' : T'.toTangleB.IsStringLink p') (hp : ∀ i j, p i < p j → p' i < p' j)
    (h : T.toFramedTangleB.FreeEndIsotopic T'.toFramedTangleB) (ht : T.topParen = T'.topParen)
    (hb : T.botParen = T'.botParen) (hD : IsDiagramOf D T) : IsDiagramOf D T' := by
  have e : ∀ {L : FramedTangleB m 0} {p : Fin m → ℝ}, L.toTangleB.IsStringLink p →
      ∀ x : Fin m × Bool, L.toTangleB.endPoint x = (p x.1, 0, if x.2 then 0 else L.height) :=
    fun hL ⟨i, b⟩ => by cases b; exacts [(hL.2 i).1, (hL.2 i).2]
  refine ⟨hD.1.of_freeEndIsotopic h ⟨fun ⟨i, b⟩ => ?_, fun x y _ hxy => ?_⟩, ht ▸ hD.2.1,
    hb ▸ hD.2.2⟩
  · rw [TangleB.IsTopEnd, TangleB.IsTopEnd, e hT, e hT']
    cases b <;> simp [T.height_pos.ne, T'.height_pos.ne]
  · rw [e hT, e hT] at hxy
    rw [e hT', e hT']
    exact hp _ _ hxy

/-- **The integral of a product of string links is the product of the integrals**, if the
parentheses between the two agree. -/
theorem parenthesizedIntegral_eq_mul (hΦ : IsAssociator K Φ) (hG : IsGroupLike Φ)
    {T₁ T₂ : FramedParenthesizedTangleB m 0}
    (hP : T₁.toFramedTangleB.IsProduct T₂.toFramedTangleB T.toFramedTangleB)
    (hT : T.toTangleB.IsStringLink p) (hT₁ : T₁.toTangleB.IsStringLink p)
    (hT₂ : T₂.toTangleB.IsStringLink p) (ht : T.topParen = T₁.topParen)
    (hm : T₁.botParen = T₂.topParen) (hb : T.botParen = T₂.botParen) :
    parenthesizedIntegral hΦ hG T =
      parenthesizedIntegral hΦ hG T₁ * parenthesizedIntegral hΦ hG T₂ := by
  obtain ⟨D, hD, h1, h2⟩ := exists_isDiagramOf T
  obtain ⟨D₁, hD₁, h3, h4⟩ := exists_isDiagramOf T₁
  obtain ⟨D₂, hD₂, h5, h6⟩ := exists_isDiagramOf T₂
  rw [parenthesizedIntegral_eq hΦ hG ⟨hD, h1, h2⟩, parenthesizedIntegral_eq hΦ hG ⟨hD₁, h3, h4⟩,
    parenthesizedIntegral_eq hΦ hG ⟨hD₂, h5, h6⟩]
  exact diagramIntegral_eq_mul hΦ hG hP hT hT₁ hT₂ hD hD₁ hD₂ (by rw [h1, h3, ht])
    (by rw [h4, h5, hm]) (by rw [h2, h6, hb])

/-- A diagram of a string link with its framing numbers is one of the string link with the same
parentheses on its ends. -/
theorem IsStringLinkDiagram.isDiagramOf {b : NonAssocWord Unit} {w : Fin m → ℤ}
    (hw : ∀ i, T.framingNumber i = w i) (ht : Level.unsigned T.topParen = b)
    (hb : Level.unsigned T.botParen = b) (hD : IsStringLinkDiagram b T.toTangleB w D) :
    IsDiagramOf D T :=
  ⟨hD.presents hw, hD.1.trans ht.symm, hD.2.1.trans hb.symm⟩

/-- Words with the same parentheses at the top and at the bottom have a letter for each strand. -/
theorem length_unsigned_topParen (hb : T.topParen = T.botParen) :
    (Level.unsigned T.topParen).length = m := by
  have h := TangleB.length_topWord_add_length_botWord T.toTangleB
  rw [← T.toList_topParen, ← T.toList_botParen, ← hb] at h
  have h' := QTangleDecomposition.length_signList T.topParen
  unfold Level.signList at h'
  omega

/-- A string link with the same parentheses at the top and at the bottom has a diagram that computes
the logarithm. -/
theorem exists_stringLinkIntegralLog_eq (hΦ : IsAssociator K Φ) (hG : IsGroupLike Φ)
    (hT : T.toTangleB.IsStringLink p) (h0 : ∀ i, T.framingNumber i = 0)
    (hb : T.topParen = T.botParen) :
    ∃ D, IsStringLinkDiagram (Level.unsigned T.topParen) T.toTangleB 0 D ∧
      stringLinkIntegralLog hΦ hG T = log (diagramIntegral Φ D) := by
  obtain ⟨D, hD⟩ := exists_isStringLinkDiagram hT (length_unsigned_topParen hb) 0
  exact ⟨D, hD, stringLinkIntegralLog_eq hΦ hG
    (hD.isDiagramOf (fun i => by simp [h0]) rfl (congrArg _ hb.symm))⟩

section Milnor

variable {K : Type*} [Field K] [CharZero K] {φ : GradedCompletion (gradedPart K (Fin 2))}
  (hΦ : IsAssociator K (associatorOfSeries K φ)) (hG : IsGroupLike (associatorOfSeries K φ))

/-- **The first tree part and the Milnor map.** Let the longitudes of a string link with the framing
numbers zero have words `w j` of level `k` in the `k`-th term of the lower central series. Then the
logarithm of its integral is a combination of diagrams with a cycle in the degrees below `k`, and
the tree map of the term of degree `k` is the value of the Milnor map. -/
theorem treeMap_component_stringLinkIntegralLog (hφ : Associator.IsDrinfeldAssociator (1 : K) φ)
    (hT : T.toTangleB.IsStringLink p) (h0 : ∀ i, T.framingNumber i = 0)
    (hb : T.topParen = T.botParen) {k : ℕ} (hk : 1 ≤ k) {w : Fin m → FreeGroup (Fin m)}
    (hw : ∀ j, hT.IsZeroFramedLongitudeWord k j (w j))
    (hwk : ∀ j, w j ∈ (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries (k - 1)) :
    (∀ d < k, component _ d (stringLinkIntegralLog hΦ hG T) ∈ cyclePart K _) ∧
      treeMap K m ((strandSymm K m).symm (component _ k (stringLinkIntegralLog hΦ hG T))) =
        FreeGroup.milnorMap K k w := by
  obtain ⟨D, hD, h⟩ := exists_stringLinkIntegralLog_eq hΦ hG hT h0 hb
  rw [h]
  exact treeMap_component_log_diagramIntegral hφ hT hD hk hw hwk

/-- **The tree parts and the Milnor invariants of two string links.** For two string links with the
framing numbers zero and the same parentheses on all ends, the logarithms of the integrals agree up
to the degree `k`, modulo diagrams with a cycle, exactly when the Milnor invariants of length at
most `k + 1` do. -/
theorem forall_component_stringLinkIntegralLog_sub_mem_cyclePart_iff
    (hφ : Associator.IsDrinfeldAssociator (1 : K) φ) (hT : T.toTangleB.IsStringLink p)
    (hT' : T'.toTangleB.IsStringLink p) (h0 : ∀ i, T.framingNumber i = 0)
    (h0' : ∀ i, T'.framingNumber i = 0) (hb : T.topParen = T.botParen)
    (hb' : T'.topParen = T'.botParen) (h : T.topParen = T'.topParen) {k : ℕ} :
    (∀ d ≤ k, component _ d (stringLinkIntegralLog hΦ hG T) -
        component _ d (stringLinkIntegralLog hΦ hG T') ∈ cyclePart K _) ↔
      ∀ (I : List (Fin m)) (j : Fin m), I ≠ [] → I.length ≤ k →
        ∀ μ : ℤ, hT.IsMilnorInvariant I j μ ↔ hT'.IsMilnorInvariant I j μ := by
  obtain ⟨D, hD, e⟩ := exists_stringLinkIntegralLog_eq hΦ hG hT h0 hb
  obtain ⟨D', hD', e'⟩ := exists_stringLinkIntegralLog_eq hΦ hG hT' h0' hb'
  rw [e, e']
  exact forall_component_log_diagramIntegral_sub_mem_cyclePart_iff hφ hT hT' hD (h ▸ hD')

end Milnor

variable {φ : GradedCompletion (gradedPart ℂ (Fin 2))}
  (hΦ : IsAssociator ℂ (associatorOfSeries ℂ φ)) (hG : IsGroupLike (associatorOfSeries ℂ φ))

/-- **The two integrals of two string links.** For two string links in Morse position with the
framing numbers zero, the logarithms of the integrals with the same parentheses on all ends agree up
to the degree `k`, modulo diagrams with a cycle, exactly when those of the integrals over the chords
do. -/
theorem forall_component_stringLinkIntegralLog_sub_mem_iff_stringLinkIntegral
    (hφ : Associator.IsDrinfeldAssociator (1 : ℂ) φ) (hT : T.toTangleB.IsStringLink p)
    (hM : T.toTangleB.IsMorse) (hT' : T'.toTangleB.IsStringLink p) (hM' : T'.toTangleB.IsMorse)
    (h0 : ∀ i, T.framingNumber i = 0) (h0' : ∀ i, T'.framingNumber i = 0)
    (hb : T.topParen = T.botParen) (hb' : T'.topParen = T'.botParen) (h : T.topParen = T'.topParen)
    {k : ℕ} :
    (∀ n ≤ k, component _ n (stringLinkIntegralLog hΦ hG T) -
        component _ n (stringLinkIntegralLog hΦ hG T') ∈ cyclePart ℂ _) ↔
      ∀ n ≤ k, component _ n (log (stringLinkIntegral T.toTangleB 0)) -
        component _ n (log (stringLinkIntegral T'.toTangleB 0)) ∈ cyclePart ℂ _ := by
  obtain ⟨D, hD, e⟩ := exists_stringLinkIntegralLog_eq hΦ hG hT h0 hb
  obtain ⟨D', hD', e'⟩ := exists_stringLinkIntegralLog_eq hΦ hG hT' h0' hb'
  rw [e, e']
  exact forall_component_log_diagramIntegral_sub_mem_iff_stringLink hφ hT hM hT' hM' hD
    (h ▸ hD')

end FurtherNotions.BracketedIntegral

end
