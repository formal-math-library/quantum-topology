import Canon.Lemmas.Jacobi.TreeMapValues
import Canon.Lemmas.Kontsevich.Bracketed.Associator
import Canon.Lemmas.Kontsevich.Bracketed.IntegralTerms
import Canon.Lemmas.Kontsevich.Bracketed.LongitudeMagnus
import Canon.Lemmas.Kontsevich.Bracketed.StringLinkMarks
import Canon.Lemmas.RingTheory.GradedCompletionLogCongr
import Canon.Lemmas.RingTheory.GradedCompletionLogIdeal

/-!
# The integral of bracketed string links and the Milnor invariants

Let a string link have the framing numbers zero and the same brackets at the top and at the bottom.
Modulo diagrams with a cycle the first term of its integral is the value of the Milnor map, and the
terms up to a degree are determined by the Milnor invariants up to a length, and determine them.

## Main results

* `FurtherNotions.BracketedIntegral.treeMap_component_log_diagramIntegral`: the first term.
* `FurtherNotions.BracketedIntegral.forall_component_log_diagramIntegral_sub_mem_cyclePart_iff`: the
  terms and the Milnor invariants.
-/

open FiniteTypeFoundations Jacobi Jacobi.TangleSpace Jacobi.Forest Jacobi.Strands Kontsevich
  Kontsevich.Bracketed StrandChord
open GradedCompletion
open FreeAlgebra (gradedPart)

noncomputable section

namespace FurtherNotions.BracketedIntegral

variable {K : Type*} [Field K] [CharZero K] {m : ℕ} {p : Fin m → ℝ} {T S : TangleB m 0}
  {φ : GradedCompletion (gradedPart K (Fin 2))} {D : QTangleDecomposition (Fin m)}
  {b : NonAssocWord Unit}

/-- **The first term of the integral.** Let the longitudes of a string link with the framing numbers
zero have words `w j` of level `k` in the `k`-th term of the lower central series. Then the terms of
the integral of its diagrams of the degrees between `0` and `k` are combinations of diagrams with a
cycle, and the tree map of its term of degree `k` is the value of the Milnor map. -/
theorem treeMap_component_diagramIntegral (hφ : Associator.IsDrinfeldAssociator (1 : K) φ)
    (hT : T.IsStringLink p) (hD : IsStringLinkDiagram b T 0 D) {k : ℕ} (hk : 1 ≤ k)
    {w : Fin m → FreeGroup (Fin m)} (hw : ∀ j, hT.IsZeroFramedLongitudeWord k j (w j))
    (hwk : ∀ j, w j ∈ (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries (k - 1)) :
    (∀ d, 1 ≤ d → d < k →
        component _ d (diagramIntegral (associatorOfSeries K φ) D) ∈ cyclePart K _) ∧
      treeMap K m ((strandSymm K m).symm
          (component _ k (diagramIntegral (associatorOfSeries K φ) D))) =
        FreeGroup.milnorMap K k w := by
  have hΦ : IsAssociator K (associatorOfSeries K φ) := isAssociator_evalChords hφ
  have hG := isGroupLike_associatorOfSeries hφ.groupLike
  obtain ⟨S, hS, hTS, hDS⟩ := hD.exists_draws hT
  obtain ⟨ht, hb, hwr, -⟩ := hD
  choose v hv using fun j => hS.exists_isZeroFramedLongitudeWord k j
  have hbm : b.length = m := ht ▸ length_unsigned_top hS hDS
  choose u hu using fun j => exists_units_lasso hφ (placed_mem (K := K) (Tuple.sort p).symm) b
    ((Tuple.sort p).symm j)
  obtain ⟨ρ, hρ0, hρ, hM⟩ := exists_isMarked hφ hS hDS ht hb hu
  have hu1 : ∀ i, component _ 1 (u i : GradedCompletion (gradedPart K (Fin m))) =
      FreeAlgebra.ι K i := fun i =>
    (congrArg (PowerSeries.coeff 1) (hu i)).trans (coeff_one_stringLasso hφ hbm p i)
  have key := fun j => component_bottom hk (hv j) (hwk j) (by
    rw [← neg_sub]
    exact neg_mem (magnus_sub_mem_degreeGE_of_fixedEndIsotopic hTS (hw j) (hv j))) hu1 hρ0 hρ
  refine treeMap_eq_of_isMarked (diagramIntegral_mem_groupLikeSeries hG D)
    (component_zero_diagramIntegral hG D) (fun j => ?_) (coeff_zero_stringLasso hφ b p)
    (coeff_one_stringLasso hφ hbm p) hM hk (fun j d hd => ?_)
    (fun j => FreeGroup.genCoeff_lieClass_eq_zero hk j (hw j).1) fun j => ?_
  · rw [chordCount_diagramIntegral hΦ hG hDS.1, hwr]
    simp
  · have h := mem_degreeGE.1 (key j).1 d (by omega)
    rw [map_sub, sub_eq_zero] at h
    exact h.trans (congrArg (PowerSeries.coeff d) (hu j))
  · have h := (key j).2
    rw [map_sub] at h
    refine Eq.trans (congrArg _ ?_) h
    exact (congrArg (PowerSeries.coeff (k + 1)) (hu j)).symm

/-- **The integral and the Milnor invariants of two string links.** The terms of the integrals of
diagrams with the same brackets, of two string links with the framing numbers zero, agree up to the
degree `k`, modulo diagrams with a cycle, exactly when the Milnor invariants of length at most
`k + 1` agree. -/
theorem forall_component_diagramIntegral_sub_mem_cyclePart_iff {T' : TangleB m 0}
    {D' : QTangleDecomposition (Fin m)} (hφ : Associator.IsDrinfeldAssociator (1 : K) φ)
    (hT : T.IsStringLink p) (hT' : T'.IsStringLink p) (hD : IsStringLinkDiagram b T 0 D)
    (hD' : IsStringLinkDiagram b T' 0 D') {k : ℕ} :
    (∀ d ≤ k, component _ d (diagramIntegral (associatorOfSeries K φ) D) -
        component _ d (diagramIntegral (associatorOfSeries K φ) D') ∈ cyclePart K _) ↔
      ∀ (I : List (Fin m)) (j : Fin m), I ≠ [] → I.length ≤ k →
        ∀ μ : ℤ, hT.IsMilnorInvariant I j μ ↔ hT'.IsMilnorInvariant I j μ := by
  have hΦ : IsAssociator K (associatorOfSeries K φ) := isAssociator_evalChords hφ
  have hG := isGroupLike_associatorOfSeries hφ.groupLike
  obtain ⟨S, hS, hTS, hDS⟩ := hD.exists_draws hT
  obtain ⟨S', hS', hTS', hDS'⟩ := hD'.exists_draws hT'
  obtain ⟨ht, hb, hwr, -⟩ := hD
  obtain ⟨ht', hb', hwr', -⟩ := hD'
  choose v hv using fun j => hS.exists_isZeroFramedLongitudeWord k j
  choose v' hv' using fun j => hS'.exists_isZeroFramedLongitudeWord k j
  have hbm : b.length = m := ht ▸ length_unsigned_top hS hDS
  choose u hu using fun j => exists_units_lasso hφ (placed_mem (K := K) (Tuple.sort p).symm) b
    ((Tuple.sort p).symm j)
  obtain ⟨ρ, hρ0, hρ, hM⟩ := exists_isMarked hφ hS hDS ht hb hu
  obtain ⟨ρ', hρ0', hρ', hM'⟩ := exists_isMarked hφ hS' hDS' ht' hb' hu
  have hu1 : ∀ i, component _ 1 (u i : GradedCompletion (gradedPart K (Fin m))) =
      FreeAlgebra.ι K i := fun i =>
    (congrArg (PowerSeries.coeff 1) (hu i)).trans (coeff_one_stringLasso hφ hbm p i)
  choose w hw using fun j => hT.exists_isZeroFramedLongitudeWord k j
  choose w' hw' using fun j => hT'.exists_isZeroFramedLongitudeWord k j
  have hu0 : ∀ {L : TangleB m 0} {hL : L.IsStringLink p}
      {ρ : (FundamentalGroup ↥L.complement L.basePoint)ᵐᵒᵖ →*
        (GradedCompletion (gradedPart K (Fin m)))ˣ} {g},
      component _ 1 (ρ (bottomMeridian hL g) : GradedCompletion (gradedPart K (Fin m))) =
        component _ 1 (ρ (hL.meridianHom (.of g)) : GradedCompletion (gradedPart K (Fin m))) →
      ρ.comp hL.meridianHom = FreeGroup.lift u →
      PowerSeries.coeff 1 (ρ (bottomMeridian hL g) : GradedCompletion (gradedPart K (Fin m))).1 =
        FreeAlgebra.ι K g := fun {L hL ρ g} h hρ => by
    refine h.trans ((congrArg (fun z : (GradedCompletion (gradedPart K (Fin m)))ˣ =>
      component _ 1 (z : GradedCompletion (gradedPart K (Fin m))))
        (DFunLike.congr_fun hρ (.of g))).trans ?_)
    rw [FreeGroup.lift_apply_of]
    exact hu1 g
  have h1 : ∀ {D : QTangleDecomposition (Fin m)} {L : TangleB m 0}
      (_ : D.Draws (Equiv.sumEmpty (Fin m) (Fin 0)).symm L) (_ : ∀ i, D.writhe i i = 0) (j : Fin m),
      chordCount K _ j j (component _ 1 (diagramIntegral (associatorOfSeries K φ) D)) = 0 :=
    fun {D L} hD h j => by
      rw [chordCount_diagramIntegral hΦ hG hD.1, h]
      simp
  rw [forall_sub_mem_cyclePart_iff (diagramIntegral_mem_groupLikeSeries hG D)
    (diagramIntegral_mem_groupLikeSeries hG D') (component_zero_diagramIntegral hG D)
    (component_zero_diagramIntegral hG D') (h1 hDS hwr) (h1 hDS' hwr') (fun j => hρ0 _)
    (fun j => hρ0' _) (coeff_zero_stringLasso hφ b p)
    (fun j => hu0 (component_one_bottom (hv j) hρ0) hρ) (coeff_one_stringLasso hφ hbm p) hM hM',
    ← forall_magnus_sub_mem_degreeGE_iff (R := K) hT hT' hw hw']
  refine forall_congr' fun j => ?_
  have h2 := magnus_sub_mem_degreeGE_of_fixedEndIsotopic (R := K) hTS (hw j) (hv j)
  have h3 := magnus_sub_mem_degreeGE_of_fixedEndIsotopic (R := K) hTS' (hw' j) (hv' j)
  have h4 := bottom_sub_mem_degreeGE_iff (hv j) (hv' j) hu1 hρ0 hρ0' hρ hρ'
  have e : ∀ a b a' b' : GradedCompletion (gradedPart K (Fin m)), a - a' =
      a - b - (a' - b') + (b - b') := fun _ _ _ _ => by abel
  rw [e _ (FreeGroup.magnus K (Fin m) (v j)).1 _ (FreeGroup.magnus K (Fin m) (v' j)).1,
    Submodule.add_mem_iff_right _ (sub_mem h2 h3), ← h4, mem_degreeGE]
  refine forall_congr' fun d => ⟨fun h hd => ?_, fun h hd => ?_⟩
  · rw [map_sub, sub_eq_zero]
    exact h (by omega)
  · exact sub_eq_zero.1 ((map_sub _ _ _).symm.trans (h (by omega)))

/-- **The first term of the logarithm.** Let the longitudes of a string link with the framing
numbers zero have words `w j` of level `k` in the `k`-th term of the lower central series. Then the
terms of the logarithm of the integral of its diagrams of the degrees below `k` are combinations of
diagrams with a cycle, and the tree map of its term of degree `k` is the value of the Milnor map. -/
theorem treeMap_component_log_diagramIntegral (hφ : Associator.IsDrinfeldAssociator (1 : K) φ)
    (hT : T.IsStringLink p) (hD : IsStringLinkDiagram b T 0 D) {k : ℕ} (hk : 1 ≤ k)
    {w : Fin m → FreeGroup (Fin m)} (hw : ∀ j, hT.IsZeroFramedLongitudeWord k j (w j))
    (hwk : ∀ j, w j ∈ (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries (k - 1)) :
    (∀ d < k, component _ d (log (diagramIntegral (associatorOfSeries K φ) D)) ∈ cyclePart K _) ∧
      treeMap K m ((strandSymm K m).symm
          (component _ k (log (diagramIntegral (associatorOfSeries K φ) D)))) =
        FreeGroup.milnorMap K k w := by
  obtain ⟨hlow, hval⟩ := treeMap_component_diagramIntegral hφ hT hD hk hw hwk
  have hid : ∀ y, ∀ x ∈ cyclePart K (fun _ : Fin m => SiteKind.interval), y * x ∈ cyclePart K _ :=
    fun y x hx => stack_mem_cyclePart_right (fun _ => Or.inl rfl) y hx
  have h0 := component_zero_diagramIntegral (isGroupLike_associatorOfSeries hφ.groupLike) D
  refine ⟨fun d hd => component_log_mem hid h0 hlow hd, ?_⟩
  rw [← hval]
  refine treeMap_eq_of_sub_mem_cyclePart K m ?_
  rw [← map_sub, strandSymm_symm_mem_cyclePart_iff]
  exact component_log_sub_mem hid h0 hk hlow

/-- **The logarithm and the Milnor invariants of two string links.** The terms of the logarithms of
the integrals of diagrams with the same brackets, of two string links with the framing numbers zero,
agree up to the degree `k`, modulo diagrams with a cycle, exactly when the Milnor invariants of
length at most `k + 1` agree. -/
theorem forall_component_log_diagramIntegral_sub_mem_cyclePart_iff {T' : TangleB m 0}
    {D' : QTangleDecomposition (Fin m)} (hφ : Associator.IsDrinfeldAssociator (1 : K) φ)
    (hT : T.IsStringLink p) (hT' : T'.IsStringLink p) (hD : IsStringLinkDiagram b T 0 D)
    (hD' : IsStringLinkDiagram b T' 0 D') {k : ℕ} :
    (∀ d ≤ k, component _ d (log (diagramIntegral (associatorOfSeries K φ) D)) -
        component _ d (log (diagramIntegral (associatorOfSeries K φ) D')) ∈ cyclePart K _) ↔
      ∀ (I : List (Fin m)) (j : Fin m), I ≠ [] → I.length ≤ k →
        ∀ μ : ℤ, hT.IsMilnorInvariant I j μ ↔ hT'.IsMilnorInvariant I j μ := by
  have hG := isGroupLike_associatorOfSeries hφ.groupLike
  exact (forall_component_log_sub_mem_iff
    (fun y _ hx => stack_mem_cyclePart_right (fun _ => Or.inl rfl) y hx)
    (fun y _ hx => stack_mem_cyclePart_left (fun _ => Or.inl rfl) hx y)
    (component_zero_diagramIntegral hG D) (component_zero_diagramIntegral hG D')).trans
      (forall_component_diagramIntegral_sub_mem_cyclePart_iff hφ hT hT' hD hD')

end FurtherNotions.BracketedIntegral

end
