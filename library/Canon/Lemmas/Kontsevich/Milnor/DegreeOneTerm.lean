import Canon.Lemmas.Kontsevich.Milnor.AlgebraMain
import Canon.Lemmas.Kontsevich.Milnor.LogTreeAssembly
import Canon.Lemmas.Kontsevich.Milnor.SelfChords
import Canon.Lemmas.Jacobi.DegreeOnePart
import Canon.Lemmas.Jacobi.SymmetrizationLegCount
import Canon.Lemmas.Jacobi.Forest.StrutCommutator

/-!
# The term of degree one of the integral of a string link without its framing

The deframing of a chord diagram on strands vanishes for a functional that counts the feet on the
strands, unless no chord of the diagram has both feet on one strand, and then the diagram has feet
on two strands. Hence the term of positive degree of the Kontsevich integral without framing has no
chord diagram with all feet on one strand, in the sense of these functionals. In degree one this
says that the preimage of the term under the symmetrization map has no chord with both legs of one
colour, so the coefficient of `a_j ⊗ A_j` in its image under the map from trees to `H ⊗ L(H)`
vanishes.

## Main results

* `Kontsevich.stringLinkIntegral.legCount_unframedTerm_eq_zero`: a leg-counting functional that
  only sees the diagrams with all feet on one strand vanishes on the terms of positive degree.
* `Kontsevich.stringLinkIntegral.diagCoeff_treeMap_eq_zero_of_strandSymm_eq_unframedTerm_one`:
  the coefficient of `a_j ⊗ A_j` in degree one.
-/

noncomputable section

namespace Kontsevich

namespace stringLinkIntegral

open Jacobi TangleSpace

variable {m d : ℕ} {W : Fin m → List (Fin d × Bool)}

/-- A chord diagram with at least one chord and no chord with both feet on one strand has feet
on a strand other than any given one. -/
theorem exists_ne_nil_of_selfChords_eq_empty (hd : d ≠ 0) (hW : IsFeetCode W)
    (h : selfChords W = ∅) (j : Fin m) : ∃ s, s ≠ j ∧ W s ≠ [] := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  obtain ⟨i, hi⟩ := hW.2.2 ((0 : Fin (e + 1)), false)
  obtain ⟨i', hi'⟩ := hW.2.2 ((0 : Fin (e + 1)), true)
  have hne : i ≠ i' := by
    rintro rfl
    have h0 : (0 : Fin (e + 1)) ∈ selfChords W :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, hi'⟩
    rw [h] at h0
    exact absurd h0 (Finset.notMem_empty _)
  by_cases hij : i = j
  · exact ⟨i', fun h' => hne (hij.trans h'.symm), List.ne_nil_of_mem hi'⟩
  · exact ⟨i, hij, List.ne_nil_of_mem hi⟩

/-- **The integral without framing has no chord diagram on one strand.** A functional that
counts the legs of the diagrams without trivalent vertices and vanishes on the diagrams with a
leg on a strand other than `j` vanishes on the term of every positive degree of the Kontsevich
integral without framing: the deframing removes the diagrams whose chords have both feet on one
strand. -/
theorem legCount_unframedTerm_eq_zero (T : TangleB m 0) (hd : d ≠ 0) (j : Fin m)
    (g : (Fin m → ℕ) → ℂ) (hg : ∀ ν : Fin m → ℕ, (∃ s, s ≠ j ∧ ν s ≠ 0) → g ν = 0) :
    legCount ℂ (fun _ : Fin m => SiteKind.interval) g (unframedTerm T d) = 0 := by
  unfold unframedTerm
  refine finsum_induction (fun x => legCount ℂ (fun _ : Fin m => SiteKind.interval) g x = 0)
    (map_zero _) (fun x y hx hy => by rw [map_add, hx, hy, add_zero]) fun W => ?_
  by_cases hW : IsFeetCode W
  · rw [map_smul, legCount_deframed hW]
    split_ifs with h0
    · obtain ⟨s, hs, hne⟩ := exists_ne_nil_of_selfChords_eq_empty hd hW h0 j
      rw [hg _ ⟨s, hs, fun h => hne (List.eq_nil_of_length_eq_zero h)⟩, smul_zero]
    · rw [smul_zero]
  · rw [coefficient_eq_zero_of_not_isFeetCode T hW, zero_smul, map_zero]

open SmallDiagram FreeLieAlgebra in
/-- **The coefficient of `a_j ⊗ A_j` in degree one.** Let `β` be the combination of diagrams
with free legs whose symmetrization is the term of degree one of the Kontsevich integral without
framing of a tangle on `m` strands. Then the coefficient of `a_j ⊗ A_j` in the image of `β`
under the map from trees to `H ⊗ L(H)` vanishes, for every `j`: up to diagrams with a cycle,
`β` is a combination of chords, and the chord with both legs of the colour `j` does not occur,
because the integral without framing has no chord diagram on one strand. -/
theorem diagCoeff_treeMap_eq_zero_of_strandSymm_eq_unframedTerm_one (T : TangleB m 0)
    {β : TangleSpace ℂ (fun _ : Fin m => SiteKind.asterisk)}
    (hβ : Forest.strandSymm ℂ m β = unframedTerm T 1) (j : Fin m) :
    diagCoeff ℂ j (treeMap ℂ m β) = 0 := by
  classical
  have hsym : ∀ x, Forest.strandSymm ℂ m x = symmetrization ℂ (List.finRange m) _ _
      (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
      (fun t ht => absurd (List.mem_finRange t) ht) x := fun x => rfl
  -- `β` is homogeneous of degree one
  have hdeg : β ∈ degreePart ℂ (fun _ : Fin m => SiteKind.asterisk) 1 := by
    refine mem_degreePart_of_map_mem (Forest.strandSymm ℂ m).toLinearMap (fun n x hx => ?_)
      (Forest.strandSymm ℂ m).injective ?_
    · rw [LinearEquiv.coe_coe, hsym]
      exact symmetrization_mem_degreePart _ _ _ hx
    · rw [LinearEquiv.coe_coe, hβ]
      exact unframedTerm_mem_degreePart T 1
  -- so it is a combination of chords, up to diagrams with a cycle
  obtain ⟨r, hr0, hr⟩ := exists_sum_strandChord_of_mem_degreePart_one ℂ hdeg
  -- the chord with both legs of the colour `j` does not occur
  have hrj : r (j, j) = 0 := by
    have h1 := legCount_eq_zero_of_mem_cyclePart ℂ _
      (fun c => if c = (strandChord j j).numLegs then (1 : ℂ) else 0) hr
    have h2 : legCount ℂ (fun _ : Fin m => SiteKind.asterisk)
        (fun c => if c = (strandChord j j).numLegs then (1 : ℂ) else 0) β = 0 := by
      rw [← legCount_symmetrization ℂ (List.finRange m) _ (fun _ : Fin m => SiteKind.interval)
        (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
        (fun t ht => absurd (List.mem_finRange t) ht), ← hsym, hβ]
      refine legCount_unframedTerm_eq_zero T one_ne_zero j _ fun ν hν => ?_
      obtain ⟨s, hs, hνs⟩ := hν
      rw [if_neg]
      intro h
      rw [h, strandChord_numLegs] at hνs
      simp only [if_neg hs, add_zero] at hνs
      exact hνs rfl
    rw [map_sub, h2, zero_sub, neg_eq_zero, map_sum, Fintype.sum_eq_single (j, j)] at h1
    · rwa [map_smul, legCount_of, if_pos (by rfl), if_pos rfl, smul_eq_mul, mul_one] at h1
    · intro p hp
      rw [map_smul, legCount_of, if_pos (by rfl)]
      by_cases hp' : p.1 ≤ p.2
      · rw [if_neg fun e => hp (strandChord_numLegs_injective hp' (q := (j, j)) le_rfl e),
          smul_zero]
      · rw [hr0 p hp', zero_smul]
  -- the coefficient is twice the coefficient of that chord
  rw [treeMap_eq_of_sub_mem_cyclePart ℂ m hr, map_sum, map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [map_smul, map_smul, treeMap_strandChord, map_add, diagCoeff_tmul, diagCoeff_tmul,
    genCoeff_of, genCoeff_of, Finsupp.single_apply, Finsupp.single_apply]
  by_cases h1 : p.1 = j
  · by_cases h2 : p.2 = j
    · have hp : p = (j, j) := Prod.ext h1 h2
      rw [hp, hrj, zero_smul]
    · rw [if_neg h2, mul_zero, zero_mul, add_zero, smul_zero]
  · rw [if_neg h1, mul_zero, zero_mul, add_zero, smul_zero]

end stringLinkIntegral

end Kontsevich

end
