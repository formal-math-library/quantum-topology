/-
The box tensor product of two nice bordered diagrams computes the glued diagram.
-/
import Canon.Lemmas.BorderedFloer.ChordIota
import Canon.Lemmas.FloerTheory.BorderedPairing.BoxSingle
import Canon.Lemmas.FloerTheory.BorderedPairing.Proofs.CellOfGlued
import Canon.Lemmas.FloerTheory.BorderedPairing.Proofs.RigidPairs

/-!
# The box product and the glued diagram

For nice bordered diagrams whose counts are those of rigid domains, the coefficient of the hat
differential of the glued diagram counts the pairs of rigid domains, and so does the coefficient of
the box tensor product: the two complexes are the same up to the names of the generators (Lipshitz,
Ozsváth and Thurston, pairing through nice diagrams).

## Main results

* `FloerTheory.BorderedPairing.hatDifferential_single_apply`: the coefficients of the glued diagram.
* `FloerTheory.BorderedPairing.isChainHomotopyEquivalent_boxDifferential`: the comparison.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing

noncomputable section

namespace FloerTheory.BorderedPairing

variable {k : ℕ} {W : PointedMatchedCircle k} (H₁ : AnalyticBorderedDiagram W.reverse)
  (H₂ : AnalyticBorderedDiagram W) (hd : 0 < H₁.genus + H₂.genus)

open Classical in
/-- **The number of pairs of rigid domains**, modulo two. -/
theorem ncard_rigidPairs (x₁ y₁ : H₁.Generator) (x₂ y₂ : H₂.Generator)
    (hfin : (rigidPairs H₁ H₂ x₁ y₁ x₂ y₂).Finite) :
    ((rigidPairs H₁ H₂ x₁ y₁ x₂ y₂).ncard : ZMod 2) =
      (if x₂ = y₂ then ((rigidDomains H₁ x₁ y₁ []).ncard : ZMod 2) else 0) +
      (if x₁ = y₁ then ((rigidDomains H₂ x₂ y₂ []).ncard : ZMod 2) else 0) +
      ∑ c ∈ Finset.univ.filter fun c : Fin (4 * k) × Fin (4 * k) => c.1 < c.2,
        ((rigidDomains H₁ x₁ y₁ [{c}]).ncard : ZMod 2) *
          (rigidDomains H₂ x₂ y₂ [{(c.2.rev, c.1.rev)}]).ncard := by
  set T := rigidPairs H₁ H₂ x₁ y₁ x₂ y₂
  set A : Set ((H₁.Surface → ℤ) × (H₂.Surface → ℤ)) :=
    {p | x₂ = y₂ ∧ p.2 = 0 ∧ p.1 ∈ rigidDomains H₁ x₁ y₁ []}
  set B : Set ((H₁.Surface → ℤ) × (H₂.Surface → ℤ)) :=
    {p | x₁ = y₁ ∧ p.1 = 0 ∧ p.2 ∈ rigidDomains H₂ x₂ y₂ []}
  set C : Fin (4 * k) × Fin (4 * k) → Set ((H₁.Surface → ℤ) × (H₂.Surface → ℤ)) := fun c =>
    rigidDomains H₁ x₁ y₁ [{c}] ×ˢ rigidDomains H₂ x₂ y₂ [{(c.2.rev, c.1.rev)}]
  set S := Finset.univ.filter fun c : Fin (4 * k) × Fin (4 * k) => c.1 < c.2
  have hS : ∀ {c}, c ∈ S ↔ c.1 < c.2 := fun {c} => by simp [S]
  have hT : T = A ∪ B ∪ ⋃ c ∈ S, C c := by
    ext p
    simp only [T, rigidPairs, A, B, C, mem_ofPred_eq, mem_union, mem_iUnion, mem_prod, or_assoc,
      exists_prop, hS]
  have fA : A.Finite := hfin.subset (hT ▸ subset_union_of_subset_left subset_union_left _)
  have fB : B.Finite := hfin.subset (hT ▸ subset_union_of_subset_left subset_union_right _)
  have fC : (⋃ c ∈ S, C c).Finite := hfin.subset (hT ▸ subset_union_right)
  have hAB : Disjoint A B := disjoint_left.2 fun p hA hB =>
    zero_notMem_rigidDomains_nil (H := H₂) x₂ y₂ (hA.2.1 ▸ hB.2.2)
  have hABC : Disjoint (A ∪ B) (⋃ c ∈ S, C c) := disjoint_left.2 fun p hp hC => by
    obtain ⟨c, hc, h1, h2⟩ := mem_iUnion₂.1 hC
    have hc' : c.2.rev < c.1.rev := Fin.rev_lt_rev.2 (hS.1 hc)
    rcases hp with hA | hB
    · exact zero_notMem_rigidDomains_chord (H := H₂) x₂ y₂ (c := (c.2.rev, c.1.rev)) hc'
        (hA.2.1 ▸ h2)
    · exact zero_notMem_rigidDomains_chord (H := H₁) x₁ y₁ (c := c)
        (hS.1 hc) (hB.2.1 ▸ h1)
  have hA : A.ncard = if x₂ = y₂ then (rigidDomains H₁ x₁ y₁ []).ncard else 0 := by
    split_ifs with e
    · rw [show A = (fun n => (n, (0 : H₂.Surface → ℤ))) '' rigidDomains H₁ x₁ y₁ [] from ?_,
        ncard_image_of_injective _ fun a b h => (Prod.ext_iff.1 h).1]
      ext ⟨p, q⟩
      simp [A, e, and_comm, eq_comm]
    · rw [show A = ∅ from eq_empty_of_forall_notMem fun p hp => e hp.1, ncard_empty]
  have hB : B.ncard = if x₁ = y₁ then (rigidDomains H₂ x₂ y₂ []).ncard else 0 := by
    split_ifs with e
    · rw [show B = (fun n => ((0 : H₁.Surface → ℤ), n)) '' rigidDomains H₂ x₂ y₂ [] from ?_,
        ncard_image_of_injective _ fun a b h => (Prod.ext_iff.1 h).2]
      ext ⟨p, q⟩
      simp [B, e, and_comm, eq_comm]
    · rw [show B = ∅ from eq_empty_of_forall_notMem fun p hp => e hp.1, ncard_empty]
  have hC : (⋃ c ∈ S, C c).ncard = ∑ c ∈ S, (C c).ncard := by
    have hsub : ∀ c ∈ S, (C c).Finite := fun c hc =>
      fC.subset (subset_biUnion_of_mem (u := C) hc)
    rw [ncard_eq_toFinset_card _ fC]
    have hU : fC.toFinset = S.biUnion fun c => if h : c ∈ S then (hsub c h).toFinset else ∅ := by
      ext p
      simp only [Finite.mem_toFinset, mem_iUnion, exists_prop, Finset.mem_biUnion]
      exact exists_congr fun c => and_congr_right fun hc => by simp [hc]
    rw [hU, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun c hc => by
        rw [dif_pos hc, ncard_eq_toFinset_card _ (hsub c hc)]
    · intro c hc d hd' hne
      simp only [Function.onFun, Finset.mem_coe] at hc hd' ⊢
      rw [dif_pos hc, dif_pos hd', Finite.disjoint_toFinset]
      exact disjoint_left.2 fun p h h' => hne (eq_of_sectorProfile_eq (hS.1 hc) (hS.1 hd') fun j =>
        by exact_mod_cast (h.1.2.2.1 j).symm.trans (h'.1.2.2.1 j))
  rw [hT, ncard_union_eq hABC (fA.union fB) fC, ncard_union_eq hAB fA fB, hA, hB, hC]
  push_cast
  congr 2
  · funext c
    rw [← Nat.cast_mul, ← Set.ncard_prod]

variable {J₁ : H₁.StructureFamily} {J₂ : H₂.StructureFamily}
  {z w : (gluedDiagram H₁ H₂ hd).Generator} {x₁ y₁ : H₁.Generator} {x₂ y₂ : H₂.Generator}
  (h₁ : IsNiceBordered H₁) (h₂ : IsNiceBordered H₂)
  (hd₂ : 2 ≤ H₁.genus + H₂.genus) (hform : BP.HasIndexFormula (gluedDiagram H₁ H₂ hd))
  (hz : ∀ t, SymmetricProductSpace.mk t = z.1 →
    range t = left H₁ H₂ '' x₁.1 ∪ right H₁ H₂ '' x₂.1)
  (hw : ∀ t, SymmetricProductSpace.mk t = w.1 →
    range t = left H₁ H₂ '' y₁.1 ∪ right H₁ H₂ '' y₂.1)
include h₁ h₂ hd₂ hform hz hw

/-- A pair of rigid domains is the pair of pieces of an empty polygon of index one. -/
theorem exists_emptyPolygon {p : (H₁.Surface → ℤ) × (H₂.Surface → ℤ)}
    (hp : p ∈ rigidPairs H₁ H₂ x₁ y₁ x₂ y₂) :
    ∃ (f : GluedSurface H₁ H₂ → ℤ) (n : ℕ), pieces H₁ H₂ f = p ∧ (n = 1 ∨ n = 2) ∧
      IsEmptyPolygon (range ∘ (gluedDiagram H₁ H₂ hd).lower)
        (range ∘ (gluedDiagram H₁ H₂ hd).upper) (gluedDiagram H₁ H₂ hd).w n z.1 w.1 f ∧
      FloerAnalysis.eulerMeasure (range ∘ (gluedDiagram H₁ H₂ hd).lower)
          (range ∘ (gluedDiagram H₁ H₂ hd).upper) f +
        FloerAnalysis.pointMeasure (range ∘ (gluedDiagram H₁ H₂ hd).lower)
          (range ∘ (gluedDiagram H₁ H₂ hd).upper) f z.1 +
        FloerAnalysis.pointMeasure (range ∘ (gluedDiagram H₁ H₂ hd).lower)
          (range ∘ (gluedDiagram H₁ H₂ hd).upper) f w.1 = 1 := by
  obtain ⟨f, hf, he⟩ := exists_gluedPolygon_of_rigid H₁ H₂ hd h₁ h₂ hd₂ hform hz hw hp
  obtain ⟨φ, hφ, hμ⟩ := index_gluedPolygon H₁ H₂ hd hform hf
  have hfree := (hφ.isWFree_iff fun m => (gluedDiagram H₁ H₂ hd).w_notMem m).2 hf.2.2.1
  rcases hf.2.2.2 with h | h
  exacts [⟨f, 1, he, .inl rfl, ⟨h, φ, hφ, hfree⟩, hμ⟩, ⟨f, 2, he, .inr rfl, ⟨h, φ, hφ, hfree⟩, hμ⟩]

variable (hJ₁ : CountsRigid H₁ J₁) (hJ₂ : CountsRigid H₂ J₂)
include hJ₁ hJ₂

omit hJ₂ in
/-- The count without chords in the first diagram, beside equal ends in the second. -/
theorem curveCount_nil_left (hxy : x₂ = y₂) :
    H₁.curveCount J₁ x₁ y₁ [] = (rigidDomains H₁ x₁ y₁ []).ncard :=
  hJ₁.nil x₁ y₁ fun n hn => by
    obtain ⟨f, m, he, hm, hpoly, hμ⟩ := exists_emptyPolygon H₁ H₂ hd h₁ h₂ hd₂ hform hz hw
      (p := (n, 0)) (.inl ⟨hxy, rfl, hn⟩)
    obtain rfl : pieceDomain H₁ (left H₁ H₂) f = n := congrArg Prod.fst he
    exact nonempty_cell_left h₁ h₂ hm hz hw hpoly hμ (congrArg Prod.snd he)

omit hJ₁ in
/-- The count without chords in the second diagram, beside equal ends in the first. -/
theorem curveCount_nil_right (hxy : x₁ = y₁) :
    H₂.curveCount J₂ x₂ y₂ [] = (rigidDomains H₂ x₂ y₂ []).ncard :=
  hJ₂.nil x₂ y₂ fun n hn => by
    obtain ⟨f, m, he, hm, hpoly, hμ⟩ := exists_emptyPolygon H₁ H₂ hd h₁ h₂ hd₂ hform hz hw
      (p := (0, n)) (.inr (.inl ⟨hxy, rfl, hn⟩))
    obtain rfl : pieceDomain H₂ (right H₁ H₂) f = n := congrArg Prod.snd he
    exact nonempty_cell_right h₁ h₂ hm hz hw hpoly hμ (congrArg Prod.fst he)

/-- The product of the counts with one chord and with its reverse. -/
theorem curveCount_chord_mul {c : Fin (4 * k) × Fin (4 * k)} (hc : c.1 < c.2) :
    H₁.curveCount J₁ x₁ y₁ [{c}] * H₂.curveCount J₂ x₂ y₂ [{(c.2.rev, c.1.rev)}] =
      ((rigidDomains H₁ x₁ y₁ [{c}]).ncard : ZMod 2) *
        (rigidDomains H₂ x₂ y₂ [{(c.2.rev, c.1.rev)}]).ncard := by
  have hc' : c.2.rev < c.1.rev := Fin.rev_lt_rev.2 hc
  have hcells : ∀ n₁ ∈ rigidDomains H₁ x₁ y₁ [{c}],
      ∀ n₂ ∈ rigidDomains H₂ x₂ y₂ [{(c.2.rev, c.1.rev)}],
      Nonempty (BorderedNice.Cell H₁ x₁ y₁ [{c}] n₁) ∧
        Nonempty (BorderedNice.Cell H₂ x₂ y₂ [{(c.2.rev, c.1.rev)}] n₂) := fun n₁ hn₁ n₂ hn₂ => by
    obtain ⟨f, m, he, hm, hpoly, hμ⟩ := exists_emptyPolygon H₁ H₂ hd h₁ h₂ hd₂ hform hz hw
      (p := (n₁, n₂)) (.inr (.inr ⟨c, hc, hn₁, hn₂⟩))
    obtain rfl : pieceDomain H₁ (left H₁ H₂) f = n₁ := congrArg Prod.fst he
    obtain rfl : pieceDomain H₂ (right H₁ H₂) f = n₂ := congrArg Prod.snd he
    exact nonempty_cells_of_chord h₁ h₂ hm hz hw hpoly hμ hc hn₁.2.2.1
  rcases (rigidDomains H₂ x₂ y₂ [{(c.2.rev, c.1.rev)}]).eq_empty_or_nonempty with e₂ | ⟨n₂, hn₂⟩
  · rw [hJ₂.chord x₂ y₂ _ hc' fun n hn => absurd hn (e₂ ▸ notMem_empty n), e₂]
    simp
  rcases (rigidDomains H₁ x₁ y₁ [{c}]).eq_empty_or_nonempty with e₁ | ⟨n₁, hn₁⟩
  · rw [hJ₁.chord x₁ y₁ _ hc fun n hn => absurd hn (e₁ ▸ notMem_empty n), e₁]
    simp
  rw [hJ₁.chord x₁ y₁ _ hc fun n hn => (hcells n hn n₂ hn₂).1,
    hJ₂.chord x₂ y₂ _ hc' fun n hn => (hcells n₁ hn₁ n hn).2]

open Classical in
/-- **The coefficients of the glued diagram** pair the counts of the two diagrams. -/
theorem hatDifferential_single_apply
    {J : ℝ → ∀ p : SymmetricProductSpace (gluedDiagram H₁ H₂ hd).Surface
      (gluedDiagram H₁ H₂ hd).d,
      TangentSpace 𝓘(ℝ, Fin (gluedDiagram H₁ H₂ hd).d → ℂ) p →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (gluedDiagram H₁ H₂ hd).d → ℂ) p}
    (hJ : BP.CountsAsNice (gluedDiagram H₁ H₂ hd) J) :
    (gluedDiagram H₁ H₂ hd).hatDifferential J (Finsupp.single z 1) w =
      (if x₂ = y₂ then H₁.curveCount J₁ x₁ y₁ [] else 0) +
      (if x₁ = y₁ then H₂.curveCount J₂ x₂ y₂ [] else 0) +
      ∑ c ∈ Finset.univ.filter fun c : Fin (4 * k) × Fin (4 * k) => c.1 < c.2,
        H₁.curveCount J₁ x₁ y₁ [{c}] * H₂.curveCount J₂ x₂ y₂ [{(c.2.rev, c.1.rev)}] := by
  have hfin := finite_gluedPolygons H₁ H₂ hd (z := z) (w := w)
    (isNiceDiagram_gluedDiagram H₁ H₂ hd h₁ h₂)
  have : Fintype (gluedPolygons H₁ H₂ hd z w) := hfin.fintype
  have hlist : BP.IsPolygonList (E := gluedDiagram H₁ H₂ hd) z w
      (fun f : gluedPolygons H₁ H₂ hd z w => (f : GluedSurface H₁ H₂ → ℤ)) := by
    refine ⟨fun f => f.2.2, fun f g h => Subtype.ext (funext fun p => ?_), fun f hf => ?_⟩
    · by_cases hp : p ∈ circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂)
      · rw [f.2.1 p hp, g.2.1 p hp]
      · exact h ((offCurves_glued_eq H₁ H₂ hd).symm.subset hp)
    · obtain ⟨g, hg, he⟩ := exists_gluedPolygon_eqOn H₁ H₂ hd hf
      exact ⟨⟨g, hg⟩, he⟩
  have hbij := bijOn_pieces H₁ H₂ hd h₁ h₂ hd₂ hform hz hw
  rw [BP.hatDifferential_eq_card hform hJ hlist, ← Set.toFinset_card,
    ← ncard_eq_toFinset_card', ← hbij.injOn.ncard_image, hbij.image_eq,
    ncard_rigidPairs H₁ H₂ x₁ y₁ x₂ y₂ (hbij.image_eq ▸ hfin.image _)]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (Finset.sum_congr rfl fun c hc => ?_)
  · split_ifs with e
    · exact (curveCount_nil_left H₁ H₂ hd h₁ h₂ hd₂ hform hz hw hJ₁ e).symm
    · rfl
  · split_ifs with e
    · exact (curveCount_nil_right H₁ H₂ hd h₁ h₂ hd₂ hform hz hw hJ₂ e).symm
    · rfl
  · exact (curveCount_chord_mul H₁ H₂ hd h₁ h₂ hd₂ hform hz hw hJ₁ hJ₂
      (Finset.mem_filter.1 hc).2).symm

omit h₁ h₂ hd₂ hform hz hw hJ₁ hJ₂ in
/-- A counted single chord runs up. -/
theorem lt_of_curveCount_ne_zero {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
    {J : H.StructureFamily} (hJ : J ∈ H.admissibleStructures) {x y : H.Generator}
    {c : Fin (4 * k) × Fin (4 * k)} (h : H.curveCount J x y [{c}] ≠ 0) : c.1 < c.2 := by
  obtain ⟨V, hV, hp, hJV⟩ := exists_isOpen_split hJ
  obtain ⟨⟨g, -, hg, -⟩, -⟩ := isChordChain_of_curveCount hV hp hJV h
  exact ChordIota.lt_of_mem_moving (f := g) (hg ▸ Finset.mem_singleton_self c)

omit hz hw in
/-- **The box product computes the glued diagram**: with counts of rigid domains on both sides and
of polygons on the glued diagram the complexes are homotopy equivalent. -/
theorem isChainHomotopyEquivalent_boxDifferential
    {M : AInfinityModule (borderedDGA W.reverse)} {N : TypeDStructure (borderedDGA W.reverse)}
    (hM : H₁.IsTypeAModule J₁ M) (hN : H₂.IsTypeDStructure J₂ N)
    {J : ℝ → ∀ p : SymmetricProductSpace (gluedDiagram H₁ H₂ hd).Surface
      (gluedDiagram H₁ H₂ hd).d,
      TangentSpace 𝓘(ℝ, Fin (gluedDiagram H₁ H₂ hd).d → ℂ) p →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (gluedDiagram H₁ H₂ hd).d → ℂ) p}
    (hJ : BP.CountsAsNice (gluedDiagram H₁ H₂ hd) J) :
    IsChainHomotopyEquivalent ((gluedDiagram H₁ H₂ hd).hatDifferential J)
      (boxDifferential M N) := by
  classical
  obtain ⟨hMa, eM, hMi, hMo⟩ := hM
  obtain ⟨hNa, eN, hNi, hNδ⟩ := hN
  obtain ⟨g, hg⟩ := exists_generator_equiv H₁ H₂ hd
  let E : {p : M.Gen × N.Gen // M.idem p.1 = N.idem p.2} ≃
      {p : H₁.Generator × H₂.Generator // H₁.occupied p.1 = (H₂.occupied p.2)ᶜ} :=
    (eM.prodCongr eN).subtypeEquiv fun p => by rw [hMi, hNi]; rfl
  refine isChainHomotopyEquivalent_of_apply_eq (E.trans g.symm) fun p q => ?_
  have hzp := hg (g.symm (E p))
  have hwq := hg (g.symm (E q))
  rw [g.apply_symm_apply] at hzp hwq
  rw [boxDifferential_apply_of_length_le_one (H₁ := H₁) (H₂ := H₂) hMa eM hMi hMo eN hNi hNδ
    hJ₁.short hJ₂.length_le p q]
  refine (hatDifferential_single_apply H₁ H₂ hd h₁ h₂ hd₂ hform hzp hwq hJ₁ hJ₂ hJ).trans ?_
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (if_congr eN.injective.eq_iff rfl rfl)
    (if_congr eM.injective.eq_iff rfl rfl)) (Finset.sum_filter_of_ne fun c _ hc => ?_)
  exact lt_of_curveCount_ne_zero hMa (left_ne_zero_of_mul hc)

end FloerTheory.BorderedPairing
