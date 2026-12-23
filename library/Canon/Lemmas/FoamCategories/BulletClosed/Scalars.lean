/-
Closed foams on uprights labelled n are scalars in nFoam•.
-/
import Canon.Lemmas.FoamCategories.BulletClosed.AllCells
import Canon.Lemmas.FoamCategories.Bending.BentRelations
import Canon.Lemmas.FoamCategories.Invariance.ClosedDegree
import Canon.Lemmas.FoamCategories.Invariance.FoamRetracts
import Canon.Lemmas.FoamCategories.Invariance.GlExtremal
import Canon.Lemmas.FoamCategories.PresentedCoarser

/-!
# Closed foams on `n`-labelled uprights

A closed foam on `n`-labelled uprights is translatable, so it is the foam of a closed diagram of
the categorified quantum group of `gl_m` at a weight with entries `0` and `n`.  Such a diagram is
a polynomial in bubbles, and each bubble goes to zero, to a scalar or to a foam with `n` dots on
a facet of label `1`.

* `FoamCat.IsBulletScalar`: a closed foam is a scalar in `nFoam•`.
* `FoamCat.isBulletScalar_diagramFoam`: the foams of closed diagrams at weights with entries `0`
  and `n`.
* `FoamCat.exists_sub_smul_one_mem_bulletIdeal`: closed foams on `n`-labelled uprights.
* `FoamCat.mem_ideal_of_neg_degree_closed`: those of negative degree vanish already in `nFoam`.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

open FoamHomogeneous

variable {k : Type u} [CommRing k] {n m : ℕ} {o : Option (List ℕ)} {x y : List WebStep}
  {ρ σ : FoamCell k}

/-- Equal foams are equal in `nFoam•`. -/
theorem FoamEq.sub_mem_bulletIdeal (h : FoamEq k n o x y ρ σ) :
    ρ - σ ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (bulletFoamRel k n) o x y :=
  ideal_le_of_rel_subset (fun _ _ _ => Set.subset_union_left) o x y h

variable (k n o) in
/-- A closed foam out of `o` is a scalar in `nFoam•`. -/
def IsBulletScalar (ρ : FoamCell k) : Prop :=
  ∃ c : k, ρ - c • 1 ∈
    ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (bulletFoamRel k n) o [] []

namespace IsBulletScalar

/-- Scalars are scalars. -/
theorem smul_one (c : k) : IsBulletScalar k n o (c • 1) :=
  ⟨c, by simp⟩

/-- A foam of the relations is a scalar. -/
theorem of_mem
    (h : ρ ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (bulletFoamRel k n) o [] []) :
    IsBulletScalar k n o ρ :=
  ⟨0, by simpa using h⟩

/-- Equal foams. -/
theorem congr (e : FoamEq k n o [] [] ρ σ) (h : IsBulletScalar k n o σ) :
    IsBulletScalar k n o ρ :=
  let ⟨c, hc⟩ := h
  ⟨c, by simpa using add_mem e.sub_mem_bulletIdeal hc⟩

/-- Sums. -/
theorem add (h : IsBulletScalar k n o ρ) (h' : IsBulletScalar k n o σ) :
    IsBulletScalar k n o (ρ + σ) :=
  let ⟨c, hc⟩ := h
  let ⟨d, hd⟩ := h'
  ⟨c + d, by rw [add_smul, add_sub_add_comm]; exact add_mem hc hd⟩

/-- Multiples. -/
theorem smul (r : k) (h : IsBulletScalar k n o ρ) : IsBulletScalar k n o (r • ρ) :=
  let ⟨c, hc⟩ := h
  ⟨r * c, by rw [mul_smul, ← smul_sub]; exact Submodule.smul_mem _ r hc⟩

/-- Composites. -/
theorem mul (hσ : σ ∈ foamCells k n o [] []) (h : IsBulletScalar k n o ρ)
    (h' : IsBulletScalar k n o σ) : IsBulletScalar k n o (ρ * σ) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, hd⟩ := h'
  refine ⟨c * d, ?_⟩
  have e : ρ * σ - (c * d) • 1 = (ρ - c • 1) * σ + c • (σ - d • 1) := by
    rw [sub_mul, smul_mul_assoc, one_mul, smul_sub, mul_smul, sub_add_sub_cancel]
  rw [e]
  exact add_mem (mul_mem_ideal_of_mem_cells hc hσ) (Submodule.smul_mem _ c hd)

end IsBulletScalar

/-- Closed diagrams equal in the categorified quantum group of `gl_m` have equal foams. -/
theorem foamEq_diagramFoam_of_mem_ideal [IsDomain k] {lam : Fin m → ℤ} {γ γ' : GlCell k m}
    (h : γ - γ' ∈ ideal k (act (glRoot m)) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (fun lam x y => coreRel k (glRoot m) (glQ k m) lam x y ∪ extendedRel k (glRoot m)
        (QuantumGroup.ReductiveDatum.gl m).coroot (glBubble k m) lam x y) lam [] []) :
    FoamEq k n (weightLabels n lam) [] [] (diagramFoam n k lam γ) (diagramFoam n k lam γ') := by
  have hR : RespectsRelations k n m := respectsRelations
  have e := genFoam_mem_ideal wordAct_dom_eq_cod foamationImage_mem hR h
  rw [map_sub] at e
  exact e

/-- `n` dots on the rung of a bounded `E_i` vanish in `nFoam•`. -/
theorem diagramFoam_dot_pow_mem_bulletIdeal {i : Fin (m - 1)} {mu : Fin m → ℤ}
    (h : WordBounded n [(1, i)] mu) :
    diagramFoam n k mu (gen k (glRoot m) mu [] (Gen.dot i) [] ^ n) ∈
      ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (bulletFoamRel k n)
        (weightLabels n mu) (rungWord n [(1, i)] mu) (rungWord n [(1, i)] mu) := by
  obtain ⟨L, a, b, R, hcut, hL, ha, hb⟩ := exists_cut i h.1 h.2
  rw [map_pow, gen, diagramFoam_ι, wordAct_nil, if_pos ⟨h, h⟩, (rungWord_of_cut hL hcut h.1 h.2).1,
    dotImage_of_cut k hL hcut, weightLabels, if_pos h.source,
    show eraseZeros (labels mu) = eraseZeros (L ++ [a, b + 1] ++ R) by rw [hcut]; simp]
  have hp : pieceCell k (L ++ [a]) (.dot 1 0) (b :: R) ^ n ∈
      foamCells k n (some (eraseZeros ((L ++ [a]) ++ [1] ++ b :: R))) [] [] :=
    pow_mem_cells (by simpa using pieceCell_dot_mem (k := k) (n := n) (L ++ [a]) 1 0 (b :: R)) n
  have hr : pieceCell k (L ++ [a]) (.dot 1 0) (b :: R) ^ n ∈
      bulletFoamRel k n (some (eraseZeros ((L ++ [a]) ++ [1] ++ b :: R))) [] [] :=
    Or.inr ⟨L ++ [a], b :: R, rfl, rfl, rfl, rfl⟩
  have hv : wordAct (webAct n) (splitWord (L ++ [a]) 1 b)
      (some (eraseZeros (L ++ [a, b + 1] ++ R))) =
        some (eraseZeros ((L ++ [a]) ++ [1] ++ b :: R)) := by
    rw [wordAct_splitWord' (L ++ [a]) 1 b R (by simp [add_comm 1 b])]
    simp
  have e := mem_ideal_of_mem (R := bulletFoamRel k n) hr hp
  rw [← hv] at e
  simpa [rungWord, dotFoam, placed, eRung, map_pow] using
    whisk_mem_ideal (mergeWord L a 1) (splitWord (L ++ [a]) 1 b) e

/-- A bubble through bounded weights with at least `n` dots vanishes in `nFoam•`. -/
theorem diagramFoam_dotted_mem_bulletIdeal {i : Fin (m - 1)} {lam : Fin m → ℤ}
    (p q : List (Letter (Fin (m - 1)))) {η ε : GlCell k m}
    (hη : η ∈ glCells k lam [] (p ++ [(1, i)] ++ q))
    (hε : ε ∈ glCells k lam (p ++ [(1, i)] ++ q) [])
    (hb : WordBounded n (p ++ [(1, i)] ++ q) lam) {j : ℕ} (hj : n ≤ j) :
    diagramFoam n k lam (η * gen k (glRoot m) lam p (Gen.dot i) q ^ j * ε) ∈
      ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (bulletFoamRel k n)
        (weightLabels n lam) [] [] := by
  rw [List.append_assoc] at hb
  obtain ⟨hq, hi⟩ := (Translation.good_append _ _).1 ((Translation.good_append _ p).1 hb).1
  set mu := wordAct (act (glRoot m)) q lam
  have hd : gen k (glRoot m) mu [] (Gen.dot i) [] ∈ glCells k mu [(1, i)] [(1, i)] := by
    simpa using gen_dot_mem_cells (k := k) (α := glRoot m) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) mu [] i []
  have hD : (gen k (glRoot m) lam p (Gen.dot i) q : GlCell k m) =
      whisk k p q (gen k (glRoot m) mu [] (Gen.dot i) []) := by
    simp [gen, whisk_ι, mu]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
  set W := p ++ [(1, i)] ++ q with hW
  have hp : diagramFoam n k lam (gen k (glRoot m) lam p (Gen.dot i) q ^ n) ∈
      ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (bulletFoamRel k n)
        (weightLabels n lam) (rungWord n W lam) (rungWord n W lam) := by
    rw [hD, ← map_pow, diagramFoam_whisk hq (pow_mem_cells hd n)]
    have e := diagramFoam_dot_pow_mem_bulletIdeal (k := k) hi
    rw [← wordAct_rungWord_of_bounded hq] at e
    have e' := whisk_mem_ideal (rungWord n p (wordAct (act (glRoot m)) ([(1, i)] ++ q) lam))
      (rungWord n q lam) e
    simpa only [W, List.append_assoc, rungWord_append, wordAct_append] using e'
  have hr : diagramFoam n k lam (gen k (glRoot m) lam p (Gen.dot i) q ^ r) ∈
      foamCells k n (weightLabels n lam) (rungWord n W lam) (rungWord n W lam) :=
    diagramFoam_mem (pow_mem_cells (gen_dot_mem_cells lam p i q) r)
  have e := mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' (diagramFoam_mem hη)
    (mul_mem_ideal_of_mem_cells hp hr)) (diagramFoam_mem (n := n) hε)
  rw [pow_add, map_mul, map_mul, map_mul]
  exact e

/-- **Bubbles at weights with entries `0` and `n` are scalars in `nFoam•`.** -/
theorem isBulletScalar_diagramFoam_bubble [IsDomain k] {lam : Fin m → ℤ}
    (h0n : ∀ a, lam a = 0 ∨ lam a = (n : ℤ)) (i : Fin (m - 1)) (j : ℕ) :
    IsBulletScalar k n (weightLabels n lam)
        (diagramFoam n k lam (bubbleCW k (glRoot m) lam i j)) ∧
      IsBulletScalar k n (weightLabels n lam)
        (diagramFoam n k lam (bubbleCCW k (glRoot m) lam i j)) := by
  set h := (QuantumGroup.ReductiveDatum.gl m).coroot i lam
  have hh : h = lam (leftUpright i) - lam (rightUpright i) := by
    simp [h, QuantumGroup.ReductiveDatum.gl, leftUpright, rightUpright]
  have hcw := bubbleCW_mem_cells (k := k) (α := glRoot m) lam i j
  have hccw := bubbleCCW_mem_cells (k := k) (α := glRoot m) lam i j
  refine ⟨?_, ?_⟩
  · rcases lt_trichotomy (1 - h + (j : ℤ)) 0 with hlt | heq | hgt
    · refine (IsBulletScalar.smul_one 0).congr ?_
      simpa using foamEq_diagramFoam_of_mem_ideal (n := n) (γ := bubbleCW k (glRoot m) lam i j)
        (γ' := 0) (mem_ideal_of_mem (Set.mem_union_right _ (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨i, j, by omega, rfl, rfl, by simp⟩)))))) (by simpa using hcw))
    · refine (IsBulletScalar.smul_one (glBubble k m lam i : k)).congr ?_
      simpa [Algebra.algebraMap_eq_smul_one] using foamEq_diagramFoam_of_mem_ideal (n := n)
        (mem_ideal_of_mem (Set.mem_union_right _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨i, j, by omega, rfl, rfl, rfl⟩))))))) (sub_mem hcw (algebraMap_mem_cells _ _ _)))
    · by_cases hb : WordBounded n [(1, i), (-1, i)] lam
      · obtain ⟨L, a, b, R, hcut, hL, ha, hb'⟩ := exists_cut_neg i hb.1.1 hb.1.2
        obtain ⟨-, e₁, e₂, -⟩ := toNat_of_cut hL hcut
        refine .of_mem (diagramFoam_dotted_mem_bulletIdeal [] [(-1, i)]
          (gen_lunit_mem_cells lam [] i []) (gen_counit_mem_cells lam [] i []) hb ?_)
        rcases h0n (leftUpright i) with hl | hl <;> rcases h0n (rightUpright i) with hr | hr <;>
          omega
      · refine .of_mem ?_
        rw [bubbleCW, map_mul, map_mul, gen, diagramFoam_ι, if_neg (fun hc => hb (by
          simpa [Gen.lunit, Gen.extra, leftCod, Gen.cod] using hc.2)), zero_mul, zero_mul]
        exact zero_mem _
  · rcases lt_trichotomy (1 + h + (j : ℤ)) 0 with hlt | heq | hgt
    · refine (IsBulletScalar.smul_one 0).congr ?_
      simpa using foamEq_diagramFoam_of_mem_ideal (n := n) (γ := bubbleCCW k (glRoot m) lam i j)
        (γ' := 0) (mem_ideal_of_mem (Set.mem_union_right _ (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl ⟨i, j, by omega, rfl, rfl, by simp⟩))))))))
            (by simpa using hccw))
    · refine (IsBulletScalar.smul_one (((glBubble k m lam i)⁻¹ : kˣ) : k)).congr ?_
      simpa [Algebra.algebraMap_eq_smul_one] using foamEq_diagramFoam_of_mem_ideal (n := n)
        (mem_ideal_of_mem (Set.mem_union_right _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl ⟨i, j, by omega, rfl, rfl, rfl⟩)))))))))
            (sub_mem hccw (algebraMap_mem_cells _ _ _)))
    · by_cases hb : WordBounded n [(-1, i), (1, i)] lam
      · obtain ⟨L, a, b, R, hcut, hL, ha, hb'⟩ := exists_cut i hb.1.1 hb.1.2
        obtain ⟨-, e₁, e₂, -⟩ := toNat_of_cut hL hcut
        refine .of_mem (diagramFoam_dotted_mem_bulletIdeal [(-1, i)] []
          (gen_unit_mem_cells lam [] i []) (gen_lcounit_mem_cells lam [] i []) hb ?_)
        rcases h0n (leftUpright i) with hl | hl <;> rcases h0n (rightUpright i) with hr | hr <;>
          omega
      · refine .of_mem ?_
        rw [bubbleCCW, map_mul, map_mul, gen, diagramFoam_ι, if_neg (fun hc => hb (by
          simpa [Gen.unit, Gen.cod] using hc.2)), zero_mul, zero_mul]
        exact zero_mem _

/-- **The foams of closed diagrams at a weight with entries `0` and `n` are scalars in
`nFoam•`.** -/
theorem isBulletScalar_diagramFoam [IsDomain k] {lam : Fin m → ℤ}
    (h0n : ∀ a, lam a = 0 ∨ lam a = (n : ℤ))
    {γ : GlCell k m} (hγ : γ ∈ glCells k lam [] []) :
    IsBulletScalar k n (weightLabels n lam) (diagramFoam n k lam γ) := by
  let R : (Fin m → ℤ) → List (Letter (Fin (m - 1))) → List (Letter (Fin (m - 1))) →
      Set (GlCell k m) := fun lam x y => coreRel k (glRoot m) (glQ k m) lam x y ∪ extendedRel k
        (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glBubble k m) lam x y
  let P : Hom₂ k (act (glRoot m)) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam
      [] [] → Prop := fun ξ => ∃ δ, ∃ hδ : δ ∈ glCells k lam [] [], ξ = Hom₂.mk R δ hδ ∧
    IsBulletScalar k n (weightLabels n lam) (diagramFoam n k lam δ)
  suffices hP : P (Hom₂.mk R γ hγ) by
    obtain ⟨δ, hδ, e, hs⟩ := hP
    exact hs.congr (foamEq_diagramFoam_of_mem_ideal (Hom₂.mk_eq_mk_iff.1 e))
  refine endId_induction_U (α := glRoot m) (h := (QuantumGroup.ReductiveDatum.gl m).coroot)
    (Q := glQ k m) (glBubble k m) (QuantumGroup.glCartan m)
    (fun i j => (QuantumGroup.ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
    (glQ_isWeightedHomogeneous k) (glQ_eq_rename_swap k) (isUnit_coeff_glQ k) (a := lam)
    P ?_ ?_ ?_ ?_ ?_ ?_ (Hom₂.mk R γ hγ)
  · exact ⟨1, one_mem_cells _ _, rfl, by simpa using IsBulletScalar.smul_one (k := k) 1⟩
  · rintro _ _ ⟨δ, hδ, rfl, hs⟩ ⟨δ', hδ', rfl, hs'⟩
    exact ⟨δ + δ', add_mem hδ hδ', (Hom₂.mk_add hδ hδ').symm, by
      rw [map_add]; exact hs.add hs'⟩
  · rintro r _ ⟨δ, hδ, rfl, hs⟩
    exact ⟨r • δ, Submodule.smul_mem _ r hδ, (Hom₂.mk_smul r hδ).symm, by
      rw [map_smul]; exact hs.smul r⟩
  · rintro _ _ ⟨δ, hδ, rfl, hs⟩ ⟨δ', hδ', rfl, hs'⟩
    have hm : δ * δ' ∈ glCells k lam [] [] := mul_mem_cells hδ hδ'
    have hf : diagramFoam n k lam δ' ∈ foamCells k n (weightLabels n lam) [] [] := by
      have hg := diagramFoam_mem (k := k) (n := n) hδ'
      simpa only [rungWord] using hg
    have hs'' := hs.mul hf hs'
    refine ⟨δ * δ', hm, Hom₂.comp_mk (R := R) hδ hδ', ?_⟩
    rw [map_mul]
    exact hs''
  · exact fun i j => ⟨_, _, rfl, (isBulletScalar_diagramFoam_bubble h0n i j).1⟩
  · exact fun i j => ⟨_, _, rfl, (isBulletScalar_diagramFoam_bubble h0n i j).2⟩

/-- The components of the foam of a diagram are the foams of its components. -/
theorem proj_diagramFoam {lam : Fin m → ℤ} {x y : List (Letter (Fin (m - 1)))} {γ : GlCell k m}
    (hγ : γ ∈ glCells k lam x y) (d : ℤ) :
    PresentedBicategory.proj k FoamGen.degree d (diagramFoam n k lam γ) =
        diagramFoam n k lam (PresentedBicategory.proj k (glDegree m) d γ) ∧
      PresentedBicategory.proj k (glDegree m) d γ ∈
        PreCell.homogeneousPart k (glDegree m) d := by
  induction hγ using Submodule.span_induction with
  | mem γ hγ =>
    obtain ⟨l, hl, rfl⟩ := hγ
    have hd := genFoam_mem_homogeneousPart (n := n) (fun g hd hc =>
      (isDeg_foamationImage (k := k) g hd hc).mem) (prod_mem_cells hl)
      (prod_mem_homogeneousPart (gdeg := glDegree m) l)
    rw [PresentedBicategory.proj_of_mem hd,
      PresentedBicategory.proj_of_mem (prod_mem_homogeneousPart l)]
    split_ifs with h
    · exact ⟨rfl, h ▸ prod_mem_homogeneousPart l⟩
    · exact ⟨(map_zero _).symm, zero_mem _⟩
  | zero => simp
  | add γ γ' _ _ ih ih' =>
    simp only [map_add, ih.1, ih'.1, true_and]
    exact add_mem ih.2 ih'.2
  | smul c γ _ ih =>
    simp only [map_smul, ih.1, true_and]
    exact Submodule.smul_mem _ c ih.2

/-- The weight of `n`-labelled uprights has the entries `0` and `n`. -/
theorem spreadWeight_replicate_apply (s : ℕ) (a : Fin m) :
    spreadWeight m (List.replicate s n) a = 0 ∨
      spreadWeight m (List.replicate s n) a = (n : ℤ) := by
  rw [spreadWeight, List.getD_eq_getElem?_getD]
  by_cases hi : (a : ℕ) < (spreadSlots (List.replicate s n)).length
  · rw [List.getElem?_eq_getElem hi, Option.getD_some]
    obtain ⟨b, hb, hx⟩ := List.mem_flatMap.1 (List.getElem_mem hi)
    rcases List.mem_cons.1 hx with e | e
    · exact Or.inr (by rw [e, List.eq_of_mem_replicate hb])
    · exact Or.inl (by simp [List.eq_of_mem_replicate e])
  · exact Or.inl (by simp [List.getElem?_eq_none (not_lt.1 hi)])

/-- A closed foam on `n`-labelled uprights is the foam of a diagram at a weight with entries `0`
and `n`. -/
theorem exists_diagram_of_closed {s : ℕ} (hn : 1 ≤ n)
    (hρ : ρ ∈ foamCells k n (some (List.replicate s n)) [] []) :
    ∃ (m : ℕ) (lam : Fin m → ℤ) (γ : GlCell k m), γ ∈ glCells k lam [] [] ∧
      weightLabels n lam = some (List.replicate s n) ∧ (∀ a, lam a = 0 ∨ lam a = (n : ℤ)) ∧
      FoamEq k n (some (List.replicate s n)) [] [] ρ (diagramFoam n k lam γ) := by
  have hf : FitLabels n (2 * (List.replicate s n).sum) (List.replicate s n) :=
    ⟨fun a ha => by rw [List.eq_of_mem_replicate ha]; omega, rfl⟩
  obtain ⟨γ, hγ, e⟩ := (translatableCell_of_mem hf (x := []) (y := []) rfl rfl hρ).trans
  refine ⟨_, _, γ, hγ, hf.weightLabels_eq, spreadWeight_replicate_apply s, ?_⟩
  simpa [webLift, rungWord, hf.weightLabels_eq] using e

/-- **Closed foams on `n`-labelled uprights are scalars in `nFoam•`.** -/
theorem exists_sub_smul_one_mem_bulletIdeal [IsDomain k] {s : ℕ} (hn : 1 ≤ n)
    (hρ : ρ ∈ foamCells k n (some (List.replicate s n)) [] []) :
    ∃ c : k, ρ - c • 1 ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod
      (bulletFoamRel k n) (some (List.replicate s n)) [] [] := by
  obtain ⟨m, lam, γ, hγ, ho, h0n, e⟩ := exists_diagram_of_closed hn hρ
  exact IsBulletScalar.congr e (ho ▸ isBulletScalar_diagramFoam h0n hγ)

/-- **Closed foams of negative degree on `n`-labelled uprights vanish in `nFoam`.** -/
theorem mem_ideal_of_neg_degree_closed [IsDomain k] {s : ℕ} (hn : 1 ≤ n) {d : ℤ} (hd : d < 0)
    (hρ : ρ ∈ foamCells k n (some (List.replicate s n)) [] [])
    (hdeg : ρ ∈ PreCell.homogeneousPart k FoamGen.degree d) :
    ρ ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (foamRel k n)
      (some (List.replicate s n)) [] [] := by
  obtain ⟨m, lam, γ, hγ, ho, -, e⟩ := exists_diagram_of_closed hn hρ
  have hc := PresentedBicategory.proj_mem_cells (glDegree m) hγ d
  obtain ⟨r, -, hz⟩ := exists_eq_smul_one_of_mem_degree (QuantumGroup.glCartan m)
    (c := glBubble k m) (fun i j => (QuantumGroup.ReductiveDatum.gl m).coroot_root i j)
    (fun i => glQ_self k i) (glQ_isWeightedHomogeneous k) (glQ_eq_rename_swap k)
    (isUnit_coeff_glQ k) hd.le (Hom₂.mk _ _ hc)
    (Hom₂.mk_mem_degree hc (proj_diagramFoam (n := n) hγ d).2)
  have e₁ := e.proj d
  rw [PresentedBicategory.proj_of_mem hdeg, if_pos rfl, (proj_diagramFoam hγ d).1] at e₁
  have e₂ := foamEq_diagramFoam_of_mem_ideal (n := n) (γ' := 0)
    (by simpa using Hom₂.mk_eq_zero_iff.1 (hz hd))
  rw [map_zero, ho] at e₂
  simpa [FoamEq] using e₁.trans e₂

end FoamCat
