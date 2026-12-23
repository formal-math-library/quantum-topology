/-
Relations between the classes of foams and between those of the diagrams of quantum sl_m.
-/
import Canon.FoamCategories.Sl2.SkewHoweRepresentation
import Canon.Lemmas.FurtherTheory.FoamCategories.CrossingInverse
import Canon.Lemmas.FoamCategories.Sl2.SkewHoweKLR

/-!
# Relations between classes of foams and of diagrams

A dot slides across a seam with a sign, and a handle is twice a dot. The classes of diagrams of
categorified quantum `sl_m` satisfy the mixed relations and the braid relations.

* `FurtherNotions.Foamation.foam_dot_slide_target`, `FurtherNotions.Foamation.foam_dot_slide_source`: dots
  at a seam.
* `FurtherNotions.Foamation.foam_handle`: a handle is twice a dot up to sign.
* `FurtherNotions.Foamation.diagram_mixed`, `FurtherNotions.Foamation.diagram_mixed'`: strands of different
  colours in opposite directions.
* `FurtherNotions.Foamation.diagram_braid`, `FurtherNotions.Foamation.diagram_braid_self`: three strands.
-/

open CategoryTheory PresentedBicategory FoamCat.Sl2

noncomputable section

namespace FurtherNotions.Foamation

variable {m : ℕ}

section Foams

variable {x y : FoamDiagrams m} {f g : x ⟶ y} {ℓ : Labels m} {a b : Step m}

/-- Combinations of foams that differ by a consequence of the relations have the same class. -/
theorem foam_congr {ρ σ : Cell m} (hρ : ρ ∈ foamCells x.as f.1 g.1)
    (hσ : σ ∈ foamCells x.as f.1 g.1)
    (h : ρ - σ ∈ foamIdeal x.as f.1 g.1) : FoamDiagrams.foam f g ρ = FoamDiagrams.foam f g σ :=
  (dif_pos hρ).trans ((cell_eq_cell_iff.2 h).trans (dif_pos hσ).symm)

/-- The class of a multiple. -/
theorem foam_smul {ρ : Cell m} (hρ : ρ ∈ foamCells x.as f.1 g.1) (n : ℤ) :
    FoamDiagrams.foam f g (n • ρ) = n • FoamDiagrams.foam f g ρ :=
  (dif_pos (Submodule.smul_mem _ n hρ)).trans
    ((cell_smul n hρ).trans (congrArg (n • ·) (dif_pos hρ).symm))

/-- **Dot sliding** where a rung joins an upright labelled `1` to give `2`: the dot on the rung is
minus the dot on the upright below it. -/
theorem foam_dot_slide_target (hx : x.as = some ℓ) (hf : f.1 = [.single a]) (h : ℓ a.target = 1) :
    FoamDiagrams.foam f f (foamCell x.as [] (.rungDot a) []) =
      -FoamDiagrams.foam f f (foamCell x.as [.single a] (.dot a.target) []) := by
  have h₁ : foamCell x.as [] (.rungDot a) [] ∈ foamCells x.as f.1 f.1 :=
    foamCell_mem_of_eq hf.symm hf.symm
  have h₂ : foamCell x.as [.single a] (.dot a.target) [] ∈ foamCells x.as f.1 f.1 :=
    foamCell_mem_of_eq hf.symm hf.symm
  rw [← neg_one_zsmul, ← foam_smul h₂]
  refine foam_congr h₁ (Submodule.smul_mem _ _ h₂) ?_
  rw [hf] at h₁ h₂ ⊢
  rw [neg_one_zsmul, sub_neg_eq_add]
  exact mem_foamIdeal (Or.inr (Or.inl (.dot_slide_target a ℓ hx h))) (add_mem h₁ h₂)

/-- **Dot sliding** where a rung leaves an upright labelled `2`: the dot on the rung is minus the
dot on the upright above it. -/
theorem foam_dot_slide_source (hx : x.as = some ℓ) (hf : f.1 = [.single a]) (h : ℓ a.source = 2) :
    FoamDiagrams.foam f f (foamCell x.as [] (.rungDot a) []) =
      -FoamDiagrams.foam f f (foamCell x.as [] (.dot a.source) [.single a]) := by
  have h₁ : foamCell x.as [] (.rungDot a) [] ∈ foamCells x.as f.1 f.1 :=
    foamCell_mem_of_eq hf.symm hf.symm
  have h₂ : foamCell x.as [] (.dot a.source) [.single a] ∈ foamCells x.as f.1 f.1 :=
    foamCell_mem_of_eq hf.symm hf.symm
  rw [← neg_one_zsmul, ← foam_smul h₂]
  refine foam_congr h₁ (Submodule.smul_mem _ _ h₂) ?_
  rw [hf] at h₁ h₂ ⊢
  rw [neg_one_zsmul, sub_neg_eq_add]
  exact mem_foamIdeal (Or.inr (Or.inl (.dot_slide_source a ℓ hx h))) (add_mem h₁ h₂)

/-- **The handle relation.** A rung from `2` to `0` and the two uprights above it are one facet, so
the two saddles above it attach a handle to this facet. It is twice a dot up to sign. -/
theorem foam_handle (hx : x.as = some ℓ) (hf : f.1 = [.single a]) (hs : ℓ a.source = 2)
    (ht : ℓ a.target = 0) (hb : b.2 = a.2) :
    FoamDiagrams.foam f f (foamCell x.as [] (.create b) [.single a] *
        foamCell x.as [] (.annihilate b) [.single a]) =
      (-2 * (a.1 : ℤ)) • FoamDiagrams.foam f f (foamCell x.as [] (.rungDot a) []) := by
  have hd : foamCell x.as [] (.rungDot a) [] ∈ foamCells x.as f.1 f.1 :=
    foamCell_mem_of_eq hf.symm hf.symm
  have hc : foamCell x.as [] (.create b) [.single a] *
      foamCell x.as [] (.annihilate b) [.single a] ∈ foamCells x.as f.1 f.1 :=
    mul_mem_cells (foamCell_mem_of_eq hf.symm rfl) (foamCell_mem_of_eq rfl hf.symm)
  rw [← foam_smul hd]
  refine foam_congr hc (Submodule.smul_mem _ _ hd) ?_
  rw [hf, hx]
  obtain ⟨ℓ', hℓ'⟩ : ∃ ℓ', wordAct Rung.act [.single a] (some ℓ) = some ℓ' :=
    ⟨_, dif_pos (by simp [Rung.step, Rung.label, hs, ht])⟩
  obtain ⟨h₁, h₂⟩ := act_single_data hℓ'
  have hs' : ℓ' a.source = 1 := Fin.ext (by simp [hs] at h₁; omega)
  have ht' : ℓ' a.target = 1 := Fin.ext (by simp [ht] at h₂; omega)
  have hw : ∀ {lo hi : List (Rung m)} (p : Piece m lo hi),
      whisk ℤ [] [.single a] (foamCell (some ℓ') [] p []) =
        foamCell (some ℓ) [] p [.single a] := fun p => by
    rw [← hℓ', whisk_foamCell, List.nil_append, List.nil_append]
  have hlr : b.left = a.left ∧ b.right = a.right :=
    ⟨Fin.ext (by simp [Step.left, hb]), Fin.ext (by simp [Step.right, hb])⟩
  have hst : ℓ' b.left = 1 ∧ ℓ' b.right = 1 := by
    rw [hlr.1, hlr.2]
    rcases Int.units_eq_one_or a.1 with e | e <;> simp_all [Step.source, Step.target]
  have hmem : ∀ {lo hi : List (Rung m)} (p : Piece m lo hi), p.dom = [] → p.cod = [] →
      foamCell (some ℓ') [] p [] ∈ foamCells (some ℓ') [] [] := fun p h h' =>
    foamCell_mem_of_eq (by simp [h]) (by simp [h'])
  have k₀ : foamCell (some ℓ') [] (.create b) [] * foamCell (some ℓ') [] (.annihilate b) [] -
      (foamCell (some ℓ') [] (.dot b.right) [] - foamCell (some ℓ') [] (.dot b.left) []) ∈
        foamIdeal (some ℓ') [] [] :=
    mem_foamIdeal (Or.inr (Or.inl (.saddle b ℓ' rfl
      (by unfold Step.source; split_ifs <;> simp [hst])
      (by unfold Step.target; split_ifs <;> simp [hst]))))
      (sub_mem (mul_mem_cells (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
        (sub_mem (hmem (.dot b.right) rfl rfl) (hmem (.dot b.left) rfl rfl)))
  have k₁ := FurtherTheory.SkewHowe.whisk_mem_foamIdeal [] [.single a] hℓ' k₀
  have k₂ : foamCell (some ℓ) [] (.rungDot a) [] +
      foamCell (some ℓ) [] (.dot a.source) [.single a] ∈
        foamIdeal (some ℓ) [.single a] [.single a] :=
    mem_foamIdeal (Or.inr (Or.inl (.dot_slide_source a ℓ rfl hs)))
      (add_mem (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
  have k₃ : foamCell (some ℓ) [] (.rungDot a) [] -
      foamCell (some ℓ) [] (.dot a.target) [.single a] ∈
        foamIdeal (some ℓ) [.single a] [.single a] :=
    mem_foamIdeal (Or.inl (.dot_target a ℓ rfl ht))
      (sub_mem (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
  rw [map_sub, map_mul, map_sub, hw, hw, hw, hw, hlr.1, hlr.2] at k₁
  have key : ∀ c d r l : Cell m,
      c - (-2 * 1 : ℤ) • d = c - (r - l) + (d + r + (d - l)) ∧
        c - (-2 * -1 : ℤ) • d = c - (r - l) - (d + l + (d - r)) := fun c d r l => by
    constructor <;> module
  rcases Int.units_eq_one_or a.1 with e | e
  · have k := add_mem k₁ (add_mem k₂ k₃)
    rw [show a.source = a.right from if_pos e, show a.target = a.left from if_pos e] at k
    rw [e, Units.val_one]
    exact (key _ _ _ _).1 ▸ k
  · have k := sub_mem k₁ (add_mem k₂ k₃)
    have e' : ¬a.1 = 1 := by rw [e]; decide
    rw [show a.source = a.left from if_neg e', show a.target = a.right from if_neg e'] at k
    rw [e, Units.val_neg, Units.val_one]
    exact (key _ _ _ _).2 ▸ k

end Foams

section Diagrams

open KacMoody

variable {x y : SlDiagrams ℤ m} {f g : x ⟶ y} {i j l : Fin (m - 1)}

/-- The combinations of diagrams between two words. -/
abbrev slCells (lam : Fin (m - 1) → ℤ) (u v : List (KacMoody.Letter (Fin (m - 1)))) :
    Submodule ℤ (SlCell m) :=
  cells ℤ (act (slRoot m)) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam u v

/-- Combinations of diagrams that differ by a relation have the same class. -/
theorem diagram_congr {γ δ : SlCell m} (hγ : γ ∈ slCells x.as f.1 g.1)
    (hδ : δ ∈ slCells x.as f.1 g.1)
    (h : γ - δ ∈ coreRel ℤ (slRoot m) (slQ ℤ m) x.as f.1 g.1 ∪
      extendedRel ℤ (slRoot m) (slCoroot m) (slBubble ℤ m) x.as f.1 g.1) :
    SlDiagrams.diagram f g γ = SlDiagrams.diagram f g δ :=
  (Presented.cellOf_eq_cell hγ).trans ((cell_eq_cell_iff.2
    (mem_ideal_of_mem h (sub_mem hγ hδ))).trans (Presented.cellOf_eq_cell hδ).symm)

/-- The class of the identity. -/
theorem diagram_one : SlDiagrams.diagram f f 1 = 𝟙 f :=
  (Presented.cellOf_eq_cell (one_mem_cells _ _)).trans (id_eq_cell f).symm

/-- **The mixed relation** on `E_i F_j` for different colours: the sideways crossing to `F_j E_i`
and back is the identity. -/
theorem diagram_mixed (hij : i ≠ j) (hf : f.1 = [(1, i), (-1, j)]) :
    SlDiagrams.diagram f f
      (sigma ℤ (slRoot m) x.as i j * sigma' ℤ (slRoot m) x.as i j) = 𝟙 f :=
  (diagram_congr (hf ▸ mul_mem_cells (sigma_mem_cells _ _ _) (sigma'_mem_cells _ _ _))
    (one_mem_cells _ _) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨i, j, hij, hf, rfl, rfl⟩))))))))))).trans diagram_one

/-- **The mixed relation** on `F_j E_i` for different colours: the sideways crossing to `E_i F_j`
and back is the identity. -/
theorem diagram_mixed' (hij : i ≠ j) (hf : f.1 = [(-1, j), (1, i)]) :
    SlDiagrams.diagram f f
      (sigma' ℤ (slRoot m) x.as i j * sigma ℤ (slRoot m) x.as i j) = 𝟙 f :=
  (diagram_congr (hf ▸ mul_mem_cells (sigma'_mem_cells _ _ _) (sigma_mem_cells _ _ _))
    (one_mem_cells _ _) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨i, j, hij, hf, rfl, rfl⟩)))))))))))).trans diagram_one

/-- Three crossings of `E_i E_j E_l`, first of the left two strands. -/
abbrev leftBraid (lam : Fin (m - 1) → ℤ) (i j l : Fin (m - 1)) : SlCell m :=
  gen ℤ (slRoot m) lam [] (Gen.cross i j) [(1, l)] *
    gen ℤ (slRoot m) lam [(1, j)] (Gen.cross i l) [] *
    gen ℤ (slRoot m) lam [] (Gen.cross j l) [(1, i)]

/-- Three crossings of `E_i E_j E_l`, first of the right two strands. -/
abbrev rightBraid (lam : Fin (m - 1) → ℤ) (i j l : Fin (m - 1)) : SlCell m :=
  gen ℤ (slRoot m) lam [(1, i)] (Gen.cross j l) [] *
    gen ℤ (slRoot m) lam [] (Gen.cross i l) [(1, j)] *
    gen ℤ (slRoot m) lam [(1, l)] (Gen.cross i j) []

/-- Three crossings go from `E_i E_j E_l` to `E_l E_j E_i`. -/
theorem braid_mem_cells (lam : Fin (m - 1) → ℤ) (i j l : Fin (m - 1)) :
    leftBraid lam i j l ∈ slCells lam [(1, i), (1, j), (1, l)] [(1, l), (1, j), (1, i)] ∧
      rightBraid lam i j l ∈ slCells lam [(1, i), (1, j), (1, l)] [(1, l), (1, j), (1, i)] :=
  ⟨mul_mem_cells (mul_mem_cells (gen_cross_mem_cells lam [] i j [(1, l)])
      (gen_cross_mem_cells lam [(1, j)] i l [])) (gen_cross_mem_cells lam [] j l [(1, i)]),
    mul_mem_cells (mul_mem_cells (gen_cross_mem_cells lam [(1, i)] j l [])
      (gen_cross_mem_cells lam [] i l [(1, j)])) (gen_cross_mem_cells lam [(1, l)] i j [])⟩

/-- **The braid relation** for three strands whose outer colours differ. -/
theorem diagram_braid (hil : i ≠ l) (hf : f.1 = [(1, i), (1, j), (1, l)])
    (hg : g.1 = [(1, l), (1, j), (1, i)]) :
    SlDiagrams.diagram f g (leftBraid x.as i j l) =
      SlDiagrams.diagram f g (rightBraid x.as i j l) :=
  diagram_congr (hf ▸ hg ▸ (braid_mem_cells _ i j l).1) (hf ▸ hg ▸ (braid_mem_cells _ i j l).2)
    (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, l, hil, hf, hg, rfl⟩)))))))

/-- **The braid relation** for equal outer colours: the two ways differ by the identity if the inner
colour is the next one, by minus the identity if it is the one before, and agree otherwise. -/
theorem diagram_braid_self (hf : f.1 = [(1, i), (1, j), (1, i)]) :
    SlDiagrams.diagram f f (leftBraid x.as i j i) = SlDiagrams.diagram f f (rightBraid x.as i j i +
      (if (j : ℕ) = i + 1 then 1 else if (i : ℕ) = j + 1 then -1 else 0 : ℤ) • 1) := by
  refine diagram_congr (hf ▸ (braid_mem_cells _ i j i).1) (add_mem
    (hf ▸ (braid_mem_cells _ i j i).2) (Submodule.smul_mem _ _ (one_mem_cells _ _)))
    (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hf, hf, ?_⟩))))))))
  rw [divDiff_slQ, sub_add_eq_sub_sub, show passingCorrection (upStep i) (upStep j) (upStep i) =
    if (j : ℕ) = i + 1 then 1 else if (i : ℕ) = j + 1 then -1 else 0 by simp [passingCorrection]]
  rfl

end Diagrams

end FurtherNotions.Foamation
