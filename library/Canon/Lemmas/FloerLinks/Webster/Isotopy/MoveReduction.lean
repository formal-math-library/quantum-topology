/-
The moves between diagrams give the local moves of slices.
-/
import Canon.Lemmas.FloerLinks.Webster.Isotopy.MoveDiagrams

/-!
# From moves between diagrams to invariance

Each local move of the values of slices, at each place of each list of ends, is represented by a
pair of diagrams of the list of moves.

## Main results

* `FloerLinks.Webster.hasLocalMoves_functorSlices`: the moves give the local moves of slices.
* `FloerLinks.Webster.hasIsotopyInvariance_of_moves`: the moves give invariance under isotopy.
-/

universe u v

open CategoryTheory

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR QuantumGroup SliceValues

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {w : List I} {D : ℕ}
  [NeZero D]

omit [Fintype I] [DecidableEq I] in
/-- Every list is the list of a row. -/
theorem exists_row (K : List ((I → ℕ) × Bool)) {n : ℕ} (h : K.length = n) :
    ∃ r : Fin n → (I → ℕ) × Bool, rowList id r = K :=
  ⟨rowOf K h, rowList_rowOf K h⟩

section Represents

variable {hfun : HasDiagramFunctors C k Q w D} {hequiv : HasCrossingEquivalences C k Q w D}
  {n m p : ℕ} {r r' : Fin n → (I → ℕ) × Bool} {s s' : Fin m → (I → ℕ) × Bool}
  {t : Fin p → (I → ℕ) × Bool} {X Y Z A L R : List ((I → ℕ) × Bool)}
  {K K' : List ((I → ℕ) × Bool)} {T : Diagram r s}

/-- A member may be taken between other expressions of the same rows. -/
theorem Represents.move {f : (functorSlices hfun hequiv).Fam X Y} {h : K = L ++ (X ++ R)}
    {h' : K' = L ++ (Y ++ R)} (hT : Represents hfun T (f.between L R h h'))
    {K₁ K₁' : List ((I → ℕ) × Bool)} (h₁ : K₁ = L ++ (X ++ R)) (h₁' : K₁' = L ++ (Y ++ R)) :
    Represents hfun T (f.between L R h₁ h₁') := by
  obtain rfl := h₁.trans h.symm
  obtain rfl := h₁'.trans h'.symm
  exact hT

/-- A member of a composite is represented by the stack. -/
theorem Represents.famComp {T' : Diagram s t} {f : (functorSlices hfun hequiv).Fam X Y}
    {g : (functorSlices hfun hequiv).Fam Y Z} {K₁ K₂ : List ((I → ℕ) × Bool)}
    {h : K = L ++ (X ++ R)} {h₁ : K₁ = L ++ (Y ++ R)} {h₂ : K₂ = L ++ (Y ++ R)}
    {h' : K' = L ++ (Z ++ R)} (hf : Represents hfun T (f.between L R h h₁))
    (hg : Represents hfun T' (g.between L R h₂ h')) :
    Represents hfun (T.append T') ((f.comp g).between L R h h') := by
  obtain rfl := h₂.trans h₁.symm
  exact (Fam.between_comp f g L R h h₁ h').symm ▸ hf.comp hg

/-- A member of a family with strands on its left is a member of the family. -/
theorem Represents.whiskerLeft {f : (functorSlices hfun hequiv).Fam X Y}
    {h : K = (L ++ A) ++ (X ++ R)} {h' : K' = (L ++ A) ++ (Y ++ R)}
    (hf : Represents hfun T (f.between (L ++ A) R h h')) :
    Represents hfun T ((f.whiskerLeft A).between L R (h.trans (by simp)) (h'.trans (by simp))) :=
  (Fam.between_whiskerLeft A f L R _ _).symm ▸ hf

/-- A member of a family with strands on its right is a member of the family. -/
theorem Represents.whiskerRight {f : (functorSlices hfun hequiv).Fam X Y}
    {h : K = L ++ (X ++ (A ++ R))} {h' : K' = L ++ (Y ++ (A ++ R))}
    (hf : Represents hfun T (f.between L (A ++ R) h h')) :
    Represents hfun T ((f.whiskerRight A).between L R (h.trans (by simp)) (h'.trans (by simp))) :=
  (Fam.between_whiskerRight f A L R _ _).symm ▸ hf

/-- Families represented at a place by agreeing diagrams have one member there. -/
theorem member_eq_of_represents {T' : Diagram r' s'} {f g : (functorSlices hfun hequiv).Fam X Y}
    {K₁ K₁' : List ((I → ℕ) × Bool)} {h : K = L ++ (X ++ R)} {h' : K' = L ++ (Y ++ R)}
    {d : K₁ = L ++ (X ++ R)} {d' : K₁' = L ++ (Y ++ R)}
    (hf : Represents hfun T (f.between L R h h')) (hg : Represents hfun T' (g.between L R d d'))
    (hagree : FunctorsAgree C Q w D T T') : f L R = g L R := by
  rw [← Fam.between_self f, ← Fam.between_self g]
  exact (hf.move rfl rfl).eq (hg.move rfl rfl) hagree

variable (hequiv)

/-- A positive crossing at a place of the list of a row. -/
theorem represents_crossing_at {i : Fin (n - 1)} {a b : (I → ℕ) × Bool}
    (h : rowList id r = L ++ ([a, b] ++ R)) (hR : R.length = i) :
    Represents hfun (.positive r i (.nil _))
      (((functorSlices hfun hequiv).crossingFam a b).between L R h (rowList_swap_of_eq h hR)) :=
  represents_crossing hequiv rfl hR _ _

/-- An opposite crossing at a place of the list of a row. -/
theorem represents_crossingInv_at {i : Fin (n - 1)} {a b : (I → ℕ) × Bool}
    (h : rowList id r = L ++ ([a, b] ++ R)) (hR : R.length = i) :
    Represents hfun (.negative r i (.nil r))
      (((functorSlices hfun hequiv).crossingInvFam a b).between L R (rowList_swap_of_eq h hR) h) :=
  represents_crossingInv hequiv rfl hR _ _

/-- A cup at a place of the list of a row. -/
theorem represents_cup_at {r : Fin (n + 2) → (I → ℕ) × Bool} {j : Fin (n + 1)} (c : I → ℕ)
    (e : Bool) (h : rowList id r = L ++ ([(c, !e), (c, e)] ++ R)) (hR : R.length = j) :
    Represents hfun (.cup r j (arc_of_rowList_eq h hR).2 (.nil r))
      (((functorSlices hfun hequiv).cupFam c e).between L R (rowList_gapSkip_of_eq h hR) h) :=
  represents_cup hequiv rfl hR _ _ _

/-- A cap at a place of the list of a row. -/
theorem represents_cap_at {r : Fin (n + 2) → (I → ℕ) × Bool} {j : Fin (n + 1)} (c : I → ℕ)
    (e : Bool) (h : rowList id r = L ++ ([(c, !e), (c, e)] ++ R)) (hR : R.length = j) :
    Represents hfun (.cap r j (arc_of_rowList_eq h hR).2 (.nil _))
      (((functorSlices hfun hequiv).capFam c e).between L R h (rowList_gapSkip_of_eq h hR)) :=
  represents_cap hequiv rfl hR _ _ _

end Represents

/-- Agreement of functors is symmetric. -/
theorem FunctorsAgree.symm {n m : ℕ} {r r' : Fin n → (I → ℕ) × Bool}
    {s s' : Fin m → (I → ℕ) × Bool} {T : Diagram r s} {T' : Diagram r' s'}
    (h : FunctorsAgree C Q w D T T') : FunctorsAgree C Q w D T' T := by
  intro hr hs Φ Φ' hΦ hΦ'
  subst hr hs
  obtain ⟨i⟩ := h rfl rfl Φ' Φ hΦ' hΦ
  exact ⟨Φ.rightUnitor ≪≫ Φ.leftUnitor.symm ≪≫ i.symm ≪≫ Φ'.rightUnitor ≪≫ Φ'.leftUnitor.symm⟩

variable {hfun : HasDiagramFunctors C k Q w D} {hequiv : HasCrossingEquivalences C k Q w D}

/-- Distant slices commute. -/
theorem isExchangeable_functorSlices (hM : HasDiagramMoves C Q w D) :
    (functorSlices hfun hequiv).IsExchangeable := by
  intro X Y X' Y' f g hf hg L M R K₁ K₂ K₃ K₄ h₁ h₂ h₃ h₄
  cases hf with
  | crossing a b =>
    cases hg with
    | crossing x y =>
      obtain ⟨r, hr⟩ := exists_row (L ++ ([a, b] ++ (M ++ ([x, y] ++ R))))
        (n := L.length + M.length + R.length + 4) (by simp; omega)
      let i : Fin (L.length + M.length + R.length + 4 - 1) := ⟨R.length, by omega⟩
      let j : Fin (L.length + M.length + R.length + 4 - 1) :=
        ⟨M.length + R.length + 2, by omega⟩
      have hj : (M ++ ([x, y] ++ R)).length = j := by simp [j]; omega
      have hj' : (M ++ ([y, x] ++ R)).length = j := by simp [j]; omega
      have hf₁ := rowList_swap_of_eq hr hj
      have hg₁ : rowList id (r ∘ ⇑(crossingPerm j)⁻¹) = (L ++ ([b, a] ++ M)) ++ ([x, y] ++ R) :=
        hf₁.trans (by simp)
      have hg₀ : rowList id r = (L ++ ([a, b] ++ M)) ++ ([x, y] ++ R) := hr.trans (by simp)
      have hf₂ : rowList id (r ∘ ⇑(crossingPerm i)⁻¹) = L ++ ([a, b] ++ (M ++ ([y, x] ++ R))) :=
        (rowList_swap_of_eq hg₀ rfl).trans (by simp)
      exact Represents.eq
        (((represents_crossing_at hequiv hr hj).move h₁ h₂).comp
          ((represents_crossing_at hequiv hg₁ (i := i) rfl).move _ _))
        (((represents_crossing_at hequiv hg₀ (i := i) rfl).move _ _).comp
          ((represents_crossing_at hequiv hf₂ (i := j) hj').move h₃ h₄))
        (hM.crossing_crossing r i j (by show R.length + 2 ≤ M.length + R.length + 2; omega))
    | cup c e =>
      obtain ⟨r, hr⟩ := exists_row (L ++ ([a, b] ++ (M ++ ([(c, !e), (c, e)] ++ R))))
        (n := L.length + M.length + R.length + 2 + 2) (by simp; omega)
      let jc : Fin (L.length + M.length + R.length + 2 + 1) := ⟨R.length, by omega⟩
      let i : Fin (L.length + M.length + R.length + 2 + 2 - 1) :=
        ⟨M.length + R.length + 2, by omega⟩
      let i' : Fin (L.length + M.length + R.length + 2 - 1) := ⟨M.length + R.length, by omega⟩
      have hi : (M ++ ([(c, !e), (c, e)] ++ R)).length = i := by simp [i]; omega
      have hi' : (M ++ ([] ++ R)).length = (i' : ℕ) := by simp [i']
      have hc : rowList id r = (L ++ ([a, b] ++ M)) ++ ([(c, !e), (c, e)] ++ R) :=
        hr.trans (by simp)
      have hx : rowList id (r ∘ gapSkip jc) = L ++ ([a, b] ++ (M ++ ([] ++ R))) :=
        (rowList_gapSkip_of_eq hc rfl).trans (by simp)
      have hs := rowList_swap_of_eq hr hi
      have hc' : rowList id (r ∘ ⇑(crossingPerm i)⁻¹) =
          (L ++ ([b, a] ++ M)) ++ ([(c, !e), (c, e)] ++ R) := hs.trans (by simp)
      have he : (r ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip jc =
          r ∘ gapSkip jc ∘ ⇑(crossingPerm i')⁻¹ :=
        eq_of_rowList_eq ((rowList_gapSkip_of_eq hc' rfl).trans
          ((by simp : _ = L ++ ([b, a] ++ (M ++ ([] ++ R)))).trans
            (rowList_swap_of_eq hx hi').symm))
      exact Represents.eq
        (((represents_crossing_at hequiv hx hi').move h₁ h₂).comp
          (((represents_cup_at hequiv c e hc' (j := jc) rfl).move _ _).castRows he rfl))
        (((represents_cup_at hequiv c e hc (j := jc) rfl).move _ _).comp
          ((represents_crossing_at hequiv hr hi).move h₃ h₄))
        (hM.crossing_cup r jc i i' (Or.inr
          ⟨by show R.length + 2 ≤ M.length + R.length + 2; omega, rfl⟩) _ _ he).symm
    | cap c e =>
      obtain ⟨r, hr⟩ := exists_row (L ++ ([a, b] ++ (M ++ ([(c, !e), (c, e)] ++ R))))
        (n := L.length + M.length + R.length + 2 + 2) (by simp; omega)
      let jc : Fin (L.length + M.length + R.length + 2 + 1) := ⟨R.length, by omega⟩
      let i : Fin (L.length + M.length + R.length + 2 + 2 - 1) :=
        ⟨M.length + R.length + 2, by omega⟩
      let i' : Fin (L.length + M.length + R.length + 2 - 1) := ⟨M.length + R.length, by omega⟩
      have hi : (M ++ ([(c, !e), (c, e)] ++ R)).length = i := by simp [i]; omega
      have hi' : (M ++ ([] ++ R)).length = (i' : ℕ) := by simp [i']
      have hc : rowList id r = (L ++ ([a, b] ++ M)) ++ ([(c, !e), (c, e)] ++ R) :=
        hr.trans (by simp)
      have hc' : rowList id (r ∘ ⇑(crossingPerm i)⁻¹) =
          (L ++ ([b, a] ++ M)) ++ ([(c, !e), (c, e)] ++ R) :=
        (rowList_swap_of_eq hr hi).trans (by simp)
      have hx : rowList id (r ∘ gapSkip jc) = L ++ ([a, b] ++ (M ++ ([] ++ R))) :=
        (rowList_gapSkip_of_eq hc rfl).trans (by simp)
      exact Represents.eq
        (((represents_crossing_at hequiv hr hi).move h₁ h₂).comp
          ((represents_cap_at hequiv c e hc' (j := jc) rfl).move _ _))
        (((represents_cap_at hequiv c e hc (j := jc) rfl).move _ _).comp
          ((represents_crossing_at hequiv hx hi').move h₃ h₄))
        (hM.crossing_cap r jc i i' (Or.inr
          ⟨by show R.length + 2 ≤ M.length + R.length + 2; omega, rfl⟩) _ _).symm
  | cup c e =>
    cases hg with
    | crossing x y =>
      obtain ⟨r, hr⟩ := exists_row (L ++ ([(c, !e), (c, e)] ++ (M ++ ([x, y] ++ R))))
        (n := L.length + M.length + R.length + 2 + 2) (by simp; omega)
      let jc : Fin (L.length + M.length + R.length + 2 + 1) :=
        ⟨M.length + R.length + 2, by omega⟩
      let i : Fin (L.length + M.length + R.length + 2 + 2 - 1) := ⟨R.length, by omega⟩
      let i' : Fin (L.length + M.length + R.length + 2 - 1) := ⟨R.length, by omega⟩
      have hj : (M ++ ([x, y] ++ R)).length = jc := by simp [jc]; omega
      have hj' : (M ++ ([y, x] ++ R)).length = jc := by simp [jc]; omega
      have hg₁ : rowList id r = (L ++ ([(c, !e), (c, e)] ++ M)) ++ ([x, y] ++ R) :=
        hr.trans (by simp)
      have hg₀ : rowList id (r ∘ gapSkip jc) = (L ++ ([] ++ M)) ++ ([x, y] ++ R) :=
        (rowList_gapSkip_of_eq hr hj).trans (by simp)
      have hc' : rowList id (r ∘ ⇑(crossingPerm i)⁻¹) =
          L ++ ([(c, !e), (c, e)] ++ (M ++ ([y, x] ++ R))) :=
        (rowList_swap_of_eq hg₁ rfl).trans (by simp)
      have he : (r ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip jc =
          r ∘ gapSkip jc ∘ ⇑(crossingPerm i')⁻¹ :=
        eq_of_rowList_eq ((rowList_gapSkip_of_eq hc' hj').trans
          ((by simp : _ = (L ++ ([] ++ M)) ++ ([y, x] ++ R)).trans
            (rowList_swap_of_eq hg₀ rfl).symm))
      exact Represents.eq
        (((represents_cup_at hequiv c e hr hj).move h₁ h₂).comp
          ((represents_crossing_at hequiv hg₁ (i := i) rfl).move _ _))
        (((represents_crossing_at hequiv hg₀ (i := i') rfl).move _ _).comp
          (((represents_cup_at hequiv c e hc' hj').move h₃ h₄).castRows he rfl))
        (hM.crossing_cup r jc i i' (Or.inl
          ⟨by show R.length + 2 ≤ M.length + R.length + 2; omega, rfl⟩) _ _ he)
    | cup d e' =>
      obtain ⟨r, hr⟩ := exists_row (L ++ ([(c, !e), (c, e)] ++ (M ++ ([(d, !e'), (d, e')] ++ R))))
        (n := L.length + M.length + R.length + 4) (by simp; omega)
      let i : Fin (L.length + M.length + R.length + 3) := ⟨R.length, by omega⟩
      let j : Fin (L.length + M.length + R.length + 3) := ⟨M.length + R.length + 2, by omega⟩
      let i₀ : Fin (L.length + M.length + R.length + 1) := ⟨R.length, by omega⟩
      let j₀ : Fin (L.length + M.length + R.length + 1) := ⟨M.length + R.length, by omega⟩
      have hj : (M ++ ([(d, !e'), (d, e')] ++ R)).length = j := by simp [j]; omega
      have hj₀ : (M ++ ([] ++ R)).length = (j₀ : ℕ) := by simp [j₀]
      have hg₁ : rowList id r = (L ++ ([(c, !e), (c, e)] ++ M)) ++ ([(d, !e'), (d, e')] ++ R) :=
        hr.trans (by simp)
      have hf₁ : rowList id (r ∘ gapSkip (l := L.length + M.length + R.length + 2) i) =
          L ++ ([(c, !e), (c, e)] ++ (M ++ ([] ++ R))) :=
        (rowList_gapSkip_of_eq hg₁ rfl).trans (by simp)
      have hg₀ : rowList id (r ∘ gapSkip (l := L.length + M.length + R.length + 2) j) =
          (L ++ ([] ++ M)) ++ ([(d, !e'), (d, e')] ++ R) :=
        (rowList_gapSkip_of_eq hr hj).trans (by simp)
      exact Represents.eq
        (((represents_cup_at hequiv c e hf₁ hj₀).move h₁ h₂).comp
          ((represents_cup_at hequiv d e' hg₁ (j := i) rfl).move _ _))
        (((represents_cup_at hequiv d e' hg₀ (j := i₀) rfl).move _ _).comp
          ((represents_cup_at hequiv c e hr hj).move h₃ h₄))
        (hM.cup_cup r i j i₀ j₀ (by show R.length + 2 ≤ M.length + R.length + 2; omega) rfl rfl
          _ _ _ _)
    | cap d e' =>
      obtain ⟨r, hr⟩ := exists_row (L ++ ([(c, !e), (c, e)] ++ (M ++ ([(d, !e'), (d, e')] ++ R))))
        (n := L.length + M.length + R.length + 4) (by simp; omega)
      let i : Fin (L.length + M.length + R.length + 3) := ⟨M.length + R.length + 2, by omega⟩
      let j : Fin (L.length + M.length + R.length + 3) := ⟨R.length, by omega⟩
      let i₀ : Fin (L.length + M.length + R.length + 1) := ⟨M.length + R.length, by omega⟩
      let j₀ : Fin (L.length + M.length + R.length + 1) := ⟨R.length, by omega⟩
      have hi : (M ++ ([(d, !e'), (d, e')] ++ R)).length = i := by simp [i]; omega
      have hi₀ : (M ++ ([] ++ R)).length = (i₀ : ℕ) := by simp [i₀]
      have hg₁ : rowList id r = (L ++ ([(c, !e), (c, e)] ++ M)) ++ ([(d, !e'), (d, e')] ++ R) :=
        hr.trans (by simp)
      have hg₀ : rowList id (r ∘ gapSkip (l := L.length + M.length + R.length + 2) i) =
          (L ++ ([] ++ M)) ++ ([(d, !e'), (d, e')] ++ R) :=
        (rowList_gapSkip_of_eq hr hi).trans (by simp)
      have hc' : rowList id (r ∘ gapSkip (l := L.length + M.length + R.length + 2) j) =
          L ++ ([(c, !e), (c, e)] ++ (M ++ ([] ++ R))) :=
        (rowList_gapSkip_of_eq hg₁ rfl).trans (by simp)
      have he : (r ∘ gapSkip (l := L.length + M.length + R.length + 2) j) ∘ gapSkip i₀ =
          (r ∘ gapSkip (l := L.length + M.length + R.length + 2) i) ∘ gapSkip j₀ :=
        eq_of_rowList_eq ((rowList_gapSkip_of_eq hc' hi₀).trans
          ((by simp : _ = (L ++ ([] ++ M)) ++ ([] ++ R)).trans
            (rowList_gapSkip_of_eq hg₀ rfl).symm))
      exact Represents.eq
        (((represents_cup_at hequiv c e hr hi).move h₁ h₂).comp
          ((represents_cap_at hequiv d e' hg₁ (j := j) rfl).move _ _))
        (((represents_cap_at hequiv d e' hg₀ (j := j₀) rfl).move _ _).comp
          (((represents_cup_at hequiv c e hc' hi₀).move h₃ h₄).castRows he rfl))
        (hM.cup_cap r i j i₀ j₀ (Or.inr
          ⟨by show R.length + 2 ≤ M.length + R.length + 2; omega, rfl, rfl⟩) _ _ _ _ he)
  | cap c e =>
    cases hg with
    | crossing x y =>
      obtain ⟨r, hr⟩ := exists_row (L ++ ([(c, !e), (c, e)] ++ (M ++ ([x, y] ++ R))))
        (n := L.length + M.length + R.length + 2 + 2) (by simp; omega)
      let jc : Fin (L.length + M.length + R.length + 2 + 1) :=
        ⟨M.length + R.length + 2, by omega⟩
      let i : Fin (L.length + M.length + R.length + 2 + 2 - 1) := ⟨R.length, by omega⟩
      let i' : Fin (L.length + M.length + R.length + 2 - 1) := ⟨R.length, by omega⟩
      have hj : (M ++ ([x, y] ++ R)).length = jc := by simp [jc]; omega
      have hj' : (M ++ ([y, x] ++ R)).length = jc := by simp [jc]; omega
      have hg₀ : rowList id r = (L ++ ([(c, !e), (c, e)] ++ M)) ++ ([x, y] ++ R) :=
        hr.trans (by simp)
      have hg₁ : rowList id (r ∘ gapSkip jc) = (L ++ ([] ++ M)) ++ ([x, y] ++ R) :=
        (rowList_gapSkip_of_eq hr hj).trans (by simp)
      have hc' : rowList id (r ∘ ⇑(crossingPerm i)⁻¹) =
          L ++ ([(c, !e), (c, e)] ++ (M ++ ([y, x] ++ R))) :=
        (rowList_swap_of_eq hg₀ rfl).trans (by simp)
      exact Represents.eq
        (((represents_cap_at hequiv c e hr hj).move h₁ h₂).comp
          ((represents_crossing_at hequiv hg₁ (i := i') rfl).move _ _))
        (((represents_crossing_at hequiv hg₀ (i := i) rfl).move _ _).comp
          ((represents_cap_at hequiv c e hc' hj').move h₃ h₄))
        (hM.crossing_cap r jc i i' (Or.inl
          ⟨by show R.length + 2 ≤ M.length + R.length + 2; omega, rfl⟩) _ _)
    | cup d e' =>
      obtain ⟨r, hr⟩ := exists_row (L ++ ([(c, !e), (c, e)] ++ (M ++ ([(d, !e'), (d, e')] ++ R))))
        (n := L.length + M.length + R.length + 4) (by simp; omega)
      let j : Fin (L.length + M.length + R.length + 3) := ⟨M.length + R.length + 2, by omega⟩
      let i : Fin (L.length + M.length + R.length + 3) := ⟨R.length, by omega⟩
      let j₀ : Fin (L.length + M.length + R.length + 1) := ⟨M.length + R.length, by omega⟩
      let i₀ : Fin (L.length + M.length + R.length + 1) := ⟨R.length, by omega⟩
      have hj : (M ++ ([(d, !e'), (d, e')] ++ R)).length = j := by simp [j]; omega
      have hj₀ : (M ++ ([] ++ R)).length = (j₀ : ℕ) := by simp [j₀]
      have hg₁ : rowList id r = (L ++ ([(c, !e), (c, e)] ++ M)) ++ ([(d, !e'), (d, e')] ++ R) :=
        hr.trans (by simp)
      have hc' : rowList id (r ∘ gapSkip (l := L.length + M.length + R.length + 2) i) =
          L ++ ([(c, !e), (c, e)] ++ (M ++ ([] ++ R))) :=
        (rowList_gapSkip_of_eq hg₁ rfl).trans (by simp)
      have hg₀ : rowList id (r ∘ gapSkip (l := L.length + M.length + R.length + 2) j) =
          (L ++ ([] ++ M)) ++ ([(d, !e'), (d, e')] ++ R) :=
        (rowList_gapSkip_of_eq hr hj).trans (by simp)
      have he : (r ∘ gapSkip (l := L.length + M.length + R.length + 2) j) ∘ gapSkip i₀ =
          (r ∘ gapSkip (l := L.length + M.length + R.length + 2) i) ∘ gapSkip j₀ :=
        eq_of_rowList_eq ((rowList_gapSkip_of_eq hg₀ rfl).trans
          ((by simp : _ = L ++ ([] ++ (M ++ ([] ++ R)))).trans
            (rowList_gapSkip_of_eq hc' hj₀).symm))
      exact Represents.eq
        (((represents_cap_at hequiv c e hc' hj₀).move h₁ h₂).comp
          (((represents_cup_at hequiv d e' hg₀ (j := i₀) rfl).move _ _).castRows he rfl))
        (((represents_cup_at hequiv d e' hg₁ (j := i) rfl).move _ _).comp
          ((represents_cap_at hequiv c e hr hj).move h₃ h₄))
        (hM.cup_cap r i j i₀ j₀ (Or.inl
          ⟨by show R.length + 2 ≤ M.length + R.length + 2; omega, rfl, rfl⟩) _ _ _ _ he).symm
    | cap d e' =>
      obtain ⟨r, hr⟩ := exists_row (L ++ ([(c, !e), (c, e)] ++ (M ++ ([(d, !e'), (d, e')] ++ R))))
        (n := L.length + M.length + R.length + 4) (by simp; omega)
      let i : Fin (L.length + M.length + R.length + 3) := ⟨R.length, by omega⟩
      let j : Fin (L.length + M.length + R.length + 3) := ⟨M.length + R.length + 2, by omega⟩
      let i₀ : Fin (L.length + M.length + R.length + 1) := ⟨R.length, by omega⟩
      let j₀ : Fin (L.length + M.length + R.length + 1) := ⟨M.length + R.length, by omega⟩
      have hj : (M ++ ([(d, !e'), (d, e')] ++ R)).length = j := by simp [j]; omega
      have hj₀ : (M ++ ([] ++ R)).length = (j₀ : ℕ) := by simp [j₀]
      have hg₀ : rowList id r = (L ++ ([(c, !e), (c, e)] ++ M)) ++ ([(d, !e'), (d, e')] ++ R) :=
        hr.trans (by simp)
      have hg₁ : rowList id (r ∘ gapSkip (l := L.length + M.length + R.length + 2) j) =
          (L ++ ([] ++ M)) ++ ([(d, !e'), (d, e')] ++ R) :=
        (rowList_gapSkip_of_eq hr hj).trans (by simp)
      have hf₁ : rowList id (r ∘ gapSkip (l := L.length + M.length + R.length + 2) i) =
          L ++ ([(c, !e), (c, e)] ++ (M ++ ([] ++ R))) :=
        (rowList_gapSkip_of_eq hg₀ rfl).trans (by simp)
      exact Represents.eq
        (((represents_cap_at hequiv c e hr hj).move h₁ h₂).comp
          ((represents_cap_at hequiv d e' hg₁ (j := i₀) rfl).move _ _))
        (((represents_cap_at hequiv d e' hg₀ (j := i) rfl).move _ _).comp
          ((represents_cap_at hequiv c e hf₁ hj₀).move h₃ h₄))
        (hM.cap_cap r i j i₀ j₀ (by show R.length + 2 ≤ M.length + R.length + 2; omega) rfl rfl
          _ _ _ _)

/-- **The moves give the local moves of slices.** -/
theorem hasLocalMoves_functorSlices (hM : HasDiagramMoves C Q w D) :
    (functorSlices hfun hequiv).HasLocalMoves where
  exchange := isExchangeable_functorSlices hM
  braid a b d := by
    refine Fam.ext fun L R => ?_
    obtain ⟨r, hr⟩ := exists_row ((L ++ [a]) ++ ([b, d] ++ R))
      (n := L.length + R.length + 3) (by simp; omega)
    let i : Fin (L.length + R.length + 3 - 1) := ⟨R.length, by omega⟩
    let j : Fin (L.length + R.length + 3 - 1) := ⟨R.length + 1, by omega⟩
    have h₁ : rowList id (r ∘ ⇑(crossingPerm i)⁻¹) = L ++ ([a, d] ++ ([b] ++ R)) :=
      (rowList_swap_of_eq hr rfl).trans (by simp)
    have h₂ : rowList id ((r ∘ ⇑(crossingPerm i)⁻¹) ∘ ⇑(crossingPerm j)⁻¹) =
        (L ++ [d]) ++ ([a, b] ++ R) :=
      (rowList_swap_of_eq h₁ (by simp [j])).trans (by simp)
    have g₀ : rowList id r = L ++ ([a, b] ++ ([d] ++ R)) := hr.trans (by simp)
    have g₁ : rowList id (r ∘ ⇑(crossingPerm j)⁻¹) = (L ++ [b]) ++ ([a, d] ++ R) :=
      (rowList_swap_of_eq g₀ (by simp [j])).trans (by simp)
    have g₂ : rowList id ((r ∘ ⇑(crossingPerm j)⁻¹) ∘ ⇑(crossingPerm i)⁻¹) =
        L ++ ([b, d] ++ ([a] ++ R)) :=
      (rowList_swap_of_eq g₁ rfl).trans (by simp)
    exact member_eq_of_represents
      ((represents_crossing_at hequiv hr (i := i) rfl).whiskerLeft.famComp
        ((represents_crossing_at hequiv h₁ (i := j) (by simp [j])).whiskerRight.famComp
          (represents_crossing_at hequiv h₂ (i := i) rfl).whiskerLeft))
      ((represents_crossing_at hequiv g₀ (i := j) (by simp [j])).whiskerRight.famComp
        ((represents_crossing_at hequiv g₁ (i := i) rfl).whiskerLeft.famComp
          (represents_crossing_at hequiv g₂ (i := j) (by simp [j])).whiskerRight))
      (hM.braid r i j rfl)
  slide_cup_left a c e := by
    refine Fam.ext fun L R => ?_
    obtain ⟨r, hr⟩ := exists_row ((L ++ [a]) ++ ([(c, !e), (c, e)] ++ R))
      (n := L.length + R.length + 1 + 2) (by simp; omega)
    let j : Fin (L.length + R.length + 1 + 1) := ⟨R.length, by omega⟩
    let j' : Fin (L.length + R.length + 1 + 1) := ⟨R.length + 1, by omega⟩
    let i₁ : Fin (L.length + R.length + 1 + 2 - 1) := ⟨R.length + 1, by omega⟩
    let i₂ : Fin (L.length + R.length + 1 + 2 - 1) := ⟨R.length, by omega⟩
    have h₁ : rowList id r = L ++ ([a, (c, !e)] ++ ([(c, e)] ++ R)) := hr.trans (by simp)
    have h₂ : rowList id (r ∘ ⇑(crossingPerm i₁)⁻¹) = (L ++ [(c, !e)]) ++ ([a, (c, e)] ++ R) :=
      (rowList_swap_of_eq h₁ (by simp [i₁])).trans (by simp)
    have h₃ : rowList id ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) =
        L ++ ([(c, !e), (c, e)] ++ ([a] ++ R)) :=
      (rowList_swap_of_eq h₂ rfl).trans (by simp)
    exact member_eq_of_represents
      ((represents_cup_at hequiv c e hr (j := j) rfl).whiskerLeft.famComp
        ((represents_crossing_at hequiv h₁ (i := i₁) (by simp [i₁])).whiskerRight.famComp
          (represents_crossing_at hequiv h₂ (i := i₂) rfl).whiskerLeft))
      (represents_cup_at hequiv c e h₃ (j := j') (by simp [j'])).whiskerRight
      (hM.slide_cup_left r j j' i₁ i₂ rfl rfl rfl _ _)
  slide_cup_right a c e := by
    refine Fam.ext fun L R => ?_
    obtain ⟨r, hr⟩ := exists_row (L ++ ([(c, !e), (c, e)] ++ ([a] ++ R)))
      (n := L.length + R.length + 1 + 2) (by simp; omega)
    let j : Fin (L.length + R.length + 1 + 1) := ⟨R.length + 1, by omega⟩
    let j' : Fin (L.length + R.length + 1 + 1) := ⟨R.length, by omega⟩
    let i₁ : Fin (L.length + R.length + 1 + 2 - 1) := ⟨R.length, by omega⟩
    let i₂ : Fin (L.length + R.length + 1 + 2 - 1) := ⟨R.length + 1, by omega⟩
    have h₁ : rowList id r = (L ++ [(c, !e)]) ++ ([(c, e), a] ++ R) := hr.trans (by simp)
    have h₂ : rowList id (r ∘ ⇑(crossingPerm i₁)⁻¹) = L ++ ([(c, !e), a] ++ ([(c, e)] ++ R)) :=
      (rowList_swap_of_eq h₁ rfl).trans (by simp)
    have h₃ : rowList id ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) =
        (L ++ [a]) ++ ([(c, !e), (c, e)] ++ R) :=
      (rowList_swap_of_eq h₂ (by simp [i₂])).trans (by simp)
    have hj : ([a] ++ R).length = j := by simp [j]
    have hi₂ : ([(c, e)] ++ R).length = i₂ := by simp [i₂]
    exact member_eq_of_represents
      ((represents_cup_at hequiv c e hr (j := j) hj).whiskerRight.famComp
        ((represents_crossing_at hequiv h₁ (i := i₁) rfl).whiskerLeft.famComp
          (represents_crossing_at hequiv h₂ (i := i₂) hi₂).whiskerRight))
      (represents_cup_at hequiv c e h₃ (j := j') rfl).whiskerLeft
      (hM.slide_cup_right r j j' i₁ i₂ rfl rfl rfl _ _)
  slide_cap_left a c e := by
    refine Fam.ext fun L R => ?_
    obtain ⟨r, hr⟩ := exists_row ((L ++ [a]) ++ ([(c, !e), (c, e)] ++ R))
      (n := L.length + R.length + 1 + 2) (by simp; omega)
    let j : Fin (L.length + R.length + 1 + 1) := ⟨R.length, by omega⟩
    let j' : Fin (L.length + R.length + 1 + 1) := ⟨R.length + 1, by omega⟩
    let i₁ : Fin (L.length + R.length + 1 + 2 - 1) := ⟨R.length + 1, by omega⟩
    let i₂ : Fin (L.length + R.length + 1 + 2 - 1) := ⟨R.length, by omega⟩
    have h₁ : rowList id r = L ++ ([a, (c, !e)] ++ ([(c, e)] ++ R)) := hr.trans (by simp)
    have h₂ : rowList id (r ∘ ⇑(crossingPerm i₁)⁻¹) = (L ++ [(c, !e)]) ++ ([a, (c, e)] ++ R) :=
      (rowList_swap_of_eq h₁ (by simp [i₁])).trans (by simp)
    have h₃ : rowList id ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) =
        L ++ ([(c, !e), (c, e)] ++ ([a] ++ R)) :=
      (rowList_swap_of_eq h₂ rfl).trans (by simp)
    exact member_eq_of_represents
      ((represents_crossing_at hequiv h₁ (i := i₁) (by simp [i₁])).whiskerRight.famComp
        ((represents_crossing_at hequiv h₂ (i := i₂) rfl).whiskerLeft.famComp
          (represents_cap_at hequiv c e h₃ (j := j') (by simp [j'])).whiskerRight))
      (represents_cap_at hequiv c e hr (j := j) rfl).whiskerLeft
      (hM.slide_cap_left r j j' i₁ i₂ rfl rfl rfl _ _)
  slide_cap_right a c e := by
    refine Fam.ext fun L R => ?_
    obtain ⟨r, hr⟩ := exists_row (L ++ ([(c, !e), (c, e)] ++ ([a] ++ R)))
      (n := L.length + R.length + 1 + 2) (by simp; omega)
    let j : Fin (L.length + R.length + 1 + 1) := ⟨R.length + 1, by omega⟩
    let j' : Fin (L.length + R.length + 1 + 1) := ⟨R.length, by omega⟩
    let i₁ : Fin (L.length + R.length + 1 + 2 - 1) := ⟨R.length, by omega⟩
    let i₂ : Fin (L.length + R.length + 1 + 2 - 1) := ⟨R.length + 1, by omega⟩
    have h₁ : rowList id r = (L ++ [(c, !e)]) ++ ([(c, e), a] ++ R) := hr.trans (by simp)
    have h₂ : rowList id (r ∘ ⇑(crossingPerm i₁)⁻¹) = L ++ ([(c, !e), a] ++ ([(c, e)] ++ R)) :=
      (rowList_swap_of_eq h₁ rfl).trans (by simp)
    have h₃ : rowList id ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) =
        (L ++ [a]) ++ ([(c, !e), (c, e)] ++ R) :=
      (rowList_swap_of_eq h₂ (by simp [i₂])).trans (by simp)
    exact member_eq_of_represents
      ((represents_crossing_at hequiv h₁ (i := i₁) rfl).whiskerLeft.famComp
        ((represents_crossing_at hequiv h₂ (i := i₂) (by simp [i₂])).whiskerRight.famComp
          (represents_cap_at hequiv c e h₃ (j := j') rfl).whiskerLeft))
      (represents_cap_at hequiv c e hr (j := j) (by simp [j])).whiskerRight
      (hM.slide_cap_right r j j' i₁ i₂ rfl rfl rfl _ _)
  zigzag_up c := by
    refine Fam.ext fun L R => ?_
    obtain ⟨r, hr⟩ := exists_row (L ++ ([(c, !false), (c, false)] ++ ([(c, true)] ++ R)))
      (n := L.length + R.length + 1 + 2) (by simp; omega)
    let j : Fin (L.length + R.length + 1 + 1) := ⟨R.length + 1, by omega⟩
    let j' : Fin (L.length + R.length + 1 + 1) := ⟨R.length, by omega⟩
    have h₁ : rowList id r = (L ++ [(c, true)]) ++ ([(c, !true), (c, true)] ++ R) :=
      hr.trans (by simp)
    have hj : ([(c, true)] ++ R).length = j := by simp [j]
    exact member_eq_of_represents
      ((represents_cup_at hequiv c false hr hj).whiskerRight.famComp
        (represents_cap_at hequiv c true h₁ (j := j') rfl).whiskerLeft)
      (represents_cast (L := L) (R := R) (X := [(c, true)]) hequiv rfl
        ((rowList_gapSkip_of_eq hr hj).trans (by simp))
        ((rowList_gapSkip_of_eq hr hj).trans (by simp)))
      (hM.zigzag r j j' (Or.inl rfl) (by rw [(arc_of_rowList_eq hr hj).1]) _ _)
  zigzag_down c := by
    refine Fam.ext fun L R => ?_
    obtain ⟨r, hr⟩ := exists_row ((L ++ [(c, false)]) ++ ([(c, !false), (c, false)] ++ R))
      (n := L.length + R.length + 1 + 2) (by simp; omega)
    let j : Fin (L.length + R.length + 1 + 1) := ⟨R.length, by omega⟩
    let j' : Fin (L.length + R.length + 1 + 1) := ⟨R.length + 1, by omega⟩
    have h₁ : rowList id r = L ++ ([(c, !true), (c, true)] ++ ([(c, false)] ++ R)) :=
      hr.trans (by simp)
    have hj : ([(c, false)] ++ R).length = j' := by simp [j']
    exact member_eq_of_represents
      ((represents_cup_at hequiv c false hr (j := j) rfl).whiskerLeft.famComp
        (represents_cap_at hequiv c true h₁ hj).whiskerRight)
      (represents_cast (L := L) (R := R) (X := [(c, false)]) hequiv rfl
        ((rowList_gapSkip_of_eq hr (j := j) rfl).trans (by simp))
        ((rowList_gapSkip_of_eq hr (j := j) rfl).trans (by simp)))
      (hM.zigzag r j j' (Or.inr rfl) (by rw [(arc_of_rowList_eq hr (j := j) rfl).1]) _ _)
  curl_curlInv c := by
    refine Fam.ext fun L R => ?_
    obtain ⟨r, hr⟩ := exists_row ((L ++ [(c, true)]) ++ ([(c, !false), (c, false)] ++ R))
      (n := L.length + R.length + 1 + 2) (by simp; omega)
    obtain ⟨q, hq⟩ := exists_row ((L ++ [(c, false)]) ++ ([(c, true), (c, true)] ++ R))
      (n := L.length + R.length + 1 + 2) (by simp; omega)
    let j : Fin (L.length + R.length + 1 + 1) := ⟨R.length, by omega⟩
    let j' : Fin (L.length + R.length + 1 + 1) := ⟨R.length + 1, by omega⟩
    let i : Fin (L.length + R.length + 1 + 2 - 1) := ⟨R.length + 1, by omega⟩
    let i' : Fin (L.length + R.length + 1 + 2 - 1) := ⟨R.length, by omega⟩
    have h₁ : rowList id r = L ++ ([(c, true), (c, true)] ++ ([(c, false)] ++ R)) :=
      hr.trans (by simp)
    have h₂ : rowList id (r ∘ ⇑(crossingPerm i)⁻¹) =
        (L ++ [(c, true)]) ++ ([(c, !false), (c, false)] ++ R) :=
      (rowList_swap_of_eq h₁ (by simp [i])).trans (by simp)
    have q₁ : rowList id (q ∘ ⇑(crossingPerm i')⁻¹) =
        L ++ ([(c, !true), (c, true)] ++ ([(c, true)] ++ R)) :=
      (rowList_swap_of_eq hq rfl).trans (by simp)
    have q₂ : rowList id q = L ++ ([(c, !true), (c, true)] ++ ([(c, true)] ++ R)) :=
      hq.trans (by simp)
    have hj' : ([(c, true)] ++ R).length = j' := by simp [j']
    have he : q ∘ ⇑(crossingPerm i')⁻¹ ∘ gapSkip j' = r ∘ ⇑(crossingPerm i)⁻¹ ∘ gapSkip j :=
      eq_of_rowList_eq ((rowList_gapSkip_of_eq q₁ hj').trans
        ((by simp : _ = (L ++ [(c, true)]) ++ ([] ++ R)).trans
          (rowList_gapSkip_of_eq h₂ (j := j) rfl).symm))
    have hcurl := (represents_cup_at (hfun := hfun) hequiv c false hr
        (j := j) rfl).whiskerLeft.famComp
      ((represents_crossing_at hequiv h₁ (i := i) (by simp [i])).whiskerRight.famComp
        (represents_cap_at hequiv c false h₂ (j := j) rfl).whiskerLeft)
    have hinv := (represents_cup_at (hfun := hfun) hequiv c true q₁ hj').whiskerRight.famComp
      ((represents_crossingInv_at hequiv hq (i := i') rfl).whiskerLeft.famComp
        (represents_cap_at hequiv c true q₂ hj').whiskerRight)
    exact member_eq_of_represents (hcurl.famComp (hinv.castRows he rfl))
      (represents_cast (L := L) (R := R) (X := [(c, true)]) hequiv rfl
        ((rowList_gapSkip_of_eq hr (j := j) rfl).trans (by simp))
        ((rowList_gapSkip_of_eq hr (j := j) rfl).trans (by simp)))
      (hM.curl_curlInv r q i i' j j' rfl rfl rfl (by rw [(arc_of_rowList_eq hr (j := j) rfl).1])
        (by rw [(arc_of_rowList_eq q₂ hj').1]) _ _ _ _ he)
  curlInv_curl c := by
    refine Fam.ext fun L R => ?_
    obtain ⟨r, hr⟩ := exists_row ((L ++ [(c, true)]) ++ ([(c, !false), (c, false)] ++ R))
      (n := L.length + R.length + 1 + 2) (by simp; omega)
    obtain ⟨q, hq⟩ := exists_row ((L ++ [(c, false)]) ++ ([(c, true), (c, true)] ++ R))
      (n := L.length + R.length + 1 + 2) (by simp; omega)
    let j : Fin (L.length + R.length + 1 + 1) := ⟨R.length, by omega⟩
    let j' : Fin (L.length + R.length + 1 + 1) := ⟨R.length + 1, by omega⟩
    let i : Fin (L.length + R.length + 1 + 2 - 1) := ⟨R.length + 1, by omega⟩
    let i' : Fin (L.length + R.length + 1 + 2 - 1) := ⟨R.length, by omega⟩
    have h₁ : rowList id r = L ++ ([(c, true), (c, true)] ++ ([(c, false)] ++ R)) :=
      hr.trans (by simp)
    have h₂ : rowList id (r ∘ ⇑(crossingPerm i)⁻¹) =
        (L ++ [(c, true)]) ++ ([(c, !false), (c, false)] ++ R) :=
      (rowList_swap_of_eq h₁ (by simp [i])).trans (by simp)
    have q₁ : rowList id (q ∘ ⇑(crossingPerm i')⁻¹) =
        L ++ ([(c, !true), (c, true)] ++ ([(c, true)] ++ R)) :=
      (rowList_swap_of_eq hq rfl).trans (by simp)
    have q₂ : rowList id q = L ++ ([(c, !true), (c, true)] ++ ([(c, true)] ++ R)) :=
      hq.trans (by simp)
    have hj' : ([(c, true)] ++ R).length = j' := by simp [j']
    have he : r ∘ gapSkip j = q ∘ gapSkip j' :=
      eq_of_rowList_eq ((rowList_gapSkip_of_eq hr (j := j) rfl).trans
        ((by simp : _ = L ++ ([] ++ ([(c, true)] ++ R))).trans
          (rowList_gapSkip_of_eq q₂ hj').symm))
    have hcurl := (represents_cup_at (hfun := hfun) hequiv c false hr
        (j := j) rfl).whiskerLeft.famComp
      ((represents_crossing_at hequiv h₁ (i := i) (by simp [i])).whiskerRight.famComp
        (represents_cap_at hequiv c false h₂ (j := j) rfl).whiskerLeft)
    have hinv := (represents_cup_at (hfun := hfun) hequiv c true q₁ hj').whiskerRight.famComp
      ((represents_crossingInv_at hequiv hq (i := i') rfl).whiskerLeft.famComp
        (represents_cap_at hequiv c true q₂ hj').whiskerRight)
    exact member_eq_of_represents (hinv.famComp (hcurl.castRows he rfl))
      (represents_cast (L := L) (R := R) (X := [(c, true)]) hequiv rfl
        ((rowList_gapSkip_of_eq q₁ hj').trans (by simp))
        ((rowList_gapSkip_of_eq q₁ hj').trans (by simp)))
      (hM.curlInv_curl r q i i' j j' rfl rfl rfl (by rw [(arc_of_rowList_eq hr (j := j) rfl).1])
        (by rw [(arc_of_rowList_eq q₂ hj').1]) _ _ _ _ he)
  cupRev_eq c := by
    refine Fam.ext fun L R => ?_
    obtain ⟨r, hr⟩ := exists_row (L ++ ([(c, !true), (c, true)] ++ R))
      (n := L.length + R.length + 2) (by simp; omega)
    obtain ⟨q, hq⟩ := exists_row
      ((L ++ [(c, false)] ++ [(c, false)]) ++ ([(c, true), (c, true)] ++ R))
      (n := L.length + R.length + 4) (by simp; omega)
    let j : Fin (L.length + R.length + 1) := ⟨R.length, by omega⟩
    let i : Fin (L.length + R.length + 2 - 1) := ⟨R.length, by omega⟩
    let j' : Fin (L.length + R.length + 3) := ⟨R.length + 1, by omega⟩
    let i' : Fin (L.length + R.length + 4 - 1) := ⟨R.length, by omega⟩
    have h₀ : rowList id r = L ++ ([(c, false), (c, true)] ++ R) := hr
    have h₁ : rowList id (r ∘ ⇑(crossingPerm i)⁻¹) =
        L ++ ([(c, !false), (c, false)] ++ R) :=
      (rowList_swap_of_eq h₀ rfl).trans (by simp)
    have q₁ : rowList id (q ∘ ⇑(crossingPerm i')⁻¹) =
        (L ++ [(c, false)]) ++ ([(c, !true), (c, true)] ++ ([(c, true)] ++ R)) :=
      (rowList_swap_of_eq hq rfl).trans (by simp)
    have q₂ : rowList id q =
        (L ++ [(c, false)]) ++ ([(c, !true), (c, true)] ++ ([(c, true)] ++ R)) :=
      hq.trans (by simp)
    have hj' : ([(c, true)] ++ R).length = j' := by simp [j']
    have he : q ∘ ⇑(crossingPerm i')⁻¹ ∘ gapSkip (l := L.length + R.length + 2) j' = r :=
      eq_of_rowList_eq ((rowList_gapSkip_of_eq q₁ hj').trans ((by simp : _ =
        L ++ ([(c, false), (c, true)] ++ R)).trans h₀.symm))
    exact member_eq_of_represents (represents_cup_at hequiv c true hr (j := j) rfl)
      (((represents_cup_at hequiv c false h₁ (j := j) rfl).famComp
        ((represents_crossingInv_at hequiv h₀ (i := i) rfl).famComp
          (((represents_cup_at hequiv c true q₁ hj').whiskerRight.famComp
            ((represents_crossingInv_at hequiv hq (i := i') rfl).whiskerLeft.famComp
              (represents_cap_at hequiv c true q₂ hj').whiskerRight)).whiskerLeft.castRows
                he rfl))))
      (hM.cupRev_eq r j i q i' j' rfl rfl rfl (by rw [(arc_of_rowList_eq hr (j := j) rfl).1])
        (by rw [(arc_of_rowList_eq q₂ hj').1]) (arc_of_rowList_eq hr (j := j) rfl).2
        (arc_of_rowList_eq h₁ (j := j) rfl).2 (arc_of_rowList_eq q₁ hj').2
        (arc_of_rowList_eq q₂ hj').2 he)
  cupRev_eq' c := by
    refine Fam.ext fun L R => ?_
    obtain ⟨r, hr⟩ := exists_row (L ++ ([(c, !true), (c, true)] ++ R))
      (n := L.length + R.length + 2) (by simp; omega)
    obtain ⟨q, hq⟩ := exists_row
      ((L ++ [(c, false)] ++ [(c, true)]) ++ ([(c, !false), (c, false)] ++ R))
      (n := L.length + R.length + 4) (by simp; omega)
    let j : Fin (L.length + R.length + 1) := ⟨R.length, by omega⟩
    let i : Fin (L.length + R.length + 2 - 1) := ⟨R.length, by omega⟩
    let j' : Fin (L.length + R.length + 3) := ⟨R.length, by omega⟩
    let i' : Fin (L.length + R.length + 4 - 1) := ⟨R.length + 1, by omega⟩
    have h₁ : rowList id (r ∘ ⇑(crossingPerm i)⁻¹) =
        L ++ ([(c, !false), (c, false)] ++ R) :=
      (rowList_swap_of_eq hr rfl).trans (by simp)
    have h₁' : rowList id (r ∘ ⇑(crossingPerm i)⁻¹) = L ++ ([(c, true), (c, false)] ++ R) := h₁
    have q₁ : rowList id q =
        (L ++ [(c, false)]) ++ ([(c, true), (c, true)] ++ ([(c, false)] ++ R)) :=
      hq.trans (by simp)
    have q₂ : rowList id (q ∘ ⇑(crossingPerm i')⁻¹) =
        (L ++ [(c, false)] ++ [(c, true)]) ++ ([(c, !false), (c, false)] ++ R) :=
      (rowList_swap_of_eq q₁ (by simp [i'])).trans (by simp)
    have he : q ∘ gapSkip (l := L.length + R.length + 2) j' =
        (r ∘ ⇑(crossingPerm i)⁻¹) ∘ ⇑(crossingPerm i)⁻¹ :=
      eq_of_rowList_eq ((rowList_gapSkip_of_eq hq (j := j') rfl).trans ((by simp : _ =
        L ++ ([(c, false), (c, true)] ++ R)).trans (rowList_swap_of_eq h₁' (i := i) rfl).symm))
    have hi' : ([(c, false)] ++ R).length = i' := by simp [i']
    exact member_eq_of_represents (represents_cup_at hequiv c true hr (j := j) rfl)
      ((represents_cup_at hequiv c false h₁ (j := j) rfl).famComp
        ((represents_crossing_at hequiv h₁' (i := i) rfl).famComp
          (((represents_cup_at hequiv c false hq (j := j') rfl).whiskerLeft.famComp
            ((represents_crossing_at hequiv q₁ (i := i') hi').whiskerRight.famComp
              (represents_cap_at hequiv c false q₂ (j := j') rfl).whiskerLeft)).whiskerLeft.castRows
                he rfl)))
      (hM.cupRev_eq' r j i q i' j' rfl rfl rfl (by rw [(arc_of_rowList_eq hr (j := j) rfl).1])
        (by rw [(arc_of_rowList_eq hq (j := j') rfl).1]) (arc_of_rowList_eq hr (j := j) rfl).2
        (arc_of_rowList_eq h₁ (j := j) rfl).2 (arc_of_rowList_eq hq (j := j') rfl).2
        (arc_of_rowList_eq q₂ (j := j') rfl).2 he)
  capRev_eq c := by
    refine Fam.ext fun L R => ?_
    obtain ⟨r, hr⟩ := exists_row (L ++ ([(c, !false), (c, false)] ++ R))
      (n := L.length + R.length + 2) (by simp; omega)
    obtain ⟨q, hq⟩ := exists_row
      ((L ++ [(c, true)]) ++ ([(c, !false), (c, false)] ++ ([(c, false)] ++ R)))
      (n := L.length + R.length + 4) (by simp; omega)
    let j : Fin (L.length + R.length + 1) := ⟨R.length, by omega⟩
    let i : Fin (L.length + R.length + 2 - 1) := ⟨R.length, by omega⟩
    let j' : Fin (L.length + R.length + 3) := ⟨R.length + 1, by omega⟩
    let i' : Fin (L.length + R.length + 4 - 1) := ⟨R.length + 2, by omega⟩
    have h₁ : rowList id (r ∘ ⇑(crossingPerm i)⁻¹) = L ++ ([(c, !true), (c, true)] ++ R) :=
      (rowList_swap_of_eq hr rfl).trans (by simp)
    have h₀ : rowList id r = L ++ ([(c, true), (c, false)] ++ R) := hr
    have hj' : ([(c, false)] ++ R).length = j' := by simp [j']
    have q₁ : rowList id q =
        L ++ ([(c, true), (c, true)] ++ ([(c, false)] ++ ([(c, false)] ++ R))) :=
      hq.trans (by simp)
    have q₂ : rowList id (q ∘ ⇑(crossingPerm i')⁻¹) =
        (L ++ [(c, true)]) ++ ([(c, !false), (c, false)] ++ ([(c, false)] ++ R)) :=
      (rowList_swap_of_eq q₁ (by simp [i'])).trans (by simp)
    have he : r = q ∘ ⇑(crossingPerm i')⁻¹ ∘ gapSkip (l := L.length + R.length + 2) j' :=
      eq_of_rowList_eq (h₀.trans ((by simp :
        _ = (L ++ [(c, true)]) ++ ([] ++ ([(c, false)] ++ R))).trans
          (rowList_gapSkip_of_eq q₂ hj').symm))
    exact member_eq_of_represents (represents_cap_at hequiv c false hr (j := j) rfl)
      (((represents_cup_at hequiv c false hq hj').whiskerLeft.famComp
          ((represents_crossing_at hequiv q₁ (i := i') (by simp [i'])).whiskerRight.famComp
            (represents_cap_at hequiv c false q₂ hj').whiskerLeft)).whiskerRight.famComp
        (((represents_crossing_at hequiv h₀ (i := i) rfl).famComp
          (represents_cap_at hequiv c true h₁ (j := j) rfl)).castRows he rfl))
      (hM.capRev_eq r j i q i' j' rfl rfl rfl (by rw [(arc_of_rowList_eq hr (j := j) rfl).1])
        (by rw [(arc_of_rowList_eq hq hj').1]) _ _ _ _ he)
  capRev_eq' c := by
    refine Fam.ext fun L R => ?_
    obtain ⟨r, hr⟩ := exists_row (L ++ ([(c, !true), (c, true)] ++ R))
      (n := L.length + R.length + 2) (by simp; omega)
    obtain ⟨q, hq⟩ := exists_row
      ((L ++ [(c, false)]) ++ ([(c, true), (c, true)] ++ ([(c, false)] ++ R)))
      (n := L.length + R.length + 4) (by simp; omega)
    let j : Fin (L.length + R.length + 1) := ⟨R.length, by omega⟩
    let i : Fin (L.length + R.length + 2 - 1) := ⟨R.length, by omega⟩
    let j' : Fin (L.length + R.length + 3) := ⟨R.length + 2, by omega⟩
    let i' : Fin (L.length + R.length + 4 - 1) := ⟨R.length + 1, by omega⟩
    have h₀ : rowList id r = L ++ ([(c, false), (c, true)] ++ R) := hr
    have h₁ : rowList id (r ∘ ⇑(crossingPerm i)⁻¹) = L ++ ([(c, !false), (c, false)] ++ R) :=
      (rowList_swap_of_eq h₀ rfl).trans (by simp)
    have hj' : ([(c, true)] ++ ([(c, false)] ++ R)).length = j' := by simp [j']
    have hi' : ([(c, false)] ++ R).length = i' := by simp [i']
    have q₁ : rowList id (q ∘ ⇑(crossingPerm i')⁻¹) =
        L ++ ([(c, !true), (c, true)] ++ ([(c, true)] ++ ([(c, false)] ++ R))) :=
      (rowList_swap_of_eq hq hi').trans (by simp)
    have q₂ : rowList id q =
        L ++ ([(c, !true), (c, true)] ++ ([(c, true)] ++ ([(c, false)] ++ R))) :=
      hq.trans (by simp)
    have he : r ∘ ⇑(crossingPerm i)⁻¹ = q ∘ gapSkip (l := L.length + R.length + 2) j' :=
      eq_of_rowList_eq (h₁.trans ((by simp :
        _ = L ++ ([] ++ ([(c, true)] ++ ([(c, false)] ++ R)))).trans
          (rowList_gapSkip_of_eq q₂ hj').symm))
    exact member_eq_of_represents (represents_cap_at hequiv c false h₁ (j := j) rfl)
      (((represents_cup_at hequiv c true q₁ hj').whiskerRight.famComp
          ((represents_crossingInv_at hequiv hq hi').whiskerLeft.famComp
            (represents_cap_at hequiv c true q₂ hj').whiskerRight)).whiskerRight.famComp
        (((represents_crossingInv_at hequiv h₀ (i := i) rfl).famComp
          (represents_cap_at hequiv c true hr (j := j) rfl)).castRows he rfl))
      (hM.capRev_eq' r j i q i' j' rfl rfl rfl (by rw [(arc_of_rowList_eq hr (j := j) rfl).1])
        (by rw [(arc_of_rowList_eq q₂ hj').1]) _ _ _ _ he)

/-- **The moves give invariance under isotopy.** -/
theorem hasIsotopyInvariance_of_moves (hfun : HasDiagramFunctors C k Q w D)
    (hequiv : HasCrossingEquivalences C k Q w D) (hM : HasDiagramMoves C Q w D) :
    HasIsotopyInvariance C k Q w D :=
  hasIsotopyInvariance_of_localMoves hfun hequiv (hasLocalMoves_functorSlices hM)

end FloerLinks.Webster
