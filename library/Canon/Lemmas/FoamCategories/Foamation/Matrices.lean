/-
Matrices of diagrams and of foams between sums with one summand.
-/
import Canon.FoamCategories.Foamation
import Canon.Lemmas.FoamCategories.Foam.TwoCategory
import Canon.Lemmas.FoamCategories.Foamation.OneSum
import Canon.Lemmas.FoamCategories.PresentedFunctor.CellTranslate

/-!
# Matrices of diagrams and of foams with one entry

Rules for `FoamCat.foamMatrix` between the sums `FoamCat.webSum` and for `FoamCat.glMatrix`
between the sums `FoamCat.glWord`.

* `FoamCat.foamMatrix_one`, `FoamCat.foamMatrix_comp`, `FoamCat.foamMatrix_smul_add`.
* `FoamCat.foamMatrix_one_comp_whiskerRight`, `FoamCat.foamMatrix_one_comp_whiskerLeft`.
* The same rules for `FoamCat.glMatrix`.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n m : ℕ}

namespace FoamTwoCategory

variable {v : Bool} {a b c : FoamTwoCategory k n v}

/-- The foam `1` from a web to the composite of two webs with its word moves a foam on the right
part past it. -/
theorem foam_one_comp_whiskerRight {x y : a ⟶ c} {f g : a ⟶ b} {e : b ⟶ c} {ρ : FoamCell k}
    (hx : word x = word e ++ word f) (hy : word y = word e ++ word g)
    (hρ : ρ ∈ cellsBetween f g) :
    foam x (f ≫ e) 1 ≫ foam f g ρ ▷ e =
      foam x y (PresentedBicategory.whisk k (word e) [] ρ) ≫ foam y (g ≫ e) 1 := by
  have h₁ : (1 : FoamCell k) ∈ cellsBetween x (f ≫ e) := one_mem_cells_of_eq _ hx
  have h₂ : (1 : FoamCell k) ∈ cellsBetween y (g ≫ e) := one_mem_cells_of_eq _ hy
  have hw := whisk_left_mem_cells (word e) hρ
  have h₃ : PresentedBicategory.whisk k (word e) [] ρ ∈ cellsBetween (f ≫ e) (g ≫ e) := hw
  have h₄ : PresentedBicategory.whisk k (word e) [] ρ ∈ cellsBetween x y := by
    rw [cellsBetween, hx, hy]
    exact hw
  rw [foam_whiskerRight e hρ, foam_comp h₁ h₃, foam_comp h₄ h₂, one_mul, mul_one]

/-- The foam `1` from a web to the composite of two webs with its word moves a foam on the left
part past it. -/
theorem foam_one_comp_whiskerLeft {x y : a ⟶ c} {e : a ⟶ b} {f g : b ⟶ c} {ρ : FoamCell k}
    (hx : word x = word f ++ word e) (hy : word y = word g ++ word e)
    (hρ : ρ ∈ cellsBetween f g) :
    foam x (e ≫ f) 1 ≫ e ◁ foam f g ρ =
      foam x y (PresentedBicategory.whisk k [] (word e) ρ) ≫ foam y (e ≫ g) 1 := by
  by_cases he : wordAct (webAct n) (word e) (eraseObject (label a)) = eraseObject (label b)
  · have h₁ : (1 : FoamCell k) ∈ cellsBetween x (e ≫ f) := one_mem_cells_of_eq _ hx
    have h₂ : (1 : FoamCell k) ∈ cellsBetween y (e ≫ g) := one_mem_cells_of_eq _ hy
    have hw := whisk_right_mem_cells (word e) he hρ
    have h₃ : PresentedBicategory.whisk k [] (word e) ρ ∈ cellsBetween (e ≫ f) (e ≫ g) := hw
    have h₄ : PresentedBicategory.whisk k [] (word e) ρ ∈ cellsBetween x y := by
      rw [cellsBetween, hx, hy]
      exact hw
    rw [whiskerLeft_foam e hρ, foam_comp h₁ h₃, foam_comp h₄ h₂, one_mul, mul_one]
  · refine (isZero_of_wordAct ?_).eq_of_src _ _
    rw [hx, wordAct_append, (wordAct_word e).resolve_left he]
    exact (isZeroRegion_none k n v).wordAct_eq _

end FoamTwoCategory

section Presented

variable {X : Type*} {L : Type*} {G : Type*} {act : L → X → X} {reg : G → X}
  {dom cod : G → List L} {R : X → List L → List L → Set (PreCell k L G)}
  {a b c : PresentedBicategory k act reg dom cod R}

/-- The diagram `1` from a word to the composite of two words moves a diagram on the right part
past it. -/
theorem cell_one_comp_whiskerRight {x y : a ⟶ c} {f g : a ⟶ b} {e : b ⟶ c}
    (hx : x.1 = e.1 ++ f.1) (hy : y.1 = e.1 ++ g.1) {γ : PreCell k L G}
    (hγ : γ ∈ cells k act reg dom cod a.as f.1 g.1)
    (h : whisk k e.1 [] γ ∈ cells k act reg dom cod a.as x.1 y.1) :
    cell x (f ≫ e) 1 (one_mem_cells_of_eq _ hx) ≫ cell f g γ hγ ▷ e =
      cell x y (whisk k e.1 [] γ) h ≫ cell y (g ≫ e) 1 (one_mem_cells_of_eq _ hy) := by
  rw [cell_whiskerRight, cell_comp_cell, cell_comp_cell]
  exact cell_congr ((one_mul _).trans (mul_one _).symm)

/-- The diagram `1` from a word to the composite of two words moves a diagram on the left part
past it. -/
theorem cell_one_comp_whiskerLeft {x y : a ⟶ c} {e : a ⟶ b} {f g : b ⟶ c}
    (hx : x.1 = f.1 ++ e.1) (hy : y.1 = g.1 ++ e.1) {γ : PreCell k L G}
    (hγ : γ ∈ cells k act reg dom cod b.as f.1 g.1)
    (h : whisk k [] e.1 γ ∈ cells k act reg dom cod a.as x.1 y.1) :
    cell x (e ≫ f) 1 (one_mem_cells_of_eq _ hx) ≫ e ◁ cell f g γ hγ =
      cell x y (whisk k [] e.1 γ) h ≫ cell y (e ≫ g) 1 (one_mem_cells_of_eq _ hy) := by
  rw [whiskerLeft_cell, cell_comp_cell, cell_comp_cell]
  exact cell_congr ((one_mul _).trans (mul_one _).symm)

end Presented

section Foams

variable {a b c : NFoam k n}

/-- The condition for a web to be a 1-morphism between two non-zero objects. -/
abbrev LeadsTo (a b : NFoam k n) (w : List WebStep) : Prop :=
  wordAct (webAct n) w (eraseObject (FoamTwoCategory.label (underObj a))) =
      eraseObject (FoamTwoCategory.label (underObj b)) ∧
    eraseObject (FoamTwoCategory.label (underObj b)) ≠ none

/-- The sum of a web between non-zero objects. -/
theorem webSum_of_leadsTo {w : List WebStep} (t : ℤ) (h : LeadsTo a b w) :
    webSum a b w t = Shifted.oneSum (Shifted.Hom.mk (FoamTwoCategory.web w h.1) t) := by
  classical exact dif_pos h

/-- The sum of a word of vertices that does not lead from the one object to the other. -/
theorem webSum_of_not_leadsTo {w : List WebStep} (t : ℤ) (h : ¬ LeadsTo a b w) :
    webSum a b w t = ⟨PEmpty, PEmpty.elim⟩ := by
  classical exact dif_neg h

/-- The summands of the sum of a web exist only when it leads from the one object to the
other. -/
theorem leadsTo_of_index {w : List WebStep} {t : ℤ} (p : (webSum a b w t).ι) :
    LeadsTo a b w := by
  by_contra h
  rw [webSum_of_not_leadsTo t h] at p
  exact p.elim

variable {F G H : a ⟶ b} {ρ σ : FoamCell k}

/-- An entry of a matrix of foams. -/
theorem foamMatrix_apply (p : F.ι) (q : G.ι)
    (hd : ρ ∈ PreCell.homogeneousPart k FoamGen.degree ((F.X p).2 - (G.X q).2)) :
    (foamMatrix ρ F G p q).1 = FoamTwoCategory.foam (F.X p).1 (G.X q).1 ρ := by
  classical rw [foamMatrix, dif_pos (NFoamDiagrams.foam_mem_deg hd)]

/-- An entry of a matrix of foams between sums with one summand. -/
theorem foamMatrix_oneSum_apply {f g : underObj a ⟶ underObj b} {s s' : ℤ}
    (hd : ρ ∈ PreCell.homogeneousPart k FoamGen.degree (s - s'))
    (p : (Shifted.oneSum (Shifted.Hom.mk f s) : a ⟶ b).ι)
    (q : (Shifted.oneSum (Shifted.Hom.mk g s') : a ⟶ b).ι) :
    (foamMatrix ρ (Shifted.oneSum (Shifted.Hom.mk f s) : a ⟶ b)
        (Shifted.oneSum (Shifted.Hom.mk g s')) p q).1 = FoamTwoCategory.foam f g ρ :=
  foamMatrix_apply p q hd

/-- The entry of the foam `1` from a web to a composite of two webs with the same shift. -/
theorem foamMatrix_one_comp_apply {f : underObj a ⟶ underObj c} {g : underObj a ⟶ underObj b}
    {e : underObj b ⟶ underObj c} {s t : ℤ}
    (p : (Shifted.oneSum (Shifted.Hom.mk f (s + t)) : a ⟶ c).ι) (q : PUnit × PUnit) :
    (foamMatrix 1 (Shifted.oneSum (Shifted.Hom.mk f (s + t)) : a ⟶ c)
        ((Shifted.oneSum (Shifted.Hom.mk g s) : a ⟶ b) ≫ Shifted.oneSum (Shifted.Hom.mk e t))
        p q).1 = FoamTwoCategory.foam f (g ≫ e) 1 :=
  foamMatrix_apply (F := (Shifted.oneSum (Shifted.Hom.mk f (s + t)) : a ⟶ c))
    (G := (Shifted.oneSum (Shifted.Hom.mk g s) : a ⟶ b) ≫ Shifted.oneSum (Shifted.Hom.mk e t))
    p q ((sub_self (s + t)).symm ▸ one_mem_homogeneousPart :
      (1 : FoamCell k) ∈ PreCell.homogeneousPart k FoamGen.degree (s + t - (s + t)))

/-- The foam `1` between sums of webs of the same shift. -/
theorem one_mem_homogeneousPart_sub (s : ℤ) :
    (1 : FoamCell k) ∈ PreCell.homogeneousPart k FoamGen.degree (s - s) :=
  (sub_self s).symm ▸ one_mem_homogeneousPart

/-- Matrices with the same entries are equal. -/
theorem matrix_ext_of_index {η θ : F ⟶ G} (h : ∀ p q, (η p q).1 = (θ p q).1) : η = θ :=
  Mat_.hom_ext _ _ fun p q => Subtype.ext (h p q)

/-- Between sums with one summand, matrices of foams are linear in the foam. -/
theorem foamMatrix_oneSum_smul_add (r : k) {f g : underObj a ⟶ underObj b} {s s' : ℤ}
    (hρ : ρ ∈ FoamTwoCategory.cellsBetween f g)
    (hρd : ρ ∈ PreCell.homogeneousPart k FoamGen.degree (s - s'))
    (hσ : σ ∈ FoamTwoCategory.cellsBetween f g)
    (hσd : σ ∈ PreCell.homogeneousPart k FoamGen.degree (s - s'))
    (p : (Shifted.oneSum (Shifted.Hom.mk f s) : a ⟶ b).ι)
    (q : (Shifted.oneSum (Shifted.Hom.mk g s') : a ⟶ b).ι) :
    (foamMatrix (r • ρ + σ) (Shifted.oneSum (Shifted.Hom.mk f s) : a ⟶ b)
        (Shifted.oneSum (Shifted.Hom.mk g s')) p q).1 =
      r • (foamMatrix ρ (Shifted.oneSum (Shifted.Hom.mk f s) : a ⟶ b)
          (Shifted.oneSum (Shifted.Hom.mk g s')) p q).1 +
        (foamMatrix σ (Shifted.oneSum (Shifted.Hom.mk f s) : a ⟶ b)
          (Shifted.oneSum (Shifted.Hom.mk g s')) p q).1 := by
  rw [foamMatrix_oneSum_apply hρd p q, foamMatrix_oneSum_apply hσd p q,
    foamMatrix_oneSum_apply (Submodule.add_mem _ (Submodule.smul_mem _ r hρd) hσd) p q]
  exact (FoamTwoCategory.foam_add (f := f) (g := g) (Submodule.smul_mem _ r hρ) hσ).trans
    (congrArg (· + FoamTwoCategory.foam f g σ) (FoamTwoCategory.foam_smul (f := f) (g := g) r hρ))

variable {w w' w'' : List WebStep} {s s' s'' : ℤ}

/-- The foam `1` is the identity of the sum of a web. -/
theorem foamMatrix_one (a b : NFoam k n) (w : List WebStep) (t : ℤ) :
    foamMatrix 1 (webSum a b w t) (webSum a b w t) = 𝟙 (webSum a b w t) := by
  by_cases h : LeadsTo a b w
  · rw [webSum_of_leadsTo t h]
    refine matrix_ext_of_index fun p q => ?_
    cases p
    cases q
    rw [foamMatrix_oneSum_apply (one_mem_homogeneousPart_sub _)]
    rw [oneSum_id_apply]
    exact FoamTwoCategory.foam_one _
  · exact matrix_ext_of_index fun p => absurd (leadsTo_of_index p) h

/-- Between webs to different targets there is only the zero combination of foams. -/
theorem eq_zero_of_leadsTo_of_not (hρ : ρ ∈ cells k (webAct n) FoamGen.reg FoamGen.dom
      FoamGen.cod (eraseObject (underObj a)) w w')
    (h : LeadsTo a b w ∧ ¬ LeadsTo a b w' ∨ ¬ LeadsTo a b w ∧ LeadsTo a b w') : ρ = 0 := by
  refine eq_zero_of_mem_cells_of_wordAct_ne hρ fun e => ?_
  rcases h with ⟨⟨h₁, h₀⟩, h₂⟩ | ⟨h₁, ⟨h₂, h₀⟩⟩
  · exact h₂ ⟨e ▸ h₁, h₀⟩
  · exact h₁ ⟨e.trans h₂, h₀⟩

/-- Matrices of foams compose by products. -/
theorem foamMatrix_comp
    (hρ : ρ ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (eraseObject (underObj a))
      w w')
    (hρd : ρ ∈ PreCell.homogeneousPart k FoamGen.degree (s - s'))
    (hσ : σ ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (eraseObject (underObj a))
      w' w'')
    (hσd : σ ∈ PreCell.homogeneousPart k FoamGen.degree (s' - s'')) :
    foamMatrix ρ (webSum a b w s) (webSum a b w' s') ≫
        foamMatrix σ (webSum a b w' s') (webSum a b w'' s'') =
      foamMatrix (ρ * σ) (webSum a b w s) (webSum a b w'' s'') := by
  have hd : ρ * σ ∈ PreCell.homogeneousPart k FoamGen.degree (s - s'') :=
    by
    rw [← sub_add_sub_cancel s s' s'']
    exact mul_mem_homogeneousPart hρd hσd
  refine Mat_.hom_ext _ _ fun p q => ?_
  have h := leadsTo_of_index p
  have h'' := leadsTo_of_index q
  revert p q
  rw [webSum_of_leadsTo s h, webSum_of_leadsTo s'' h'']
  intro p q
  cases p
  cases q
  by_cases h' : LeadsTo a b w'
  · rw [webSum_of_leadsTo s' h']
    refine Subtype.ext ?_
    rw [comp_apply_oneSum, foamMatrix_oneSum_apply hρd, foamMatrix_oneSum_apply hσd,
      foamMatrix_oneSum_apply hd]
    exact FoamTwoCategory.foam_comp hρ hσ
  · rw [webSum_of_not_leadsTo s' h']
    refine Subtype.ext ((comp_apply_of_isEmpty (G := ⟨PEmpty, PEmpty.elim⟩) _ _ _ _).trans
      (Eq.symm ((foamMatrix_oneSum_apply hd _ _).trans ?_)))
    rw [eq_zero_of_leadsTo_of_not hρ (Or.inl ⟨h, h'⟩), zero_mul]
    exact FoamTwoCategory.foam_zero _ _

/-- Matrices of foams are linear in the foam, entry by entry. -/
theorem foamMatrix_smul_add (r : k)
    (hρ : ρ ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (eraseObject (underObj a))
      w w')
    (hρd : ρ ∈ PreCell.homogeneousPart k FoamGen.degree (s - s'))
    (hσ : σ ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (eraseObject (underObj a))
      w w')
    (hσd : σ ∈ PreCell.homogeneousPart k FoamGen.degree (s - s'))
    (p : (webSum a b w s).ι) (q : (webSum a b w' s').ι) :
    (foamMatrix (r • ρ + σ) (webSum a b w s) (webSum a b w' s') p q).1 =
      r • (foamMatrix ρ (webSum a b w s) (webSum a b w' s') p q).1 +
        (foamMatrix σ (webSum a b w s) (webSum a b w' s') p q).1 := by
  have h := leadsTo_of_index p
  have h' := leadsTo_of_index q
  revert p q
  rw [webSum_of_leadsTo s h, webSum_of_leadsTo s' h']
  intro p q
  exact foamMatrix_oneSum_smul_add r (f := FoamTwoCategory.web w h.1)
    (g := FoamTwoCategory.web w' h'.1) hρ hρd hσ hσd p q

/-- The foam `1` from a web to the composite of its two parts moves a foam on the right part
past it. -/
theorem foamMatrix_one_comp_whiskerRight {v : List WebStep} {t : ℤ}
    (hρ : ρ ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (eraseObject (underObj a))
      w w')
    (hρd : ρ ∈ PreCell.homogeneousPart k FoamGen.degree (s - s')) :
    foamMatrix 1 (webSum a c (v ++ w) (s + t)) (webSum a b w s ≫ webSum b c v t) ≫
        foamMatrix ρ (webSum a b w s) (webSum a b w' s') ▷ webSum b c v t =
      foamMatrix (whisk k v [] ρ) (webSum a c (v ++ w) (s + t))
          (webSum a c (v ++ w') (s' + t)) ≫
        foamMatrix 1 (webSum a c (v ++ w') (s' + t)) (webSum a b w' s' ≫ webSum b c v t) := by
  have hd : whisk k v [] ρ ∈ PreCell.homogeneousPart k FoamGen.degree (s + t - (s' + t)) :=
    by
    rw [show s + t - (s' + t) = s - s' by ring]
    exact whisk_mem_homogeneousPart _ _ hρd
  refine Mat_.hom_ext _ _ fun p q => ?_
  have hx := leadsTo_of_index p
  have hw' := leadsTo_of_index q.1
  have hv := leadsTo_of_index q.2
  have hy : LeadsTo a c (v ++ w') := ⟨wordAct_append_of_eq hw'.1 hv.1, hv.2⟩
  revert p q
  rw [webSum_of_leadsTo (s + t) hx, webSum_of_leadsTo (s' + t) hy, webSum_of_leadsTo s' hw',
    webSum_of_leadsTo t hv]
  intro p q
  obtain ⟨⟨⟩, ⟨⟩⟩ := q
  cases p
  have hρ' : whisk k v [] ρ ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod
      (eraseObject (underObj a)) (v ++ w) (v ++ w') := whisk_left_mem_cells v hρ
  refine Subtype.ext ?_
  rw [comp_apply_oneSum, foamMatrix_oneSum_apply hd, foamMatrix_one_comp_apply]
  by_cases hw : LeadsTo a b w
  · rw [webSum_of_leadsTo s hw, comp_apply_oneSum_comp, whiskerRight_apply_oneSum,
      foamMatrix_oneSum_apply hρd, foamMatrix_one_comp_apply]
    exact FoamTwoCategory.foam_one_comp_whiskerRight (x := FoamTwoCategory.web (v ++ w) hx.1)
      (y := FoamTwoCategory.web (v ++ w') hy.1) (f := FoamTwoCategory.web w hw.1)
      (g := FoamTwoCategory.web w' hw'.1) (e := FoamTwoCategory.web v hv.1) rfl rfl hρ
  · have : IsEmpty (webSum a b w s ≫ Shifted.oneSum
        (Shifted.Hom.mk (FoamTwoCategory.web v hv.1) t)).ι := by
      rw [webSum_of_not_leadsTo s hw]
      exact inferInstanceAs (IsEmpty (PEmpty × PUnit))
    rw [comp_apply_of_isEmpty, eq_zero_of_leadsTo_of_not hρ (Or.inr ⟨hw, hw'⟩), map_zero,
      FoamTwoCategory.foam_zero, Limits.zero_comp]

/-- The foam `1` from a web to the composite of its two parts moves a foam on the left part
past it. -/
theorem foamMatrix_one_comp_whiskerLeft {v v' : List WebStep} {t t' : ℤ}
    (hρ : ρ ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (eraseObject (underObj b))
      v v')
    (hρd : ρ ∈ PreCell.homogeneousPart k FoamGen.degree (t - t')) :
    foamMatrix 1 (webSum a c (v ++ w) (s + t)) (webSum a b w s ≫ webSum b c v t) ≫
        webSum a b w s ◁ foamMatrix ρ (webSum b c v t) (webSum b c v' t') =
      foamMatrix (whisk k [] w ρ) (webSum a c (v ++ w) (s + t))
          (webSum a c (v' ++ w) (s + t')) ≫
        foamMatrix 1 (webSum a c (v' ++ w) (s + t')) (webSum a b w s ≫ webSum b c v' t') := by
  have hd : whisk k [] w ρ ∈ PreCell.homogeneousPart k FoamGen.degree (s + t - (s + t')) := by
    rw [show s + t - (s + t') = t - t' by ring]
    exact whisk_mem_homogeneousPart _ _ hρd
  refine Mat_.hom_ext _ _ fun p q => ?_
  have hx := leadsTo_of_index p
  have hw := leadsTo_of_index q.1
  have hv' := leadsTo_of_index q.2
  have hy : LeadsTo a c (v' ++ w) := ⟨wordAct_append_of_eq hw.1 hv'.1, hv'.2⟩
  revert p q
  rw [webSum_of_leadsTo (s + t) hx, webSum_of_leadsTo (s + t') hy, webSum_of_leadsTo s hw,
    webSum_of_leadsTo t' hv']
  intro p q
  obtain ⟨⟨⟩, ⟨⟩⟩ := q
  cases p
  refine Subtype.ext ?_
  rw [comp_apply_oneSum, foamMatrix_oneSum_apply hd, foamMatrix_one_comp_apply]
  by_cases hv : LeadsTo b c v
  · rw [webSum_of_leadsTo t hv, comp_apply_oneSum_comp, whiskerLeft_apply_oneSum,
      foamMatrix_oneSum_apply hρd, foamMatrix_one_comp_apply]
    exact FoamTwoCategory.foam_one_comp_whiskerLeft (x := FoamTwoCategory.web (v ++ w) hx.1)
      (y := FoamTwoCategory.web (v' ++ w) hy.1) (e := FoamTwoCategory.web w hw.1)
      (f := FoamTwoCategory.web v hv.1) (g := FoamTwoCategory.web v' hv'.1) rfl rfl hρ
  · have : IsEmpty ((Shifted.oneSum (Shifted.Hom.mk (FoamTwoCategory.web w hw.1) s) : a ⟶ b) ≫
        webSum b c v t).ι := by
      rw [webSum_of_not_leadsTo t hv]
      exact inferInstanceAs (IsEmpty (PUnit × PEmpty))
    rw [comp_apply_of_isEmpty, eq_zero_of_leadsTo_of_not hρ (Or.inr ⟨hv, hv'⟩), map_zero,
      FoamTwoCategory.foam_zero, Limits.zero_comp]

end Foams

section Diagrams

/-- The 2-morphism of the categorified quantum group of a combination of diagrams. -/
abbrev GlCell (k : Type u) [CommRing k] (m : ℕ) : Type u :=
  PreCell k (Letter (Fin (m - 1)))
    (Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ)))

/-- The combinations of diagrams between two words seen from a weight. -/
abbrev glCells (k : Type u) [CommRing k] {m : ℕ} (lam : Fin m → ℤ)
    (x y : List (Letter (Fin (m - 1)))) : Submodule k (GlCell k m) :=
  cells k (act (glRoot m)) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y

/-- The degree of a generating diagram. -/
abbrev glDegree (m : ℕ) :
    Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ)) → ℤ :=
  Gen.deg (QuantumGroup.glCartan m) (QuantumGroup.ReductiveDatum.gl m).coroot
    (leftDeg (QuantumGroup.glCartan m) (QuantumGroup.ReductiveDatum.gl m).coroot)

/-- The 1-morphism of a word in `E_i` and `F_i` in the 2-category of all diagrams. -/
abbrev glHom (k : Type u) [CommRing k] {m : ℕ} (x : List (Letter (Fin (m - 1))))
    (lam mu : Fin m → ℤ) (hx : wordAct (act (glRoot m)) x lam = mu) :
    (FormalSums.as (C := Shifted (CategorifiedGl.Diagrams k m)) (glWeight k lam)).as ⟶
      (FormalSums.as (C := Shifted (CategorifiedGl.Diagrams k m)) (glWeight k mu)).as :=
  homMk x hx

/-- On combinations of diagrams between two words the diagram of a homogeneous combination is
its class, of the same degree. -/
theorem glDiagram_spec {a b : CategorifiedGl.Diagrams k m} {f g : a ⟶ b} {γ : GlCell k m} {d : ℤ}
    (hγ : γ ∈ glCells k a.as f.1 g.1) (hd : γ ∈ PreCell.homogeneousPart k (glDegree m) d) :
    glDiagram f g γ = cell f g γ hγ ∧ glDiagram f g γ ∈ Grading.deg f g d := by
  have h : glDiagram f g γ = cell f g γ hγ := dif_pos hγ
  exact ⟨h, h ▸ Hom₂.mk_mem_degree hγ hd⟩

/-- An entry of a matrix of diagrams between sums with one summand. -/
theorem glMatrix_oneSum_apply {a b : FormalSums (Shifted (CategorifiedGl.Diagrams k m))}
    {f g : a.as.as ⟶ b.as.as}
    {γ : GlCell k m} {s s' : ℤ} (hγ : γ ∈ glCells k a.as.as.as f.1 g.1)
    (hd : γ ∈ PreCell.homogeneousPart k (glDegree m) (s - s'))
    (p : (Shifted.oneSum (Shifted.Hom.mk f s) : a ⟶ b).ι)
    (q : (Shifted.oneSum (Shifted.Hom.mk g s') : a ⟶ b).ι) :
    (glMatrix γ (Shifted.oneSum (Shifted.Hom.mk f s) : a ⟶ b)
        (Shifted.oneSum (Shifted.Hom.mk g s')) p q).1 = cell f g γ hγ :=
  (congrArg Subtype.val (dif_pos (glDiagram_spec (f := f) (g := g) hγ hd).2)).trans
    (glDiagram_spec (f := f) (g := g) hγ hd).1

/-- The entry of the diagram `1` from a word to a composite of two words with its word. -/
theorem glMatrix_oneSum_one_comp_apply {a b c : FormalSums (Shifted (CategorifiedGl.Diagrams k m))}
    {f : a.as.as ⟶ c.as.as}
    {g : a.as.as ⟶ b.as.as} {e : b.as.as ⟶ c.as.as} {s t : ℤ} (h : f.1 = e.1 ++ g.1)
    (p : (Shifted.oneSum (Shifted.Hom.mk f (s + t)) : a ⟶ c).ι) (q : PUnit × PUnit) :
    (glMatrix 1 (Shifted.oneSum (Shifted.Hom.mk f (s + t)) : a ⟶ c)
        ((Shifted.oneSum (Shifted.Hom.mk g s) : a ⟶ b) ≫ Shifted.oneSum (Shifted.Hom.mk e t))
        p q).1 = cell f (g ≫ e) 1 (one_mem_cells_of_eq _ h) :=
  have h₁ : (1 : GlCell k m) ∈ PreCell.homogeneousPart k (glDegree m) (s + t - (s + t)) :=
    (sub_self (s + t)).symm ▸ one_mem_homogeneousPart
  (congrArg Subtype.val (dif_pos
    (glDiagram_spec (f := f) (g := g ≫ e) (one_mem_cells_of_eq _ h) h₁).2)).trans
    (glDiagram_spec (f := f) (g := g ≫ e) (one_mem_cells_of_eq _ h) h₁).1

/-- Moving a diagram on the right part past the diagram `1`, between sums with one summand. -/
theorem glMatrix_oneSum_whiskerRight {a b c : FormalSums (Shifted (CategorifiedGl.Diagrams k m))}
    {x y : a.as.as ⟶ c.as.as} {f g : a.as.as ⟶ b.as.as} {e : b.as.as ⟶ c.as.as}
    {γ : GlCell k m} {s s' t : ℤ} (hx : x.1 = e.1 ++ f.1) (hy : y.1 = e.1 ++ g.1)
    (hγ : γ ∈ glCells k a.as.as.as f.1 g.1)
    (hγd : γ ∈ PreCell.homogeneousPart k (glDegree m) (s - s'))
    (hc : whisk k e.1 [] γ ∈ glCells k a.as.as.as x.1 y.1)
    (hd : whisk k e.1 [] γ ∈ PreCell.homogeneousPart k (glDegree m) (s + t - (s' + t))) :
    glMatrix 1 (Shifted.oneSum (Shifted.Hom.mk x (s + t)) : a ⟶ c)
          ((Shifted.oneSum (Shifted.Hom.mk f s) : a ⟶ b) ≫ Shifted.oneSum (Shifted.Hom.mk e t)) ≫
        glMatrix γ (Shifted.oneSum (Shifted.Hom.mk f s) : a ⟶ b)
          (Shifted.oneSum (Shifted.Hom.mk g s')) ▷ Shifted.oneSum (Shifted.Hom.mk e t) =
      glMatrix (whisk k e.1 [] γ) (Shifted.oneSum (Shifted.Hom.mk x (s + t)) : a ⟶ c)
          (Shifted.oneSum (Shifted.Hom.mk y (s' + t))) ≫
        glMatrix 1 (Shifted.oneSum (Shifted.Hom.mk y (s' + t)) : a ⟶ c)
          ((Shifted.oneSum (Shifted.Hom.mk g s') : a ⟶ b) ≫
            Shifted.oneSum (Shifted.Hom.mk e t)) := by
  refine Mat_.hom_ext _ _ fun p q => Subtype.ext ?_
  simp only [comp_apply_oneSum_comp, comp_apply_oneSum, whiskerRight_apply_oneSum,
    glMatrix_oneSum_apply hγ hγd, glMatrix_oneSum_apply hc hd,
    glMatrix_oneSum_one_comp_apply hx, glMatrix_oneSum_one_comp_apply hy]
  exact cell_one_comp_whiskerRight hx hy hγ hc

/-- Moving a diagram on the left part past the diagram `1`, between sums with one summand. -/
theorem glMatrix_oneSum_whiskerLeft {a b c : FormalSums (Shifted (CategorifiedGl.Diagrams k m))}
    {x y : a.as.as ⟶ c.as.as} {e : a.as.as ⟶ b.as.as} {f g : b.as.as ⟶ c.as.as}
    {γ : GlCell k m} {s t t' : ℤ} (hx : x.1 = f.1 ++ e.1) (hy : y.1 = g.1 ++ e.1)
    (hγ : γ ∈ glCells k b.as.as.as f.1 g.1)
    (hγd : γ ∈ PreCell.homogeneousPart k (glDegree m) (t - t'))
    (hc : whisk k [] e.1 γ ∈ glCells k a.as.as.as x.1 y.1)
    (hd : whisk k [] e.1 γ ∈ PreCell.homogeneousPart k (glDegree m) (s + t - (s + t'))) :
    glMatrix 1 (Shifted.oneSum (Shifted.Hom.mk x (s + t)) : a ⟶ c)
          ((Shifted.oneSum (Shifted.Hom.mk e s) : a ⟶ b) ≫ Shifted.oneSum (Shifted.Hom.mk f t)) ≫
        (Shifted.oneSum (Shifted.Hom.mk e s) : a ⟶ b) ◁
          glMatrix γ (Shifted.oneSum (Shifted.Hom.mk f t) : b ⟶ c)
            (Shifted.oneSum (Shifted.Hom.mk g t')) =
      glMatrix (whisk k [] e.1 γ) (Shifted.oneSum (Shifted.Hom.mk x (s + t)) : a ⟶ c)
          (Shifted.oneSum (Shifted.Hom.mk y (s + t'))) ≫
        glMatrix 1 (Shifted.oneSum (Shifted.Hom.mk y (s + t')) : a ⟶ c)
          ((Shifted.oneSum (Shifted.Hom.mk e s) : a ⟶ b) ≫
            Shifted.oneSum (Shifted.Hom.mk g t')) := by
  refine Mat_.hom_ext _ _ fun p q => Subtype.ext ?_
  simp only [comp_apply_oneSum_comp, comp_apply_oneSum, whiskerLeft_apply_oneSum,
    glMatrix_oneSum_apply hγ hγd, glMatrix_oneSum_apply hc hd,
    glMatrix_oneSum_one_comp_apply hx, glMatrix_oneSum_one_comp_apply hy]
  exact cell_one_comp_whiskerLeft hx hy hγ hc

variable {lam mu nu : Fin m → ℤ} {x y z v : List (Letter (Fin (m - 1)))}
  {γ δ : GlCell k m} {s s' s'' t t' : ℤ}
  (hx : wordAct (act (glRoot m)) x lam = mu) (hy : wordAct (act (glRoot m)) y lam = mu)
  (hz : wordAct (act (glRoot m)) z lam = mu)

/-- The entry of a matrix of diagrams between sums with one summand. -/
theorem glMatrix_glWord_apply (hγ : γ ∈ glCells k lam x y)
    (hγd : γ ∈ PreCell.homogeneousPart k (glDegree m) (s - s'))
    (p : (glWord k x lam mu hx s).ι) (q : (glWord k y lam mu hy s').ι) :
    (glMatrix γ (glWord k x lam mu hx s) (glWord k y lam mu hy s') p q).1 =
      cell (glHom k x lam mu hx) (glHom k y lam mu hy) γ hγ := by
  exact glMatrix_oneSum_apply (f := glHom k x lam mu hx) (g := glHom k y lam mu hy) hγ hγd p q

/-- The diagram `1` is the identity. -/
theorem glMatrix_one : glMatrix 1 (glWord k x lam mu hx s) (glWord k x lam mu hx s) =
    𝟙 (glWord k x lam mu hx s) := by
  refine Mat_.hom_ext _ _ fun p q => Subtype.ext ?_
  rw [glMatrix_glWord_apply hx hx (one_mem_cells _ _) ((sub_self s).symm ▸ one_mem_homogeneousPart)]
  exact ((oneSum_id_apply _ p q).trans (id_eq_cell _)).symm

/-- Matrices of diagrams compose by products. -/
theorem glMatrix_comp (hγ : γ ∈ glCells k lam x y)
    (hγd : γ ∈ PreCell.homogeneousPart k (glDegree m) (s - s')) (hδ : δ ∈ glCells k lam y z)
    (hδd : δ ∈ PreCell.homogeneousPart k (glDegree m) (s' - s'')) :
    glMatrix γ (glWord k x lam mu hx s) (glWord k y lam mu hy s') ≫
        glMatrix δ (glWord k y lam mu hy s') (glWord k z lam mu hz s'') =
      glMatrix (γ * δ) (glWord k x lam mu hx s) (glWord k z lam mu hz s'') := by
  have hd : γ * δ ∈ PreCell.homogeneousPart k (glDegree m) (s - s'') := by
    rw [← sub_add_sub_cancel s s' s'']
    exact mul_mem_homogeneousPart hγd hδd
  refine Mat_.hom_ext _ _ fun p q => Subtype.ext ?_
  refine (comp_apply_oneSum _ _ p q).trans ?_
  erw [glMatrix_glWord_apply hx hy hγ hγd, glMatrix_glWord_apply hy hz hδ hδd,
    glMatrix_glWord_apply hx hz (mul_mem_cells hγ hδ) hd]
  exact cell_comp_cell (f := glHom k x lam mu hx) (g := glHom k y lam mu hy)
    (h := glHom k z lam mu hz) hγ hδ

/-- Matrices of diagrams are linear in the diagram, entry by entry. -/
theorem glMatrix_smul_add (r : k) (hγ : γ ∈ glCells k lam x y)
    (hγd : γ ∈ PreCell.homogeneousPart k (glDegree m) (s - s')) (hδ : δ ∈ glCells k lam x y)
    (hδd : δ ∈ PreCell.homogeneousPart k (glDegree m) (s - s'))
    (p : (glWord k x lam mu hx s).ι) (q : (glWord k y lam mu hy s').ι) :
    (glMatrix (r • γ + δ) (glWord k x lam mu hx s) (glWord k y lam mu hy s') p q).1 =
      r • (glMatrix γ (glWord k x lam mu hx s) (glWord k y lam mu hy s') p q).1 +
        (glMatrix δ (glWord k x lam mu hx s) (glWord k y lam mu hy s') p q).1 := by
  have hc : r • γ + δ ∈ glCells k lam x y :=
    Submodule.add_mem _ (Submodule.smul_mem _ r hγ) hδ
  have hd : r • γ + δ ∈ PreCell.homogeneousPart k (glDegree m) (s - s') :=
    Submodule.add_mem _ (Submodule.smul_mem _ r hγd) hδd
  erw [glMatrix_glWord_apply hx hy hc hd, glMatrix_glWord_apply hx hy hγ hγd,
    glMatrix_glWord_apply hx hy hδ hδd]
  refine (cell_add (f := glHom k x lam mu hx) (g := glHom k y lam mu hy)
    (Submodule.smul_mem _ r hγ) hδ).trans ?_
  erw [cell_smul]
  rfl

/-- The diagram `1` from a word to the composite of its two parts moves a diagram on the right
part past it. -/
theorem glMatrix_one_comp_whiskerRight (hv : wordAct (act (glRoot m)) v mu = nu)
    (hγ : γ ∈ glCells k lam x y)
    (hγd : γ ∈ PreCell.homogeneousPart k (glDegree m) (s - s')) :
    glMatrix 1 (glWord k (v ++ x) lam nu (wordAct_append_of_eq hx hv) (s + t))
          (glWord k x lam mu hx s ≫ glWord k v mu nu hv t) ≫
        glMatrix γ (glWord k x lam mu hx s) (glWord k y lam mu hy s') ▷ glWord k v mu nu hv t =
      glMatrix (whisk k v [] γ) (glWord k (v ++ x) lam nu (wordAct_append_of_eq hx hv) (s + t))
          (glWord k (v ++ y) lam nu (wordAct_append_of_eq hy hv) (s' + t)) ≫
        glMatrix 1 (glWord k (v ++ y) lam nu (wordAct_append_of_eq hy hv) (s' + t))
          (glWord k y lam mu hy s' ≫ glWord k v mu nu hv t) := by
  have hd : whisk k v [] γ ∈ PreCell.homogeneousPart k (glDegree m) (s + t - (s' + t)) := by
    rw [show s + t - (s' + t) = s - s' by ring]
    exact whisk_mem_homogeneousPart _ _ hγd
  have hc : whisk k v [] γ ∈ glCells k lam (v ++ x) (v ++ y) := whisk_left_mem_cells v hγ
  exact glMatrix_oneSum_whiskerRight (x := glHom k (v ++ x) lam nu (wordAct_append_of_eq hx hv))
    (y := glHom k (v ++ y) lam nu (wordAct_append_of_eq hy hv)) (f := glHom k x lam mu hx)
    (g := glHom k y lam mu hy) (e := glHom k v mu nu hv) rfl rfl hγ hγd hc hd

/-- The diagram `1` from a word to the composite of its two parts moves a diagram on the left
part past it. -/
theorem glMatrix_one_comp_whiskerLeft (hv : wordAct (act (glRoot m)) v nu = lam)
    (hγ : γ ∈ glCells k lam x y)
    (hγd : γ ∈ PreCell.homogeneousPart k (glDegree m) (t - t')) :
    glMatrix 1 (glWord k (x ++ v) nu mu (wordAct_append_of_eq hv hx) (s + t))
          (glWord k v nu lam hv s ≫ glWord k x lam mu hx t) ≫
        glWord k v nu lam hv s ◁ glMatrix γ (glWord k x lam mu hx t) (glWord k y lam mu hy t') =
      glMatrix (whisk k [] v γ) (glWord k (x ++ v) nu mu (wordAct_append_of_eq hv hx) (s + t))
          (glWord k (y ++ v) nu mu (wordAct_append_of_eq hv hy) (s + t')) ≫
        glMatrix 1 (glWord k (y ++ v) nu mu (wordAct_append_of_eq hv hy) (s + t'))
          (glWord k v nu lam hv s ≫ glWord k y lam mu hy t') := by
  have hd : whisk k [] v γ ∈ PreCell.homogeneousPart k (glDegree m) (s + t - (s + t')) := by
    rw [show s + t - (s + t') = t - t' by ring]
    exact whisk_mem_homogeneousPart _ _ hγd
  have hc : whisk k [] v γ ∈ glCells k nu (x ++ v) (y ++ v) := whisk_right_mem_cells v hv hγ
  exact glMatrix_oneSum_whiskerLeft (x := glHom k (x ++ v) nu mu (wordAct_append_of_eq hv hx))
    (y := glHom k (y ++ v) nu mu (wordAct_append_of_eq hv hy)) (e := glHom k v nu lam hv)
    (f := glHom k x lam mu hx) (g := glHom k y lam mu hy) rfl rfl hγ hγd hc hd

end Diagrams

end FoamCat
