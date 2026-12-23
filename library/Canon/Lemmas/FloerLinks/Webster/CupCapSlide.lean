/-
Cups and caps map classes in every place.
-/
import Canon.Lemmas.FloerLinks.Webster.Assembly
import Canon.Lemmas.FloerLinks.Webster.DiagramFunctor
import Canon.Lemmas.FloerLinks.Webster.Isotopy.MoveDiagrams
import Canon.Lemmas.FloerLinks.Webster.SlideSlices

/-!
# Cups and caps in every place

A cup in one place is, by a slide, a cup one place to the left followed by two crossings, and a
cap is two crossings followed by a cap one place to the left. Both sides draw the same tangle,
so cups and caps map classes in every place once they do in the first and crossings do.

## Main results

* `FloerLinks.Webster.hasSliceClasses_of_first`
-/

universe u v

open CategoryTheory

open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)] [NeZero D]
  {w : List I} {hC : C.IsFiniteType} {hN : C.IsNormalized} {S : STData C hC hN w}
  {col : Colouring C hC hN S.q w}

omit [Fintype I] [DecidableEq I] in
/-- The values of the exchange of two neighbours. -/
theorem crossingPerm_apply_val {n : ℕ} (i : Fin (n - 1)) (a : Fin n) :
    (crossingPerm i a : ℕ) =
      if (a : ℕ) = i then (i : ℕ) + 1 else if (a : ℕ) = i + 1 then (i : ℕ) else a := by
  rw [Equiv.swap_apply_def]
  have e1 : (KLRAlgebra.lo i : ℕ) = i := rfl
  have e2 : (KLRAlgebra.hi i : ℕ) = i + 1 := rfl
  split_ifs <;> simp only [Fin.ext_iff] at * <;> omega

omit [Fintype I] [DecidableEq I] in
/-- The rows of a slide over a cap. -/
theorem gapSkip_crossing_right {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j j' : Fin (n + 1))
    (i₁ i₂ : Fin (n + 2 - 1)) (hi₁ : (i₁ : ℕ) + 1 = j) (hi₂ : (i₂ : ℕ) = j)
    (hj : (j' : ℕ) + 1 = j) :
    ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) ∘ gapSkip j' = r ∘ gapSkip j ∧
      ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) j'.succ = r j.succ ∧
      ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) j'.castSucc = r j.castSucc := by
  have h₁ : (crossingPerm i₁)⁻¹ = crossingPerm i₁ := Equiv.swap_inv _ _
  have h₂ : (crossingPerm i₂)⁻¹ = crossingPerm i₂ := Equiv.swap_inv _ _
  rw [h₁, h₂]
  refine ⟨funext fun a => congrArg r (Fin.ext ?_), congrArg r (Fin.ext ?_),
    congrArg r (Fin.ext ?_)⟩
  · simp only [crossingPerm_apply_val, gapSkip_val]
    split_ifs <;> omega
  · simp only [crossingPerm_apply_val, Fin.val_succ]
    split_ifs <;> omega
  · simp only [crossingPerm_apply_val, Fin.val_castSucc]
    split_ifs <;> omega

omit [Fintype I] [DecidableEq I] in
/-- The rows of a slide over a cup. -/
theorem exists_crossing_left {n : ℕ} (r' : Fin (n + 2) → (I → ℕ) × Bool) (j j' : Fin (n + 1))
    (i₁ i₂ : Fin (n + 2 - 1)) (hi₁ : (i₁ : ℕ) = j + 1) (hi₂ : (i₂ : ℕ) = j)
    (hj : (j' : ℕ) = j + 1) :
    ∃ r, r' = (r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹ ∧
      r ∘ gapSkip j = r' ∘ gapSkip j' ∧ r j.succ = r' j'.succ ∧
      r j.castSucc = r' j'.castSucc := by
  refine ⟨(r' ∘ ⇑(crossingPerm i₂)) ∘ ⇑(crossingPerm i₁), ?_, ?_, ?_, ?_⟩
  · funext a
    simp
  · refine funext fun a => congrArg r' (Fin.ext ?_)
    simp only [crossingPerm_apply_val, gapSkip_val]
    split_ifs <;> omega
  · refine congrArg r' (Fin.ext ?_)
    simp only [crossingPerm_apply_val, Fin.val_succ]
    split_ifs <;> omega
  · refine congrArg r' (Fin.ext ?_)
    simp only [crossingPerm_apply_val, Fin.val_castSucc]
    split_ifs <;> omega

omit [NeZero D] in
/-- Functors that map classes compose. -/
theorem mapsClasses_append {n m p : ℕ} {r : Fin n → (I → ℕ) × Bool}
    {s : Fin m → (I → ℕ) × Bool} {t : Fin p → (I → ℕ) × Bool} {T : Diagram r s}
    {T' : Diagram s t} {Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w s)}
    {Φ' : Cat C Q D (labels C w s) ⥤ Cat C Q D (labels C w t)}
    {Ψ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w t)}
    (h : MapsClasses Q D col T Φ) (h' : MapsClasses Q D col T' Φ') (e : Ψ ≅ Φ ⋙ Φ') :
    MapsClasses Q D col (T.append T') Ψ := fun X x hx => by
  rw [rtMap_append]
  exact isClass_of_iso (h' _ _ (h X x hx)) (e.app X).symm

omit [NeZero D] in
/-- The identity maps classes by the diagram without slices. -/
theorem mapsClasses_nil {n : ℕ} {r : Fin n → (I → ℕ) × Bool}
    {Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w r)} (e : Φ ≅ 𝟭 _) :
    MapsClasses Q D col (.nil r) Φ := fun X x hx => by
  rw [rtMap_nil]
  exact isClass_of_iso hx (e.app X).symm

/-- Of two agreeing diagrams of the same tangle, one maps classes if the other does. -/
theorem mapsClasses_of_agree {n m : ℕ} {r r' : Fin n → (I → ℕ) × Bool}
    {s s' : Fin m → (I → ℕ) × Bool} {T : Diagram r s} {T' : Diagram r' s'}
    {Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w s)}
    {Φ' : Cat C Q D (labels C w r') ⥤ Cat C Q D (labels C w s')}
    (hag : FunctorsAgree C Q w D T T') (hr : r = r') (hs : s = s')
    (hΦ : IsDiagramFunctor C D Q w T Φ) (hΦ' : IsDiagramFunctor C D Q w T' Φ')
    (h : MapsClasses Q D col T Φ)
    (htc : T.tangleClass col.obj ≫ eqToHom (congrArg (rowObj col.obj) hs) =
      eqToHom (congrArg (rowObj col.obj) hr) ≫ T'.tangleClass col.obj) :
    MapsClasses Q D col T' Φ' := by
  obtain ⟨e⟩ := hag hr hs Φ Φ' hΦ hΦ'
  subst hr hs
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp] at htc
  intro X x hx
  have hrt : rtMap col T' = rtMap col T := by
    simp only [rtMap, rtHom, htc]
    rfl
  rw [hrt]
  exact isClass_of_iso (h X x hx) (e.app X)

variable (k Q D col) in
/-- **Cups and caps map classes in every place** if positive crossings do and the cups and caps
in the first place do. -/
theorem hasSliceClasses_of_first (hfun : HasDiagramFunctors C k Q w D)
    (hmoves : HasDiagramMoves C Q w D)
    (hpos : ∀ {n : ℕ} (r : Fin n → (I → ℕ) × Bool) (i : Fin (n - 1))
      (Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w (r ∘ ⇑(crossingPerm i)⁻¹))),
      IsPositiveCrossing C D Q (labels C w r) i Φ →
        MapsClasses Q D col (.positive r i (.nil _)) Φ)
    (hcup : ∀ {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1)), (j : ℕ) = 0 →
      ∀ (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2))
      (Φ : Cat C Q D (labels C w (r ∘ gapSkip j)) ⥤ Cat C Q D (labels C w r)),
      IsCup C D Q w (labels C w r) j Φ → MapsClasses Q D col (.cup r j h (.nil _)) Φ)
    (hcap : ∀ {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1)), (j : ℕ) = 0 →
      ∀ (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2))
      (Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w (r ∘ gapSkip j))),
      IsCap C D Q w (labels C w r) j Φ → MapsClasses Q D col (.cap r j h (.nil _)) Φ) :
    HasSliceClasses k Q D col := by
  refine ⟨hpos, fun {n} r j => ?_, fun {n} r j => ?_⟩
  · obtain ⟨d, hd⟩ : ∃ d, (j : ℕ) = d := ⟨_, rfl⟩
    induction d generalizing r j with
    | zero => exact hcup r j hd
    | succ d ih =>
      intro h' Φ' hΦ'
      have hlt := j.isLt
      let j₀ : Fin (n + 1) := ⟨d, by omega⟩
      let i₁ : Fin (n + 2 - 1) := ⟨d + 1, by omega⟩
      let i₂ : Fin (n + 2 - 1) := ⟨d, by omega⟩
      obtain ⟨r₀, rfl, hgap, hsucc, hcast⟩ := exists_crossing_left r j₀ j i₁ i₂ rfl rfl hd
      have h : r₀ j₀.succ = ((r₀ j₀.castSucc).1, !(r₀ j₀.castSucc).2) := by
        rw [hsucc, hcast]
        exact h'
      obtain ⟨Φ, hΦ⟩ := (hfun (.cup r₀ j₀ h (.positive r₀ i₁ (.positive _ i₂ (.nil _))))).1
      obtain ⟨Φ₁, Ψ₁, h₁, hΨ₁, ⟨e₁⟩⟩ := splitsFirst hΦ
      obtain ⟨Φ₂, Ψ₂, h₂, hΨ₂, ⟨e₂⟩⟩ := splitsFirst hΨ₁
      obtain ⟨Φ₃, Ψ₃, h₃, hΨ₃, ⟨e₃⟩⟩ := splitsFirst hΨ₂
      obtain ⟨e₄⟩ := splitsFirst hΨ₃
      have hmap : MapsClasses Q D col
          (.cup r₀ j₀ h (.positive r₀ i₁ (.positive _ i₂ (.nil _)))) Φ :=
        mapsClasses_append (T := .cup r₀ j₀ h (.nil _)) (ih r₀ j₀ rfl h Φ₁ h₁)
          (mapsClasses_append (T := .positive r₀ i₁ (.nil _)) (hpos r₀ i₁ Φ₂ h₂)
            (mapsClasses_append (T := .positive _ i₂ (.nil _)) (hpos _ i₂ Φ₃ h₃)
              (mapsClasses_nil e₄) e₃) e₂) e₁
      refine mapsClasses_of_agree
        (hmoves.slide_cup_left r₀ j₀ j i₁ i₂ rfl rfl hd h h') hgap rfl hΦ
        (.cup j h' _ Φ' (𝟭 _) Φ' hΦ' (.nil _ _ (Iso.refl _)) (Functor.rightUnitor Φ').symm) hmap ?_
      rw [eqToHom_refl, Category.comp_id]
      exact FloerLinks.Webster.tangleClass_slide_cup r₀ j₀ j i₁ i₂ rfl rfl hd h h' hgap
  · obtain ⟨d, hd⟩ : ∃ d, (j : ℕ) = d := ⟨_, rfl⟩
    induction d generalizing r j with
    | zero => exact hcap r j hd
    | succ d ih =>
      intro h Φ' hΦ'
      have hlt := j.isLt
      let j' : Fin (n + 1) := ⟨d, by omega⟩
      let i₁ : Fin (n + 2 - 1) := ⟨d, by omega⟩
      let i₂ : Fin (n + 2 - 1) := ⟨d + 1, by omega⟩
      obtain ⟨hgap, hsucc, hcast⟩ :=
        gapSkip_crossing_right r j j' i₁ i₂ hd.symm hd.symm hd.symm
      have h' : ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) j'.succ =
          ((((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) j'.castSucc).1,
            !(((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) j'.castSucc).2) := by
        rw [hsucc, hcast]
        exact h
      obtain ⟨Φ, hΦ⟩ := (hfun (.positive r i₁ (.positive _ i₂
        (.cap ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) j' h' (.nil _))))).1
      obtain ⟨Φ₁, Ψ₁, h₁, hΨ₁, ⟨e₁⟩⟩ := splitsFirst hΦ
      obtain ⟨Φ₂, Ψ₂, h₂, hΨ₂, ⟨e₂⟩⟩ := splitsFirst hΨ₁
      obtain ⟨Φ₃, Ψ₃, h₃, hΨ₃, ⟨e₃⟩⟩ := splitsFirst hΨ₂
      obtain ⟨e₄⟩ := splitsFirst hΨ₃
      have hmap : MapsClasses Q D col (.positive r i₁ (.positive _ i₂
          (.cap ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) j' h' (.nil _)))) Φ :=
        mapsClasses_append (T := .positive r i₁ (.nil _)) (hpos r i₁ Φ₁ h₁)
          (mapsClasses_append (T := .positive _ i₂ (.nil _)) (hpos _ i₂ Φ₂ h₂)
            (mapsClasses_append (T := .cap _ j' h' (.nil _)) (ih _ j' rfl h' Φ₃ h₃)
              (mapsClasses_nil e₄) e₃) e₂) e₁
      refine mapsClasses_of_agree
        (hmoves.slide_cap_right r j j' i₁ i₂ hd.symm hd.symm hd.symm h h') rfl hgap hΦ
        (.cap j h _ Φ' (𝟭 _) Φ' hΦ' (.nil _ _ (Iso.refl _)) (Functor.rightUnitor Φ').symm) hmap ?_
      rw [eqToHom_refl, Category.id_comp]
      exact FloerLinks.Webster.tangleClass_slide_cap r j j' i₁ i₂ hd.symm hd.symm hd.symm h h' hgap

end FloerLinks.Webster

end
