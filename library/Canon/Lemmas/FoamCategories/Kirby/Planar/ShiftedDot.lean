/-
Shifted straight strands beside a complex are a shift of it, and carry dots to boundary points.
-/
import Canon.Lemmas.FoamCategories.Kirby.StackedDot

/-!
# Dots on straight strands beside a complex

Shifted straight strands below or above a complex move it by their shifts, compatibly with their
passing it.  A dot on them becomes the dot at the boundary point of the complex where that strand
ends.

## Main definitions

* `FoamCat.belowShiftIso`, `FoamCat.aboveShiftIso`: strands below or above are a shift.

## Main results

* `FoamCat.stackHom_dot_below`, `FoamCat.stackHom_dot_above`: the dots.
-/

open CategoryTheory Limits BarNatan HomologicalComplex

noncomputable section

namespace FoamCat

section Compose

variable {A : Type*} [Category A] [Preadditive A] {κ : Type*} {c : ComplexShape κ}
  {K L M : HomologicalComplex (Mat_ A) c} {T : κ → Type*} {O : ∀ r, T r → A}

/-- Two correspondences with a common list compose. -/
theorem correspondenceMat_trans (ρ : ∀ r, (K.X r).ι → T r) (σ : ∀ r, (L.X r).ι → T r)
    (τ : ∀ r, (M.X r).ι → T r)
    (u : ∀ r a, (K.X r).X a ≅ O r (ρ r a)) (v : ∀ r b, (L.X r).X b ≅ O r (σ r b))
    (w : ∀ r m, (M.X r).X m ≅ O r (τ r m)) (hσ : ∀ r, Function.Injective (σ r))
    (hL : ∀ r t, (∀ b, σ r b ≠ t) → IsZero (O r t)) (r : κ) :
    correspondenceMat ρ σ u v r ≫ correspondenceMat σ τ v w r =
      correspondenceMat ρ τ u w r := by
  classical
  ext a m
  rw [Mat_.comp_apply]
  by_cases hb : ∃ b, σ r b = ρ r a
  · obtain ⟨b, hb⟩ := hb
    rw [Finset.sum_eq_single b]
    · rw [correspondenceMat_apply ρ σ u v hb.symm]
      by_cases hm : ρ r a = τ r m
      · rw [correspondenceMat_apply σ τ v w (hb.trans hm), correspondenceMat_apply ρ τ u w hm]
        simp
      · rw [correspondenceMat_apply_of_ne σ τ v w fun h => hm (hb.symm.trans h),
          correspondenceMat_apply_of_ne ρ τ u w hm, comp_zero]
    · intro b' _ hne
      rw [correspondenceMat_apply_of_ne ρ σ u v fun h => hne (hσ r (h.symm.trans hb.symm)),
        zero_comp]
    · simp
  · push Not at hb
    exact ((hL r _ hb).of_iso (u r a)).eq_of_src _ _

end Compose

open TemperleyLiebB (Diagram)

variable {k : Type} [CommRing k] {a b c : ℕ} (X : TangleKom k (b + c)) (h q : ℤ)

/-- **Shifted straight strands below move a complex** by their shifts. -/
def belowShiftIso : (X.stack (shiftedStraightKom k b h q)).1 ≅ (X.shift h q).1 :=
  isoOfSummandCorrespondence
    (T := MovedSummand X h)
    (O := fun _ t => (ShiftedDotted.shiftBy k (b + c) q).obj ((X.1.X t.1.1).X t.1.2))
    (fun r z => ⟨⟨((upperSummand z.1).1 : ℤ), (upperSummand z.1).2⟩, by
      have h0 : ((lowerSummand z.1).1 : ℤ) = h := (lowerSummand z.1).2.down
      have := upperSummand_add_lowerSummand z
      change ((upperSummand z.1).1 : ℤ) + h = r
      omega⟩)
    (fun r w => ⟨⟨r - h, w⟩, sub_add_cancel r h⟩)
    (fun r z w e => Subtype.ext (summands_ext (by
      obtain ⟨h1, h2⟩ := Sigma.mk.inj (congrArg Subtype.val e)
      exact Sigma.ext (Subtype.ext h1) h2) (eq_of_complexSummand_oneSummand _ _)))
    (fun r z w e => eq_of_heq (Sigma.mk.inj (congrArg Subtype.val e)).2)
    (fun r z => stackSummandIso z.1 ≪≫
      summandShiftBelow ((X.1.X (upperSummand z.1).1).X (upperSummand z.1).2) q)
    (fun r w => Iso.refl _)
    (fun r t ht => by
      obtain ⟨⟨p, w⟩, rfl⟩ := t
      by_cases hp : IsZero (X.1.X p)
      · exact (ShiftedDotted.shiftBy k (b + c) q).map_isZero (Mat_.isZero_summand hp w)
      by_cases h0 : IsZero ((shiftedStraightKom k b h q).1.X h)
      · exact IsZero.of_iso ((stackTop b ((X.1.X p).X w)).map_isZero
          ((IsZero.iff_id_eq_zero _).2 (id_eq_zero_of_isZero h
            (ShiftedDotted.of k (Smoothing.ofDiagram (Diagram.id b)) q) h0)))
          (summandShiftBelow ((X.1.X p).X w) q).symm
      exact absurd rfl (ht ⟨pairSummand ⟨⟨p, hp⟩, w⟩ ⟨⟨h, h0⟩, ⟨rfl⟩⟩,
        Fin.sum_univ_two _⟩))
    (fun r t ht => by
      obtain ⟨⟨p, w⟩, hr⟩ := t
      obtain rfl : p = r - h := eq_sub_of_add_eq hr
      exact absurd rfl (ht w))
    (fun r s t t' => (ShiftedDotted.shiftBy k (b + c) q).map (X.1.d t.1.1 t'.1.1 t.1.2 t'.1.2))
    (fun r s hrs z w => by
      refine comp_trans_hom_eq (stackComplex_d_apply (hc := Or.inl rfl) (hX := X.2)
        (hY := (shiftedStraightKom k b h q).2) z w) ?_
      exact (congrArg (· ≫ _) (stackEntry_summand_below (upperSummand z.1) (upperSummand w.1)
        (lowerSummand z.1) (lowerSummand w.1))).trans (summandShiftBelow_naturality _ q))
    (fun r s _ w w' => (Category.comp_id _).trans (Category.id_comp _).symm)

/-- **Shifted straight strands above move a complex** by their shifts. -/
def aboveShiftIso : ((shiftedStraightKom k c h q).stack X).1 ≅ (X.shift h q).1 :=
  isoOfSummandCorrespondence
    (T := MovedSummand X h)
    (O := fun _ t => (ShiftedDotted.shiftBy k (b + c) q).obj ((X.1.X t.1.1).X t.1.2))
    (fun r z => ⟨⟨((lowerSummand z.1).1 : ℤ), (lowerSummand z.1).2⟩, by
      have h0 : ((upperSummand z.1).1 : ℤ) = h := (upperSummand z.1).2.down
      have := upperSummand_add_lowerSummand z
      change ((lowerSummand z.1).1 : ℤ) + h = r
      omega⟩)
    (fun r w => ⟨⟨r - h, w⟩, sub_add_cancel r h⟩)
    (fun r z w e => Subtype.ext (summands_ext (eq_of_complexSummand_oneSummand _ _) (by
      obtain ⟨h1, h2⟩ := Sigma.mk.inj (congrArg Subtype.val e)
      exact Sigma.ext (Subtype.ext h1) h2)))
    (fun r z w e => eq_of_heq (Sigma.mk.inj (congrArg Subtype.val e)).2)
    (fun r z => stackSummandIso z.1 ≪≫ signedIso (h * (lowerSummand z.1).1)
      (summandShiftAbove ((X.1.X (lowerSummand z.1).1).X (lowerSummand z.1).2) q))
    (fun r w => Iso.refl _)
    (fun r t ht => by
      obtain ⟨⟨p, w⟩, rfl⟩ := t
      by_cases hp : IsZero (X.1.X p)
      · exact (ShiftedDotted.shiftBy k (b + c) q).map_isZero (Mat_.isZero_summand hp w)
      by_cases h0 : IsZero ((shiftedStraightKom k c h q).1.X h)
      · exact IsZero.of_iso ((stackBot c ((X.1.X p).X w)).map_isZero
          ((IsZero.iff_id_eq_zero _).2 (id_eq_zero_of_isZero h
            (ShiftedDotted.of k (Smoothing.ofDiagram (Diagram.id c)) q) h0)))
          (summandShiftAbove ((X.1.X p).X w) q).symm
      exact absurd rfl (ht ⟨pairSummand ⟨⟨h, h0⟩, ⟨rfl⟩⟩ ⟨⟨p, hp⟩, w⟩,
        (Fin.sum_univ_two _).trans (add_comm _ _)⟩))
    (fun r t ht => by
      obtain ⟨⟨p, w⟩, hr⟩ := t
      obtain rfl : p = r - h := eq_sub_of_add_eq hr
      exact absurd rfl (ht w))
    (fun r s t t' => (ShiftedDotted.shiftBy k (b + c) q).map (X.1.d t.1.1 t'.1.1 t.1.2 t'.1.2))
    (fun r s hrs z w => by
      refine comp_trans_hom_eq (stackComplex_d_apply (hc := Or.inl rfl)
        (hX := (shiftedStraightKom k c h q).2) (hY := X.2) z w) ?_
      have h₁ : ((upperSummand z.1).1 : ℤ) = h := (upperSummand z.1).2.down
      have h₂ : ((upperSummand w.1).1 : ℤ) = h := (upperSummand w.1).2.down
      have hp : ((lowerSummand w.1).1 : ℤ) = (lowerSummand z.1).1 + 1 := by
        have := upperSummand_add_lowerSummand z
        have := upperSummand_add_lowerSummand w
        have : r + 1 = s := hrs
        omega
      refine (congrArg (· ≫ _) (stackEntry_summand_above (upperSummand z.1) (upperSummand w.1)
        (lowerSummand z.1) (lowerSummand w.1))).trans ?_
      refine (Preadditive.zsmul_comp _ _ _).trans ?_
      refine Eq.trans ?_ (Preadditive.zsmul_comp _ _ _).symm
      refine (congrArg (_ • ·) (Preadditive.comp_zsmul _ _ _)).trans ?_
      refine (smul_smul _ _ _).trans ?_
      refine congrArg₂ (· • ·) ?_ (summandShiftAbove_naturality _ q)
      rw [hp, mul_add, mul_one, Int.negOnePow_add, Units.val_mul, mul_left_comm, ← Units.val_mul,
        Int.units_mul_self, Units.val_one, mul_one])
    (fun r s _ w w' => (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The entry of a map of complexes of one summand. -/
theorem slotEntry_oneSummandHom {n : ℕ} (r : ℤ) {P Q : ShiftedDotted k n} (f : P ⟶ Q)
    (x : ComplexSummand (oneSummand (ComplexShape.up ℤ) r P))
    (y : ComplexSummand (oneSummand (ComplexShape.up ℤ) r Q)) :
    slotEntry (slotHom (oneSummandHom r f)) x y = f := by
  obtain ⟨⟨p, hp⟩, ⟨u⟩⟩ := x
  obtain ⟨⟨p', hp'⟩, ⟨v⟩⟩ := y
  change p = r at u
  change p' = r at v
  subst u v
  exact congrFun (congrFun (slotHom_self _ _) _) _

/-- **A dot on strands below a complex** is the dot at the boundary point over it. -/
theorem stackHom_dot_below (p : Fin b) :
    stackHom (𝟙 X.1) (oneSummandHom (c := ComplexShape.up ℤ) h (strandDot k b p q)) ≫
        (belowShiftIso X h (q + 2)).hom =
      (belowShiftIso X h q).hom ≫ movedDot X (Fin.castAdd c p) h q := by
  symm
  unfold belowShiftIso
  refine (isoOfSummandCorrespondence_naturality
    (T := MovedSummand X h) (T' := MovedSummand X h)
    (O := fun _ t => (ShiftedDotted.shiftBy k (b + c) q).obj ((X.1.X t.1.1).X t.1.2))
    (O' := fun _ t => (ShiftedDotted.shiftBy k (b + c) (q + 2)).obj ((X.1.X t.1.1).X t.1.2))
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun _ t t' => (ShiftedDotted.shiftBy k (b + c) q).map
      (slotHom (𝟙 X.1) t.1.1 t'.1.1 t.1.2 t'.1.2) ≫
        (boundaryDot k (Fin.castAdd c p) q).app _) _ _ (fun r z w => ?_) fun r z w => ?_)
  · refine comp_trans_hom_eq (stackHom_summand _ _ z w) ?_
    refine (congrArg (· ≫ _) (congrArg (stackMap _) (slotEntry_oneSummandHom h _ _ _))).trans ?_
    let P := (X.1.X (upperSummand z.1).1).X (upperSummand z.1).2
    let P' := (X.1.X (upperSummand w.1).1).X (upperSummand w.1).2
    have key : ∀ g : P ⟶ P', stackMap g (strandDot k b p q) ≫ (summandShiftBelow P' (q + 2)).hom =
        (summandShiftBelow P q).hom ≫ (ShiftedDotted.shiftBy k (b + c) q).map g ≫
          (boundaryDot k (Fin.castAdd c p) q).app P' := fun g => by
      rw [← Category.comp_id g, ← Category.id_comp (strandDot k b p q), ← stackMap_comp,
        Category.assoc, stackMap_strandDot_below, Category.comp_id,
        reassoc_of% (summandShiftBelow_naturality g q)]
    exact key _
  · refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact congrArg (fun g => (ShiftedDotted.shiftBy k (b + c) q).map g ≫ _)
      (congrFun (congrFun (slotHom_self (𝟙 X.1) (r - h)) z) w).symm

/-- **A dot on strands above a complex** is the dot at the boundary point under it. -/
theorem stackHom_dot_above (p : Fin c) :
    stackHom (oneSummandHom (c := ComplexShape.up ℤ) h (strandDot k c p q)) (𝟙 X.1) ≫
        (aboveShiftIso X h (q + 2)).hom =
      (aboveShiftIso X h q).hom ≫ movedDot X (boundaryEquiv b c (Sum.inr p)) h q := by
  symm
  unfold aboveShiftIso
  refine (isoOfSummandCorrespondence_naturality
    (T := MovedSummand X h) (T' := MovedSummand X h)
    (O := fun _ t => (ShiftedDotted.shiftBy k (b + c) q).obj ((X.1.X t.1.1).X t.1.2))
    (O' := fun _ t => (ShiftedDotted.shiftBy k (b + c) (q + 2)).obj ((X.1.X t.1.1).X t.1.2))
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun _ t t' => (ShiftedDotted.shiftBy k (b + c) q).map
      (slotHom (𝟙 X.1) t.1.1 t'.1.1 t.1.2 t'.1.2) ≫
        (boundaryDot k (boundaryEquiv b c (Sum.inr p)) q).app _) _ _ (fun r z w => ?_)
    fun r z w => ?_)
  · refine comp_trans_hom_eq (stackHom_summand _ _ z w) ?_
    refine (congrArg (· ≫ _)
      (congrArg (stackMap · _) (slotEntry_oneSummandHom h _ _ _))).trans ?_
    have hp : ((lowerSummand w.1).1 : ℤ) = (lowerSummand z.1).1 := by
      have h₁ : ((upperSummand z.1).1 : ℤ) = h := (upperSummand z.1).2.down
      have h₂ : ((upperSummand w.1).1 : ℤ) = h := (upperSummand w.1).2.down
      have := upperSummand_add_lowerSummand z
      have := upperSummand_add_lowerSummand w
      omega
    let P := (X.1.X (lowerSummand z.1).1).X (lowerSummand z.1).2
    let P' := (X.1.X (lowerSummand w.1).1).X (lowerSummand w.1).2
    have key : ∀ g : P ⟶ P', stackMap (strandDot k c p q) g ≫ (summandShiftAbove P' (q + 2)).hom =
        (summandShiftAbove P q).hom ≫ (ShiftedDotted.shiftBy k (b + c) q).map g ≫
          (boundaryDot k (boundaryEquiv b c (Sum.inr p)) q).app P' := fun g => by
      rw [← Category.comp_id g, ← Category.id_comp (strandDot k c p q), ← stackMap_comp,
        Category.assoc, stackMap_strandDot_above, Category.comp_id,
        reassoc_of% (summandShiftAbove_naturality g q)]
    simp only [signedIso, Preadditive.zsmul_comp, hp]
    refine (Preadditive.comp_zsmul _ _ _).trans (congrArg
      (fun g : stackObj (ShiftedDotted.of k (Smoothing.ofDiagram (Diagram.id c)) q) P ⟶
        (ShiftedDotted.shiftBy k (b + c) (q + 2)).obj P' =>
        ((h * (lowerSummand z.1).1).negOnePow : ℤ) • g) (key _))
  · refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact congrArg (fun g => (ShiftedDotted.shiftBy k (b + c) q).map g ≫ _)
      (congrFun (congrFun (slotHom_self (𝟙 X.1) (r - h)) z) w).symm

end FoamCat

end
