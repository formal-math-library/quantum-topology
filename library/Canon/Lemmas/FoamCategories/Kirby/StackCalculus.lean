/-
Chain maps of stacked complexes: composition, linearity, homotopies and naturality of associativity.
-/
import Canon.Lemmas.FoamCategories.Kirby.TowerWhisker

/-!
# Calculus of maps of stacked complexes

The stack of two chain maps depends functorially and additively on them and respects homotopies,
and the associativity of stacking is natural in all three factors.  These are the laws by which
maps of different blocks of a tower commute.

## Main results

* `FoamCat.stackHom_id`, `FoamCat.stackHom_comp`, `FoamCat.stackHom_add_left`: functoriality.
* `FoamCat.nonempty_homotopy_stackHom`: homotopic maps have homotopic stacks.
* `FoamCat.stackHom_summand`: the entries of a stack of maps.
* `FoamCat.stackComplexAssocIso_naturality`: naturality of associativity.
-/

open CategoryTheory Limits BarNatan

noncomputable section

namespace FoamCat

section Correspondence

open HomologicalComplex

variable {A : Type*} [Category A] [Preadditive A] {κ : Type*} {c : ComplexShape κ}
  {K L K' L' : HomologicalComplex (Mat_ A) c} {T T' : κ → Type*} {O : ∀ r, T r → A}
  {O' : ∀ r, T' r → A}

/-- A matrix that joins equal objects of two lists carries maps with the same entries on the
listed objects to each other. -/
theorem correspondenceMat_naturality
    (ρ : ∀ r, (K.X r).ι → T r) (σ : ∀ r, (L.X r).ι → T r)
    (u : ∀ r a, (K.X r).X a ≅ O r (ρ r a)) (v : ∀ r b, (L.X r).X b ≅ O r (σ r b))
    (ρ' : ∀ r, (K'.X r).ι → T' r) (σ' : ∀ r, (L'.X r).ι → T' r)
    (u' : ∀ r a, (K'.X r).X a ≅ O' r (ρ' r a)) (v' : ∀ r b, (L'.X r).X b ≅ O' r (σ' r b))
    (hσ : ∀ r, Function.Injective (σ r)) (hρ' : ∀ r, Function.Injective (ρ' r))
    (hL : ∀ r t, (∀ b, σ r b ≠ t) → IsZero (O r t))
    (hK' : ∀ r t, (∀ a, ρ' r a ≠ t) → IsZero (O' r t))
    (E : ∀ r t t', O r t ⟶ O' r t') (φ : K ⟶ K') (ψ : L ⟶ L') (r : κ)
    (hφ : ∀ a a', φ.f r a a' ≫ (u' r a').hom = (u r a).hom ≫ E r (ρ r a) (ρ' r a'))
    (hψ : ∀ b b', ψ.f r b b' ≫ (v' r b').hom = (v r b).hom ≫ E r (σ r b) (σ' r b')) :
    correspondenceMat ρ σ u v r ≫ ψ.f r = φ.f r ≫ correspondenceMat ρ' σ' u' v' r := by
  classical
  ext a b'
  rw [Mat_.comp_apply, Mat_.comp_apply]
  by_cases hb : ∃ b, σ r b = ρ r a
  · obtain ⟨b, hb⟩ := hb
    by_cases ha : ∃ a', ρ' r a' = σ' r b'
    · obtain ⟨a', ha⟩ := ha
      rw [Finset.sum_eq_single b, Finset.sum_eq_single a']
      · rw [correspondenceMat_apply ρ σ u v hb.symm, correspondenceMat_apply ρ' σ' u' v' ha]
        have h1 : ψ.f r b b' = (v r b).hom ≫ E r (σ r b) (σ' r b') ≫ (v' r b').inv := by
          rw [← Category.assoc, ← hψ b b', Category.assoc, Iso.hom_inv_id, Category.comp_id]
        have h2 : ∀ (t₀ : T r) (h₀ : ρ r a = t₀) (t : T' r) (h : ρ' r a' = t),
            eqToHom (congrArg (O r) h₀) ≫ E r t₀ t =
              E r (ρ r a) (ρ' r a') ≫ eqToHom (congrArg (O' r) h) := by
          rintro _ rfl _ rfl
          simp
        rw [← Category.assoc (φ.f r a a'), hφ a a', h1]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        exact congrArg ((u r a).hom ≫ ·)
          (by rw [← Category.assoc, h2 _ hb.symm _ ha, Category.assoc])
      · intro a'' _ hne
        rw [correspondenceMat_apply_of_ne ρ' σ' u' v' fun h => hne (hρ' r (h.trans ha.symm)),
          comp_zero]
      · simp
      · intro b'' _ hne
        rw [correspondenceMat_apply_of_ne ρ σ u v fun h => hne (hσ r (h.symm.trans hb.symm)),
          zero_comp]
      · simp
    · push Not at ha
      exact ((hK' r _ ha).of_iso (v' r b')).eq_of_tgt _ _
  · push Not at hb
    exact ((hL r _ hb).of_iso (u r a)).eq_of_src _ _

/-- The isomorphism of a correspondence of summands is natural. -/
theorem isoOfSummandCorrespondence_naturality
    (ρ : ∀ r, (K.X r).ι → T r) (σ : ∀ r, (L.X r).ι → T r) (hρ : ∀ r, Function.Injective (ρ r))
    (hσ : ∀ r, Function.Injective (σ r))
    (u : ∀ r a, (K.X r).X a ≅ O r (ρ r a)) (v : ∀ r b, (L.X r).X b ≅ O r (σ r b))
    (hK : ∀ r t, (∀ a, ρ r a ≠ t) → IsZero (O r t))
    (hL : ∀ r t, (∀ b, σ r b ≠ t) → IsZero (O r t))
    (D : ∀ r s t t', O r t ⟶ O s t')
    (hKd : ∀ r s, c.Rel r s → ∀ a a',
      K.d r s a a' ≫ (u s a').hom = (u r a).hom ≫ D r s (ρ r a) (ρ s a'))
    (hLd : ∀ r s, c.Rel r s → ∀ b b',
      L.d r s b b' ≫ (v s b').hom = (v r b).hom ≫ D r s (σ r b) (σ s b'))
    (ρ' : ∀ r, (K'.X r).ι → T' r) (σ' : ∀ r, (L'.X r).ι → T' r)
    (hρ' : ∀ r, Function.Injective (ρ' r)) (hσ' : ∀ r, Function.Injective (σ' r))
    (u' : ∀ r a, (K'.X r).X a ≅ O' r (ρ' r a)) (v' : ∀ r b, (L'.X r).X b ≅ O' r (σ' r b))
    (hK' : ∀ r t, (∀ a, ρ' r a ≠ t) → IsZero (O' r t))
    (hL' : ∀ r t, (∀ b, σ' r b ≠ t) → IsZero (O' r t))
    (D' : ∀ r s t t', O' r t ⟶ O' s t')
    (hKd' : ∀ r s, c.Rel r s → ∀ a a',
      K'.d r s a a' ≫ (u' s a').hom = (u' r a).hom ≫ D' r s (ρ' r a) (ρ' s a'))
    (hLd' : ∀ r s, c.Rel r s → ∀ b b',
      L'.d r s b b' ≫ (v' s b').hom = (v' r b).hom ≫ D' r s (σ' r b) (σ' s b'))
    (E : ∀ r t t', O r t ⟶ O' r t') (φ : K ⟶ K') (ψ : L ⟶ L')
    (hφ : ∀ r a a', φ.f r a a' ≫ (u' r a').hom = (u r a).hom ≫ E r (ρ r a) (ρ' r a'))
    (hψ : ∀ r b b', ψ.f r b b' ≫ (v' r b').hom = (v r b).hom ≫ E r (σ r b) (σ' r b')) :
    (isoOfSummandCorrespondence ρ σ hρ hσ u v hK hL D hKd hLd).hom ≫ ψ =
      φ ≫ (isoOfSummandCorrespondence ρ' σ' hρ' hσ' u' v' hK' hL' D' hKd' hLd').hom :=
  HomologicalComplex.hom_ext _ _ fun r =>
    correspondenceMat_naturality ρ σ u v ρ' σ' u' v' hσ hρ' hL hK' E φ ψ r (hφ r) (hψ r)

end Correspondence

variable {k : Type} [CommRing k] {a b c d : ℕ}

/-- The stack of two chain maps is the value of stacking at the pair. -/
theorem stackHom_def {X X' : TangleKom k (b + c)} {Y Y' : TangleKom k (a + b)} (f : X.1 ⟶ X'.1)
    (g : Y.1 ⟶ Y'.1) :
    stackHom f g = boundedAboveMap isSlotAdditive_stackOp (Or.inl rfl)
      (boundedAbove_stackFamily X.2 Y.2) (boundedAbove_stackFamily X'.2 Y'.2) fun
        | ⟨0, _⟩ => f
        | ⟨1, _⟩ => g :=
  rfl

/-- Identities stack to the identity. -/
theorem stackHom_id (X : TangleKom k (b + c)) (Y : TangleKom k (a + b)) :
    stackHom (𝟙 X.1) (𝟙 Y.1) = 𝟙 (X.stack Y).1 := by
  rw [stackHom_def]
  simp only [TangleKom.stack, stackComplex]
  refine Eq.trans (congrArg (boundedAboveMap _ _ _ _) (funext fun i => ?_))
    (boundedAboveMap_id (boundedAbove_stackFamily X.2 Y.2) isSlotAdditive_stackOp (Or.inl rfl))
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- Stacks of maps compose factor by factor. -/
@[reassoc]
theorem stackHom_comp {X X' X'' : TangleKom k (b + c)} {Y Y' Y'' : TangleKom k (a + b)}
    (f : X.1 ⟶ X'.1) (f' : X'.1 ⟶ X''.1) (g : Y.1 ⟶ Y'.1) (g' : Y'.1 ⟶ Y''.1) :
    stackHom f g ≫ stackHom f' g' = stackHom (f ≫ f') (g ≫ g') := by
  refine (boundedAboveMap_comp _ _ _ isSlotAdditive_stackOp (Or.inl rfl) _ _).trans ?_
  exact congrArg _ (funext fun
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl)

/-- Homotopic maps have homotopic stacks. -/
theorem nonempty_homotopy_stackHom {X X' : TangleKom k (b + c)} {Y Y' : TangleKom k (a + b)}
    {f f' : X.1 ⟶ X'.1} {g g' : Y.1 ⟶ Y'.1} (hf : Homotopy f f') (hg : Homotopy g g') :
    Nonempty (Homotopy (stackHom f g) (stackHom f' g')) :=
  nonempty_homotopy_boundedAboveMap _ _ isSlotAdditive_stackOp (Or.inl rfl) _ _ fun
    | ⟨0, _⟩ => hf
    | ⟨1, _⟩ => hg

/-- The entries of a stack of maps: the stacks of their entries. -/
theorem stackHom_summand {X X' : TangleKom k (b + c)} {Y Y' : TangleKom k (a + b)}
    (f : X.1 ⟶ X'.1) (g : Y.1 ⟶ Y'.1) {r : ℤ} (z : AboveIndex (stackFamily X.1 Y.1) r)
    (w : AboveIndex (stackFamily X'.1 Y'.1) r) :
    (stackHom f g).f r z w ≫ (stackSummandIso w.1).hom = (stackSummandIso z.1).hom ≫
      stackMap (slotEntry (slotHom f) (upperSummand z.1) (upperSummand w.1))
        (slotEntry (slotHom g) (lowerSummand z.1) (lowerSummand w.1)) := by
  refine (congrArg (· ≫ (stackSummandIso w.1).hom) (one_smul ℤ
    (aboveValue (stackOp a b c k) _ z.1 w.1))).trans ?_
  have key : ∀ (φ : (fun i => ((stackFamily X.1 Y.1 i).X (z.1 i).1).X (z.1 i).2) ⟶
      fun i => ((stackFamily X'.1 Y'.1 i).X (w.1 i).1).X (w.1 i).2),
      φ 0 = slotEntry (slotHom f) (upperSummand z.1) (upperSummand w.1) →
      φ 1 = slotEntry (slotHom g) (lowerSummand z.1) (lowerSummand w.1) →
      (stackOp a b c k).map φ ≫ (stackOp a b c k).map (summandSlotsIso w.1).hom =
        (stackSummandIso z.1).hom ≫
          stackMap (slotEntry (slotHom f) (upperSummand z.1) (upperSummand w.1))
            (slotEntry (slotHom g) (lowerSummand z.1) (lowerSummand w.1)) := by
    intro φ h₀ h₁
    rw [← h₀, ← h₁]
    refine ((stackOp a b c k).map_comp _ _).symm.trans
      (Eq.trans (congrArg (stackOp a b c k).map ?_) ((stackOp a b c k).map_comp _ _))
    exact stackSlots_hom_ext ((Category.comp_id (φ 0)).trans (Category.id_comp (φ 0)).symm)
      ((Category.comp_id (φ 1)).trans (Category.id_comp (φ 1)).symm)
  exact key _ rfl rfl

/-- The entries of a stack of maps between summands in any two degrees. -/
theorem stackHom_slotEntry {X X' : TangleKom k (b + c)} {Y Y' : TangleKom k (a + b)}
    (f : X.1 ⟶ X'.1) (g : Y.1 ⟶ Y'.1) (u : ComplexSummand (X.stack Y).1)
    (v : ComplexSummand (X'.stack Y').1) :
    slotEntry (slotHom (stackHom f g)) u v ≫ (stackSummandIso v.2.1).hom =
      (stackSummandIso u.2.1).hom ≫
        stackMap (slotEntry (slotHom f) (upperSummand u.2.1) (upperSummand v.2.1))
          (slotEntry (slotHom g) (lowerSummand u.2.1) (lowerSummand v.2.1)) := by
  obtain ⟨⟨p, hp⟩, z⟩ := u
  obtain ⟨⟨q, hq⟩, w⟩ := v
  by_cases h : p = q
  · subst h
    have h1 : slotEntry (slotHom (stackHom f g)) ⟨⟨p, hp⟩, z⟩ ⟨⟨p, hq⟩, w⟩ =
        (stackHom f g).f p z w := congrFun (congrFun (slotHom_self _ p) z) w
    exact (congrArg (· ≫ (stackSummandIso w.1).hom) h1).trans (stackHom_summand f g z w)
  · have h1 : slotEntry (slotHom (stackHom f g)) ⟨⟨p, hp⟩, z⟩ ⟨⟨q, hq⟩, w⟩ = 0 :=
      congrFun (congrFun (slotHom_of_ne _ h) z) w
    refine (congrArg (· ≫ (stackSummandIso w.1).hom) h1).trans (zero_comp.trans ?_)
    have e₁ := upperSummand_add_lowerSummand z
    have e₂ := upperSummand_add_lowerSummand w
    by_cases h₀ : ((upperSummand z.1).1 : ℤ) = (upperSummand w.1).1
    · have hne : ((lowerSummand z.1).1 : ℤ) ≠ (lowerSummand w.1).1 := fun hl =>
        h (e₁.symm.trans ((congrArg₂ (· + ·) h₀ hl).trans e₂))
      have h₁ : slotEntry (slotHom g) (lowerSummand z.1) (lowerSummand w.1) = 0 :=
        congrFun (congrFun (slotHom_of_ne g hne) _) _
      rw [h₁, stackMap_zero_right]
      exact comp_zero.symm
    · have h₁ : slotEntry (slotHom f) (upperSummand z.1) (upperSummand w.1) = 0 :=
        congrFun (congrFun (slotHom_of_ne f h₀) _) _
      rw [h₁, stackMap_zero_left]
      exact comp_zero.symm

/-- A triple of summands that is not met by the summands of `(X ⊗ Y) ⊗ Z` is zero. -/
theorem isZero_tripleObj_of_upper {X : TangleKom k (c + d)} {Y : TangleKom k (b + c)}
    {Z : TangleKom k (a + b)} (r : ℤ) (t : TripleSummand X.1 Y.1 Z.1 r)
    (ht : ∀ z : AboveIndex (stackFamily (X.stack Y).1 Z.1) r,
      (⟨(upperSummand (upperSummand z.1).2.1, lowerSummand (upperSummand z.1).2.1,
          lowerSummand z.1), by
        have e₁ := upperSummand_add_lowerSummand z
        have e₂ := upperSummand_add_lowerSummand (upperSummand z.1).2
        change ((upperSummand (upperSummand z.1).2.1).1 : ℤ) +
          (lowerSummand (upperSummand z.1).2.1).1 + (lowerSummand z.1).1 = r
        omega⟩ : TripleSummand X.1 Y.1 Z.1 r) ≠ t) : IsZero (tripleObj t) := by
  obtain ⟨⟨x, y, w⟩, rfl⟩ := t
  let v : AboveIndex (stackFamily X.1 Y.1) ((x.1 : ℤ) + y.1) :=
    ⟨pairSummand x y, Fin.sum_univ_two _⟩
  by_cases h : IsZero ((X.stack Y).1.X ((x.1 : ℤ) + y.1))
  · exact ((stackBot d ((Z.1.X w.1).X w.2)).map_isZero
      ((Mat_.isZero_summand h v).of_iso (stackSummandIso v.1).symm)).of_iso (stackAssoc _ _ _)
  · exact (ht ⟨pairSummand ⟨⟨_, h⟩, v⟩ w, Fin.sum_univ_two _⟩ rfl).elim

/-- A triple of summands that is not met by the summands of `X ⊗ (Y ⊗ Z)` is zero. -/
theorem isZero_tripleObj_of_lower {X : TangleKom k (c + d)} {Y : TangleKom k (b + c)}
    {Z : TangleKom k (a + b)} (r : ℤ) (t : TripleSummand X.1 Y.1 Z.1 r)
    (ht : ∀ z : AboveIndex (stackFamily X.1 (Y.stack Z).1) r,
      (⟨(upperSummand z.1, upperSummand (lowerSummand z.1).2.1,
          lowerSummand (lowerSummand z.1).2.1), by
        have e₁ := upperSummand_add_lowerSummand z
        have e₂ := upperSummand_add_lowerSummand (lowerSummand z.1).2
        change ((upperSummand z.1).1 : ℤ) + (upperSummand (lowerSummand z.1).2.1).1 +
          (lowerSummand (lowerSummand z.1).2.1).1 = r
        omega⟩ : TripleSummand X.1 Y.1 Z.1 r) ≠ t) : IsZero (tripleObj t) := by
  obtain ⟨⟨x, y, w⟩, rfl⟩ := t
  let v : AboveIndex (stackFamily Y.1 Z.1) ((y.1 : ℤ) + w.1) :=
    ⟨pairSummand y w, Fin.sum_univ_two _⟩
  by_cases h : IsZero ((Y.stack Z).1.X ((y.1 : ℤ) + w.1))
  · exact (stackTop a ((X.1.X x.1).X x.2)).map_isZero
      ((Mat_.isZero_summand h v).of_iso (stackSummandIso v.1).symm)
  · exact (ht ⟨pairSummand x ⟨⟨_, h⟩, v⟩,
      (Fin.sum_univ_two _).trans (add_assoc _ _ _).symm⟩ rfl).elim

/-- The associativity of stacking is natural in the three factors. -/
@[reassoc]
theorem stackComplexAssocIso_naturality {X X' : TangleKom k (c + d)} {Y Y' : TangleKom k (b + c)}
    {Z Z' : TangleKom k (a + b)} (f : X.1 ⟶ X'.1) (g : Y.1 ⟶ Y'.1) (h : Z.1 ⟶ Z'.1) :
    (stackComplexAssocIso (Or.inl rfl) X.2 Y.2 Z.2).hom ≫ stackHom (X := X.stack Y)
        (X' := X'.stack Y') (stackHom f g) h =
      stackHom (Y := Y.stack Z) (Y' := Y'.stack Z') f (stackHom g h) ≫
        (stackComplexAssocIso (Or.inl rfl) X'.2 Y'.2 Z'.2).hom := by
  classical
  refine HomologicalComplex.hom_ext _ _ fun r => ?_
  refine correspondenceMat_naturality
    (T := TripleSummand X.1 Y.1 Z.1) (T' := TripleSummand X'.1 Y'.1 Z'.1)
    (O := fun _ t => tripleObj t) (O' := fun _ t => tripleObj t)
    _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
    (fun r t t' => stackMap (slotEntry (slotHom f) t.1.1 t'.1.1)
      (stackMap (slotEntry (slotHom g) t.1.2.1 t'.1.2.1)
        (slotEntry (slotHom h) t.1.2.2 t'.1.2.2))) _ _ r ?_ ?_
  · intro r z w h
    have e := congrArg Subtype.val h
    simp only [Prod.mk.injEq] at e
    exact Subtype.ext (summands_ext (complexSummand_stack_ext e.1 e.2.1) e.2.2)
  · intro r z w h
    have e := congrArg Subtype.val h
    simp only [Prod.mk.injEq] at e
    exact Subtype.ext (summands_ext e.1 (complexSummand_stack_ext e.2.1 e.2.2))
  · exact isZero_tripleObj_of_upper
  · exact isZero_tripleObj_of_lower
  · intro z w
    refine comp_trans_hom_eq (stackHom_summand f (stackHom g h) z w) ?_
    exact (stackMap_comp _ _ _ _).trans ((congrArg₂ stackMap
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      (stackHom_slotEntry g h _ _)).trans (stackMap_comp _ _ _ _).symm)
  · intro z w
    refine comp_trans_hom_eq (stackHom_summand (stackHom f g) h z w)
      (comp_trans_hom_eq (v := stackMap
        (stackMap (slotEntry (slotHom f) (upperSummand (upperSummand z.1).2.1)
            (upperSummand (upperSummand w.1).2.1))
          (slotEntry (slotHom g) (lowerSummand (upperSummand z.1).2.1)
            (lowerSummand (upperSummand w.1).2.1)))
        (slotEntry (slotHom h) (lowerSummand z.1) (lowerSummand w.1))) ?_ ?_)
    · exact (stackMap_comp _ _ _ _).trans ((congrArg₂ stackMap (stackHom_slotEntry f g _ _)
        ((Category.comp_id _).trans (Category.id_comp _).symm)).trans
          (stackMap_comp _ _ _ _).symm)
    · exact stackAssoc_inv_naturality _ _ _

end FoamCat

end
