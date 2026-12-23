/-
The pentagon of the associativity of stacking of complexes of tangles.
-/
import Canon.Lemmas.FoamCategories.Kirby.StackCalculus
import Canon.Lemmas.FoamCategories.Kirby.StackPentagon
import Canon.Lemmas.MatrixFactorization.SplitTransfer

/-!
# The pentagon of stacking of complexes

A chain map is described on labelled summands: the summands of both complexes are labelled by
objects of one family, the missed ones being zero, and the map joins equal labels by the
identity.  Such maps compose and stack, and the associator is one of them, so the pentagon of
complexes follows from that of smoothings.

## Main definitions

* `FoamCat.Labelling`: the summands of a complex labelled by the members of a family.
* `FoamCat.Matches`: a chain map joins equal labels by the identity.

## Main results

* `FoamCat.stackComplexAssocIso_pentagon`: the pentagon.
-/

open CategoryTheory Limits BarNatan
open MatrixFactorization (familyDelta familyDelta_of_ne)

noncomputable section

namespace FoamCat

section Generic

variable {A : Type*} [Category A] [Preadditive A] {c : ComplexShape ℤ} {T T' : Type}

/-- Between equal members it is the identification. -/
theorem familyDelta_of_eq (O : T → A) {t t' : T} (h : t = t') :
    familyDelta O t t' = eqToHom (congrArg O h) := by
  rw [familyDelta, dif_pos h]

/-- Isomorphic families along an injection have the same identity entries. -/
theorem familyDelta_naturality {O : T → A} {O' : T' → A} {f : T → T'} (hf : Function.Injective f)
    (w : ∀ t, O t ≅ O' (f t)) (t t' : T) :
    familyDelta O t t' ≫ (w t').hom = (w t).hom ≫ familyDelta O' (f t) (f t') := by
  by_cases h : t = t'
  · subst h
    rw [familyDelta_of_eq O rfl, familyDelta_of_eq O' rfl]
    simp
  · rw [familyDelta_of_ne O h, familyDelta_of_ne O' fun e => h (hf e), zero_comp, comp_zero]

/-- The entries of a matrix of a correspondence, as identity entries of the family. -/
theorem correspondenceMat_comp_hom {κ : Type*} {c' : ComplexShape κ}
    {K L : HomologicalComplex (Mat_ A) c'} {S : κ → Type} {O : ∀ r, S r → A}
    (ρ : ∀ r, (K.X r).ι → S r) (σ : ∀ r, (L.X r).ι → S r)
    (u : ∀ r a, (K.X r).X a ≅ O r (ρ r a)) (v : ∀ r b, (L.X r).X b ≅ O r (σ r b)) (r : κ)
    (a : (K.X r).ι) (b : (L.X r).ι) :
    HomologicalComplex.correspondenceMat ρ σ u v r a b ≫ (v r b).hom =
      (u r a).hom ≫ familyDelta (O r) (ρ r a) (σ r b) := by
  by_cases hl : ρ r a = σ r b
  · rw [HomologicalComplex.correspondenceMat_apply ρ σ u v hl, familyDelta_of_eq _ hl]
    simp
  · rw [HomologicalComplex.correspondenceMat_apply_of_ne ρ σ u v hl, familyDelta_of_ne _ hl]
    simp

/-- The summands of a complex labelled, without repetition, by members of a family, of which the
members that are missed are zero. -/
structure Labelling (K : HomologicalComplex (Mat_ A) c) (O : T → A) where
  /-- The label of a summand. -/
  label : ComplexSummand K → T
  /-- A summand is its label. -/
  iso : ∀ x, (K.X x.1).X x.2 ≅ O (label x)
  /-- Labels do not repeat. -/
  injective : Function.Injective label
  /-- Missed members are zero. -/
  isZero : ∀ t, (∀ x, label x ≠ t) → IsZero (O t)

/-- A complex labelled by its own summands. -/
def Labelling.self (K : HomologicalComplex (Mat_ A) c) :
    Labelling K fun x : ComplexSummand K => (K.X x.1).X x.2 where
  label x := x
  iso _ := Iso.refl _
  injective _ _ h := h
  isZero t h := (h t rfl).elim

/-- A labelling renamed along a bijection of the labels and isomorphisms of their objects. -/
def Labelling.map {K : HomologicalComplex (Mat_ A) c} {O : T → A} (ρ : Labelling K O) (e : T ≃ T')
    {O' : T' → A} (w : ∀ t, O t ≅ O' (e t)) : Labelling K O' where
  label x := e (ρ.label x)
  iso x := ρ.iso x ≪≫ w (ρ.label x)
  injective := e.injective.comp ρ.injective
  isZero t ht := by
    obtain ⟨s, rfl⟩ := e.surjective t
    exact (ρ.isZero s fun x hx => ht x (congrArg e hx)).of_iso (w s).symm

variable {K L M : HomologicalComplex (Mat_ A) c} {O : T → A}

/-- A chain map joins equal labels by the identity and different ones by zero. -/
def Matches (f : K ⟶ L) (ρ : Labelling K O) (σ : Labelling L O) : Prop :=
  ∀ x y, slotEntry (slotHom f) x y ≫ (σ.iso y).hom =
    (ρ.iso x).hom ≫ familyDelta O (ρ.label x) (σ.label y)

/-- The identity matches a labelling with itself. -/
theorem matches_id (ρ : Labelling K O) : Matches (𝟙 K) ρ ρ := by
  intro x y
  rw [← summandId_eq_slotEntry, summandId]
  by_cases h : x = y
  · subst h
    rw [dif_pos rfl, familyDelta_of_eq O rfl]
    simp
  · rw [dif_neg h, familyDelta_of_ne O fun e => h (ρ.injective e), zero_comp, comp_zero]

variable {f : K ⟶ L} {g : L ⟶ M} {ρ : Labelling K O} {σ : Labelling L O} {τ : Labelling M O}

/-- Matching maps stay matching after renaming the labels. -/
theorem Matches.map (hf : Matches f ρ σ) (e : T ≃ T') {O' : T' → A} (w : ∀ t, O t ≅ O' (e t)) :
    Matches f (ρ.map e w) (σ.map e w) :=
  fun x y => comp_trans_hom_eq (hf x y) (familyDelta_naturality e.injective w _ _)

/-- Matching maps compose. -/
theorem Matches.comp (hf : Matches f ρ σ) (hg : Matches g σ τ) : Matches (f ≫ g) ρ τ := by
  classical
  intro x z
  by_cases hy : ∃ y, σ.label y = ρ.label x
  swap
  · push Not at hy
    exact ((σ.isZero _ hy).of_iso (ρ.iso x)).eq_of_src _ _
  obtain ⟨y, hy⟩ := hy
  have key : slotEntry (slotHom f) x y ≫ slotEntry (slotHom g) y z ≫ (τ.iso z).hom =
      (ρ.iso x).hom ≫ familyDelta O (ρ.label x) (τ.label z) := by
    rw [hg y z, ← Category.assoc, hf x y, Category.assoc, familyDelta_of_eq O hy.symm]
    have h₂ : ∀ (t₀ : T) (h₀ : t₀ = σ.label y),
        eqToHom (congrArg O h₀) ≫ familyDelta O (σ.label y) (τ.label z) =
          familyDelta O t₀ (τ.label z) := by
      rintro _ rfl
      simp
    rw [h₂ _ hy.symm]
  rw [← key]
  obtain ⟨⟨p, hp⟩, a⟩ := x
  obtain ⟨⟨q, hq⟩, e⟩ := z
  obtain ⟨⟨m, hm⟩, b⟩ := y
  by_cases hpq : p = q
  · subst hpq
    have h1 : slotEntry (slotHom (f ≫ g)) ⟨⟨p, hp⟩, a⟩ ⟨⟨p, hq⟩, e⟩ =
        ∑ b', f.f p a b' ≫ g.f p b' e :=
      (congrFun (congrFun (slotHom_self (f ≫ g) p) a) e).trans (Mat_.comp_apply _ _ a e)
    refine (congrArg (· ≫ _) h1).trans ((Preadditive.sum_comp _ _ _).trans ?_)
    have hz : ∀ b', (∀ h : ¬ IsZero (L.X p),
        σ.label ⟨⟨p, h⟩, b'⟩ ≠ ρ.label ⟨⟨p, hp⟩, a⟩) →
        (f.f p a b' ≫ g.f p b' e) ≫ (τ.iso ⟨⟨p, hq⟩, e⟩).hom = 0 := by
      intro b' hb'
      suffices h0 : f.f p a b' = 0 by simp [h0]
      by_cases h : IsZero (L.X p)
      · exact (Mat_.isZero_summand h b').eq_of_tgt _ _
      · have hh := hf ⟨⟨p, hp⟩, a⟩ ⟨⟨p, h⟩, b'⟩
        rw [familyDelta_of_ne O (Ne.symm (hb' h)), comp_zero] at hh
        have h2 : slotEntry (slotHom f) ⟨⟨p, hp⟩, a⟩ ⟨⟨p, h⟩, b'⟩ = f.f p a b' :=
          congrFun (congrFun (slotHom_self f p) a) b'
        rw [h2] at hh
        exact (Preadditive.IsIso.comp_right_eq_zero _ _).1 hh
    by_cases hmp : m = p
    · subst hmp
      rw [Finset.sum_eq_single b (fun b' _ hne => hz b' fun h e' => hne
        (eq_of_heq (Sigma.mk.inj (σ.injective (e'.trans hy.symm))).2)) (by simp)]
      rw [Category.assoc]
      exact congrArg₂ (· ≫ ·) (congrFun (congrFun (slotHom_self f m) a) b).symm
        (congrArg (· ≫ _) (congrFun (congrFun (slotHom_self g m) b) e).symm)
    · rw [Finset.sum_eq_zero fun b' _ => hz b' fun h e' => hmp (congrArg (fun u => (u.1 : ℤ))
        (σ.injective (e'.trans hy.symm))).symm]
      have h0 : slotEntry (slotHom f) ⟨⟨p, hp⟩, a⟩ ⟨⟨m, hm⟩, b⟩ = 0 :=
        congrFun (congrFun (slotHom_of_ne f (Ne.symm hmp)) a) b
      exact ((congrArg (· ≫ _) h0).trans zero_comp).symm
  · have h1 : slotEntry (slotHom (f ≫ g)) ⟨⟨p, hp⟩, a⟩ ⟨⟨q, hq⟩, e⟩ = 0 :=
      congrFun (congrFun (slotHom_of_ne (f ≫ g) hpq) a) e
    refine ((congrArg (· ≫ _) h1).trans zero_comp).trans ?_
    by_cases hmp : p = m
    · have h0 : slotEntry (slotHom g) ⟨⟨m, hm⟩, b⟩ ⟨⟨q, hq⟩, e⟩ = 0 :=
        congrFun (congrFun (slotHom_of_ne g (hmp ▸ hpq)) b) e
      exact ((congrArg (fun u => _ ≫ u ≫ _) h0).trans (by simp)).symm
    · have h0 : slotEntry (slotHom f) ⟨⟨p, hp⟩, a⟩ ⟨⟨m, hm⟩, b⟩ = 0 :=
        congrFun (congrFun (slotHom_of_ne f hmp) a) b
      exact ((congrArg (· ≫ _) h0).trans zero_comp).symm

/-- The same labelling up to the names of equal objects. -/
def Labelling.Same (ρ ρ' : Labelling K O) : Prop :=
  ∀ x, ∃ h : ρ.label x = ρ'.label x, (ρ.iso x).hom ≫ eqToHom (congrArg O h) = (ρ'.iso x).hom

/-- A matching map matches the same labellings. -/
theorem Matches.congr (hf : Matches f ρ σ) {ρ' : Labelling K O} {σ' : Labelling L O}
    (hρ : ρ.Same ρ') (hσ : σ.Same σ') : Matches f ρ' σ' := by
  intro x y
  obtain ⟨h, hu⟩ := hρ x
  obtain ⟨h', hv⟩ := hσ y
  rw [← hu, ← hv, ← Category.assoc, hf x y, Category.assoc, Category.assoc]
  have : ∀ (t₀ t₁ : T) (h : ρ.label x = t₀) (h' : σ.label y = t₁),
      familyDelta O (ρ.label x) (σ.label y) ≫ eqToHom (congrArg O h') =
        eqToHom (congrArg O h) ≫ familyDelta O t₀ t₁ := by
    rintro _ _ rfl rfl
    simp
  rw [this _ _ h h']

/-- A chain map is determined by two labellings it matches. -/
theorem Matches.eq (hf : Matches f ρ σ) {f' : K ⟶ L} (hf' : Matches f' ρ σ) : f = f' := by
  ext p a b
  by_cases h₁ : IsZero (K.X p)
  · exact (Mat_.isZero_summand h₁ a).eq_of_src _ _
  by_cases h₂ : IsZero (L.X p)
  · exact (Mat_.isZero_summand h₂ b).eq_of_tgt _ _
  rw [← cancel_mono (σ.iso ⟨⟨p, h₂⟩, b⟩).hom]
  have e : ∀ f : K ⟶ L, slotEntry (slotHom f) ⟨⟨p, h₁⟩, a⟩ ⟨⟨p, h₂⟩, b⟩ = f.f p a b :=
    fun f => congrFun (congrFun (slotHom_self f p) a) b
  exact (congrArg (· ≫ _) (e f)).symm.trans
    ((hf _ _).trans ((hf' _ _).symm.trans (congrArg (· ≫ _) (e f'))))

end Generic

variable {k : Type} [CommRing k] {a b c d e : ℕ}

/-- A stack labelled by the pairs of labels of its factors. -/
def Labelling.stack {T T' : Type} {X : TangleKom k (b + c)} {Y : TangleKom k (a + b)}
    {O : T → ShiftedDotted k (b + c)} {O' : T' → ShiftedDotted k (a + b)}
    (ρ : Labelling X.1 O) (ρ' : Labelling Y.1 O') :
    Labelling (X.stack Y).1 fun t : T × T' => stackObj (O t.1) (O' t.2) where
  label z := (ρ.label (upperSummand z.2.1), ρ'.label (lowerSummand z.2.1))
  iso z := stackSummandIso z.2.1 ≪≫ stackIso (ρ.iso _) (ρ'.iso _)
  injective z w h := complexSummand_stack_ext (hc := Or.inl rfl) (hX := X.2) (hY := Y.2)
    (u := z) (v := w) (ρ.injective (congrArg Prod.fst h)) (ρ'.injective (congrArg Prod.snd h))
  isZero := by
    classical
    rintro ⟨t, t'⟩ ht
    by_cases hx : ∃ x, ρ.label x = t
    swap
    · push Not at hx
      exact (stackBot c (O' t')).map_isZero (ρ.isZero t hx)
    by_cases hy : ∃ y, ρ'.label y = t'
    swap
    · push Not at hy
      exact (stackTop a (O t)).map_isZero (ρ'.isZero t' hy)
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    let v : AboveIndex (stackFamily X.1 Y.1) ((x.1 : ℤ) + y.1) :=
      ⟨pairSummand x y, Fin.sum_univ_two _⟩
    by_cases h : IsZero ((X.stack Y).1.X ((x.1 : ℤ) + y.1))
    · exact ((Mat_.isZero_summand h v).of_iso (stackSummandIso v.1).symm).of_iso
        (stackIso (ρ.iso x) (ρ'.iso y)).symm
    · exact (ht ⟨⟨_, h⟩, v⟩ rfl).elim

/-- Stacked identity entries are the identity entries of the pairs. -/
theorem stackMap_familyDelta {T T' : Type} (O : T → ShiftedDotted k (b + c))
    (O' : T' → ShiftedDotted k (a + b)) (t : T × T') (u : T × T') :
    stackMap (familyDelta O t.1 u.1) (familyDelta O' t.2 u.2) =
      familyDelta (fun t : T × T' => stackObj (O t.1) (O' t.2)) t u := by
  obtain ⟨s, s'⟩ := t
  obtain ⟨t, t'⟩ := u
  by_cases h : s = t
  · subst h
    by_cases h' : s' = t'
    · subst h'
      rw [familyDelta_of_eq O rfl, familyDelta_of_eq O' rfl, familyDelta_of_eq _ rfl]
      exact stackMap_id _ _
    · rw [familyDelta_of_ne O' h', stackMap_zero_right,
        familyDelta_of_ne _ fun e => h' (congrArg Prod.snd e)]
  · rw [familyDelta_of_ne O h, stackMap_zero_left,
      familyDelta_of_ne _ fun e => h (congrArg Prod.fst e)]

/-- Stacks of matching maps match. -/
theorem Matches.stack {T T' : Type} {X X' : TangleKom k (b + c)} {Y Y' : TangleKom k (a + b)}
    {O : T → ShiftedDotted k (b + c)} {O' : T' → ShiftedDotted k (a + b)} {f : X.1 ⟶ X'.1}
    {g : Y.1 ⟶ Y'.1} {ρ : Labelling X.1 O} {σ : Labelling X'.1 O} {ρ' : Labelling Y.1 O'}
    {σ' : Labelling Y'.1 O'} (hf : Matches f ρ σ) (hg : Matches g ρ' σ') :
    Matches (stackHom f g) (ρ.stack ρ') (σ.stack σ') := by
  intro z w
  refine comp_trans_hom_eq (stackHom_slotEntry f g z w) ?_
  refine (stackMap_comp _ _ _ _).trans ((congrArg₂ stackMap (hf _ _) (hg _ _)).trans
    ((stackMap_comp _ _ _ _).symm.trans (congrArg (_ ≫ ·)
      (stackMap_familyDelta O O' ((ρ.stack ρ').label z) ((σ.stack σ').label w)))))

/-- The associator matches the two bracketings of a triple of labels. -/
theorem matches_stackComplexAssocIso {T T' T'' : Type} {X : TangleKom k (c + d)}
    {Y : TangleKom k (b + c)} {Z : TangleKom k (a + b)} {O : T → ShiftedDotted k (c + d)}
    {O' : T' → ShiftedDotted k (b + c)} {O'' : T'' → ShiftedDotted k (a + b)}
    (ρ : Labelling X.1 O) (ρ' : Labelling Y.1 O') (ρ'' : Labelling Z.1 O'') :
    Matches (stackComplexAssocIso (Or.inl rfl) X.2 Y.2 Z.2).hom (ρ.stack (ρ'.stack ρ''))
      (((ρ.stack ρ').stack ρ'').map (Equiv.prodAssoc T T' T'')
        fun t => (stackAssoc (O t.1.1) (O' t.1.2) (O'' t.2)).symm) := by
  classical
  intro z w
  obtain ⟨⟨p, hp⟩, z⟩ := z
  obtain ⟨⟨q, hq⟩, w⟩ := w
  by_cases h : p = q
  swap
  · have h0 : slotEntry (slotHom (stackComplexAssocIso (Or.inl rfl) X.2 Y.2 Z.2).hom)
        ⟨⟨p, hp⟩, z⟩ ⟨⟨q, hq⟩, w⟩ = 0 := congrFun (congrFun (slotHom_of_ne _ h) z) w
    refine (congrArg (· ≫ _) h0).trans (zero_comp.trans ?_)
    rw [familyDelta_of_ne _ fun hl => h ?_, comp_zero]
    have e₁ : ((upperSummand z.1).1 : ℤ) = (upperSummand (upperSummand w.1).2.1).1 :=
      congrArg (fun u => (u.1 : ℤ)) (ρ.injective (congrArg (fun t => t.1) hl))
    have e₂ : ((upperSummand (lowerSummand z.1).2.1).1 : ℤ) =
        (lowerSummand (upperSummand w.1).2.1).1 :=
      congrArg (fun u => (u.1 : ℤ)) (ρ'.injective (congrArg (fun t => t.2.1) hl))
    have e₃ : ((lowerSummand (lowerSummand z.1).2.1).1 : ℤ) = (lowerSummand w.1).1 :=
      congrArg (fun u => (u.1 : ℤ)) (ρ''.injective (congrArg (fun t => t.2.2) hl))
    have a₁ := upperSummand_add_lowerSummand z
    have a₂ := upperSummand_add_lowerSummand (lowerSummand z.1).2
    have b₁ := upperSummand_add_lowerSummand w
    have b₂ := upperSummand_add_lowerSummand (upperSummand w.1).2
    dsimp only at a₁ b₁
    omega
  subst h
  have h0 : slotEntry (slotHom (stackComplexAssocIso (Or.inl rfl) X.2 Y.2 Z.2).hom)
      ⟨⟨p, hp⟩, z⟩ ⟨⟨p, hq⟩, w⟩ = (stackComplexAssocIso (Or.inl rfl) X.2 Y.2 Z.2).hom.f p z w :=
    congrFun (congrFun (slotHom_self _ p) z) w
  let uz := stackSummandIso z.1 ≪≫ stackIso (Iso.refl _) (stackSummandIso (lowerSummand z.1).2.1)
  let uw := stackSummandIso w.1 ≪≫
    stackIso (stackSummandIso (upperSummand w.1).2.1) (Iso.refl _) ≪≫ (stackAssoc _ _ _).symm
  let Tc := ComplexSummand X.1 × ComplexSummand Y.1 × ComplexSummand Z.1
  let Oc : Tc → ShiftedDotted k (a + d) := fun t => stackObj ((X.1.X t.1.1).X t.1.2)
    (stackObj ((Y.1.X t.2.1.1).X t.2.1.2) ((Z.1.X t.2.2.1).X t.2.2.2))
  let lz : Tc := (upperSummand z.1, upperSummand (lowerSummand z.1).2.1,
    lowerSummand (lowerSummand z.1).2.1)
  let lw : Tc := (upperSummand (upperSummand w.1).2.1, lowerSummand (upperSummand w.1).2.1,
    lowerSummand w.1)
  have h1 : (stackComplexAssocIso (Or.inl rfl) X.2 Y.2 Z.2).hom.f p z w ≫ uw.hom =
      uz.hom ≫ familyDelta Oc lz lw := by
    change HomologicalComplex.correspondenceMat _ _ _ _ p z w ≫ _ = _
    refine (correspondenceMat_comp_hom _ _ _ _ p z w).trans (congrArg (uz.hom ≫ ·) ?_)
    refine (Category.comp_id _).symm.trans ((familyDelta_naturality (O' := Oc)
      Subtype.val_injective (fun t => Iso.refl (tripleObj t)) _ _).trans (Category.id_comp _))
  refine (congrArg (· ≫ _) h0).trans ?_
  let f : Tc → T × T' × T'' := fun t => (ρ.label t.1, ρ'.label t.2.1, ρ''.label t.2.2)
  have hf : Function.Injective f := fun t t' e => Prod.ext (ρ.injective (congrArg (·.1) e))
    (Prod.ext (ρ'.injective (congrArg (·.2.1) e)) (ρ''.injective (congrArg (·.2.2) e)))
  have hn := familyDelta_naturality (O := Oc)
    (O' := fun t : T × T' × T'' => stackObj (O t.1) (stackObj (O' t.2.1) (O'' t.2.2)))
    hf (fun t => stackIso (ρ.iso _) (stackIso (ρ'.iso _) (ρ''.iso _))) lz lw
  have hcomb := comp_trans_hom_eq h1 hn
  have eu : (uz ≪≫ stackIso (ρ.iso lz.1) (stackIso (ρ'.iso lz.2.1) (ρ''.iso lz.2.2))).hom =
      ((ρ.stack (ρ'.stack ρ'')).iso ⟨⟨p, hp⟩, z⟩).hom :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((stackMap_comp _ _ _ _).trans
      (congrArg (stackMap · _) (Category.id_comp _))))
  have ew : (uw ≪≫ stackIso (ρ.iso lw.1) (stackIso (ρ'.iso lw.2.1) (ρ''.iso lw.2.2))).hom =
      ((((ρ.stack ρ').stack ρ'').map (Equiv.prodAssoc T T' T'')
        (O' := fun t : T × T' × T'' => stackObj (O t.1) (stackObj (O' t.2.1) (O'' t.2.2)))
        fun t => (stackAssoc (O t.1.1) (O' t.1.2) (O'' t.2)).symm).iso ⟨⟨p, hq⟩, w⟩).hom := by
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (stackAssoc_inv_naturality _ _ _).symm).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_))))
    exact (stackMap_comp _ _ _ _).trans (congrArg (stackMap _) (Category.id_comp _))
  exact (congrArg (_ ≫ ·) ew).symm.trans (hcomb.trans (congrArg (· ≫ _) eu))

/-- The pentagon of stacking of smoothings, for the inverse associators. -/
theorem stackAssoc_pentagon_inv (X : ShiftedDotted k (d + e)) (Y : ShiftedDotted k (c + d))
    (Z : ShiftedDotted k (b + c)) (W : ShiftedDotted k (a + b)) :
    (stackAssoc (stackObj X Y) Z W).inv ≫ (stackAssoc X Y (stackObj Z W)).inv =
      stackMap (stackAssoc X Y Z).inv (𝟙 W) ≫ (stackAssoc X (stackObj Y Z) W).inv ≫
        stackMap (𝟙 X) (stackAssoc Y Z W).inv := by
  have h : stackAssoc X Y (stackObj Z W) ≪≫ stackAssoc (stackObj X Y) Z W =
      stackIso (Iso.refl X) (stackAssoc Y Z W) ≪≫ stackAssoc X (stackObj Y Z) W ≪≫
        stackIso (stackAssoc X Y Z) (Iso.refl W) :=
    Iso.ext (stackAssoc_pentagon X Y Z W)
  exact (congrArg Iso.inv h).trans (Category.assoc _ _ _)

/-- The pentagon, after a map to a stack of two stacks. -/
theorem comp_stackAssoc_pentagon_inv {A : ShiftedDotted k (a + e)} {P : ShiftedDotted k (b + e)}
    {Q W : ShiftedDotted k (a + b)} (X : ShiftedDotted k (d + e)) (Y : ShiftedDotted k (c + d))
    (Z : ShiftedDotted k (b + c)) (i : A ⟶ stackObj P Q)
    (p : P ⟶ stackObj (stackObj X Y) Z) (q : Q ⟶ W) :
    ((i ≫ stackMap p q) ≫ (stackAssoc (stackObj X Y) Z W).inv) ≫
        (stackAssoc X Y (stackObj Z W)).inv =
      ((i ≫ stackMap (p ≫ (stackAssoc X Y Z).inv) q) ≫ (stackAssoc X (stackObj Y Z) W).inv) ≫
        stackMap (𝟙 X) (stackAssoc Y Z W).inv := by
  simp only [Category.assoc]
  rw [stackAssoc_pentagon_inv, ← Category.assoc (stackMap p q), stackMap_comp, Category.comp_id]

section Pentagon

variable {T₁ T₂ T₃ T₄ : Type} {X : TangleKom k (d + e)} {Y : TangleKom k (c + d)}
  {Z : TangleKom k (b + c)} {W : TangleKom k (a + b)} (O₁ : T₁ → ShiftedDotted k (d + e))
  (O₂ : T₂ → ShiftedDotted k (c + d)) (O₃ : T₃ → ShiftedDotted k (b + c))
  (O₄ : T₄ → ShiftedDotted k (a + b))

/-- The stack of four labels, bracketed to the lower end. -/
abbrev quadObj (t : T₁ × T₂ × T₃ × T₄) : ShiftedDotted k (a + e) :=
  stackObj (O₁ t.1) (stackObj (O₂ t.2.1) (stackObj (O₃ t.2.2.1) (O₄ t.2.2.2)))

variable {O₁ O₂ O₃ O₄}

/-- The two sides of the pentagon match the same labellings. -/
theorem stackComplexAssocIso_pentagon_of_labelling (x : Labelling X.1 O₁) (y : Labelling Y.1 O₂)
    (z : Labelling Z.1 O₃) (w : Labelling W.1 O₄) :
    (stackComplexAssocIso (Or.inl rfl) X.2 Y.2 (Z.stack W).2).hom ≫
        (stackComplexAssocIso (Or.inl rfl) (X.stack Y).2 Z.2 W.2).hom =
      stackHom (Y := Y.stack (Z.stack W)) (Y' := (Y.stack Z).stack W) (𝟙 X.1)
          (stackComplexAssocIso (Or.inl rfl) Y.2 Z.2 W.2).hom ≫
        (stackComplexAssocIso (Or.inl rfl) X.2 (Y.stack Z).2 W.2).hom ≫
        stackHom (X := X.stack (Y.stack Z)) (X' := (X.stack Y).stack Z)
          (stackComplexAssocIso (Or.inl rfl) X.2 Y.2 Z.2).hom (𝟙 W.1) := by
  have hL : Matches _ _ _ := (matches_stackComplexAssocIso x y (z.stack w)).comp
    ((matches_stackComplexAssocIso (x.stack y) z w).map (Equiv.prodAssoc T₁ T₂ (T₃ × T₄))
      (O' := quadObj O₁ O₂ O₃ O₄)
      fun t => (stackAssoc (O₁ t.1.1) (O₂ t.1.2) (stackObj (O₃ t.2.1) (O₄ t.2.2))).symm)
  have h₁ := Matches.stack (Y := Y.stack (Z.stack W)) (Y' := (Y.stack Z).stack W)
    (matches_id x) (matches_stackComplexAssocIso y z w)
  have h₂ := (matches_stackComplexAssocIso x (y.stack z) w).map
    ((Equiv.refl T₁).prodCongr (Equiv.prodAssoc T₂ T₃ T₄)) (O' := quadObj O₁ O₂ O₃ O₄)
    fun t => stackIso (Iso.refl (O₁ t.1))
      (stackAssoc (O₂ t.2.1.1) (O₃ t.2.1.2) (O₄ t.2.2)).symm
  have h₂' := h₂.congr
    (ρ' := x.stack (((y.stack z).stack w).map (Equiv.prodAssoc T₂ T₃ T₄)
      (O' := fun t : T₂ × T₃ × T₄ => stackObj (O₂ t.1) (stackObj (O₃ t.2.1) (O₄ t.2.2)))
      fun t => (stackAssoc (O₂ t.1.1) (O₃ t.1.2) (O₄ t.2)).symm))
    (fun u => ⟨rfl, by
      refine (Category.comp_id _).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
      exact (stackMap_comp _ _ _ _).trans (congrArg (stackMap · _) (Category.comp_id _))⟩)
    (fun u => ⟨rfl, Category.comp_id _⟩)
  have h₃ := ((Matches.stack (X := X.stack (Y.stack Z)) (X' := (X.stack Y).stack Z)
    (matches_stackComplexAssocIso x y z) (matches_id w)).map
    (Equiv.prodAssoc T₁ (T₂ × T₃) T₄)
    (O' := fun t : T₁ × (T₂ × T₃) × T₄ => stackObj (O₁ t.1)
      (stackObj (stackObj (O₂ t.2.1.1) (O₃ t.2.1.2)) (O₄ t.2.2)))
    fun t => (stackAssoc (O₁ t.1.1) (stackObj (O₂ t.1.2.1) (O₃ t.1.2.2)) (O₄ t.2)).symm).map
    ((Equiv.refl T₁).prodCongr (Equiv.prodAssoc T₂ T₃ T₄)) (O' := quadObj O₁ O₂ O₃ O₄)
    fun t => stackIso (Iso.refl (O₁ t.1))
      (stackAssoc (O₂ t.2.1.1) (O₃ t.2.1.2) (O₄ t.2.2)).symm
  refine Matches.eq ?_ (h₁.comp (h₂'.comp h₃))
  refine hL.congr (fun u => ⟨rfl, Category.comp_id _⟩) fun u => ⟨rfl, ?_⟩
  refine (Category.comp_id _).trans ?_
  exact comp_stackAssoc_pentagon_inv _ _ _ _ _ _

/-- **The pentagon of the associativity of stacking of complexes.** -/
theorem stackComplexAssocIso_pentagon (X : TangleKom k (d + e)) (Y : TangleKom k (c + d))
    (Z : TangleKom k (b + c)) (W : TangleKom k (a + b)) :
    (stackComplexAssocIso (Or.inl rfl) X.2 Y.2 (Z.stack W).2).hom ≫
        (stackComplexAssocIso (Or.inl rfl) (X.stack Y).2 Z.2 W.2).hom =
      stackHom (Y := Y.stack (Z.stack W)) (Y' := (Y.stack Z).stack W) (𝟙 X.1)
          (stackComplexAssocIso (Or.inl rfl) Y.2 Z.2 W.2).hom ≫
        (stackComplexAssocIso (Or.inl rfl) X.2 (Y.stack Z).2 W.2).hom ≫
        stackHom (X := X.stack (Y.stack Z)) (X' := (X.stack Y).stack Z)
          (stackComplexAssocIso (Or.inl rfl) X.2 Y.2 Z.2).hom (𝟙 W.1) :=
  stackComplexAssocIso_pentagon_of_labelling (.self X.1) (.self Y.1) (.self Z.1) (.self W.1)

end Pentagon

end FoamCat

end
