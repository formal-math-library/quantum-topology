/-
The morphisms of relative cobordisms which exchange two blocks of handles.
-/
import Canon.Lemmas.FurtherTheory.HandleSlide.Exchange
import Canon.StatementNotions.RelativeCobordismCat

/-!
# Exchanges of handles as relative cobordisms

The mapping cylinders of the slides which exchange the handles of two surfaces satisfy the hexagon
identities of a braiding.

## Main definitions

* `FurtherTheory.IsHandleExchange A B c`: the morphism `c` exchanges the handles of `A` and `B`.

## Main results

* `FurtherTheory.IsHandleExchange.hexagon_forward`,
  `FurtherTheory.IsHandleExchange.hexagon_reverse`: the hexagon identities.
-/

open CategoryTheory MonoidalCategory FiniteTypeFoundations StatementNotions
open scoped unitInterval

noncomputable section

namespace FurtherTheory

open RelativeCobordismCat

variable {n a s t r : ℕ}

/-- The endomorphism `c` of `F_n` is the mapping cylinder of a slide of the `s` handles after the
first `a` in front of the next `t`. -/
def IsExchange (n a s t : ℕ) (c : of n ⟶ of n) : Prop :=
  ∃ φ, ∃ h : SlidesAlong (exchangePlaces n a s t) φ,
    CobordismClass.mk (Cobordism.mappingCylinder φ.symm h.fixesRim.symm) = c

/-- Exchanges exist. -/
theorem exists_isExchange (hn : a + s + t ≤ n) : ∃ c, IsExchange n a s t c := by
  obtain ⟨φ, h⟩ := exists_slidesAlong (b := fun i => if (i : ℕ) < a + s then 0 else 1)
    continuous_exchangePlaces (exchangePlaces_mem hn fun i j hi hj => by
      rw [if_pos hi, if_neg (by omega)]
      norm_num) exchangePlaces_zero (exchangePlaces_one hn)
  exact ⟨_, φ, h, rfl⟩

/-- Exchanges are unique. -/
theorem IsExchange.unique {c d : of n ⟶ of n} (hn : a + s + t ≤ n) (hc : IsExchange n a s t c)
    (hd : IsExchange n a s t d) : c = d := by
  obtain ⟨φ, h, rfl⟩ := hc
  obtain ⟨ψ, h', rfl⟩ := hd
  exact Quot.sound (h.equivalent_of_samePath h' (exchangePlaces_one hn))

/-- A block passes two others in turn. -/
theorem IsExchange.comp {b : ℕ} {c d e : of n ⟶ of n} (hn : a + s + t + r ≤ n) (hb : b = a + t)
    (hc : IsExchange n a s t c) (hd : IsExchange n b s r d) (he : IsExchange n a s (t + r) e) :
    c ≫ d = e := by
  subst hb
  obtain ⟨φ, h, rfl⟩ := hc
  obtain ⟨ψ, h', rfl⟩ := hd
  obtain ⟨χ, h'', rfl⟩ := he
  refine (CobordismClass.comp_mk (Cobordism.isComposite_mappingCylinder _ _)).trans
    (Quot.sound (h.exchange_trans h' h'' hn))

/-- Two blocks pass another in turn. -/
theorem IsExchange.comp' {b : ℕ} {c d e : of n ⟶ of n} (hn : a + s + t + r ≤ n) (hb : b = a + s)
    (hc : IsExchange n b t r c) (hd : IsExchange n a s r d) (he : IsExchange n a (s + t) r e) :
    c ≫ d = e := by
  subst hb
  obtain ⟨φ, h, rfl⟩ := hc
  obtain ⟨ψ, h', rfl⟩ := hd
  obtain ⟨χ, h'', rfl⟩ := he
  exact (CobordismClass.comp_mk (Cobordism.isComposite_mappingCylinder _ _)).trans
    (Quot.sound (h.exchange_trans' h' h'' hn))

theorem addCases_exchangePlaces_left {g k : ℕ} (hg : a + s + t ≤ g) :
    (fun τ => Fin.addCases (exchangePlaces g a s t τ) fun j : Fin k => ((g : ℝ) + (j : ℕ), 0)) =
      exchangePlaces (g + k) a s t := by
  funext τ j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [exchangePlaces, exchangeAt]
  · simp only [Fin.addCases_right, exchangePlaces, exchangeAt, Fin.val_natAdd]
    rw [if_neg (by omega), if_neg (by omega)]
    push_cast
    rfl

theorem addCases_exchangePlaces_right {g k : ℕ} :
    (fun τ => Fin.addCases (fun i : Fin g => (((i : ℕ) : ℝ), (0 : ℝ))) fun j =>
      ((g : ℝ) + (exchangePlaces k a s t τ j).1, (exchangePlaces k a s t τ j).2)) =
      exchangePlaces (g + k) (g + a) s t := by
  funext τ j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [Fin.addCases_left, exchangePlaces, exchangeAt, Fin.val_castAdd]
    rw [if_neg (by omega), if_neg (by omega)]
  · simp only [Fin.addCases_right, exchangePlaces, exchangeAt, Fin.val_natAdd]
    split_ifs <;> first | omega | (push_cast; ring_nf)

theorem exchangePlaces_fst_mem (hn : a + s + t ≤ n) (τ : I) (i : Fin n) :
    (exchangePlaces n a s t τ i).1 ∈ Set.Icc 0 ((n : ℝ) - 1) :=
  ((exchangePlaces_mem (b := fun i => (i : ℕ)) hn (fun i j hi hj => by
    exact_mod_cast (by omega : (i : ℕ) < j)) τ).1 i).1

/-- An exchange with more handles on the right. -/
theorem IsExchange.whiskerRight {c : of n ⟶ of n} (hn : a + s + t ≤ n) (hc : IsExchange n a s t c)
    (k : ℕ) : IsExchange (n + k) a s t (c ▷ of k) := by
  obtain ⟨φ, h, rfl⟩ := hc
  obtain ⟨φ', h', hl, hr⟩ := h.exists_sumLeft k (exchangePlaces_fst_mem hn) (exchangePlaces_one hn)
  rw [addCases_exchangePlaces_left hn] at h'
  exact ⟨φ', h', ((congrArg (CobordismClass.tensor _) (Quot.sound
    Cobordism.equivalent_mappingCylinder_refl).symm).trans (CobordismClass.tensor_mk
      (isTensor_mappingCylinder h.fixesRim.symm FixesRim.refl h'.fixesRim.symm
        (fun x => φ'.symm_apply_eq.2 ((hl _).trans (congrArg _ (φ.apply_symm_apply x))).symm)
        fun x => φ'.symm_apply_eq.2 (hr x).symm))).symm⟩

/-- An exchange with more handles on the left. -/
theorem IsExchange.whiskerLeft {c : of n ⟶ of n} (hn : a + s + t ≤ n) (hc : IsExchange n a s t c)
    (g : ℕ) : IsExchange (g + n) (g + a) s t (of g ◁ c) := by
  obtain ⟨φ, h, rfl⟩ := hc
  obtain ⟨φ', h', hl, hr⟩ := h.exists_sumRight g (exchangePlaces_fst_mem hn) (exchangePlaces_one hn)
  rw [addCases_exchangePlaces_right] at h'
  exact ⟨φ', h', ((congrArg (fun d => CobordismClass.tensor d _) (Quot.sound
    Cobordism.equivalent_mappingCylinder_refl).symm).trans (CobordismClass.tensor_mk
      (isTensor_mappingCylinder FixesRim.refl h.fixesRim.symm h'.fixesRim.symm
        (fun x => φ'.symm_apply_eq.2 (hl x).symm)
        fun x => φ'.symm_apply_eq.2 ((hr _).trans (congrArg _ (φ.apply_symm_apply x))).symm))).symm⟩

/-- Exchanges of the same handles in surfaces of equal genera. -/
theorem IsExchange.comp_eqToHom {A B : RelativeCobordismCat} (h : A = B) {c : A ⟶ A} {d : B ⟶ B}
    (hn : a + s + t ≤ n) (hA : A = of n) (hc : IsExchange A a s t c) (hd : IsExchange B a s t d) :
    c ≫ eqToHom h = eqToHom h ≫ d := by
  subst h hA
  rw [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact hc.unique hn hd

theorem tensor_comm (A B : RelativeCobordismCat) : A ⊗ B = B ⊗ A :=
  Nat.add_comm A B

/-- The morphism `c` **exchanges the handles** of `A` and `B`, the first passing in front. -/
def IsHandleExchange (A B : RelativeCobordismCat) (c : A ⊗ B ⟶ B ⊗ A) : Prop :=
  ∃ d : A ⊗ B ⟶ A ⊗ B, IsExchange (A ⊗ B : RelativeCobordismCat) 0 A B d ∧
    d ≫ eqToHom (tensor_comm A B) = c

variable {A B C : RelativeCobordismCat}

/-- **The first hexagon identity** for the exchange of handles. -/
theorem IsHandleExchange.hexagon_forward {β₁ : A ⊗ B ⟶ B ⊗ A} {β₂ : A ⊗ C ⟶ C ⊗ A}
    {β₃ : A ⊗ B ⊗ C ⟶ (B ⊗ C) ⊗ A} (h₁ : IsHandleExchange A B β₁) (h₂ : IsHandleExchange A C β₂)
    (h₃ : IsHandleExchange A (B ⊗ C) β₃) :
    (α_ A B C).hom ≫ β₃ ≫ (α_ B C A).hom = β₁ ▷ C ≫ (α_ B A C).hom ≫ B ◁ β₂ := by
  obtain ⟨c, hc, rfl⟩ := h₁
  obtain ⟨d, hd, rfl⟩ := h₂
  obtain ⟨e, he, rfl⟩ := h₃
  have n1 : ∀ x y : ℕ, 0 + x + y ≤ x + y := fun x y => by omega
  have n2 : ∀ x y z : ℕ, 0 + x + y + z ≤ x + y + z := fun x y z => by omega
  have n3 : ∀ x y z : ℕ, y + x + z ≤ x + y + z := fun x y z => by omega
  have n4 : ∀ x y z : ℕ, 0 + x + (y + z) ≤ x + y + z := fun x y z => by omega
  obtain ⟨d', hd'⟩ : ∃ d' : (A ⊗ B) ⊗ C ⟶ (A ⊗ B) ⊗ C,
    IsExchange ((A ⊗ B) ⊗ C : RelativeCobordismCat) B A C d' := exists_isExchange (n3 A B C)
  obtain ⟨e', he'⟩ : ∃ e' : (A ⊗ B) ⊗ C ⟶ (A ⊗ B) ⊗ C, IsExchange ((A ⊗ B) ⊗ C :
    RelativeCobordismCat) 0 A (B ⊗ C : RelativeCobordismCat) e' := exists_isExchange (n4 A B C)
  have k1 : c ▷ C ≫ d' = e' :=
    (hc.whiskerRight (n1 A B) C).comp (n2 A B C) (Nat.zero_add B).symm hd' he'
  have k2 := he'.comp_eqToHom (assoc_obj A B C) (n4 A B C) rfl he
  have h : (A ⊗ B) ⊗ C = B ⊗ A ⊗ C := (congrArg (· ⊗ C) (tensor_comm A B)).trans (assoc_obj B A C)
  have k3 : d' ≫ eqToHom h = eqToHom h ≫ B ◁ d :=
    hd'.comp_eqToHom h (n3 A B C) rfl (hd.whiskerLeft (n1 A C) B)
  simp only [associator_eq, eqToIso.hom, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    eqToHom_whiskerRight, whiskerLeft_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rw [← Category.assoc, ← k2, ← k1, ← Category.assoc (eqToHom _) (B ◁ d), ← k3]
  simp only [Category.assoc, eqToHom_trans]

/-- **The second hexagon identity** for the exchange of handles. -/
theorem IsHandleExchange.hexagon_reverse {β₁ : B ⊗ C ⟶ C ⊗ B} {β₂ : A ⊗ C ⟶ C ⊗ A}
    {β₃ : (A ⊗ B) ⊗ C ⟶ C ⊗ A ⊗ B} (h₁ : IsHandleExchange B C β₁) (h₂ : IsHandleExchange A C β₂)
    (h₃ : IsHandleExchange (A ⊗ B) C β₃) :
    (α_ A B C).inv ≫ β₃ ≫ (α_ C A B).inv = A ◁ β₁ ≫ (α_ A C B).inv ≫ β₂ ▷ B := by
  obtain ⟨c, hc, rfl⟩ := h₁
  obtain ⟨d, hd, rfl⟩ := h₂
  obtain ⟨e, he, rfl⟩ := h₃
  have n1 : ∀ x y : ℕ, 0 + x + y ≤ x + y := fun x y => by omega
  have n2 : ∀ x y z : ℕ, 0 + x + y + z ≤ x + (y + z) := fun x y z => by omega
  have n3 : ∀ x y z : ℕ, 0 + x + z ≤ x + (y + z) := fun x y z => by omega
  have n4 : ∀ x y z : ℕ, 0 + (x + y) + z ≤ x + (y + z) := fun x y z => by omega
  obtain ⟨d', hd'⟩ : ∃ d' : A ⊗ B ⊗ C ⟶ A ⊗ B ⊗ C,
    IsExchange (A ⊗ B ⊗ C : RelativeCobordismCat) 0 A C d' := exists_isExchange (n3 A B C)
  obtain ⟨e', he'⟩ : ∃ e' : A ⊗ B ⊗ C ⟶ A ⊗ B ⊗ C, IsExchange (A ⊗ B ⊗ C :
    RelativeCobordismCat) 0 (A ⊗ B : RelativeCobordismCat) C e' := exists_isExchange (n4 A B C)
  have k1 : A ◁ c ≫ d' = e' :=
    (hc.whiskerLeft (n1 B C) A).comp' (n2 A B C) (Nat.zero_add A).symm hd' he'
  have k2 := he'.comp_eqToHom (assoc_obj A B C).symm (n4 A B C) rfl he
  have h : A ⊗ B ⊗ C = (A ⊗ C) ⊗ B :=
    (congrArg (A ⊗ ·) (tensor_comm B C)).trans (assoc_obj A C B).symm
  have k3 : d' ≫ eqToHom h = eqToHom h ≫ d ▷ B :=
    hd'.comp_eqToHom h (n3 A B C) rfl (hd.whiskerRight (n1 A C) B)
  simp only [associator_eq, eqToIso.inv, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    eqToHom_whiskerRight, whiskerLeft_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rw [← Category.assoc, ← k2, ← k1, ← Category.assoc (eqToHom _) (d ▷ B), ← k3]
  simp only [Category.assoc, eqToHom_trans]

end FurtherTheory

end
