import Canon.Lemmas.Homology.HomotopyOverField
import Canon.Lemmas.FurtherProofs.BlobGluing.IntervalMaps
import Canon.StatementNotions.AInfinityCategoryModule
import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# Embeddings of intervals act trivially

An embedding of the unit interval in itself acts on the morphisms of an A∞ `1`-category by moving
them to the image and gluing on product morphisms.  If gluing on product morphisms is a
quasi-isomorphism, then these maps are homotopic to the identity.

## Main results

* `PLBlob.nonempty_homotopy_id_of_quasiIso`: the maps are homotopic to the identity.
* `PLBlob.nonempty_homotopy_id_right`, `PLBlob.nonempty_homotopy_id_left`: the same for the values
  of a module.
-/

open CategoryTheory MonoidalCategory Set

universe w v u

noncomputable section

namespace PLBlob

namespace GluingMap

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {F A B : OneBall ⥤ C}

section Above

variable {m : GluingMap F B F} {v : ∀ J, 𝟙_ C ⟶ B.obj J} {a b c d : ℝ} (hab : a < b)

theorem padAbove_of_lt (hbc : b < c) : GluingMap.padAbove m v hab hbc.le =
    (ρ_ _).inv ≫ _ ◁ v (.mk hbc) ≫ m hab hbc := by
  rw [padAbove, dif_pos hbc]

theorem padAbove_refl : GluingMap.padAbove m v hab le_rfl = 𝟙 _ := by
  rw [padAbove, dif_neg (lt_irrefl b)]
  exact F.map_id _

/-- Product morphisms are glued on one after the other. -/
theorem padAbove_padAbove {cB : GluingMap B B B}
    (hm : ∀ {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d),
      m hab hbc ▷ _ ≫ m (hab.trans hbc) hcd = (α_ _ _ _).hom ≫ _ ◁ cB hbc hcd ≫ m hab _)
    (hv : ∀ {a b c : ℝ} (hab : a < b) (hbc : b < c),
      (λ_ _).inv ≫ (v _ ⊗ₘ v _) ≫ cB hab hbc = v _) (hbc : b ≤ c) (hcd : c ≤ d) :
    GluingMap.padAbove m v hab hbc ≫ GluingMap.padAbove m v (hab.trans_le hbc) hcd =
      GluingMap.padAbove m v hab (hbc.trans hcd) := by
  obtain rfl | hbc := hbc.eq_or_lt
  · rw [padAbove_refl, Category.id_comp]
  obtain rfl | hcd := hcd.eq_or_lt
  · rw [padAbove_refl, Category.comp_id]
  rw [padAbove_of_lt hab hbc, padAbove_of_lt (hab.trans hbc) hcd,
    padAbove_of_lt hab (hbc.trans hcd), ← hv hbc hcd, Category.assoc, Category.assoc,
    rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, hm hab hbc hcd,
    MonoidalCategory.tensorHom_def]
  monoidal

/-- Gluing on product morphisms commutes with homeomorphisms. -/
theorem padAbove_map (hm : m.IsNatural) (hv : ∀ {J J' : OneBall} (f : J ⟶ J'), v J ≫ B.map f = v J')
    {a' b' c' : ℝ} (hab' : a' < b') (hbc : b ≤ c) (hbc' : b' ≤ c') (f : .mk hab ⟶ .mk hab')
    (h : .mk (hab.trans_le hbc) ⟶ .mk (hab'.trans_le hbc')) (hf : OneBall.Restricts h f) :
    GluingMap.padAbove m v hab hbc ≫ F.map h = F.map f ≫ GluingMap.padAbove m v hab' hbc' := by
  have hh : StrictMono h.1 := h.2.strictMono_of_injective (EquivLike.injective h.1)
  have hb : (h.1 ⟨b, hab.le, hbc⟩ : ℝ) = b' :=
    (hf ⟨b, right_mem_Icc.2 hab.le⟩ _ rfl).symm.trans (congrArg Subtype.val (OneBall.map_last f))
  have hc : (h.1 ⟨c, hab.le.trans hbc, le_rfl⟩ : ℝ) = c' :=
    congrArg Subtype.val (OneBall.map_last h)
  obtain rfl | hbc := hbc.eq_or_lt
  · obtain rfl : b' = c' := hb.symm.trans hc
    obtain rfl : f = h := OneBall.hom_ext fun x => Subtype.ext (hf x x rfl)
    rw [padAbove_refl, padAbove_refl, Category.id_comp, Category.comp_id]
  · have hbc' : b' < c' := hb.symm.trans_lt (lt_of_lt_of_eq
      (Subtype.coe_lt_coe.2 (hh (show (⟨b, _⟩ : Icc a c) < ⟨c, _⟩ from hbc))) hc)
    obtain ⟨K, g, h0, h1, hg⟩ := OneBall.exists_restricts h (K := .mk hbc)
      (Icc_subset_Icc_left hab.le)
    obtain rfl : K = .mk hbc' := Subtype.ext (NonemptyInterval.ext (Prod.ext (h0.trans hb)
      (h1.trans hc)))
    rw [padAbove_of_lt hab hbc, padAbove_of_lt hab' hbc', Category.assoc, Category.assoc,
      hm hab hbc hab' hbc' f g h hf hg, ← hv g, MonoidalCategory.tensorHom_def',
      rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
    monoidal

end Above

section Below

variable {m : GluingMap A F F} {u : ∀ J, 𝟙_ C ⟶ A.obj J} {a b c d : ℝ}

theorem padBelow_of_lt (hab : a < b) (hbc : b < c) : GluingMap.padBelow m u hab.le hbc =
    (λ_ _).inv ≫ u (.mk hab) ▷ _ ≫ m hab hbc := by
  rw [padBelow, dif_pos hab]

theorem padBelow_refl (hbc : b < c) : GluingMap.padBelow m u le_rfl hbc = 𝟙 _ := by
  rw [padBelow, dif_neg (lt_irrefl b)]
  exact F.map_id _

/-- Product morphisms are glued on one after the other. -/
theorem padBelow_padBelow {cA : GluingMap A A A}
    (hm : ∀ {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d),
      cA hab hbc ▷ _ ≫ m (hab.trans hbc) hcd = (α_ _ _ _).hom ≫ _ ◁ m hbc hcd ≫ m hab _)
    (hu : ∀ {a b c : ℝ} (hab : a < b) (hbc : b < c),
      (λ_ _).inv ≫ (u _ ⊗ₘ u _) ≫ cA hab hbc = u _) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c < d) :
    GluingMap.padBelow m u hbc hcd ≫ GluingMap.padBelow m u hab (hbc.trans_lt hcd) =
      GluingMap.padBelow m u (hab.trans hbc) hcd := by
  obtain rfl | hbc := hbc.eq_or_lt
  · rw [padBelow_refl, Category.id_comp]
  obtain rfl | hab := hab.eq_or_lt
  · rw [padBelow_refl, Category.comp_id]
  rw [padBelow_of_lt hab (hbc.trans hcd), padBelow_of_lt hbc hcd,
    padBelow_of_lt (hab.trans hbc) hcd, ← hu hab hbc, Category.assoc, Category.assoc,
    leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    ← (Iso.inv_comp_eq _).2 (hm hab hbc hcd), MonoidalCategory.tensorHom_def']
  monoidal

/-- Gluing on product morphisms commutes with homeomorphisms. -/
theorem padBelow_map (hm : m.IsNatural) (hu : ∀ {J J' : OneBall} (f : J ⟶ J'), u J ≫ A.map f = u J')
    {a' b' c' : ℝ} (hab : a ≤ b) (hbc : b < c) (hab' : a' ≤ b') (hbc' : b' < c')
    (f : .mk hbc ⟶ .mk hbc') (h : .mk (hab.trans_lt hbc) ⟶ .mk (hab'.trans_lt hbc'))
    (hf : OneBall.Restricts h f) :
    GluingMap.padBelow m u hab hbc ≫ F.map h = F.map f ≫ GluingMap.padBelow m u hab' hbc' := by
  have hh : StrictMono h.1 := h.2.strictMono_of_injective (EquivLike.injective h.1)
  have hb : (h.1 ⟨b, hab, hbc.le⟩ : ℝ) = b' :=
    (hf ⟨b, left_mem_Icc.2 hbc.le⟩ _ rfl).symm.trans (congrArg Subtype.val (OneBall.map_first f))
  have ha : (h.1 ⟨a, le_rfl, hab.trans hbc.le⟩ : ℝ) = a' :=
    congrArg Subtype.val (OneBall.map_first h)
  obtain rfl | hab := hab.eq_or_lt
  · obtain rfl : a' = b' := ha.symm.trans hb
    obtain rfl : f = h := OneBall.hom_ext fun x => Subtype.ext (hf x x rfl)
    rw [padBelow_refl, padBelow_refl, Category.id_comp, Category.comp_id]
  · have hab' : a' < b' := ha.symm.trans_lt (lt_of_lt_of_eq
      (Subtype.coe_lt_coe.2 (hh (show (⟨a, _⟩ : Icc a c) < ⟨b, _⟩ from hab))) hb)
    obtain ⟨K, g, h0, h1, hg⟩ := OneBall.exists_restricts h (K := .mk hab)
      (Icc_subset_Icc_right hbc.le)
    obtain rfl : K = .mk hab' := Subtype.ext (NonemptyInterval.ext (Prod.ext (h0.trans ha)
      (h1.trans hb)))
    rw [padBelow_of_lt hab hbc, padBelow_of_lt hab' hbc', Category.assoc, Category.assoc,
      hm hab hbc hab' hbc' g f h hg hf, ← hu g, MonoidalCategory.tensorHom_def,
      leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
    monoidal

end Below

section Both

variable {m : GluingMap F B F} {m' : GluingMap A F F} {v : ∀ J, 𝟙_ C ⟶ B.obj J}
  {u : ∀ J, 𝟙_ C ⟶ A.obj J} {a b c d : ℝ}

/-- Gluing on product morphisms above and below commutes. -/
theorem padAbove_padBelow (h : ∀ {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d),
      m' hab hbc ▷ _ ≫ m (hab.trans hbc) hcd = (α_ _ _ _).hom ≫ _ ◁ m hbc hcd ≫ m' hab _)
    (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) :
    GluingMap.padAbove m v hbc hcd ≫ GluingMap.padBelow m' u hab (hbc.trans_le hcd) =
      GluingMap.padBelow m' u hab hbc ≫ GluingMap.padAbove m v (hab.trans_lt hbc) hcd := by
  obtain rfl | hab := hab.eq_or_lt
  · rw [padBelow_refl, padBelow_refl, Category.id_comp, Category.comp_id]
  obtain rfl | hcd := hcd.eq_or_lt
  · rw [padAbove_refl, padAbove_refl, Category.id_comp, Category.comp_id]
  rw [padBelow_of_lt hab hbc, padBelow_of_lt hab (hbc.trans hcd), padAbove_of_lt hbc hcd,
    padAbove_of_lt (hab.trans hbc) hcd]
  simp only [Category.assoc]
  conv_lhs => rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    ← (Iso.inv_comp_eq _).2 (h hab hbc hcd), leftUnitor_inv_naturality_assoc,
    whisker_exchange_assoc]
  conv_rhs => rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
  monoidal

variable (m m' v u) in
/-- Gluing on product morphisms above and below. -/
def pad {a' b' : ℝ} (ha : a' ≤ a) (hab : a < b) (hb : b ≤ b') :
    F.obj (.mk hab) ⟶ F.obj (.mk (ha.trans_lt (hab.trans_le hb))) :=
  GluingMap.padAbove m v hab hb ≫ GluingMap.padBelow m' u ha (hab.trans_le hb)

theorem pad_pad {cA : GluingMap A A A} {cB : GluingMap B B B}
    (hm : ∀ {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d),
      m hab hbc ▷ _ ≫ m (hab.trans hbc) hcd = (α_ _ _ _).hom ≫ _ ◁ cB hbc hcd ≫ m hab _)
    (hv : ∀ {a b c : ℝ} (hab : a < b) (hbc : b < c),
      (λ_ _).inv ≫ (v _ ⊗ₘ v _) ≫ cB hab hbc = v _)
    (hm' : ∀ {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d),
      cA hab hbc ▷ _ ≫ m' (hab.trans hbc) hcd = (α_ _ _ _).hom ≫ _ ◁ m' hbc hcd ≫ m' hab _)
    (hu : ∀ {a b c : ℝ} (hab : a < b) (hbc : b < c),
      (λ_ _).inv ≫ (u _ ⊗ₘ u _) ≫ cA hab hbc = u _)
    (h : ∀ {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d),
      m' hab hbc ▷ _ ≫ m (hab.trans hbc) hcd = (α_ _ _ _).hom ≫ _ ◁ m hbc hcd ≫ m' hab _)
    {a' b' a'' b'' : ℝ} (ha : a' ≤ a) (hab : a < b) (hb : b ≤ b') (ha' : a'' ≤ a')
    (hb' : b' ≤ b'') :
    pad m m' v u ha hab hb ≫ pad m m' v u ha' (ha.trans_lt (hab.trans_le hb)) hb' =
      pad m m' v u (ha'.trans ha) hab (hb.trans hb') := by
  rw [pad, pad, pad, Category.assoc, ← padAbove_padAbove hab hm hv hb hb',
    ← padBelow_padBelow hm' hu ha' ha, Category.assoc]
  have := padAbove_padBelow (v := v) (u := u) h ha (hab.trans_le hb) hb'
  rw [reassoc_of% this]

theorem pad_map (hm : m.IsNatural) (hm' : m'.IsNatural)
    (hv : ∀ {J J' : OneBall} (f : J ⟶ J'), v J ≫ B.map f = v J')
    (hu : ∀ {J J' : OneBall} (f : J ⟶ J'), u J ≫ A.map f = u J')
    {a' b' a₁ b₁ a₁' b₁' : ℝ} (ha : a' ≤ a) (hab : a < b) (hb : b ≤ b') (ha₁ : a₁' ≤ a₁)
    (hab₁ : a₁ < b₁) (hb₁ : b₁ ≤ b₁') (f : .mk hab ⟶ .mk hab₁)
    (h : .mk (ha.trans_lt (hab.trans_le hb)) ⟶ .mk (ha₁.trans_lt (hab₁.trans_le hb₁)))
    (hf : OneBall.Restricts h f) :
    pad m m' v u ha hab hb ≫ F.map h = F.map f ≫ pad m m' v u ha₁ hab₁ hb₁ := by
  obtain ⟨K, g, h0, h1, hg⟩ := OneBall.exists_restricts h (K := .mk (hab.trans_le hb))
    (Icc_subset_Icc_left ha)
  obtain rfl : K = .mk (hab₁.trans_le hb₁) := by
    refine Subtype.ext (NonemptyInterval.ext (Prod.ext (h0.trans ?_) (h1.trans ?_)))
    · exact (hf ⟨a, left_mem_Icc.2 hab.le⟩ _ rfl).symm.trans
        (congrArg Subtype.val (OneBall.map_first f))
    · exact congrArg Subtype.val (OneBall.map_last h)
  have hgf : OneBall.Restricts g f := fun x y hxy =>
    (hf x ⟨y, Icc_subset_Icc_left ha y.2⟩ hxy).trans (hg y _ rfl).symm
  rw [pad, pad, Category.assoc, padBelow_map hm' hu ha _ ha₁ _ g h hg, ← Category.assoc,
    padAbove_map hab hm hv hab₁ hb hb₁ f g hgf, Category.assoc]

end Both

end GluingMap

section Module

variable {K : Type w} [Field K]

/-- A chain map over a field that does not change a quasi-isomorphism is homotopic to the
identity. -/
theorem nonempty_homotopy_id_of_comp_eq {P X : ChainComplex (ModuleCat.{w} K) ℕ} (α : P ⟶ X)
    [QuasiIso α] {t : X ⟶ X} (h : α ≫ t = α) : Nonempty (Homotopy t (𝟙 X)) := by
  obtain ⟨e, rfl⟩ := HomologicalComplex.nonempty_homotopyEquiv_of_quasiIso α
  refine ⟨(Homotopy.ofEq (Category.id_comp t).symm).trans
    ((e.homotopyInvHomId.symm.compRight t).trans ((Homotopy.ofEq ?_).trans e.homotopyInvHomId))⟩
  rw [Category.assoc, h]

variable {M B : OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ} {v : ∀ J, 𝟙_ _ ⟶ B.obj J}
  {P : ChainComplex (ModuleCat.{w} K) ℕ}

/-- Embeddings that fix `0` act trivially if the values are equivalent to a complex `P`, compatibly
with homeomorphisms and with product morphisms. -/
theorem nonempty_homotopy_id_right {m : GluingMap M B M} (α : ∀ {b : ℝ} (hb : 0 < b),
      P ⟶ M.obj (.mk hb)) (hα : QuasiIso (α one_pos))
    (hf : ∀ {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (f : OneBall.mk hb ⟶ .mk hc), α hb ≫ M.map f = α hc)
    (hm : ∀ {b c : ℝ} (hb : 0 < b) (hbc : b < c),
      α hb ≫ GluingMap.padAbove m v hb hbc.le = α (hb.trans hbc))
    {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (f : OneBall.unit ⟶ .mk hb) :
    Nonempty (Homotopy (M.map f ≫ GluingMap.padAbove m v hb hb') (𝟙 _)) := by
  refine nonempty_homotopy_id_of_comp_eq (α one_pos) ((Category.assoc _ _ _).symm.trans ?_)
  rw [hf one_pos hb f]
  obtain rfl | hb' := hb'.eq_or_lt
  · rw [GluingMap.padAbove_refl, Category.comp_id]
  · exact hm hb hb'

/-- Embeddings that fix `1` act trivially if the values are equivalent to a complex `P`, compatibly
with homeomorphisms and with product morphisms. -/
theorem nonempty_homotopy_id_left {m : GluingMap B M M} (α : ∀ {a : ℝ} (ha : a < 1),
      P ⟶ M.obj (.mk ha)) (hα : QuasiIso (α zero_lt_one))
    (hf : ∀ {a c : ℝ} (ha : a < 1) (hc : c < 1) (f : OneBall.mk ha ⟶ .mk hc), α ha ≫ M.map f = α hc)
    (hm : ∀ {a b : ℝ} (hab : a < b) (hb : b < 1),
      α hb ≫ GluingMap.padBelow m v hab.le hb = α (hab.trans hb))
    {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (f : OneBall.unit ⟶ .mk ha') :
    Nonempty (Homotopy (M.map f ≫ GluingMap.padBelow m v ha ha') (𝟙 _)) := by
  refine nonempty_homotopy_id_of_comp_eq (α zero_lt_one) ((Category.assoc _ _ _).symm.trans ?_)
  rw [hf zero_lt_one ha' f]
  obtain rfl | ha := ha.eq_or_lt
  · rw [GluingMap.padBelow_refl, Category.comp_id]
  · exact hm ha ha'

end Module

section Category

variable {K : Type w} [Field K] {Obj : Type}
  {hom : Obj → Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ}
  (comp : ∀ x y z, GluingMap (hom x y) (hom y z) (hom x z))
  (comp_natural : ∀ x y z, GluingMap.IsNatural (comp x y z))
  (comp_assoc : ∀ (x y z t : Obj) {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d),
    comp x y z hab hbc ▷ _ ≫ comp x z t (hab.trans hbc) hcd =
      (α_ _ _ _).hom ≫ _ ◁ comp y z t hbc hcd ≫ comp x y t hab (hbc.trans hcd))
  (product : ∀ (x : Obj) (J : OneBall), 𝟙_ _ ⟶ (hom x x).obj J)
  (product_map : ∀ (x : Obj) {J J' : OneBall} (f : J ⟶ J'),
    product x J ≫ (hom x x).map f = product x J')
  (product_comp : ∀ (x : Obj) {a b c : ℝ} (hab : a < b) (hbc : b < c),
    (λ_ _).inv ≫ (product x _ ⊗ₘ product x _) ≫ comp x x x hab hbc = product x _)

include comp_natural comp_assoc product_map product_comp in
/-- **Embeddings act trivially** on the morphisms if gluing on product morphisms is a
quasi-isomorphism. -/
theorem nonempty_homotopy_id_of_quasiIso
    (h : ∀ x y {a b c : ℝ} (hab : a < b) (hbc : b < c),
      QuasiIso (GluingMap.padAbove (comp x y y) (product y) hab hbc.le))
    (h' : ∀ x y {a b c : ℝ} (hab : a < b) (hbc : b < c),
      QuasiIso (GluingMap.padBelow (comp x x y) (product x) hab.le hbc))
    (x y : Obj) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (f : OneBall.unit ⟶ .mk hab) :
    Nonempty (Homotopy ((hom x y).map f ≫ GluingMap.padAbove (comp x y y) (product y) hab hb ≫
      GluingMap.padBelow (comp x x y) (product x) ha (hab.trans_le hb)) (𝟙 _)) := by
  let Q := HomotopyCategory.quotient (ModuleCat.{w} K) (ComplexShape.down ℕ)
  have hQ {C D : ChainComplex (ModuleCat.{w} K) ℕ} (g : C ⟶ D) [QuasiIso g] : IsIso (Q.map g) := by
    obtain ⟨e, rfl⟩ := HomologicalComplex.nonempty_homotopyEquiv_of_quasiIso g
    exact (HomotopyCategory.isoOfHomotopyEquiv e).isIso_hom
  have h₁ {a b c : ℝ} (hab : a < b) (hbc : b ≤ c) :
      QuasiIso (GluingMap.padAbove (comp x y y) (product y) hab hbc) := by
    obtain rfl | hbc := hbc.eq_or_lt
    · rw [GluingMap.padAbove_refl]
      infer_instance
    · exact h x y hab hbc
  have h₂ {a b c : ℝ} (hab : a ≤ b) (hbc : b < c) :
      QuasiIso (GluingMap.padBelow (comp x x y) (product x) hab hbc) := by
    obtain rfl | hab := hab.eq_or_lt
    · rw [GluingMap.padBelow_refl]
      infer_instance
    · exact h' x y hab hbc
  have hle {J J' : OneBall} (hJ : J.carrier ⊆ J'.carrier) :
      J'.1.fst ≤ J.1.fst ∧ J.1.snd ≤ J'.1.snd := (Icc_subset_Icc_iff J.2.le).1 hJ
  let P {a b a' b' : ℝ} (ha : a' ≤ a) (hab : a < b) (hb : b ≤ b') := GluingMap.pad (comp x y y)
    (comp x x y) (product y) (product x) ha hab hb
  have hP {a b a' b' : ℝ} (ha : a' ≤ a) (hab : a < b) (hb : b ≤ b') : QuasiIso (P ha hab hb) := by
    have := h₁ hab hb
    have := h₂ ha (hab.trans_le hb)
    exact quasiIso_comp _ _
  have key := OneBall.map_comp_eq_id (hom x y ⋙ Q)
    (fun {J J'} hJ => Q.map (P (hle hJ).1 J.2 (hle hJ).2))
    (fun {J J'} hJ => have := hP (hle hJ).1 J.2 (hle hJ).2; hQ (P (hle hJ).1 J.2 (hle hJ).2))
    (fun {J J' J''} hJ hJ' => (Q.map_comp _ _).symm.trans (congrArg Q.map
      (GluingMap.pad_pad (comp_assoc x y y y) (product_comp y) (comp_assoc x x x y) (product_comp x)
        (comp_assoc x x y y) (hle hJ).1 J.2 (hle hJ).2 (hle hJ').1 (hle hJ').2)))
    (fun {J J' I I'} hJ hI g g' hg => (Q.map_comp _ _).symm.trans ((congrArg Q.map
      (GluingMap.pad_map (comp_natural x y y) (comp_natural x x y) (product_map y) (product_map x)
        (hle hJ).1 J.2 (hle hJ).2 (hle hI).1 I.2 (hle hI).2 g g' hg)).trans (Q.map_comp _ _)))
    (J := .mk hab) (Icc_subset_Icc ha hb) f
  exact ⟨HomotopyCategory.homotopyOfEq _ _ ((Q.map_comp _ _).trans (key.trans (Q.map_id _).symm))⟩

end Category

end PLBlob
