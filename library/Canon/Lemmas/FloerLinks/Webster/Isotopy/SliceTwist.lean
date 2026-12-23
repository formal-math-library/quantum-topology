/-
The full twists of the category of slices.
-/
import Canon.Lemmas.FloerLinks.Webster.Isotopy.SliceBraiding
import Canon.Lemmas.Pivotal.FullTwist
import Canon.Lemmas.Pivotal.Mates
import Canon.Lemmas.RibbonDiagram.RowRibbon

/-!
# The twist of the category of slices

With the local moves the curl of an upward end, its mate on the downward end and the balancing
formula give full twists of all rows.  They are natural for every generated morphism, so the
category of slices is balanced, and the elementary cup and cap make a downward end the dual of the
upward one.

## Main definitions

* `FloerLinks.Webster.SliceValues.SliceRow.twist`: the full twists.

## Main results

* `FloerLinks.Webster.SliceValues.SliceRow.twist_tensor`: the balancing formula.
* `FloerLinks.Webster.SliceValues.SliceRow.twist_natural`: every morphism slides through the
  full twists.
* `FloerLinks.Webster.SliceValues.SliceRow.cupHom_comp_twist`: a full twist slides round the
  elementary cup.
-/

universe v u w

open CategoryTheory MonoidalCategory

namespace FloerLinks.Webster.SliceValues.SliceRow

variable {P : Type w} {W : Type u} [Category.{v} W] {S : SliceValues P W} {hS : S.IsExchangeable}

/-- The row of one end. -/
abbrev one (a : P × Bool) : SliceRow S hS := ⟨[a]⟩

/-- The elementary cup. -/
def cupHom (c : P) : 𝟙_ (SliceRow S hS) ⟶ one (c, true) ⊗ one (c, false) :=
  ⟨S.cupFam c false, .basic (.cup c false)⟩

/-- The elementary cap. -/
def capHom (c : P) : (one (c, false) : SliceRow S hS) ⊗ one (c, true) ⟶ 𝟙_ (SliceRow S hS) :=
  ⟨S.capFam c true, .basic (.cap c true)⟩

/-- The positive curl is generated. -/
theorem generated_curlFam (c : P) : S.Generated (S.curlFam c) :=
  .comp (.whiskerLeft [(c, true)] (.basic (.cup c false)))
    (.comp (.whiskerRight (.basic (.crossing _ _)) [(c, false)])
      (.whiskerLeft [(c, true)] (.basic (.cap c false))))

/-- The negative curl is generated. -/
theorem generated_curlInvFam (c : P) : S.Generated (S.curlInvFam c) :=
  .comp (.whiskerRight (.basic (.cup c true)) [(c, true)])
    (.comp (.whiskerLeft [(c, false)] (.crossingInv _ _))
      (.whiskerRight (.basic (.cap c true)) [(c, true)]))

variable [hI : Fact S.HasLocalMoves]

/-- The crossing of two ends is their braiding. -/
theorem braiding_one_one (a b : P × Bool) :
    (β_ (one a : SliceRow S hS) (one b)).hom = (cross a b).hom := by
  refine hom_ext fun L R K K' h h' => ?_
  refine (between_braidingList_one a [b] L R h h').trans ?_
  rw [between_braidingOne_cons (K₁ := K') a b [] L R h h' (h'.trans (by simp)),
    between_braidingOne_nil, eqToHom_refl, Category.comp_id]
  rfl

/-- The curl of an upward end, invertible by the local moves. -/
def curlIso (c : P) : (one (c, true) : SliceRow S hS) ≅ one (c, true) where
  hom := ⟨S.curlFam c, generated_curlFam c⟩
  inv := ⟨S.curlInvFam c, generated_curlInvFam c⟩
  hom_inv_id := Subtype.ext (hI.out.curl_curlInv c)
  inv_hom_id := Subtype.ext (hI.out.curlInv_curl c)

/-- The elementary cup and cap make a downward end the right dual of the upward one. -/
@[instance_reducible]
def exactPairing (c : P) : ExactPairing (one (c, true) : SliceRow S hS) (one (c, false)) where
  coevaluation' := cupHom c
  evaluation' := capHom c
  coevaluation_evaluation' := by
    show (one (c, false) : SliceRow S hS) ◁ cupHom c ≫
      𝟙 (⟨[(c, false), (c, true), (c, false)]⟩ : SliceRow S hS) ≫
        capHom c ▷ one (c, false) =
      (𝟙 _ ≫ 𝟙 _ : (one (c, false) : SliceRow S hS) ⟶ one (c, false))
    exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans
      ((Subtype.ext (hI.out.zigzag_down c)).trans (Category.id_comp (𝟙 (one (c, false)))).symm)
  evaluation_coevaluation' := by
    show cupHom c ▷ (one (c, true) : SliceRow S hS) ≫
      𝟙 (⟨[(c, true), (c, false), (c, true)]⟩ : SliceRow S hS) ≫
        one (c, true) ◁ capHom c =
      (𝟙 _ ≫ 𝟙 _ : (one (c, true) : SliceRow S hS) ⟶ one (c, true))
    exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans
      ((Subtype.ext (hI.out.zigzag_up c)).trans (Category.id_comp (𝟙 (one (c, true)))).symm)

attribute [local instance] exactPairing

/-- The mate of an automorphism of an upward end, as an automorphism of the downward end. -/
def mateIso (c : P) (t : (one (c, true) : SliceRow S hS) ≅ one (c, true)) :
    (one (c, false) : SliceRow S hS) ≅ one (c, false) where
  hom := Pivotal.rightMate (one (c, true)) (one (c, false)) (one (c, true)) (one (c, false)) t.hom
  inv := Pivotal.rightMate (one (c, true)) (one (c, false)) (one (c, true)) (one (c, false)) t.inv
  hom_inv_id := by
    rw [← CenterInduction.rightMate_comp, Iso.inv_hom_id, CenterInduction.rightMate_id]
  inv_hom_id := by
    rw [← CenterInduction.rightMate_comp, Iso.hom_inv_id, CenterInduction.rightMate_id]

/-- The full twist of one end: the curl, and its mate for a downward end. -/
def twistOne : ∀ a : P × Bool, (one a : SliceRow S hS) ≅ one a
  | (c, true) => curlIso c
  | (c, false) => mateIso c (curlIso c)

/-- The full twist of a list of ends, by the balancing formula. -/
def twistList : ∀ X : List (P × Bool), (⟨X⟩ : SliceRow S hS) ≅ ⟨X⟩
  | [] => Iso.refl _
  | a :: X =>
    Iso.trans (β_ (one a) (⟨X⟩ : SliceRow S hS))
      (Iso.trans (β_ (⟨X⟩ : SliceRow S hS) (one a))
        (tensorIso (twistOne a) (twistList X)))

/-- The full twist of a row. -/
def twist (X : SliceRow S hS) : X ≅ X :=
  twistList X.ends

/-- The double braiding with no end does nothing. -/
theorem monodromy_unit_left (Y : SliceRow S hS) :
    Pivotal.monodromy (𝟙_ (SliceRow S hS)) Y = 𝟙 _ := by
  rw [Pivotal.monodromy, braiding_tensorUnit_left, braiding_tensorUnit_right]
  simp

/-- The full twist of no end is trivial. -/
theorem twistList_nil : (twistList (hS := hS) []).hom = 𝟙 _ := rfl

/-- The full twist of a longer row. -/
theorem twistList_cons (a : P × Bool) (X : List (P × Bool)) :
    (twistList (hS := hS) (a :: X)).hom =
      Pivotal.monodromy (one a) ⟨X⟩ ≫ ((twistOne a).hom ⊗ₘ (twistList X).hom) :=
  (Category.assoc _ _ _).symm

omit hI in
/-- A morphism beside no end. -/
theorem tensorHom_unit_left {X Y : SliceRow S hS} (f : X ⟶ Y) :
    𝟙 (𝟙_ (SliceRow S hS)) ⊗ₘ f = (λ_ X).hom ≫ f ≫ (λ_ Y).inv := by
  simp

/-- The full twist of two lists side by side. -/
theorem twistList_append : ∀ X Y : List (P × Bool),
    (twistList (hS := hS) (X ++ Y)).hom =
      Pivotal.monodromy (⟨X⟩ : SliceRow S hS) ⟨Y⟩ ≫
        ((twistList X).hom ⊗ₘ (twistList Y).hom)
  | [], Y => by
    have e : Pivotal.monodromy (⟨[]⟩ : SliceRow S hS) ⟨Y⟩ = 𝟙 _ := monodromy_unit_left ⟨Y⟩
    rw [e, twistList_nil, Category.id_comp]
    refine Eq.trans ?_ (tensorHom_unit_left (twistList (hS := hS) Y).hom).symm
    show (twistList (hS := hS) Y).hom = 𝟙 _ ≫ (twistList Y).hom ≫ 𝟙 (⟨Y⟩ : SliceRow S hS)
    simp
  | a :: X, Y => by
    have h := Pivotal.monodromy_comp_tensorHom_assoc (X := (one a : SliceRow S hS))
      (Y := ⟨X⟩) (Z := ⟨Y⟩) (twistOne a).hom (twistList X).hom (twistList Y).hom
    rw [← twistList_append X Y, ← twistList_cons] at h
    refine (twistList_cons a (X ++ Y)).trans (Eq.trans ?_ h)
    show _ = 𝟙 _ ≫ _ ≫ _ ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    rfl

/-- **The balancing formula.** -/
theorem twist_tensor (X Y : SliceRow S hS) :
    (twist (X ⊗ Y)).hom =
      (β_ X Y).hom ≫ (β_ Y X).hom ≫ ((twist X).hom ⊗ₘ (twist Y).hom) :=
  (twistList_append X.ends Y.ends).trans (Category.assoc _ _ _)

/-- The full twist of a row of one end. -/
theorem twist_one (a : P × Bool) : (twist (one a : SliceRow S hS)).hom = (twistOne a).hom := by
  refine (twistList_cons a []).trans ?_
  have e : Pivotal.monodromy (one a : SliceRow S hS) ⟨[]⟩ = 𝟙 _ := by
    show Pivotal.monodromy (one a) (𝟙_ (SliceRow S hS)) = _
    rw [Pivotal.monodromy, braiding_tensorUnit_left, braiding_tensorUnit_right]
    simp
    rfl
  rw [e, twistList_nil, Category.id_comp]
  show (twistOne a).hom ⊗ₘ 𝟙 (𝟙_ (SliceRow S hS)) = _
  rw [tensorHom_id, ← cancel_mono (ρ_ (one a : SliceRow S hS)).hom, rightUnitor_naturality]
  show 𝟙 _ ≫ (twistOne (hS := hS) a).hom = (twistOne a).hom ≫ 𝟙 _
  simp

/-- A morphism slides through the full twists. -/
def TwistNatural {X Y : SliceRow S hS} (f : X ⟶ Y) : Prop :=
  f ≫ (twist Y).hom = (twist X).hom ≫ f

/-- Composites slide through the full twists. -/
theorem TwistNatural.comp {X Y Z : SliceRow S hS} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : TwistNatural f)
    (hg : TwistNatural g) : TwistNatural (f ≫ g) := by
  rw [TwistNatural, Category.assoc, hg, ← Category.assoc, hf, Category.assoc]

/-- Inverses slide through the full twists. -/
theorem TwistNatural.inv {X Y : SliceRow S hS} (e : X ≅ Y) (he : TwistNatural e.hom) :
    TwistNatural e.inv := by
  rw [TwistNatural, ← cancel_epi e.hom, Iso.hom_inv_id_assoc, ← Category.assoc, he,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Morphisms with strands on their left slide through the full twists. -/
theorem TwistNatural.whiskerLeft (A : SliceRow S hS) {X Y : SliceRow S hS} {f : X ⟶ Y}
    (hf : TwistNatural f) : TwistNatural (A ◁ f) := by
  rw [TwistNatural, twist_tensor, twist_tensor, BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_naturality_left_assoc, Category.assoc, Category.assoc,
    ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hf]
  simp

/-- Morphisms with strands on their right slide through the full twists. -/
theorem TwistNatural.whiskerRight {X Y : SliceRow S hS} {f : X ⟶ Y} (hf : TwistNatural f)
    (A : SliceRow S hS) : TwistNatural (f ▷ A) := by
  rw [TwistNatural, twist_tensor, twist_tensor, BraidedCategory.braiding_naturality_left_assoc,
    BraidedCategory.braiding_naturality_right_assoc, Category.assoc, Category.assoc,
    ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hf]
  simp

/-- The crossing of two ends slides through the full twists. -/
theorem twistNatural_cross (a b : P × Bool) :
    TwistNatural (cross (hS := hS) a b).hom := by
  show (cross (hS := hS) a b).hom ≫ (twist ((one b : SliceRow S hS) ⊗ one a)).hom =
    (twist ((one a : SliceRow S hS) ⊗ one b)).hom ≫ (cross a b).hom
  rw [← braiding_one_one, twist_tensor, twist_tensor, Category.assoc, Category.assoc,
    BraidedCategory.braiding_naturality]

/-- The curl slides through the full twists. -/
theorem twistNatural_curl (c : P) : TwistNatural (curlIso (hS := hS) c).hom := by
  rw [TwistNatural, twist_one]
  rfl

omit hI in
/-- Two ways of writing an arc against the elementary one determine the double twist. -/
theorem coevaluation_monodromy {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {X X' : C} (e : 𝟙_ C ⟶ X ⊗ X') (t : X ≅ X)
    (h : e ≫ (β_ X' X).inv ≫ X' ◁ t.inv = e ≫ (β_ X X').hom ≫ X' ◁ t.hom) :
    e ≫ Pivotal.monodromy X X' ≫ (t.hom ≫ t.hom) ▷ X' = e := by
  have h' := congrArg (fun z => z ≫ X' ◁ t.hom ≫ (β_ X' X).hom) h
  simp only [Category.assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id, Category.comp_id] at h'
  refine Eq.trans ?_ h'.symm
  rw [Pivotal.monodromy, Category.assoc, BraidedCategory.braiding_naturality_right,
    BraidedCategory.braiding_naturality_right_assoc]
  simp

omit hI in
/-- Two ways of writing an arc against the elementary one determine the double twist. -/
theorem monodromy_evaluation {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {X X' : C} (e : X' ⊗ X ⟶ 𝟙_ C) (t : X ≅ X)
    (h : t.inv ▷ X' ≫ (β_ X' X).inv ≫ e = t.hom ▷ X' ≫ (β_ X X').hom ≫ e) :
    Pivotal.monodromy X' X ≫ X' ◁ (t.hom ≫ t.hom) ≫ e = e := by
  have h' := congrArg (fun z => (β_ X' X).hom ≫ t.hom ▷ X' ≫ z) h
  simp only [hom_inv_whiskerRight_assoc, Iso.hom_inv_id_assoc] at h'
  refine Eq.trans ?_ h'.symm
  rw [Pivotal.monodromy, Category.assoc, MonoidalCategory.whiskerLeft_comp_assoc,
    ← BraidedCategory.braiding_naturality_left_assoc,
    ← BraidedCategory.braiding_naturality_left_assoc]

/-- The elementary cup slides through the full twists. -/
theorem twistNatural_cupHom (c : P) : TwistNatural (cupHom (hS := hS) c) := by
  let X : SliceRow S hS := one (c, true)
  let X' : SliceRow S hS := one (c, false)
  let t : X ≅ X := curlIso c
  have h : cupHom c ≫ (β_ X' X).inv ≫ X' ◁ t.inv = cupHom c ≫ (β_ X X').hom ≫ X' ◁ t.hom := by
    have hb : β_ X' X = cross (hS := hS) (c, false) (c, true) :=
      Iso.ext (braiding_one_one (c, false) (c, true))
    rw [hb, braiding_one_one]
    exact Subtype.ext ((hI.out.cupRev_eq c).symm.trans (hI.out.cupRev_eq' c))
  show cupHom c ≫ (twist (X ⊗ X')).hom = 𝟙 (𝟙_ (SliceRow S hS)) ≫ cupHom c
  rw [Category.id_comp, twist_tensor, twist_one, twist_one, ← Category.assoc (β_ X X').hom]
  show cupHom c ≫ Pivotal.monodromy X X' ≫ (t.hom ⊗ₘ Pivotal.rightMate X X' X X' t.hom) = _
  have hm : cupHom c ≫ X ◁ Pivotal.rightMate X X' X X' t.hom = cupHom c ≫ t.hom ▷ X' :=
    Pivotal.coevaluation_rightMate X X' X X' t.hom
  rw [tensorHom_def, ← reassoc_of% (Pivotal.monodromy_naturality_left t.hom X'),
    ← Pivotal.monodromy_naturality_right, ← whisker_exchange_assoc, reassoc_of% hm]
  refine Eq.trans ?_ (coevaluation_monodromy (cupHom c) t h)
  rw [comp_whiskerRight, ← reassoc_of% (Pivotal.monodromy_naturality_left t.hom X'),
    ← Pivotal.monodromy_naturality_left]

/-- The elementary cap slides through the full twists. -/
theorem twistNatural_capHom (c : P) : TwistNatural (capHom (hS := hS) c) := by
  let X : SliceRow S hS := one (c, true)
  let X' : SliceRow S hS := one (c, false)
  let t : X ≅ X := curlIso c
  have h : t.inv ▷ X' ≫ (β_ X' X).inv ≫ capHom c = t.hom ▷ X' ≫ (β_ X X').hom ≫ capHom c := by
    have hb : β_ X' X = cross (hS := hS) (c, false) (c, true) :=
      Iso.ext (braiding_one_one (c, false) (c, true))
    rw [hb, braiding_one_one]
    exact Subtype.ext ((hI.out.capRev_eq' c).symm.trans (hI.out.capRev_eq c))
  show capHom c ≫ 𝟙 (𝟙_ (SliceRow S hS)) = (twist (X' ⊗ X)).hom ≫ capHom c
  rw [Category.comp_id, twist_tensor, twist_one, twist_one, ← Category.assoc (β_ X' X).hom]
  show capHom c = (Pivotal.monodromy X' X ≫ (Pivotal.rightMate X X' X X' t.hom ⊗ₘ t.hom)) ≫ _
  have hm : Pivotal.rightMate X X' X X' t.hom ▷ X ≫ capHom c = X' ◁ t.hom ≫ capHom c :=
    Pivotal.rightMate_evaluation X X' X X' t.hom
  rw [tensorHom_def', Category.assoc, Category.assoc, hm]
  refine (monodromy_evaluation (capHom c) t h).symm.trans ?_
  simp
  rfl

/-- **Every morphism slides through the full twists.** -/
theorem twist_natural {X Y : SliceRow S hS} (f : X ⟶ Y) :
    f ≫ (twist Y).hom = (twist X).hom ≫ f := by
  suffices h : ∀ {A B : List (P × Bool)} (g : S.Fam A B) (hg : S.Generated g),
      TwistNatural (X := (⟨A⟩ : SliceRow S hS)) (Y := ⟨B⟩) ⟨g, hg⟩ from h f.1 f.2
  intro A B g hg
  induction hg with
  | @cast A B e =>
    subst e
    show 𝟙 _ ≫ _ = _ ≫ 𝟙 _
    simp
  | @basic A B g hg =>
    cases hg with
    | crossing a b => exact twistNatural_cross a b
    | cup c b =>
      cases b with
      | false => exact twistNatural_cupHom c
      | true =>
        have e : (⟨S.cupFam c true, .basic (.cup c true)⟩ :
            (⟨[]⟩ : SliceRow S hS) ⟶ one (c, false) ⊗ one (c, true)) =
            cupHom c ≫ (cross (c, false) (c, true)).inv ≫ one (c, false) ◁ (curlIso c).inv :=
          Subtype.ext (hI.out.cupRev_eq c)
        exact e ▸ (twistNatural_cupHom c).comp (((twistNatural_cross _ _).inv).comp
          (((twistNatural_curl c).inv).whiskerLeft _))
    | cap c b =>
      cases b with
      | true => exact twistNatural_capHom c
      | false =>
        have e : (⟨S.capFam c false, .basic (.cap c false)⟩ :
            one (c, true) ⊗ one (c, false) ⟶ (⟨[]⟩ : SliceRow S hS)) =
            (curlIso c).hom ▷ one (c, false) ≫ (cross (c, true) (c, false)).hom ≫ capHom c :=
          Subtype.ext (hI.out.capRev_eq c)
        exact e ▸ ((twistNatural_curl c).whiskerRight _).comp
          ((twistNatural_cross _ _).comp (twistNatural_capHom c))
  | crossingInv a b => exact (twistNatural_cross (hS := hS) a b).inv
  | comp _ _ ih ih' => exact ih.comp ih'
  | whiskerLeft A _ ih => exact ih.whiskerLeft ⟨A⟩
  | whiskerRight _ A ih => exact ih.whiskerRight ⟨A⟩

/-- A full twist slides round the elementary cup. -/
theorem cupHom_comp_twist (c : P) :
    cupHom c ≫ ((twist (one (c, true) : SliceRow S hS)).hom ⊗ₘ 𝟙 (one (c, false))) =
      cupHom c ≫ (𝟙 (one (c, true)) ⊗ₘ (twist (one (c, false) : SliceRow S hS)).hom) := by
  rw [tensorHom_id, id_tensorHom, twist_one, twist_one]
  exact (Pivotal.coevaluation_rightMate (one (c, true)) (one (c, false)) _ _
    (curlIso c).hom).symm

end FloerLinks.Webster.SliceValues.SliceRow
