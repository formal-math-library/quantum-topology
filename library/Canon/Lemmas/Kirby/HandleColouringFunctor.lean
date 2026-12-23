/-
Linking colourings as a braided monoidal functor on 2-handlebodies.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.CrossedRelation
import Canon.Lemmas.Kirby.HandleColouringValues

/-!
# The functor of linking colourings

For a commutative group `G` the pairs related by linking colourings give a braided monoidal
functor from 2-handlebodies to crossed relations over any commutative group `A`: the genus `n`
goes to the rows of `n` pairs in `G`, with trivial action and trivial degree.

* `Kirby.HandleColouringFunctor.plain`: a set with trivial action and degree.
* `Kirby.HandleColouringFunctor.functor`: the functor, with its braided monoidal structure.
* `Kirby.HandleColouringFunctor.singleIso`: the object `1` goes to the pairs.
* `Kirby.HandleColouringFunctor.map_mulHandle_rel` and the like: the values on the handles.
* `Kirby.HandleColouringFunctor.endIntegral`, `Kirby.HandleColouringFunctor.endCointegral`: the
  normalised integral and cointegral of the end of crossed relations.
-/

namespace Kirby

open CategoryTheory MonoidalCategory KirbyDiagram KirbyTangleCat

namespace KirbyTangleCat

variable {G : Type*} [Group G]

/-- Colours of classes are given on all the ends. -/
theorem classColours_length {a b : ℕ} {f : (KirbyTangleCat.mk a) ⟶ ⟨b⟩} {X Y : List (Colour G)}
    (h : classColours f X Y) : X.length = a ∧ Y.length = b := by
  obtain ⟨T, rfl⟩ := homMk_surjective f
  exact colours_length h

/-- Stacking composes colours. -/
theorem classColours_comp {a b c : ℕ} (f : (KirbyTangleCat.mk a) ⟶ ⟨b⟩)
    (g : (KirbyTangleCat.mk b) ⟶ ⟨c⟩) (X Y : List (Colour G)) :
    classColours (f ≫ g) X Y ↔ ∃ Z, classColours f X Z ∧ classColours g Z Y := by
  obtain ⟨T, rfl⟩ := homMk_surjective f
  obtain ⟨U, rfl⟩ := homMk_surjective g
  exact Iff.rfl

/-- Renaming the ends keeps colours. -/
theorem classColours_eqToHom_comp_eqToHom {a a' b b' : ℕ}
    (ha : (KirbyTangleCat.mk a) = ⟨a'⟩) (hb : (KirbyTangleCat.mk b') = ⟨b⟩)
    (x : (KirbyTangleCat.mk a') ⟶ ⟨b'⟩) (X Y : List (Colour G)) :
    classColours (eqToHom ha ≫ x ≫ eqToHom hb) X Y ↔ classColours x X Y := by
  obtain rfl : a = a' := congrArg KirbyTangleCat.ends ha
  obtain rfl : b' = b := congrArg KirbyTangleCat.ends hb
  simp

/-- Juxtaposition of pairs of ends juxtaposes colours. -/
theorem classColours_pairsTensor {s s' t t' : ℕ} (f : (KirbyTangleCat.mk (2 * s)) ⟶ ⟨2 * s'⟩)
    (g : (KirbyTangleCat.mk (2 * t)) ⟶ ⟨2 * t'⟩) (X Y : List (Colour G)) :
    classColours (pairsTensor f g) X Y ↔ ∃ X₁ X₂ Y₁ Y₂, X = X₁ ++ X₂ ∧ Y = Y₁ ++ Y₂ ∧
      classColours f X₁ Y₁ ∧ classColours g X₂ Y₂ := by
  obtain ⟨T, rfl⟩ := homMk_surjective f
  obtain ⟨U, rfl⟩ := homMk_surjective g
  exact classColours_eqToHom_comp_eqToHom _ _ _ _ _

/-- The crossing of two bundles of pairs raises the second bundle by the charge of the first. -/
theorem classColours_braidClass (s t : ℕ) (X Y : List (Colour G)) :
    classColours (braidClass s t) X Y ↔ ∃ u v, u.length = 2 * s ∧ v.length = 2 * t ∧
      X = u ++ v ∧ Y = raise (charge u) v ++ u :=
  classColours_eqToHom_comp_eqToHom _ _ _ _ _

end KirbyTangleCat

namespace HandlebodyCat

variable {G : Type*} [Group G] {X Y Z : HandlebodyCat}

/-- Related rows have as many pairs as the genera. -/
theorem pairColours_length {f : X ⟶ Y} {p q : List (G × G)} (h : pairColours f p q) :
    p.length = X.genus ∧ q.length = Y.genus := by
  obtain ⟨A, B, hA, hB, hc⟩ := h
  have l := classColours_length hc
  rw [spans_length hA, spans_length hB] at l
  omega

/-- Composition composes the relations. -/
theorem pairColours_comp (f : X ⟶ Y) (g : Y ⟶ Z) (p r : List (G × G)) :
    pairColours (f ≫ g) p r ↔ ∃ q, pairColours f p q ∧ pairColours g q r := by
  constructor
  · rintro ⟨A, C, hA, hC, hc⟩
    rw [tangle_comp, ← tangle_comp_idClass f, Category.assoc, classColours_comp] at hc
    obtain ⟨B, hf, hg⟩ := hc
    obtain ⟨B', hid, hg⟩ := (classColours_comp _ _ _ _).1 hg
    obtain ⟨q, -, hB, hB'⟩ := (colours_idDiagram Y.genus _ _).1 hid
    exact ⟨q, ⟨A, B, hA, hB, hf⟩, B', C, hB', hC, hg⟩
  · rintro ⟨q, ⟨A, B, hA, hB, hf⟩, ⟨B', C, hB', hC, hg⟩⟩
    refine ⟨A, C, hA, hC, ?_⟩
    rw [tangle_comp, ← tangle_comp_idClass f, Category.assoc, classColours_comp]
    have hl := (classColours_length hf).2
    rw [spans_length hB] at hl
    exact ⟨B, hf, (classColours_comp _ _ _ _).2
      ⟨B', (colours_idDiagram Y.genus _ _).2 ⟨q, by omega, hB, hB'⟩, hg⟩⟩

/-- Juxtaposition juxtaposes the relations. -/
theorem pairColours_tensor {X' Y' : HandlebodyCat} (f : X ⟶ Y) (g : X' ⟶ Y')
    (p q : List (G × G)) :
    pairColours (f ⊗ₘ g) p q ↔ ∃ p₁ p₂ q₁ q₂, p = p₁ ++ p₂ ∧ q = q₁ ++ q₂ ∧
      pairColours f p₁ q₁ ∧ pairColours g p₂ q₂ := by
  constructor
  · rintro ⟨A, B, hA, hB, hc⟩
    obtain ⟨A₁, A₂, B₁, B₂, rfl, rfl, hf, hg⟩ :=
      (classColours_pairsTensor (tangle f) (tangle g) _ _).1 hc
    rw [← tangle_comp_idClass f, ← idClass_comp_tangle f, classColours_comp] at hf
    rw [← tangle_comp_idClass g, ← idClass_comp_tangle g, classColours_comp] at hg
    obtain ⟨C₁, hf, hB₁⟩ := hf
    obtain ⟨D₁, hA₁, hf⟩ := (classColours_comp _ _ _ _).1 hf
    obtain ⟨C₂, hg, hB₂⟩ := hg
    obtain ⟨D₂, hA₂, hg⟩ := (classColours_comp _ _ _ _).1 hg
    obtain ⟨p₁, -, hA₁, hD₁⟩ := (colours_idDiagram _ _ _).1 hA₁
    obtain ⟨p₂, -, hA₂, hD₂⟩ := (colours_idDiagram _ _ _).1 hA₂
    obtain ⟨q₁, -, hC₁, hB₁⟩ := (colours_idDiagram _ _ _).1 hB₁
    obtain ⟨q₂, -, hC₂, hB₂⟩ := (colours_idDiagram _ _ _).1 hB₂
    exact ⟨p₁, p₂, q₁, q₂, spans_injective hA (spans_append.2 ⟨_, _, rfl, hA₁, hA₂⟩),
      spans_injective hB (spans_append.2 ⟨_, _, rfl, hB₁, hB₂⟩), ⟨D₁, C₁, hD₁, hC₁, hf⟩,
      ⟨D₂, C₂, hD₂, hC₂, hg⟩⟩
  · rintro ⟨p₁, p₂, q₁, q₂, rfl, rfl, ⟨A, B, hA, hB, hf⟩, ⟨A', B', hA', hB', hg⟩⟩
    exact ⟨A ++ A', B ++ B', spans_append.2 ⟨_, _, rfl, hA, hA'⟩,
      spans_append.2 ⟨_, _, rfl, hB, hB'⟩,
      (classColours_pairsTensor _ _ _ _).2 ⟨A, A', B, B', rfl, rfl, hf, hg⟩⟩

/-- A change of the names of the genera relates each row to itself. -/
theorem pairColours_eqToHom (h : X = Y) (p q : List (G × G)) :
    pairColours (eqToHom h) p q ↔ p.length = X.genus ∧ p = q := by
  subst h
  exact pairColours_id _ p q

end HandlebodyCat

section Abelian

variable {G : Type*} [CommGroup G]

/-- In a commutative group the two colours of a pair have charges inverse to each other. -/
theorem KirbyDiagram.charge_eq_one_of_spans :
    ∀ {p : List (G × G)} {X : List (Colour G)}, Spans p X → charge X = 1
  | [], X, h => by simp [spans_nil.1 h]
  | s :: p, _, ⟨y, X', rfl, h⟩ => by
    simp [KirbyDiagram.charge_eq_one_of_spans h, shift, bar]

/-- Over a commutative group the braiding exchanges the rows. -/
theorem HandlebodyCat.pairColours_braiding (X Y : HandlebodyCat) (p q : List (G × G)) :
    HandlebodyCat.pairColours (β_ X Y).hom p q ↔
      ∃ u v, u.length = X.genus ∧ v.length = Y.genus ∧ p = u ++ v ∧ q = v ++ u := by
  constructor
  · rintro ⟨A, B, hA, hB, hc⟩
    obtain ⟨C, hid, hc⟩ := (classColours_comp _ _ _ _).1 hc
    obtain ⟨p', hp, hA', hC⟩ := (colours_idDiagram _ _ _).1 hid
    obtain rfl := spans_injective hA hA'
    obtain ⟨U, V, hU, hV, rfl, rfl⟩ := (classColours_braidClass _ _ _ _).1 hc
    obtain ⟨u, v, rfl, hu, hv⟩ : ∃ u v, p = u ++ v ∧ u.length = X.genus ∧ v.length = Y.genus := by
      change p.length = X.genus + Y.genus at hp
      refine ⟨p.take X.genus, p.drop X.genus, (List.take_append_drop _ _).symm, ?_, ?_⟩ <;>
        simp <;> omega
    obtain ⟨U', V', e, hU', hV'⟩ := spans_append.1 hC
    change U.length = 2 * X.genus at hU
    obtain ⟨rfl, rfl⟩ := List.append_inj e (by rw [hU, spans_length hU']; omega)
    rw [charge_eq_one_of_spans hU', raise_one] at hB
    exact ⟨u, v, hu, hv, rfl, spans_injective hB (spans_append.2 ⟨_, _, rfl, hV', hU'⟩)⟩
  · rintro ⟨u, v, hu, hv, rfl, rfl⟩
    obtain ⟨U, hU⟩ := exists_spans u
    obtain ⟨V, hV⟩ := exists_spans v
    have hUV : Spans (u ++ v) (U ++ V) := spans_append.2 ⟨_, _, rfl, hU, hV⟩
    refine ⟨U ++ V, V ++ U, hUV, spans_append.2 ⟨_, _, rfl, hV, hU⟩, (classColours_comp _ _ _ _).2
      ⟨U ++ V, (colours_idDiagram _ _ _).2 ⟨_, by simp [hu, hv], hUV, hUV⟩,
        (classColours_braidClass _ _ _ _).2
          ⟨U, V, by rw [spans_length hU, hu], by rw [spans_length hV, hv], rfl, ?_⟩⟩⟩
    rw [charge_eq_one_of_spans hU, raise_one]

end Abelian

namespace HandleColouringFunctor

open HandlebodyCat

variable (G A : Type) [CommGroup G] [CommGroup A]

/-- A set with trivial action and trivial degree. -/
abbrev plain (T : Type) : AbelianCrossedRel A where
  obj :=
    { carrier := T
      action :=
        { smul := fun _ p => p
          one_smul := fun _ => rfl
          mul_smul := fun _ _ _ => rfl } }
  deg _ := 1
  deg_smul _ _ := rfl

variable {A} in
/-- A relation between sets with trivial action and degree. -/
abbrev plainHom {T U : Type} (R : T → U → Prop) : plain A T ⟶ plain A U :=
  ⟨⟨R, fun _ _ _ _ h => h⟩, fun _ _ _ => rfl⟩

/-- The rows of `n` pairs. -/
abbrev Rows (n : ℕ) : Type :=
  { p : List (G × G) // p.length = n }

/-- Linking colourings as a functor. -/
def functor : HandlebodyCat ⥤ AbelianCrossedRel A where
  obj X := plain A (Rows G X.genus)
  map f := plainHom fun p q => pairColours f p.1 q.1
  map_id X := AbelianCrossedRel.hom_ext fun p q => by
    change pairColours (𝟙 X) p.1 q.1 ↔ q = p
    exact (pairColours_id _ _ _).trans
      ⟨fun h => (Subtype.ext h.2).symm, fun h => ⟨p.2, congrArg Subtype.val h.symm⟩⟩
  map_comp {X Y Z} f g := AbelianCrossedRel.hom_ext fun p r => by
    change pairColours (f ≫ g) p.1 r.1 ↔
      ∃ q : Rows G Y.genus, pairColours f p.1 q.1 ∧ pairColours g q.1 r.1
    exact (pairColours_comp f g _ _).trans
      ⟨fun ⟨q, a, b⟩ => ⟨⟨q, (pairColours_length a).2⟩, a, b⟩, fun ⟨q, h⟩ => ⟨q.1, h⟩⟩

theorem functor_map_rel {X Y : HandlebodyCat} (f : X ⟶ Y) (p : Rows G X.genus)
    (q : Rows G Y.genus) :
    ((functor G A).map f).val.rel p q ↔ pairColours f p.1 q.1 :=
  Iff.rfl

/-- Two rows side by side are one row. -/
def rowsAppend (m n : ℕ) : Rows G m × Rows G n ≃ Rows G (m + n) where
  toFun p := ⟨p.1.1 ++ p.2.1, by rw [List.length_append, p.1.2, p.2.2]⟩
  invFun r := (⟨r.1.take m, by simp [r.2]⟩, ⟨r.1.drop m, by simp [r.2]⟩)
  left_inv p := Prod.ext (Subtype.ext (List.take_left' p.1.2)) (Subtype.ext (List.drop_left' p.1.2))
  right_inv r := Subtype.ext (List.take_append_drop m r.1)

/-- The empty row. -/
def rowsNil : PUnit.{1} ≃ Rows G 0 where
  toFun _ := ⟨[], rfl⟩
  invFun _ := PUnit.unit
  left_inv _ := rfl
  right_inv r := Subtype.ext (List.eq_nil_of_length_eq_zero r.2).symm

/-- The functor on the tensor unit. -/
def unitIso : 𝟙_ (AbelianCrossedRel A) ≅ (functor G A).obj (𝟙_ HandlebodyCat) :=
  AbelianCrossedRel.isoOfEquiv (rowsNil G) (fun _ _ => rfl) fun _ => rfl

/-- The functor on tensor products. -/
def tensorIso (X Y : HandlebodyCat) :
    (functor G A).obj X ⊗ (functor G A).obj Y ≅ (functor G A).obj (X ⊗ Y) :=
  AbelianCrossedRel.isoOfEquiv (rowsAppend G X.genus Y.genus) (fun _ _ => rfl)
    fun _ => (mul_one (1 : A)).symm

/-- The monoidal structure of the functor. -/
def coreMonoidal : (functor G A).CoreMonoidal where
  εIso := unitIso G A
  μIso := tensorIso G A
  μIso_hom_natural_left {X Y} f X' := by
    ext ⟨p, p'⟩ r
    change (∃ s : Rows G Y.genus × Rows G X'.genus,
        (pairColours f p.1 s.1.1 ∧ s.2 = p') ∧ r = rowsAppend G _ _ s) ↔
      ∃ t : Rows G (X.genus + X'.genus), t = rowsAppend G _ _ (p, p') ∧
        pairColours (f ⊗ₘ 𝟙 X') t.1 r.1
    constructor
    · rintro ⟨⟨s, s'⟩, ⟨h, (hs : s' = p')⟩, rfl⟩
      subst s'
      exact ⟨_, rfl, (pairColours_tensor _ _ _ _).2 ⟨_, _, _, _, rfl, rfl, h,
        (pairColours_id _ _ _).2 ⟨p'.2, rfl⟩⟩⟩
    · rintro ⟨_, rfl, h⟩
      obtain ⟨p₁, p₂, q₁, q₂, hp, hq, hf, hid⟩ := (pairColours_tensor _ _ _ _).1 h
      obtain ⟨rfl, rfl⟩ := List.append_inj hp (p.2.trans (pairColours_length hf).1.symm)
      obtain ⟨-, rfl⟩ := (pairColours_id _ _ _).1 hid
      exact ⟨(⟨q₁, (pairColours_length hf).2⟩, p'), ⟨hf, rfl⟩, Subtype.ext hq⟩
  μIso_hom_natural_right {X Y} X' f := by
    ext ⟨p', p⟩ r
    change (∃ s : Rows G X'.genus × Rows G Y.genus,
        (s.1 = p' ∧ pairColours f p.1 s.2.1) ∧ r = rowsAppend G _ _ s) ↔
      ∃ t : Rows G (X'.genus + X.genus), t = rowsAppend G _ _ (p', p) ∧
        pairColours (𝟙 X' ⊗ₘ f) t.1 r.1
    constructor
    · rintro ⟨⟨s', s⟩, ⟨(hs : s' = p'), h⟩, rfl⟩
      subst s'
      exact ⟨_, rfl, (pairColours_tensor _ _ _ _).2 ⟨_, _, _, _, rfl, rfl,
        (pairColours_id _ _ _).2 ⟨p'.2, rfl⟩, h⟩⟩
    · rintro ⟨_, rfl, h⟩
      obtain ⟨p₁, p₂, q₁, q₂, hp, hq, hid, hf⟩ := (pairColours_tensor _ _ _ _).1 h
      obtain ⟨rfl, rfl⟩ := List.append_inj' hp (p.2.trans (pairColours_length hf).1.symm)
      obtain ⟨-, rfl⟩ := (pairColours_id _ _ _).1 hid
      exact ⟨(p', ⟨q₂, (pairColours_length hf).2⟩), ⟨rfl, hf⟩, Subtype.ext hq⟩
  associativity X Y Z := by
    ext ⟨⟨p, q⟩, r⟩ t
    constructor
    · rintro ⟨⟨u, r'⟩, ⟨(hu : u = rowsAppend G _ _ (p, q)), (hr : r' = r)⟩, v, rfl, hv⟩
      refine ⟨(p, q, r), rfl, (p, rowsAppend G _ _ (q, r)), ⟨rfl, rfl⟩, Subtype.ext ?_⟩
      subst hu hr
      exact ((pairColours_eqToHom (congrArg HandlebodyCat.mk (Nat.add_assoc _ _ _)) _ _).1
        hv).2.symm.trans (List.append_assoc _ _ _)
    · rintro ⟨⟨p', qr⟩, (he : (p', qr) = (p, (q, r))), ⟨p'', w⟩,
        ⟨(hp : p'' = p'), (hw : w = rowsAppend G _ _ qr)⟩, rfl⟩
      obtain rfl : p' = p := congrArg Prod.fst he
      obtain rfl : qr = (q, r) := congrArg Prod.snd he
      subst hp hw
      exact ⟨(rowsAppend G _ _ (p'', q), r), ⟨rfl, rfl⟩,
        rowsAppend G _ _ (rowsAppend G _ _ (p'', q), r), rfl,
        (pairColours_eqToHom (congrArg HandlebodyCat.mk (Nat.add_assoc _ _ _)) _ _).2
          ⟨(rowsAppend G _ _ (rowsAppend G _ _ (p'', q), r)).2, List.append_assoc _ _ _⟩⟩
  left_unitality X := by
    ext ⟨u, p⟩ t
    constructor
    · rintro (rfl : t = p)
      exact ⟨(rowsNil G PUnit.unit, t), ⟨rfl, rfl⟩, rowsAppend G _ _ (rowsNil G PUnit.unit, t),
        rfl, (pairColours_eqToHom (congrArg HandlebodyCat.mk (Nat.zero_add X.genus)) _ _).2
        ⟨(rowsAppend G 0 X.genus (rowsNil G PUnit.unit, t)).2, rfl⟩⟩
    · rintro ⟨⟨v, p'⟩, ⟨(hv : v = rowsNil G u), (hp : p' = p)⟩, w, rfl, hw⟩
      subst hv hp
      exact Subtype.ext ((pairColours_eqToHom (congrArg HandlebodyCat.mk (Nat.zero_add X.genus)) _ _).1 hw).2.symm
  right_unitality X := by
    ext ⟨p, u⟩ t
    constructor
    · rintro (rfl : t = p)
      exact ⟨(t, rowsNil G PUnit.unit), ⟨rfl, rfl⟩, rowsAppend G _ _ (t, rowsNil G PUnit.unit),
        rfl, (pairColours_eqToHom (congrArg HandlebodyCat.mk (Nat.add_zero X.genus)) _ _).2
        ⟨(rowsAppend G X.genus 0 (t, rowsNil G PUnit.unit)).2, List.append_nil _⟩⟩
    · rintro ⟨⟨p', v⟩, ⟨(hp : p' = p), (hv : v = rowsNil G u)⟩, w, rfl, hw⟩
      subst hv hp
      exact Subtype.ext (((pairColours_eqToHom (congrArg HandlebodyCat.mk (Nat.add_zero X.genus)) _ _).1 hw).2.symm.trans (List.append_nil _))

instance monoidal : (functor G A).Monoidal :=
  (coreMonoidal G A).toMonoidal

instance braided : (functor G A).Braided where
  braided X Y := by
    ext ⟨p, q⟩ t
    constructor
    · rintro ⟨_, rfl, h⟩
      obtain ⟨u, v, hu, hv, e, e'⟩ := (pairColours_braiding X Y _ _).1 h
      obtain ⟨rfl, rfl⟩ := List.append_inj e (p.2.trans hu.symm)
      exact ⟨(q, p), rfl, Subtype.ext e'⟩
    · rintro ⟨_, rfl, rfl⟩
      exact ⟨rowsAppend G _ _ (p, q), rfl,
        (pairColours_braiding X Y _ _).2 ⟨p.1, q.1, p.2, q.2, rfl, rfl⟩⟩

/-- One row of one pair is a pair. -/
def rowsSingle : G × G ≃ Rows G 1 where
  toFun s := ⟨[s], rfl⟩
  invFun r := r.1.headD 1
  left_inv _ := rfl
  right_inv r := by
    obtain ⟨_, h⟩ := r
    obtain ⟨s, rfl⟩ := List.length_eq_one_iff.1 h
    rfl

/-- The object `1` goes to the pairs. -/
def singleIso : (functor G A).obj HandlebodyCat.one ≅ plain A (G × G) :=
  AbelianCrossedRel.isoOfEquiv (rowsSingle G).symm (fun _ _ => rfl) fun _ => rfl

section Values

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {G A}

/-- The product multiplies the second entries of pairs with one first entry. -/
theorem map_mulHandle_rel (s t u : G × G) :
    (μ (functor G A) one one ≫ (functor G A).map mulHandle).val.rel
        (rowsSingle G s, rowsSingle G t) (rowsSingle G u) ↔
      s.1 = t.1 ∧ u.1 = t.1 ∧ u.2 = s.2 * t.2 := by
  constructor
  · rintro ⟨_, rfl, h⟩
    simpa using (mulHandle_pairs s t u).1 h
  · exact fun h => ⟨_, rfl, (mulHandle_pairs s t u).2 (by simpa using h)⟩

/-- The unit gives every first entry. -/
theorem map_unitHandle_rel (x : PUnit) (u : G × G) :
    (ε (functor G A) ≫ (functor G A).map unitHandle).val.rel x (rowsSingle G u) ↔ u.2 = 1 :=
  ⟨fun ⟨_, e, h⟩ => by subst e; exact (unitHandle_pairs u).1 h,
    fun h => ⟨_, rfl, (unitHandle_pairs u).2 h⟩⟩

/-- The coproduct factors the first entry and copies the second. -/
theorem map_comulHandle_rel (s u v : G × G) :
    ((functor G A).map comulHandle ≫ δ (functor G A) one one).val.rel (rowsSingle G s)
        (rowsSingle G u, rowsSingle G v) ↔
      v.2 = s.2 ∧ u.2 = s.2 ∧ u.1 * v.1 = s.1 := by
  constructor
  · rintro ⟨w, h, hw⟩
    obtain rfl : w = rowsAppend G 1 1 (rowsSingle G u, rowsSingle G v) :=
      ((rowsAppend G 1 1).apply_symm_apply w).symm.trans
        (congrArg (rowsAppend G 1 1) (hw : (rowsSingle G u, rowsSingle G v) =
          (rowsAppend G 1 1).symm w).symm)
    simpa [eq_mul_inv_iff_mul_eq] using (comulHandle_pairs s u v).1 h
  · exact fun h => ⟨rowsAppend G 1 1 (rowsSingle G u, rowsSingle G v),
      (comulHandle_pairs s u v).2 (by simpa [eq_mul_inv_iff_mul_eq] using h),
      ((rowsAppend G 1 1).symm_apply_apply _).symm⟩

/-- The counit asks for first entry one. -/
theorem map_counitHandle_rel (s : G × G) (x : PUnit) :
    ((functor G A).map counitHandle ≫ η (functor G A)).val.rel (rowsSingle G s) x ↔ s.1 = 1 := by
  constructor
  · rintro ⟨⟨_, hw⟩, h, -⟩
    obtain rfl := List.eq_nil_of_length_eq_zero hw
    exact (counitHandle_pairs s).1 h
  · exact fun h => ⟨rowsNil G PUnit.unit, (counitHandle_pairs s).2 h, rfl⟩

/-- The antipode inverts both entries. -/
theorem map_antipodeHandle_rel (s u : G × G) :
    ((functor G A).map antipodeHandle).val.rel (rowsSingle G s) (rowsSingle G u) ↔
      u.1 = s.1⁻¹ ∧ u.2 = s.2⁻¹ :=
  (antipodeHandle_pairs s u).trans (by simp [mul_comm, mul_assoc])

/-- The ribbon morphism multiplies the second entry by the first. -/
theorem map_ribbonHandle_rel (s u : G × G) :
    ((functor G A).map ribbonHandle).val.rel (rowsSingle G s) (rowsSingle G u) ↔
      u.1 = s.1 ∧ u.2 = s.2 * s.1 :=
  ribbonHandle_pairs s u

/-- The integral form asks for second entry one. -/
theorem map_integralHandle_rel (s : G × G) (x : PUnit) :
    ((functor G A).map integralHandle ≫ η (functor G A)).val.rel (rowsSingle G s) x ↔ s.2 = 1 := by
  constructor
  · rintro ⟨⟨_, hw⟩, h, -⟩
    obtain rfl := List.eq_nil_of_length_eq_zero hw
    exact (integralHandle_pairs s).1 h
  · exact fun h => ⟨rowsNil G PUnit.unit, (integralHandle_pairs s).2 h, rfl⟩

/-- The integral element gives first entry one. -/
theorem map_cointegralHandle_rel (x : PUnit) (u : G × G) :
    (ε (functor G A) ≫ (functor G A).map cointegralHandle).val.rel x (rowsSingle G u) ↔
      u.1 = 1 :=
  ⟨fun ⟨_, e, h⟩ => by subst e; exact (cointegralHandle_pairs u).1 h,
    fun h => ⟨_, rfl, (cointegralHandle_pairs u).2 h⟩⟩

end Values

section End

variable {A}

/-- An isomorphism of crossed relations is the graph of a bijection. -/
theorem exists_equiv_of_iso {X Y : AbelianCrossedRel A} (e : X ≅ Y) :
    ∃ f : X.obj.carrier ≃ Y.obj.carrier, ∀ x y, e.hom.val.rel x y ↔ y = f x := by
  have h : ∀ x x', (∃ y, e.hom.val.rel x y ∧ e.inv.val.rel y x') ↔ x' = x := fun x x' =>
    iff_of_eq (congrArg (fun r : X ⟶ X => r.val.rel x x') e.hom_inv_id)
  have h' : ∀ y y', (∃ x, e.inv.val.rel y x ∧ e.hom.val.rel x y') ↔ y' = y := fun y y' =>
    iff_of_eq (congrArg (fun r : Y ⟶ Y => r.val.rel y y') e.inv_hom_id)
  choose f hf using fun x => (h x x).2 rfl
  choose g hg using fun y => (h' y y).2 rfl
  refine ⟨⟨f, g, fun x => ((h x _).1 ⟨f x, (hf x).1, (hg (f x)).1⟩),
    fun y => (h' y _).1 ⟨g y, (hg y).1, (hf (g y)).1⟩⟩, fun x y => ⟨fun hy => ?_, ?_⟩⟩
  · exact (h' (f x) y).1 ⟨x, (hf x).2, hy⟩
  · rintro rfl
    exact (hf x).1

/-- The form at the elements one, of every degree. -/
def endIntegral : AbelianCrossedRel.fullObj A ⟶ 𝟙_ (AbelianCrossedRel A) :=
  AbelianCrossedRel.fullHom (fun p _ => p.2 = 1) (fun _ _ _ h => h) fun _ _ _ => rfl

/-- The elements of degree one. -/
def endCointegral : 𝟙_ (AbelianCrossedRel A) ⟶ AbelianCrossedRel.fullObj A :=
  ⟨⟨fun _ p => p.1 = 1, fun _ _ _ _ h => h⟩, fun _ _ _ => rfl⟩

/-- The form at the elements one is a two-sided integral of the end. -/
theorem endIntegral_isTwoSidedIntegral :
    (AbelianCrossedRel.fullEnd A).IsTwoSidedIntegral endIntegral := by
  constructor <;> ext ⟨d, a⟩ ⟨e, b⟩ <;> simp [AbelianCrossedRel.fullEnd, endIntegral]
  · exact ⟨fun h => ⟨h.2.2.symm, h.2.1.trans h.2.2.symm⟩,
      fun h => ⟨⟨e⁻¹ * d, mul_inv_cancel_left e d⟩, h.2.trans h.1.symm, h.1.symm⟩⟩
  · exact ⟨fun h => ⟨h.2.1.symm, h.2.2.trans h.2.1.symm⟩,
      fun h => ⟨⟨d * e⁻¹, inv_mul_cancel_right d e⟩, h.1.symm, h.2.trans h.1.symm⟩⟩

/-- The elements of degree one are a two-sided cointegral of the end. -/
theorem endCointegral_isTwoSidedCointegral :
    (AbelianCrossedRel.fullEnd A).IsTwoSidedCointegral endCointegral := by
  constructor <;> ext ⟨d, a⟩ ⟨e, b⟩ <;> simp [AbelianCrossedRel.fullEnd, endCointegral]
  · have h : ∃ x, b = x * a := ⟨b * a⁻¹, (inv_mul_cancel_right b a).symm⟩
    aesop
  · exact fun _ _ => ⟨a⁻¹ * b, (mul_inv_cancel_left a b).symm⟩

/-- The integral and the cointegral have value one. -/
theorem endCointegral_endIntegral :
    endCointegral ≫ endIntegral = 𝟙 (𝟙_ (AbelianCrossedRel A)) := by
  ext ⟨⟩ ⟨⟩
  simp [endIntegral, endCointegral]

end End

end HandleColouringFunctor

end Kirby
