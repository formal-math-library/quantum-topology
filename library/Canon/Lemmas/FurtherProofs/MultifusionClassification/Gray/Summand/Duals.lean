/-
Adjoints and duals in the linear Gray category of summands.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.AdjointDuals
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Completion.Dense
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.SummandDuals

/-!
# Adjoints and duals of summands

* `Summand.hasAdjoints`: 1-morphisms of summands have adjoints if those of the 2-category do.
* `Summand.hasDuals`: the linear Gray category of summands has duals if `D` does.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories

variable {k : Type w} [Field k]

namespace Summand

variable {B : LinearTwoCat.{w, u} k}

theorem cell_zigzag {P Q : Summand B} {F G G' H : Hom P Q} (θ : F ⟶ G) (h : G = G') (κ : G' ⟶ H) :
    cell (θ ≫ eqToHom h ≫ κ).1 = cell θ.1 ++ cell κ.1 := by
  subst h
  rw [eqToHom_refl, Category.id_comp, Hom.cell_comp_val]

theorem cell_eqToHom_val {P Q : Summand B} {F G : Hom P Q} (h : F = G) :
    cell (eqToHom h).1 = cell F.idem := by
  subst h
  rfl

theorem cell_eqToHom_comp_eqToHom {P Q : Summand B} {F G H : Hom P Q} (h : F = G) (h' : G = H) :
    cell (eqToHom h ≫ eqToHom h').1 = cell G.idem := by
  subst h h'
  exact (Hom.cell_comp_val _ _).trans (Hom.cell_idem F)

section

variable (P : Summand B)

theorem one_comp_one : P.one ≫ P.one = 𝟙 P.obj := by rw [P.one_eq, Strict.comp_id]

theorem cell_ofWhole_comp_toWhole : cell ((ofWhole P).comp (toWhole P)).idem = cell P.idem :=
  (Hom.cell_comp_idem _ _).trans P.idem_horiz

/-- The projection to a summand followed by the inclusion is a retract of the identity. -/
def retractOne : Retract ((ofWhole P).comp (toWhole P)) (Hom.one (whole P.obj)) where
  i := ⟨((ofWhole P).comp (toWhole P)).idem ≫ eqToHom (one_comp_one P), by
    rw [← Category.assoc, Hom.idem_comp], Category.comp_id _⟩
  r := ⟨eqToHom (one_comp_one P).symm ≫ ((ofWhole P).comp (toWhole P)).idem, Category.id_comp _, by
    rw [Category.assoc, Hom.idem_comp]⟩
  retract := Subtype.ext (by
    change (_ ≫ _) ≫ _ ≫ _ = ((ofWhole P).comp (toWhole P)).idem
    rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Hom.idem_comp])

theorem cell_retractOne_i : cell (retractOne P).i.1 = cell P.idem :=
  (cell_comp_eqToHom _ _).trans (cell_ofWhole_comp_toWhole P)

theorem cell_retractOne_r : cell (retractOne P).r.1 = cell P.idem :=
  (cell_eqToHom_comp _ _).trans (cell_ofWhole_comp_toWhole P)

theorem vert_idem_horiz : (cell P.idem * cell P.idem) ++ (cell P.idem * cell P.idem) =
    cell P.idem := by
  rw [P.idem_horiz, ← cell_comp, P.idem_comp]

/-- The inclusion of a summand is left adjoint to the projection. -/
def toWholeAdjunction : Bicategory.Adjunction (B := (core B).toTwoCat) (a := P) (b := whole P.obj)
    (toWhole P) (ofWhole P) where
  unit := (eqToHom (toWhole_comp_ofWhole P).symm : Hom.one P ⟶ (toWhole P).comp (ofWhole P))
  counit := (retractOne P).i
  left_triangle := (Splitting.leftZigzag_eq (C := (core B).toTwoCat) _ _).trans
    (Subtype.ext (cell_injective ((cell_zigzag _ (Hom.comp_assoc _ _ _) _).trans
      ((congrArg₂ (· ++ ·) ((Hom.cell_horiz_val _ _).trans (congrArg (· * _)
        (cell_eqToHom_val _))) ((Hom.cell_horiz_val _ _).trans (congrArg (_ * ·)
          (cell_retractOne_i P)))).trans ((vert_idem_horiz P).trans
            (cell_eqToHom_comp_eqToHom (Hom.one_comp (toWhole P)) (Hom.comp_one _).symm).symm)))))
  right_triangle := (Splitting.rightZigzag_eq (C := (core B).toTwoCat) _ _).trans
    (Subtype.ext (cell_injective ((cell_zigzag _ (Hom.comp_assoc _ _ _).symm _).trans
      ((congrArg₂ (· ++ ·) ((Hom.cell_horiz_val _ _).trans (congrArg (_ * ·)
        (cell_eqToHom_val _))) ((Hom.cell_horiz_val _ _).trans (congrArg (· * _)
          (cell_retractOne_i P)))).trans ((vert_idem_horiz P).trans
            (cell_eqToHom_comp_eqToHom (Hom.comp_one (ofWhole P)) (Hom.one_comp _).symm).symm)))))

/-- The projection to a summand is left adjoint to the inclusion. -/
def ofWholeAdjunction : Bicategory.Adjunction (B := (core B).toTwoCat) (a := whole P.obj) (b := P)
    (ofWhole P) (toWhole P) where
  unit := (retractOne P).r
  counit := (eqToHom (toWhole_comp_ofWhole P) : (toWhole P).comp (ofWhole P) ⟶ Hom.one P)
  left_triangle := (Splitting.leftZigzag_eq (C := (core B).toTwoCat) _ _).trans
    (Subtype.ext (cell_injective ((cell_zigzag _ (Hom.comp_assoc _ _ _) _).trans
      ((congrArg₂ (· ++ ·) ((Hom.cell_horiz_val _ _).trans (congrArg (· * _)
        (cell_retractOne_r P))) ((Hom.cell_horiz_val _ _).trans (congrArg (_ * ·)
          ((cell_eqToHom_val _).trans ((Hom.cell_comp_idem _ _).trans P.idem_horiz))))).trans
            ((vert_idem_horiz P).trans (cell_eqToHom_comp_eqToHom (Hom.one_comp (ofWhole P))
              (Hom.comp_one _).symm).symm)))))
  right_triangle := (Splitting.rightZigzag_eq (C := (core B).toTwoCat) _ _).trans
    (Subtype.ext (cell_injective ((cell_zigzag _ (Hom.comp_assoc _ _ _).symm _).trans
      ((congrArg₂ (· ++ ·) ((Hom.cell_horiz_val _ _).trans (congrArg (_ * ·)
        (cell_retractOne_r P))) ((Hom.cell_horiz_val _ _).trans (congrArg (· * _)
          ((cell_eqToHom_val _).trans ((Hom.cell_comp_idem _ _).trans P.idem_horiz))))).trans
            ((vert_idem_horiz P).trans (cell_eqToHom_comp_eqToHom (Hom.comp_one (toWhole P))
              (Hom.one_comp _).symm).symm)))))

end

open MultifusionClassification (hasAdjoints_map hasAdjoints_of_iso)

theorem toWhole_comp_comp {P Q : Summand B} (F : Hom P Q) :
    (toWhole P).comp (((ofWhole P).comp (F.comp (toWhole Q))).comp (ofWhole Q)) = F := by
  rw [Hom.comp_assoc, ← Hom.comp_assoc (toWhole P), toWhole_comp_ofWhole, Hom.one_comp,
    Hom.comp_assoc, toWhole_comp_ofWhole, Hom.comp_one]

/-- The 1-morphisms of summands have adjoints if those of the 2-category do. -/
theorem hasAdjoints (hB : ∀ {x y : B} (f : x ⟶ y), HasAdjoints f) {P Q : (core B).toTwoCat}
    (F : P ⟶ Q) : HasAdjoints F := by
  let P' : (core B).toTwoCat := whole P.obj
  let Q' : (core B).toTwoCat := whole Q.obj
  let M : P' ⟶ Q' := (ofWhole P).comp (F.comp (toWhole Q))
  have : IsIdempotentComplete (Q' ⟶ P') := isIdempotentComplete _ _
  have hM : HasAdjoints (B := (core B).toTwoCat) M :=
    HasAdjoints.of_retract (hasAdjoints_map (wholeFun B) (hB M.obj)) (retractWhole M)
  have hP : HasAdjoints (B := (core B).toTwoCat) (toWhole P) :=
    ⟨⟨_, ⟨toWholeAdjunction P⟩⟩, _, ⟨ofWholeAdjunction P⟩⟩
  have hQ : HasAdjoints (B := (core B).toTwoCat) (ofWhole Q) :=
    ⟨⟨_, ⟨ofWholeAdjunction Q⟩⟩, _, ⟨toWholeAdjunction Q⟩⟩
  exact hasAdjoints_of_iso (eqToIso (toWhole_comp_comp F)) (hP.comp (hM.comp hQ))

/-- The retracts of the identity of a summand split. -/
theorem exists_splitting {P : Summand B} (f : Hom P P) (t : Retract f (Hom.one P)) :
    ∃ (Q : Summand B) (l : Hom Q P) (r : Hom P Q), Nonempty (l.comp r ≅ Hom.one Q) ∧
      Nonempty (r.comp l ≅ f) := by
  let e := t.r ≫ t.i
  have he : e.1 ≫ e.1 = e.1 := congrArg Subtype.val (show (t.r ≫ t.i) ≫ t.r ≫ t.i = t.r ≫ t.i by
    simp)
  let Q : Summand B := ⟨P.obj, P.one, P.one_eq, e.1, he⟩
  let l : Hom Q P := ⟨P.one, e.1, he, Q.idem_horiz, Hom.right_val e⟩
  let r : Hom P Q := ⟨P.one, e.1, he, Hom.left_val e, Q.idem_horiz⟩
  let F : Hom P P := ⟨P.one, e.1, he, Hom.left_val e, Hom.right_val e⟩
  let i : F ⟶ Hom.one P := ⟨e.1, he, e.2.2⟩
  let p : Hom.one P ⟶ F := ⟨e.1, e.2.1, he⟩
  have hF : r.comp l = F := Hom.ext_cell ((Hom.cell_comp_idem _ _).trans Q.idem_horiz)
  refine ⟨Q, l, r, ⟨eqToIso (Hom.ext_cell ((Hom.cell_comp_idem _ _).trans Q.idem_horiz))⟩,
    ⟨eqToIso hF ≪≫ ⟨i ≫ t.r, t.i ≫ p, ?_, ?_⟩⟩⟩
  · have h : i ≫ e ≫ p = 𝟙 F := Subtype.ext (by
      change e.1 ≫ e.1 ≫ e.1 = e.1
      rw [he, he])
    rw [← h]
    simp [e]
  · have h : p ≫ i = e := Subtype.ext he
    rw [Category.assoc, reassoc_of% h]
    simp [e]

section

variable {ι : Type} {D : LinearGrayCat.{w, u} k ι}

/-- The linear Gray category of summands has adjoints if `D` does. -/
theorem hasAdjoints_hom (hD : ∀ {i j : ι} {x y : D.hom i j} (f : x ⟶ y), HasAdjoints f) {i j : ι}
    {P Q : (functor.obj D).hom i j} (F : P ⟶ Q) : HasAdjoints F :=
  hasAdjoints hD F

/-- The linear Gray category of summands has duals if `D` does. -/
theorem hasDuals (hD : D.HasDuals) :
    (functor.obj D).HasDuals := fun {i j} (P : Summand (D.hom i j)) => by
  obtain ⟨⟨y, hy⟩, z, hz⟩ := hD P.obj
  have h : Nonempty ((toWhole P).comp (ofWhole P) ≅ Hom.one P) :=
    ⟨eqToIso (toWhole_comp_ofWhole P)⟩
  refine ⟨exists_isDualPair_of_retract
    (MultifusionClassification.isDualPair_map (inclusion.app D) hy) h (retractOne P)
      fun f ⟨t⟩ => exists_splitting f t, ?_⟩
  obtain ⟨Q, hQ⟩ := exists_isDualPair_of_retract (D := reverse (functor.obj D))
    (isDualPair_reverse_iff.2 (MultifusionClassification.isDualPair_map (inclusion.app D) hz))
      h (retractOne P) fun f ⟨t⟩ => exists_splitting f t
  exact ⟨Q, isDualPair_reverse_iff.1 hQ⟩

end

end Summand

end FurtherProofs.GrayCategories
