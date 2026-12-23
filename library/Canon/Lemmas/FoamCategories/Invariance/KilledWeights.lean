/-
The completed hom categories of the categorified quantum group with killed weights.
-/
import Canon.KacMoody.CompletedShift
import Canon.KacMoody.IdempotentCompletion
import Canon.Lemmas.Bicategory.ShiftedSumRetract
import Canon.Lemmas.FoamCategories.Invariance.ObjectQuotient

/-!
# Killed weights

Given a set of weights, the words of `E_i` and `F_i` that pass through one of them span an ideal
in every completed hom category of `KacMoody.U`, stable under horizontal composition and under
the grading shifts.  The quotient by it is where the single-term computations of the invariance
of link complexes take place: a 2-representation that is zero on these weights factors through
it.

## Main results

* `FoamCat.PassesThrough`, `FoamCat.killedObjects`, `FoamCat.KilledHom`: the quotient.
* `FoamCat.killedShift`: the grading shifts of the quotient.
* `FoamCat.killedWhiskerLeft`: horizontal composition with a fixed 1-morphism.
-/

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody Idempotents

universe u v w

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)]

/-- The word of the 1-morphism passes through a weight of the set `bad`, at one of its ends or
between two letters. -/
def PassesThrough (bad : Set X) {a b : X} (f : U.obj k α h Q c a ⟶ U.obj k α h Q c b) : Prop :=
  ∃ u v : List (Letter I), f.1 = u ++ v ∧ wordAct (act α) v a ∈ bad

/-- A composite passes through a killed weight if its first factor does. -/
theorem PassesThrough.comp_right {bad : Set X} {a b d : X}
    {f : U.obj k α h Q c a ⟶ U.obj k α h Q c b} (hf : PassesThrough bad f)
    (g : U.obj k α h Q c b ⟶ U.obj k α h Q c d) : PassesThrough bad (f ≫ g) := by
  obtain ⟨u, v, e, hv⟩ := hf
  exact ⟨g.1 ++ u, v, by show g.1 ++ f.1 = _; rw [e, List.append_assoc], hv⟩

/-- A composite passes through a killed weight if its second factor does. -/
theorem PassesThrough.comp_left {bad : Set X} {a b d : X}
    {g : U.obj k α h Q c b ⟶ U.obj k α h Q c d} (hg : PassesThrough bad g)
    (f : U.obj k α h Q c a ⟶ U.obj k α h Q c b) : PassesThrough bad (f ≫ g) := by
  obtain ⟨u, v, e, hv⟩ := hg
  refine ⟨u, v ++ f.1, by show g.1 ++ f.1 = _; rw [e, List.append_assoc], ?_⟩
  rw [wordAct_append]
  have hf : wordAct (act α) f.1 a = b := f.2
  rwa [hf]

section Completed

variable [Grading (U k α h Q c)]

/-- The shifts of the words through killed weights. -/
def killedObjects (bad : Set X) (a b : X) :
    ObjectProperty (Karoubi (Mat_ ((Shifted.mk (U.obj k α h Q c a) : Shifted (U k α h Q c)) ⟶
      Shifted.mk (U.obj k α h Q c b)))) :=
  fun P => ∃ (f : U.obj k α h Q c a ⟶ U.obj k α h Q c b) (t : ℤ),
    PassesThrough bad f ∧ P = Shifted.shiftObj f t

/-- The completed hom category from `a` to `b` modulo the killed weights. -/
abbrev KilledHom (bad : Set X) (a b : X) : Type _ :=
  ObjectQuotient (killedObjects (k := k) (α := α) (h := h) (Q := Q) (c := c) bad a b)

/-- The functor to the hom category modulo the killed weights. -/
noncomputable abbrev killedFunctor (bad : Set X) (a b : X) :
    Karoubi (Mat_ ((Shifted.mk (U.obj k α h Q c a) : Shifted (U k α h Q c)) ⟶
      Shifted.mk (U.obj k α h Q c b))) ⥤ KilledHom (k := k) (α := α) (h := h) (Q := Q) (c := c)
        bad a b :=
  objectQuotientFunctor _

/-- In the quotient, composition with `P` on the left kills what is killed. -/
theorem id_killed_karComp_left {bad : Set X} {a b d : X}
    (P : Karoubi (Mat_ ((Shifted.mk (U.obj k α h Q c a) : Shifted (U k α h Q c)) ⟶
      Shifted.mk (U.obj k α h Q c b))))
    {z} (hz : killedObjects bad b d z) :
    𝟙 ((killedFunctor bad a d).obj (karComp P z)) = 0 := by
  obtain ⟨f, t, hf, rfl⟩ := hz
  refine id_map_eq_zero_of_isSumRetract
    (karCompRight (Shifted.mk (U.obj k α h Q c a)) (Shifted.shiftObj f t) ⋙
      killedFunctor bad a d) (Shifted.isSumRetract_shiftObj P) fun x => ?_
  let e : karComp (Shifted.shiftObj x.1 x.2) (Shifted.shiftObj f t) ≅
      Shifted.shiftObj (x.1 ≫ f) (x.2 + t) :=
    karOfIdemComp _ _ _ _ _ _ ≪≫ karOfIdemIso _ _ (𝟙 _) (𝟙 _)
      (Subtype.ext (show 𝟙 _ ≫ 𝟙 _ = hcomp₂B (𝟙 x.1) (𝟙 f) by
        rw [hcomp₂_idB, Category.id_comp])) (Category.id_comp _)
  have h0 := id_objectQuotient_eq_zero (Z := killedObjects bad a d)
    (z := Shifted.shiftObj (x.1 ≫ f) (x.2 + t)) ⟨x.1 ≫ f, x.2 + t, hf.comp_left _, rfl⟩
  exact id_map_eq_zero_of_iso (killedFunctor bad a d) e h0

/-- In the quotient, composition with `P` on the right kills what is killed. -/
theorem id_killed_karComp_right {bad : Set X} {a b d : X}
    (P : Karoubi (Mat_ ((Shifted.mk (U.obj k α h Q c b) : Shifted (U k α h Q c)) ⟶
      Shifted.mk (U.obj k α h Q c d))))
    {z} (hz : killedObjects bad a b z) :
    𝟙 ((killedFunctor bad a d).obj (karComp z P)) = 0 := by
  obtain ⟨f, t, hf, rfl⟩ := hz
  refine id_map_eq_zero_of_isSumRetract
    (karCompLeft (Shifted.shiftObj f t) (Shifted.mk (U.obj k α h Q c d)) ⋙
      killedFunctor bad a d) (Shifted.isSumRetract_shiftObj P) fun x => ?_
  let e : karComp (Shifted.shiftObj f t) (Shifted.shiftObj x.1 x.2) ≅
      Shifted.shiftObj (f ≫ x.1) (t + x.2) :=
    karOfIdemComp _ _ _ _ _ _ ≪≫ karOfIdemIso _ _ (𝟙 _) (𝟙 _)
      (Subtype.ext (show 𝟙 _ ≫ 𝟙 _ = hcomp₂B (𝟙 f) (𝟙 x.1) by
        rw [hcomp₂_idB, Category.id_comp])) (Category.id_comp _)
  have h0 := id_objectQuotient_eq_zero (Z := killedObjects bad a d)
    (z := Shifted.shiftObj (f ≫ x.1) (t + x.2)) ⟨f ≫ x.1, t + x.2, hf.comp_right _, rfl⟩
  exact id_map_eq_zero_of_iso (killedFunctor bad a d) e h0

variable (bad : Set X) {a b d : X}

/-- Composition with a fixed 1-morphism on the left, modulo the killed weights. -/
noncomputable def killedWhiskerLeft
    (P : Karoubi (Mat_ ((Shifted.mk (U.obj k α h Q c a) : Shifted (U k α h Q c)) ⟶
      Shifted.mk (U.obj k α h Q c b)))) :
    KilledHom (k := k) (α := α) (h := h) (Q := Q) (c := c) bad b d ⥤
      KilledHom (k := k) (α := α) (h := h) (Q := Q) (c := c) bad a d :=
  liftObjectQuotient (karCompLeft P _ ⋙ killedFunctor bad a d)
    fun _ hz => id_killed_karComp_left P hz

/-- Composition on the left is additive modulo the killed weights. -/
instance killedWhiskerLeft_additive
    (P : Karoubi (Mat_ ((Shifted.mk (U.obj k α h Q c a) : Shifted (U k α h Q c)) ⟶
      Shifted.mk (U.obj k α h Q c b)))) :
    (killedWhiskerLeft (d := d) bad P).Additive := by
  delta killedWhiskerLeft
  exact liftObjectQuotient_additive _ _

end Completed

section Shift

variable {C : QuantumGroup.CartanDatum I} {hα : ∀ i j, h i (α j) = C.cartan i j}
  {hQ0 : ∀ i, Q i i = 0}
  {hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j))}

omit [Fact (IsBubbleCompatible α h Q c)] in
/-- The extension of an additive functor to formal sums and images of idempotents is additive. -/
theorem additive_extend_mapMat {C D : Type*} [Category C] [Category D] [Preadditive C]
    [Preadditive D] (F : C ⥤ D) [F.Additive] :
    ((functorExtension₂ (Mat_ C) (Mat_ D)).obj F.mapMat_).Additive :=
  ⟨Karoubi.Hom.ext (Mat_.hom_ext _ _ fun _ _ => F.map_add)⟩

omit [Fact (IsBubbleCompatible α h Q c)] in
/-- The translation of shifted 1-morphisms is additive, in any graded bicategory. -/
theorem additive_translate {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    [Grading B] {a b : B} (t : ℤ) :
    Functor.Additive (C := (Shifted.mk a : Shifted B) ⟶ Shifted.mk b)
      (D := (Shifted.mk a : Shifted B) ⟶ Shifted.mk b)
      { obj := fun f => Shifted.Hom.mk f.hom (f.shift + t)
        map := fun η => ⟨η.1, Grading.mem_of_eq (by ring) η.2⟩ } :=
  ⟨Subtype.ext rfl⟩

/-- The grading shifts are additive. -/
instance completedShift_additive (a b : X) (t : ℤ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    (U.completedShift k α h Q c C hα hQ0 hQ a b t).Additive :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  by
    delta U.completedShift
    exact @additive_extend_mapMat _ _ _ _ _ _ _ (additive_translate (B := U k α h Q c) t)

/-- The grading shifts modulo the killed weights. -/
noncomputable def killedShift (bad : Set X) (a b : X) (t : ℤ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    KilledHom (k := k) (α := α) (h := h) (Q := Q) (c := c) bad a b ⥤
      KilledHom (k := k) (α := α) (h := h) (Q := Q) (c := c) bad a b :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  liftObjectQuotient (U.completedShift k α h Q c C hα hQ0 hQ a b t ⋙ killedFunctor bad a b)
    fun _ hz => by
      obtain ⟨f, s, hf, rfl⟩ := hz
      exact id_objectQuotient_eq_zero ⟨f, s + t, hf, rfl⟩

/-- The grading shifts are additive modulo the killed weights. -/
instance killedShift_additive (bad : Set X) (a b : X) (t : ℤ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    (killedShift (C := C) (hα := hα) (hQ0 := hQ0) (hQ := hQ) (k := k) (h := h) (Q := Q) (c := c)
      (α := α) bad a b t).Additive := by
  delta killedShift
  exact liftObjectQuotient_additive _ _

end Shift

end FoamCat
