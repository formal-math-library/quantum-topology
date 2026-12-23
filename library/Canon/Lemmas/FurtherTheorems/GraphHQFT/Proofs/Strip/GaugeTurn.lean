/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ActionConj
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.DressPart
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.GaugeDress

/-!
# Parts of dressed graphs whose colours are turned

A dressed graph over a group is mapped to another one, whose colours are changed by elements of the
group.  If these elements are undone, then the first graph is a part of the second one.

## Main definitions

* `FurtherTheory.GraphHQFT.GDress.Turn`: the colours of a part are changed by elements of the group.

## Main results

* `FurtherTheory.GraphHQFT.GDress.Turn.gauge`: the elements are multiplied by those of a change.
* `FurtherTheory.GraphHQFT.GDress.Turn.toPart`: parts of dressed graphs.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT

universe w w' v' v u

noncomputable section

/-- Squares of isomorphisms over the elements of a group are composed. -/
theorem TensorCat.GroupAction.compIso_comp {G : Type w} [Group G] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] (T : GroupAction G C) {X X' X'' Y Y' Y'' : C} {a b c d p q s t m l n : G}
    {f : X ≅ (T.F a).obj X'} {f' : X' ≅ (T.F b).obj X''} {g : Y ≅ (T.F c).obj Y'}
    {g' : Y' ≅ (T.F d).obj Y''} {i : X ≅ (T.F p).obj Y} {i' : X' ≅ (T.F q).obj Y'}
    {i'' : X'' ≅ (T.F s).obj Y''} {h₁ : a * q = m} {h₂ : p * c = m}
    (h : T.compIso h₁ f i' = T.compIso h₂ i g) {h₃ : b * s = l} {h₄ : q * d = l}
    (h' : T.compIso h₃ f' i'' = T.compIso h₄ i' g') {hb : a * b = t} {hd : c * d = n} {m' : G}
    (h₅ : t * s = m') (h₆ : p * n = m') :
    T.compIso h₅ (T.compIso hb f f') i'' = T.compIso h₆ i (T.compIso hd g g') := by
  have e : a * l = m' := by rw [← h₃, ← mul_assoc, hb, h₅]
  have e' : m * d = m' := by rw [← h₂, mul_assoc, hd, h₆]
  rw [T.compIso_assoc _ _ _ hb h₅ h₃ e, h', ← T.compIso_assoc _ _ _ h₁ e' h₄ e, h,
    T.compIso_assoc _ _ _ h₂ e' hd h₆]

namespace FurtherTheory.GraphHQFT

open RibbonGraph

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {γ : Grading G C} [RightRigidCategory γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  {V W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph V} {Γ' : RibbonGraph W} {ι ι' : Type}
  {tip : ι → Fin Γ.arcs × Bool} {tip' : ι' → Fin Γ'.arcs × Bool}

/-- **A part of a dressed graph whose colours are turned** by the elements `t` at the strata and `e`
at the free ends. -/
structure GDress.Turn (D : GDress S Γ tip) (D' : GDress S Γ' tip') {f : Fin Γ.arcs → Fin Γ'.arcs}
    {g : Fin Γ.coupons → Fin Γ'.coupons}
    (hl : ∀ c top, Γ'.legs (g c) top = (Γ.legs c top).map (Prod.map f id))
    (free : ι → Γ'.Leg ⊕ ι') (t : Γ.Stratum → G) (e : ι → G) where
  endOf_eq : ∀ h, endOf tip' (mapPlace hl free h) = Prod.map f id (endOf tip h)
  /-- The isomorphism of the colours of an arc in its middle. -/
  mid : ∀ r r', r' = f r → (D'.mid r' ≅ (S.action.F (t (.inl r))).obj (D.mid r))
  /-- The isomorphism of the colours at an end. -/
  near : ∀ h, D'.near (mapPlace hl free h) ≅
    (S.action.F (Sum.elim (fun l => t (.inr l.1)) e h)).obj (D.near h)
  degree_eq : ∀ h, D'.degree (mapPlace hl free h) * t (.inl (endOf tip h).1) =
    Sum.elim (fun l => t (.inr l.1)) e h * D.degree h
  iso_comp : ∀ h, S.action.compIso (degree_eq h) (D'.iso (mapPlace hl free h))
      (mid _ _ (congrArg Prod.fst (endOf_eq h))) = S.action.compIso rfl (near h) (D.iso h)
  hom_comp : ∀ c, D'.hom (g c) ≫ (tensorIso (S.action.F (t (.inr c)))
      (Y := fun i => signed (((Γ.legs c true).get i).2 != true) (D.near (.inl ⟨c, true, i⟩)))
      (length_of_eq_map (hl c true)) fun i => signedIso (S.action.F (t (.inr c)))
        (near (.inl ⟨c, true, i.cast (length_of_eq_map (hl c true))⟩))
          (congrArg (·.2 != true) (get_of_eq_map (hl c true) i))).hom =
    (tensorIso (S.action.F (t (.inr c)))
      (Y := fun i => signed (((Γ.legs c false).get i).2 != false) (D.near (.inl ⟨c, false, i⟩)))
      (length_of_eq_map (hl c false)) fun i => signedIso (S.action.F (t (.inr c)))
        (near (.inl ⟨c, false, i.cast (length_of_eq_map (hl c false))⟩))
          (congrArg (·.2 != false) (get_of_eq_map (hl c false) i))).hom ≫
      (S.action.F (t (.inr c))).map (D.hom c)

/-- A strand whose colours are compared over the neutral element passes behind a face. -/
theorem comp_behind [RightRigidCategory C] [PivotalCategoryB C] (hS : IsGCentreConstruction γ S)
    {g g' t s m : G} (ht : 1 = t) (hs : 1 = s) (h₁ : g' * t = m) (h₂ : s * g = m)
    {U U' V V' : γ.GCentre} {i' : U' ≅ (S.action.F g').obj V'} {i : U ≅ (S.action.F g).obj V}
    {v : V' ≅ (S.action.F t).obj V} {u : U' ≅ (S.action.F s).obj U}
    (h : S.action.compIso h₁ i' v = S.action.compIso h₂ u i) {e e' : Bool} (he : e' = e) (A : C) :
    (open scoped Classical in if hA : γ.component g' A then
      (behind hS hA (signedIso (S.action.F g') i' (rfl : e' = e'))).hom else 0) ≫
        (signedIso (𝟭 _) (Y := U) (u ≪≫ (S.action.oneIso hs U).symm) he).hom.f ▷ A =
      A ◁ (signedIso (𝟭 _) (Y := V) (v ≪≫ (S.action.oneIso ht V).symm) he).hom.f ≫
        (open scoped Classical in if hA : γ.component g A then
          (behind hS hA (signedIso (S.action.F g) i (rfl : e = e))).hom else 0) := by
  subst ht hs he
  obtain rfl : g = m := (one_mul g).symm.trans h₂
  obtain rfl : g' = g := (mul_one g').symm.trans h₁
  by_cases hA : γ.component g' A
  swap
  · rw [dif_neg hA, dif_neg hA, Limits.zero_comp, Limits.comp_zero]
  rw [dif_pos hA, dif_pos hA]
  have h₃ : ∀ Z : γ.GCentre, (S.action.oneIso rfl Z).symm = S.action.unitIso.app Z := fun Z => by
    ext1
    simp [GroupAction.oneIso, GroupAction.congrIso]
  rw [h₃, h₃]
  rw [S.action.compIso_one, S.action.one_compIso] at h
  refine (whiskerLeft_behind hS hA ?_).symm
  have h₄ := signedIso_transIso (Functor.leftUnitor (S.action.F g')) (F' := 𝟭 _) i'
    (v ≪≫ S.action.unitIso.app V) (rfl : e' = e') rfl rfl
  have h₅ := signedIso_transIso (S.action.F g').rightUnitor (F := 𝟭 _)
    (u ≪≫ S.action.unitIso.app U) i (rfl : e' = e') rfl rfl
  rw [transIso_leftUnitor, transIso_leftUnitor, h] at h₄
  rw [transIso_rightUnitor, transIso_rightUnitor] at h₅
  exact congrArg Iso.hom (h₅.symm.trans h₄)

/-- The isomorphisms of tensor products of colours that are compared over the neutral element. -/
theorem tensorIso_oneIso_symm {t : G} (ht : 1 = t) {m n : ℕ} (h : m = n) {X : Fin m → γ.GCentre}
    {Y : Fin n → γ.GCentre} (f : ∀ i, X i ≅ (S.action.F t).obj (Y (i.cast h))) {s : Fin m → Bool}
    {s' : Fin n → Bool} (hs : ∀ i, s i = s' (i.cast h)) :
    tensorIso (𝟭 _) (Y := fun i => signed (s' i) (Y i)) h (fun i => signedIso (𝟭 _)
        (f i ≪≫ (S.action.oneIso ht _).symm) (hs i)) ≪≫
          S.action.oneIso ht (tensorObj fun i => signed (s' i) (Y i)) =
      tensorIso (S.action.F t) (Y := fun i => signed (s' i) (Y i)) h
        fun i => signedIso (S.action.F t) (f i) (hs i) := by
  rw [← tensorIso_oneIso]
  refine (transIso_rightUnitor _ _).symm.trans
    ((tensorIso_transIso (S.action.F t).rightUnitor h rfl h _ _).symm.trans ?_)
  refine congrArg (tensorIso _ h) (funext fun i => ?_)
  refine (signedIso_transIso (S.action.F t).rightUnitor _ _ _ rfl (hs i)).symm.trans ?_
  rw [transIso_rightUnitor, Iso.trans_assoc, Iso.symm_self_id]
  exact congrArg (signedIso _ · _) (Iso.trans_refl _)

namespace GDress

section Gauge

variable (D : GDress S Γ tip) (u : Γ.Stratum → G)

/-- The element of the group by which a change of the colours changes that at an end of an arc. -/
def endElem : Γ.Leg ⊕ ι → G :=
  Sum.elim (fun l => u (.inr l.1)) fun _ => 1

/-- The changed colour at an end of an arc. -/
def gaugeNear : ∀ h, (D.gauge u).near h ≅ (S.action.F (endElem u h)).obj (D.near h)
  | .inl _ => Iso.refl _
  | .inr _ => (S.action.unitIso.app _).symm

theorem degree_gauge (h : Γ.Leg ⊕ ι) : (D.gauge u).degree h * u (.inl (endOf tip h).1) =
    endElem u h * D.degree h := by
  rcases h with l | a
  · exact inv_mul_cancel_right _ _
  · exact (inv_mul_cancel_right _ _).trans (one_mul _).symm

theorem iso_gauge (h : Γ.Leg ⊕ ι) {m : G}
    (h₁ : (D.gauge u).degree h * u (.inl (endOf tip h).1) = m) (h₂ : endElem u h * D.degree h = m) :
    S.action.compIso h₁ ((D.gauge u).iso h) (Iso.refl _) =
      S.action.compIso h₂ (D.gaugeNear u h) (D.iso h) := by
  rcases h with l | a
  · subst h₂
    exact S.action.compIso_rightDivIso _ _ _
  · obtain rfl : D.degree (.inr a) = m := (one_mul _).symm.trans h₂
    exact (S.action.compIso_rightDivIso _ _ _).trans (S.action.unitIso_compIso h₂ _).symm

end Gauge

namespace Turn

variable {D : GDress S Γ tip} {D' : GDress S Γ' tip'} {f : Fin Γ.arcs → Fin Γ'.arcs}
  {g : Fin Γ.coupons → Fin Γ'.coupons}
  {hl : ∀ c top, Γ'.legs (g c) top = (Γ.legs c top).map (Prod.map f id)}
  {free : ι → Γ'.Leg ⊕ ι'} {t : Γ.Stratum → G} {e : ι → G} (I : D.Turn D' hl free t e)
  (u : Γ'.Stratum → G)

/-- **The colours of the larger graph are changed**, too. -/
def gauge : D.Turn (D'.gauge u) hl free (fun s => u (s.map f g) * t s)
    fun a => endElem u (free a) * e a where
  endOf_eq := I.endOf_eq
  mid r r' hr := S.action.compIso (congrArg (fun r => u (.inl r) * _) hr) (Iso.refl _)
    (I.mid r r' hr)
  near
    | .inl l => S.action.compIso rfl (D'.gaugeNear u (.inl (mapLeg hl l))) (I.near (.inl l))
    | .inr a => S.action.compIso rfl (D'.gaugeNear u (free a)) (I.near (.inr a))
  degree_eq h := by
    have h₁ := D'.degree_gauge u (mapPlace hl free h)
    have h₂ := I.degree_eq h
    have h₃ : (endOf tip' (mapPlace hl free h)).1 = f (endOf tip h).1 :=
      congrArg Prod.fst (I.endOf_eq h)
    rw [h₃] at h₁
    refine (mul_assoc _ _ _).symm.trans ((congrArg (· * _) h₁).trans ?_)
    rw [mul_assoc, h₂]
    rcases h with l | a
    exacts [(mul_assoc _ _ _).symm, (mul_assoc _ _ _).symm]
  iso_comp h := by
    have h₁ := D'.iso_gauge u (mapPlace hl free h) (D'.degree_gauge u _) rfl
    have h₂ := I.iso_comp h
    rcases h with l | a
    · exact (S.action.compIso_comp h₁.symm h₂.symm _ _).symm
    · exact (S.action.compIso_comp h₁.symm h₂.symm _ _).symm
  hom_comp c := by
    have h₁ : (D'.gauge u).hom (g c) ≫ (moveIso (S := S) (u (.inr (g c))) _ _).hom =
        (moveIso (S := S) (u (.inr (g c))) _ _).hom ≫
          (S.action.F (u (.inr (g c)))).map (D'.hom (g c)) := by
      simp [GDress.gauge]
    have h₂ := comp_transIso_hom (S.action.mulIso rfl) h₁ (I.hom_comp c)
    have h₃ : ∀ top : Bool, tensorIso (S.action.F (u (.inr (g c)) * t (.inr c)))
        (X := fun i => signed (((Γ'.legs (g c) top).get i).2 != top)
          ((S.action.F (u (.inr (g c)))).obj (D'.near (.inl ⟨g c, top, i⟩))))
        (Y := fun i => signed (((Γ.legs c top).get i).2 != top) (D.near (.inl ⟨c, top, i⟩)))
        (length_of_eq_map (hl c top)) (fun i => signedIso _
          (S.action.compIso rfl (Iso.refl _)
            (I.near (.inl ⟨c, top, i.cast (length_of_eq_map (hl c top))⟩)))
          (congrArg (·.2 != top) (get_of_eq_map (hl c top) i))) =
      transIso (S.action.mulIso rfl) (moveIso (S := S) (u (.inr (g c))) _ _)
        (tensorIso (S.action.F (t (.inr c)))
          (Y := fun i => signed (((Γ.legs c top).get i).2 != top) (D.near (.inl ⟨c, top, i⟩)))
          (length_of_eq_map (hl c top)) fun i => signedIso _
            (I.near (.inl ⟨c, top, i.cast (length_of_eq_map (hl c top))⟩))
            (congrArg (·.2 != top) (get_of_eq_map (hl c top) i))) := fun top =>
      (congrArg (tensorIso _ _) (funext fun i => signedIso_transIso _ _ _ rfl _ _)).trans
        (tensorIso_transIso (S.action.mulIso rfl) rfl _ _ _ _)
    exact (congrArg (_ ≫ Iso.hom ·) (h₃ true)).trans
      (h₂.trans (congrArg (Iso.hom · ≫ _) (h₃ false)).symm)

variable [RightRigidCategory C] [PivotalCategoryB C] [PivotalCategoryB γ.GCentre]
  (hS : IsGCentreConstruction γ S) (ht : ∀ s, 1 = t s) (he : ∀ a, 1 = e a)

/-- **A part of a dressed graph**, if the colours are turned by the neutral element. -/
def toPart : (D.toDress hS).Part (D'.toDress hS) hl free where
  endOf_eq := I.endOf_eq
  mid r r' hr := I.mid r r' hr ≪≫ (S.action.oneIso (ht _) _).symm
  near
    | .inl l => I.near (.inl l) ≪≫ (S.action.oneIso (ht _) _).symm
    | .inr a => I.near (.inr a) ≪≫ (S.action.oneIso (he _) _).symm
  pass_comp h A := by
    rcases h with l | a
    · exact comp_behind hS (ht _) (ht _) _ _ (I.iso_comp (.inl l)) _ A
    · exact comp_behind hS (ht _) (he _) _ _ (I.iso_comp (.inr a)) _ A
  hom_comp c := by
    have key : ∀ {A A' B B' : γ.GCentre} {p : A ⟶ A'} {q : B ⟶ B'} {a : A ≅ B} {a' : A' ≅ B'}
        {E : A ≅ (S.action.F (t (.inr c))).obj B} {E' : A' ≅ (S.action.F (t (.inr c))).obj B'}
        (_ : a ≪≫ S.action.oneIso (ht _) B = E) (_ : a' ≪≫ S.action.oneIso (ht _) B' = E')
        (_ : p ≫ E'.hom = E.hom ≫ (S.action.F (t (.inr c))).map q), a.hom ≫ q = p ≫ a'.hom := by
      rintro A A' B B' p q a a' _ _ rfl rfl h
      have h' := S.action.oneIso_naturality (ht (.inr c)) q
      rw [← cancel_mono (S.action.oneIso (ht (.inr c)) B').hom]
      simpa [h'] using h.symm
    have h₁ := fun top => tensorIso_oneIso_symm (S := S) (ht (.inr c)) (length_of_eq_map (hl c top))
      (X := fun i => D'.near (.inl ⟨g c, top, i⟩)) (Y := fun i => D.near (.inl ⟨c, top, i⟩))
      (fun i => I.near (.inl ⟨c, top, i.cast (length_of_eq_map (hl c top))⟩))
      (s := fun i => ((Γ'.legs (g c) top).get i).2 != top)
      (s' := fun i => ((Γ.legs c top).get i).2 != top)
      fun i => congrArg (·.2 != top) (get_of_eq_map (hl c top) i)
    exact key (h₁ false) (h₁ true) (I.hom_comp c)

end Turn

end GDress

end FurtherTheory.GraphHQFT

end
