/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FillingImage
import Canon.Lemmas.FurtherTheory.GraphHQFT.Stabilisation
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Weight
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.DressIso

/-!
# Dresses with other colours at the ends

The colours of a dressed graph at the ends of its arcs may be replaced by isomorphic ones.  In a
graph with an inserted coupon the strands then have at this coupon the colour of the old end.

## Main definitions

* `FurtherTheory.GraphHQFT.Dress.change`: the dress with other colours at the ends.

## Main results

* `FurtherTheory.GraphHQFT.Dress.exists_isBead`: the dress of a graph with an inserted coupon.
-/

open CategoryTheory MonoidalCategory

universe v v'' u u'

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v''} D]
  [MonoidalCategory D] [RightRigidCategory D] {F : D ⥤ C}
  {W : HQFT.Cobordism.{0} 2} {Γ Γ' : RibbonGraph W} {ι : Type} {tip : ι → Fin Γ.arcs × Bool}
  {tip' : ι → Fin Γ'.arcs × Bool}

namespace Dress

variable (d : Dress F Γ tip) {near : Γ.Leg ⊕ ι → D} (i : ∀ h, d.near h ≅ near h)

/-- The isomorphism of the products of the colours on a base of a coupon. -/
def baseIso (c : Fin Γ.coupons) (top : Bool) :
    tensorObj (fun j => signed (((Γ.legs c top).get j).2 != top) (d.near (.inl ⟨c, top, j⟩))) ≅
      tensorObj fun j => signed (((Γ.legs c top).get j).2 != top) (near (.inl ⟨c, top, j⟩)) :=
  tensorIso (𝟭 D) (Y := fun j => signed (((Γ.legs c top).get j).2 != top) (near (.inl ⟨c, top, j⟩)))
    rfl fun j => signedIso (𝟭 D) (Y := near _) (i (.inl ⟨c, top, j⟩)) rfl

/-- **The dress with other colours at the ends**, which are isomorphic to the given ones. -/
def change : Dress F Γ tip where
  mid := d.mid
  near := near
  pass h A := d.pass h A ≫ F.map (signedIso (𝟭 D) (Y := near h) (i h) rfl).hom ▷ A
  hom c := (d.baseIso i c false).inv ≫ d.hom c ≫ (d.baseIso i c true).hom

/-- It is isomorphic to the given one if the colours on the boundary are the same. -/
def changeIso (hi : ∀ a, ∃ e, i (.inr a) = eqToIso e) : (d.change i).Iso d where
  arc := .refl _
  coupon := .refl _
  legs_eq c top := (List.map_id _).symm
  toPart :=
    { endOf_eq := Sum.rec (fun _ => rfl) fun _ => rfl
      mid := fun r r' hr => eqToIso (congrArg d.mid hr)
      near := Sum.rec (fun l => i (.inl l)) fun a => i (.inr a)
      pass_comp := by
        have key : ∀ {V N : D} {e : Bool} (p : V = V) (q : e = e) {A : C}
            (f : A ⊗ F.obj (signed e V) ⟶ F.obj (signed e N) ⊗ A),
              f = A ◁ F.map (signedIso (𝟭 D) (Y := V) (eqToIso p) q).hom ≫ f := by
          intro V N e p q A f
          refine (Category.id_comp f).symm.trans (congrArg (· ≫ f) ?_)
          have h : (signedIso (𝟭 D) (Y := V) (eqToIso p) q).hom = 𝟙 _ :=
            congrArg Iso.hom (signedIso_id_refl V q)
          rw [h, F.map_id]
          exact (MonoidalCategory.whiskerLeft_id _ _).symm
        rintro (l | a) A
        · exact key rfl rfl ((d.change i).pass (.inl l) A)
        · exact key rfl rfl ((d.change i).pass (.inr a) A)
      hom_comp := fun c => (Iso.hom_inv_id_assoc (d.baseIso i c false) _) }
  near_eq := hi

theorem comp_signedIso_refl {N : D} {b : Bool} {A X : C} (f : X ⟶ F.obj (signed b N) ⊗ A)
    (h : b = b) : f ≫ F.map (signedIso (𝟭 D) (Y := N) (Iso.refl N) h).hom ▷ A = f := by
  refine (congrArg (fun i => f ≫ F.map (Iso.hom i) ▷ A) (signedIso_id_refl N h)).trans ?_
  simp

variable {J : Γ.Insertion Γ'}

/-- **The dress of a graph with an inserted coupon** can be changed such that the strands have at
this coupon the same colour as at the old end, where this is known up to an isomorphism. -/
theorem exists_isBead {d : Dress F Γ tip} {e : Dress F Γ' tip'} {V U₀ U : D} (u : U₀ ≅ U)
    {κ : ∀ (b : Bool) (A : C), A ⊗ F.obj (signed b V) ⟶ F.obj (signed b U₀) ⊗ A}
    (tip_eq : ∀ a, tip' a = J.half (tip a)) (mid_eq : ∀ r, e.mid r = d.mid (J.arc r))
    (mid_whole : d.mid J.whole = V) (near_eq : ∀ h, e.near (J.endOld h) = d.near h)
    (near_inner : ∀ b, e.near (.inl (J.inner b)) = U₀)
    (near_end : ∀ h, endOf tip h = (J.whole, true) → d.near h = U)
    (pass_eq : ∀ h A, e.pass (J.endOld h) A ≍ d.pass h A)
    (pass_inner : ∀ b A, e.pass (.inl (J.inner b)) A ≍ κ (b != false) A)
    (pass_end : ∀ h A, endOf tip h = (J.whole, true) → d.pass h A ≍ κ (true != false) A ≫
      F.map (signedIso (𝟭 D) (Y := U) u (rfl : (true != false) = _)).hom ▷ A)
    (hom_eq : ∀ c, e.hom (J.coupon (some c)) ≍ d.hom c)
    (hom_inner : ∃ h, e.hom (J.coupon none) = eqToHom h) :
    ∃ (e' : Dress F Γ' tip') (φ : e'.Iso e), φ.arc = .refl _ ∧ d.IsBead J e' V U fun b A =>
      κ b A ≫ F.map (signedIso (𝟭 D) (Y := U) u (rfl : b = b)).hom ▷ A := by
  have he : ∀ {N N₁ N₂ : D} (h₁ : N = N₁) (h₂ : N = N₂), eqToIso h₁ ≍ eqToIso h₂ := by
    rintro N _ _ rfl rfl
    rfl
  have key' : ∀ {N₁ N₂ N₁' N₂' : D} {b₁ b₂ : Bool} (_ : b₁ = b₂) (_ : N₁ = N₂) (_ : N₁' = N₂')
      {i₁ : N₁ ≅ N₁'} {i₂ : N₂ ≅ N₂'} (_ : i₁ ≍ i₂),
        signedIso (𝟭 D) (Y := N₁') i₁ (rfl : b₁ = b₁) ≍
          signedIso (𝟭 D) (Y := N₂') i₂ (rfl : b₂ = b₂) := by
    rintro N _ N' _ b _ rfl rfl rfl i _ h
    rw [eq_of_heq h]
  have key : ∀ {V₁ V₂ N₁ N₂ N₁' N₂' : D} {b₁ b₂ : Bool} {A : C} (_ : V₁ = V₂) (_ : N₁ = N₂)
      (_ : N₁' = N₂') (_ : b₁ = b₂) {f₁ : A ⊗ F.obj (signed b₁ V₁) ⟶ F.obj (signed b₁ N₁) ⊗ A}
      {f₂ : A ⊗ F.obj (signed b₂ V₂) ⟶ F.obj (signed b₂ N₂) ⊗ A} (_ : f₁ ≍ f₂) {i₁ : N₁ ≅ N₁'}
      {i₂ : N₂ ≅ N₂'} (_ : i₁ ≍ i₂),
        f₁ ≫ F.map (signedIso (𝟭 D) (Y := N₁') i₁ (rfl : b₁ = b₁)).hom ▷ A ≍
          f₂ ≫ F.map (signedIso (𝟭 D) (Y := N₂') i₂ (rfl : b₂ = b₂)).hom ▷ A := by
    rintro V _ N _ N' _ b _ A rfl rfl rfl rfl f _ h i _ h'
    rw [eq_of_heq h, eq_of_heq h']
  have h₀ : ∀ h, ∃ (N : D) (i : e.near h ≅ N), (∀ b, h = .inl (J.inner b) → N = U ∧ i ≍ u) ∧
      ∀ h', h = J.endOld h' → N = e.near h ∧ i ≍ Iso.refl (e.near h) := fun h => by
    by_cases hb : ∃ b, h = .inl (J.inner b)
    · obtain ⟨b, rfl⟩ := hb
      have key : ∀ {N : D} (hN : N = U₀), ∃ i : N ≅ U, i ≍ u := by
        rintro _ rfl
        exact ⟨u, .rfl⟩
      obtain ⟨i, hi⟩ := key (near_inner b)
      refine ⟨U, i, fun _ _ => ⟨rfl, hi⟩, ?_⟩
      rintro (l | a) h
      · exact (J.leg_ne_inner l b (Sum.inl_injective h).symm).elim
      · cases h
    · exact ⟨_, .refl _, fun b h => (hb ⟨b, h⟩).elim, fun _ _ => ⟨rfl, .rfl⟩⟩
  choose N i hb ho using h₀
  have ho := fun h' => ho _ h' rfl
  have hb := fun b => hb _ b rfl
  refine ⟨e.change i, e.changeIso i fun a => ?_, rfl, tip_eq, mid_eq, mid_whole,
    fun h => (ho h).1.trans (near_eq h), fun b => (hb b).1, near_end, fun h A => ?_, fun b A => ?_,
    pass_end, fun c => ?_, ?_⟩
  · exact ⟨(ho (.inr a)).1.symm, eq_of_heq ((ho (.inr a)).2.trans (he rfl _))⟩
  · refine (key rfl rfl (ho h).1 rfl .rfl (ho h).2).trans ((heq_of_eq ?_).trans (pass_eq h A))
    exact comp_signedIso_refl _ _
  · exact key ((mid_eq _).trans ((congrArg (fun a => d.mid (J.arc a.1)) (J.tip_inner b)).trans
      ((congrArg d.mid (J.arc_piece b)).trans mid_whole))) (near_inner b) (hb b).1
        (congrArg (·.2 != false) (J.tip_inner b)) (pass_inner b A) (hb b).2
  · have hB : ∀ top, ∃ h, e.baseIso i (J.coupon (some c)) top = eqToIso h := fun top =>
      exists_tensorIso_eq rfl _ fun j => by
        have h := ho (.inl ⟨c, top, j.cast (by rw [J.legs_eq, List.length_map])⟩)
        exact ⟨congrArg _ h.1.symm, eq_of_heq ((key' rfl rfl h.1 h.2).trans
          ((heq_of_eq (signedIso_id_refl _ rfl)).trans (he _ _)))⟩
    obtain ⟨h₀, h₀'⟩ := hB false
    obtain ⟨h₁, h₁'⟩ := hB true
    have key : ∀ {A A' B B' : D} (hA : A = A') (hB : B = B') (f : A ⟶ B),
        (eqToIso hA).inv ≫ f ≫ (eqToIso hB).hom ≍ f := by
      rintro A _ B _ rfl rfl f
      simp
    refine HEq.trans ?_ (hom_eq c)
    refine (heq_of_eq ?_).trans (key h₀ h₁ (e.hom (J.coupon (some c))))
    rw [← h₀', ← h₁']
    rfl
  · have hn := (J.length_inner false).trans (J.length_inner true).symm
    have hl : ∀ l : Γ'.Leg, l.1 = J.coupon none → (l.tip.2 != l.2.1) = J.below.2 ∧
        e.near (.inl l) = U₀ ∧ N (.inl l) = U ∧ i (.inl l) ≍ u := fun l hl => by
      rcases J.leg_cases l with ⟨l, rfl⟩ | ⟨b, rfl⟩
      · cases J.coupon.injective hl
      · refine ⟨?_, near_inner b, hb b⟩
        rw [J.tip_inner]
        change (b != (J.below.2 != b)) = _
        cases b <;> simp
    have hs := fun top j => hl ⟨J.coupon none, top, j⟩ rfl
    have hX := fun j => congrArg₂ signed ((hs false j).1.trans (hs true (j.cast hn)).1.symm)
      ((hs false j).2.1.trans (hs true (j.cast hn)).2.1.symm)
    have hY := fun j => congrArg₂ signed ((hs false j).1.trans (hs true (j.cast hn)).1.symm)
      ((hs false j).2.2.1.trans (hs true (j.cast hn)).2.2.1.symm)
    have hk : (e.baseIso i (J.coupon none) false).hom ≫ eqToHom (tensorObj_congr hn hY) =
        eqToHom (tensorObj_congr hn hX) ≫ (e.baseIso i (J.coupon none) true).hom :=
      tensorIso_congr (𝟭 D) hn hX hY fun j => key' ((hs false j).1.trans (hs true _).1.symm)
        ((hs false j).2.1.trans (hs true _).2.1.symm)
          ((hs false j).2.2.1.trans (hs true _).2.2.1.symm)
            ((hs false j).2.2.2.trans (hs true _).2.2.2.symm)
    obtain ⟨h, hh⟩ := hom_inner
    refine ⟨tensorObj_congr hn hY, (Iso.inv_comp_eq _).2 ?_⟩
    exact (congrArg (· ≫ _) hh).trans hk.symm

end Dress

end FurtherTheory.GraphHQFT

end
