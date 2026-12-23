/-
Diffeomorphisms that keep births after a birth in a disjoint torus.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CommutesUpTo
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.NearDuals

/-!
# Diffeomorphisms that keep births

Two births of one pair of circles are compared with the help of a second handle: they agree when
they do so after a birth along the second handle. There more diffeomorphisms keep them: those that
only move the second handle, and those that move a dual circle along the dual circle of the second
handle. They form a group.

## Main definitions

* `FurtherProofs.FloerNaturality.BendTheory.Arrow.Fixes`: a diffeomorphism keeps a birth.

## Main results

* `FurtherProofs.FloerNaturality.BendTheory.Arrow.fixes_of_isTrivial`: the second handle moves;
* `FurtherProofs.FloerNaturality.BendTheory.birth_comp_eq_of_bend`: the second dual circle bounds;
* `FurtherProofs.FloerNaturality.BendTheory.CommutesUpTo.birth_eq`: the second handle is removed.
-/

noncomputable section

open CategoryTheory Set Filter Topology Canon

universe u v

namespace FurtherProofs.FloerNaturality.BendTheory

open BasedSurface Cut

variable {C : Type u} [Category.{v} C] {T : BendTheory C} {F₀ F : BasedSurface}
  {ε : ∀ {F : BasedSurface} (P : T.Pair F), T.obj P ≅ T.obj P}

/-- Two births in disjoint tori, in both orders. -/
theorem CommutesUpTo.birth_birth (hT : T.CommutesUpTo ε) {K K' : Cut F} {L' : Cut K.base}
    {L : Cut K'.base} {h : Diffeo L'.base L.base} (hK : K.IsSquare K' L' L h) {e : K.Dual}
    {e' : K'.Dual} {d : L.Dual} {d' : L'.Dual} (he : e.IsCarried d) (he' : e'.IsCarried d')
    (hd : Disjoint e.curve.range e'.curve.range) (P : T.Pair L'.base) :
    (T.birth L' d' P ≫ T.birth K e (T.sum L' P)) ≫ eqToHom (congrArg T.obj (T.sum_sum hK P)) =
      (ε P).hom ≫ (T.map h rfl).hom ≫ T.birth L d (T.move h P) ≫
        T.birth K' e' (T.sum L (T.move h P)) := by
  have h1 := congrArg Iso.hom (hT.square hK he he' hd P)
  simp only [Iso.trans_hom, eqToIso.hom] at h1
  rw [BendTheory.birth_birth, BendTheory.birth_birth, Category.assoc, right_eqToHom _
    (T.exchange_bend_sum K' e' (T.exchange_bend_sum L d (T.exchange_refl (T.move h P))))
    (T.bend_bend hK he he' hd P) (T.sum_sum hK P), ← Category.assoc,
    Category.assoc (T.bendIso L' d' P).hom, h1]
  simp only [Category.assoc]

/-- Births after a birth in a disjoint torus agree when births on the surface without that torus
do. -/
theorem CommutesUpTo.birth_eq (hT : T.CommutesUpTo ε) {K K' : Cut F} {L' : Cut K.base}
    {L : Cut K'.base} {h : Diffeo L'.base L.base} (hK : K.IsSquare K' L' L h) {e e₁ : K.Dual}
    {e' : K'.Dual} {d d₁ : L.Dual} {d' : L'.Dual} (he : e.IsCarried d) (he₁ : e₁.IsCarried d₁)
    (he' : e'.IsCarried d') (hd : Disjoint e.curve.range e'.curve.range)
    (hd₁ : Disjoint e₁.curve.range e'.curve.range) (P : T.Pair L'.base)
    (heq : T.birth L' d' P ≫ T.birth K e (T.sum L' P) =
      T.birth L' d' P ≫ T.birth K e₁ (T.sum L' P)) :
    T.birth L d (T.move h P) = T.birth L d₁ (T.move h P) := by
  have h1 := hT.birth_birth hK he he' hd P
  rw [heq, hT.birth_birth hK he₁ he' hd₁ P, cancel_epi, cancel_epi, cancel_mono] at h1
  exact h1.symm

/-- Births after a birth along `d'` agree when those of the pair in which `d'` bounds do. -/
theorem birth_comp_eq_of_bend {K : Cut F} {L' : Cut K.base} {d' : L'.Dual} {e e₁ : K.Dual}
    {P : T.Pair L'.base} (h : T.birth K e (T.bend L' d' P) = T.birth K e₁ (T.bend L' d' P)) :
    T.birth L' d' P ≫ T.birth K e (T.sum L' P) = T.birth L' d' P ≫ T.birth K e₁ (T.sum L' P) := by
  have h1 : ∀ e : K.Dual, T.birth L' d' P ≫ T.birth K e (T.sum L' P) = (T.bendIso L' d' P).hom ≫
      T.birth K e (T.bend L' d' P) ≫
        T.right (T.exchange_sum K (T.exchange_bend_sum L' d' (T.exchange_refl P))) := fun e => by
    rw [T.birth_right, ← Category.assoc]
    rfl
  rw [h1, h1, h]

namespace Arrow

variable {P : T.Pair F₀}

/-- Pairs under `P` that come from one by births are equal when the births are. -/
theorem handle_congr {K : Cut F} {e e' : K.Dual} {x : T.Arrow P K.base}
    (h : T.birth K e x.pair = T.birth K e' x.pair) : x.handle K e = x.handle K e' :=
  congrArg (fun b => (⟨T.sum K x.pair, x.hom ≫ b⟩ : T.Arrow P F)) h

/-- Births after a fixed morphism see neither isotopies nor twists about the circle. -/
theorem isInvariantRel_handle {K : Cut F} (x : T.Arrow P K.base) :
    K.IsInvariantRel fun e e' => x.handle K e = x.handle K e' where
  equivalence := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  of_isTrivial hK hg _ _ he := handle_congr ((isInvariantRel_birth x.pair).of_isTrivial hK hg he)
  of_isTwist hg _ _ he := handle_congr (T.birth_twist hg he x.pair)

/-- A diffeomorphism that keeps the morphism after surgery carries births to births. -/
theorem handle_image_eq {K : Cut F} {x : T.Arrow P K.base} {g : Diffeo F F}
    {h : Diffeo K.base K.base} (hK : K.Induces K g h) (hx : x.move h = x) {e₁ e₂ e₁' e₂' : K.Dual}
    (h₁ : g '' e₁.curve.range = e₁'.curve.range) (h₂ : g '' e₂.curve.range = e₂'.curve.range)
    (h₁₂ : x.handle K e₁ = x.handle K e₂) : x.handle K e₁' = x.handle K e₂' := by
  rw [← hx, ← move_handle hK h₁, ← move_handle hK h₂, h₁₂]

/-- **Disjoint births** in both orders, up to the automorphism `ε`. -/
theorem handle_handle_upTo (hT : T.CommutesUpTo ε) {K K' : Cut F} {L' : Cut K.base}
    {L : Cut K'.base}
    {h : Diffeo L'.base L.base} (hK : K.IsSquare K' L' L h) {e : K.Dual} {e' : K'.Dual} {d : L.Dual}
    {d' : L'.Dual} (he : e.IsCarried d) (he' : e'.IsCarried d')
    (hd : Disjoint e.curve.range e'.curve.range) (x : T.Arrow P L'.base) :
    (x.handle L' d').handle K e =
      (((⟨x.pair, x.hom ≫ (ε x.pair).hom⟩ : T.Arrow P L'.base).move h).handle L d).handle
        K' e' := by
  refine ext (T.sum_sum hK x.pair) ?_
  have h1 := hT.birth_birth hK he he' hd x.pair
  simp only [Category.assoc] at h1
  simp only [move, handle, Category.assoc]
  rw [h1]

/-- A diffeomorphism that is trivial after surgery keeps a birth that does not see how it changes
the dual circle. -/
theorem move_handle_eq {K : Cut F} {x : T.Arrow P K.base} {g : Diffeo F F}
    {h : Diffeo K.base K.base} (hK : K.Induces K g h) (hh : h.IsTrivial) {e e₁ : K.Dual}
    (he : g '' e.curve.range = e₁.curve.range) (hb : T.birth K e x.pair = T.birth K e₁ x.pair) :
    (x.handle K e).move g = x.handle K e := by
  rw [move_handle hK he, move_of_isTrivial hh, handle_congr hb]

/-- The diffeomorphism `g`, which is `h` after surgery, keeps the morphism there and the birth along
the dual circle. -/
structure Fixes {K : Cut F} (x : T.Arrow P K.base) (e : K.Dual) (g : Diffeo F F)
    (h : Diffeo K.base K.base) : Prop where
  induces : K.Induces K g h
  move_eq : x.move h = x
  exists_image : ∃ e' : K.Dual, g '' e.curve.range = e'.curve.range ∧ x.handle K e = x.handle K e'

namespace Fixes

variable {K : Cut F} {x : T.Arrow P K.base} {e : K.Dual} {g g' : Diffeo F F}
  {h h' : Diffeo K.base K.base}

/-- Composites. -/
theorem trans (hg : x.Fixes e g h) (hg' : x.Fixes e g' h') :
    x.Fixes e (g.trans g') (h.trans h') := by
  obtain ⟨e₁, h₁, hb⟩ := hg.exists_image
  obtain ⟨e₂, h₂, hb'⟩ := hg'.exists_image
  obtain ⟨e₃, h₃⟩ := e₁.exists_image_of_image_curve hg'.induces.image_curve
  refine ⟨hg.induces.trans hg'.induces, by rw [move_trans, hg.move_eq, hg'.move_eq], e₃, ?_,
    hb'.trans (handle_image_eq hg'.induces hg'.move_eq h₂ h₃ hb)⟩
  rw [← h₃, ← h₁, image_image]
  rfl

/-- Inverses. -/
theorem symm (hg : x.Fixes e g h) : x.Fixes e g.symm h.symm := by
  obtain ⟨e₁, h₁, hb⟩ := hg.exists_image
  obtain ⟨e₂, h₂⟩ := e.exists_image_of_image_curve hg.induces.symm.image_curve
  have hx : x.move h.symm = x := by
    conv_lhs => rw [← hg.move_eq, ← move_trans, Diffeo.self_trans_symm]
    exact move_of_isTrivial (Diffeo.isTrivial_of_apply_eq _ fun _ => rfl) x
  refine ⟨hg.induces.symm, hx, e₂, h₂, (handle_image_eq hg.induces.symm hx h₂ ?_ hb).symm⟩
  rw [← h₁, image_image]
  exact (image_congr fun y _ => g.toDiffeomorph.symm_apply_apply y).trans (image_id' _)

/-- The image of the dual circle under any such diffeomorphism has the same birth. -/
theorem handle_eq (hg : x.Fixes e g h) {e' : K.Dual} (he : g '' e.curve.range = e'.curve.range) :
    x.handle K e = x.handle K e' := by
  obtain ⟨e₁, h₁, hb⟩ := hg.exists_image
  exact hb.trans ((isInvariantRel_handle x).of_isTrivial (g := .refl F) (h := .refl K.base)
    ⟨image_id _, fun _ _ => rfl⟩ (Diffeo.isTrivial_of_apply_eq _ fun _ => rfl)
    ((image_id _).trans (h₁.symm.trans he)))

end Fixes

/-- **A diffeomorphism that only moves the second handle** keeps births after a birth along it: it
is trivial on the surface without that handle, and births do not see how it changes the second dual
circle. -/
theorem fixes_of_isTrivial (hT : T.CommutesUpTo ε) {K K' : Cut F} {L' : Cut K.base}
    {L : Cut K'.base} {h : Diffeo L'.base L.base} (hK : K.IsSquare K' L' L h) {e : K.Dual}
    {e' e₁' : K'.Dual} {d : L.Dual} {d' : L'.Dual} (he : e.IsCarried d) (he' : e'.IsCarried d')
    (hd : Disjoint e.curve.range e'.curve.range) (x : T.Arrow P L'.base) {g : Diffeo F F}
    {g₁ : Diffeo K.base K.base} {g₂ : Diffeo K'.base K'.base} (h₁ : K.Induces K g g₁)
    (h₂ : K'.Induces K' g g₂) (ht : g₂.IsTrivial) (hx : (x.handle L' d').move g₁ = x.handle L' d')
    (hg : g '' e'.curve.range = e₁'.curve.range)
    (hb : T.birth K' e' (T.sum L (T.move h x.pair)) =
      T.birth K' e₁' (T.sum L (T.move h x.pair))) :
    (x.handle L' d').Fixes e g g₁ := by
  obtain ⟨e₁, h₃⟩ := e.exists_image_of_image_curve h₁.image_curve
  refine ⟨h₁, hx, e₁, h₃, ?_⟩
  rw [← hx, ← move_handle h₁ h₃, hx, handle_handle_upTo hT hK he he' hd x,
    move_handle_eq h₂ ht hg hb]

end Arrow

/-- **The second handle is removed**: if a diffeomorphism keeps a birth after a birth along the
second handle, then the dual circle and its image under an isotopic one off that handle have equal
births on the surface without it. -/
theorem CommutesUpTo.birth_eq_of_fixes (hT : T.CommutesUpTo ε) {K K' : Cut F} {L' : Cut K.base}
    {L : Cut K'.base} {h : Diffeo L'.base L.base} (hK : K.IsSquare K' L' L h) {e e₁ : K.Dual}
    {e' : K'.Dual} {d d₁ : L.Dual} {d' : L'.Dual} (he : e.IsCarried d) (he₁ : e₁.IsCarried d₁)
    (he' : e'.IsCarried d') (hd : Disjoint e.curve.range e'.curve.range)
    (hd₁ : Disjoint e₁.curve.range e'.curve.range) {P : T.Pair L'.base} {g k : Diffeo F F}
    {g₁ k₁ : Diffeo K.base K.base}
    (hg : ((⟨P, 𝟙 _⟩ : T.Arrow P L'.base).handle L' d').Fixes e g g₁) (hk : K.Induces K k k₁)
    (hke : k '' e.curve.range = e₁.curve.range) (hg₁ : ∀ z ∈ K.cap.centres, ∀ᶠ y in 𝓝 z, g₁ y = y)
    (hk₁ : ∀ z ∈ K.cap.centres, ∀ᶠ y in 𝓝 z, k₁ y = y)
    (hi : Homeomorph.IsotopicThrough (Homeomorph.fixing (insert K.base.point K.cap.centres))
      g₁.toDiffeomorph.toHomeomorph k₁.toDiffeomorph.toHomeomorph) :
    T.birth L d (T.move h P) = T.birth L d₁ (T.move h P) := by
  obtain ⟨e₂, h₂, hb⟩ := hg.exists_image
  obtain ⟨_, h₃⟩ := Arrow.exists_comp_eqToHom (hb.trans
    ((Arrow.isInvariantRel_handle _).of_isotopicThrough hg.induces hk hg₁ hk₁ hi h₂ hke))
  exact hT.birth_eq hK he he₁ he' hd hd₁ P (by simpa [Arrow.handle] using h₃)

end FurtherProofs.FloerNaturality.BendTheory

end
