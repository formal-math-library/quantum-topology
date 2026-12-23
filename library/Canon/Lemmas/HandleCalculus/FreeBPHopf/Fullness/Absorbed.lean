/-
Tangles absorbed by the identity diagrams into generated morphisms of handlebodies.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Fullness.Placed
import Canon.Lemmas.Kirby.Handlebody.HandleTangles

/-!
# Tangles absorbed into generated morphisms

A property of morphisms of handlebodies that holds for the handles and crossings and is closed
under composition and boundary connected sum defines the tangles that, below the identity
diagrams, are the tangle of a morphism with the property.  The elementary tangles on whole pairs
of ends are such.

## Main definitions

* `HandleCalculus.Strands.ContainsHandles`: the hypotheses on the property.
* `HandleCalculus.Strands.Absorbed`: the absorbed tangles.

## Main results

* `HandleCalculus.Strands.Absorbed.comp`, `Absorbed.placed`: absorbed tangles compose and stand
  between pairs of strands.
-/

open CategoryTheory MonoidalCategory Kirby Kirby.KirbyTangleCat Kirby.HandlebodyCat

namespace HandleCalculus.Strands

attribute [local instance] strandPairing

/-- A property of morphisms of handlebodies holding for the structure morphisms of the handle and
the crossings, and closed under composition and boundary connected sum. -/
structure ContainsHandles (W : MorphismProperty HandlebodyCat) : Prop where
  comp {X Y Z : HandlebodyCat} {f : X ⟶ Y} {g : Y ⟶ Z} : W f → W g → W (f ≫ g)
  tensor {X Y X' Y' : HandlebodyCat} {f : X ⟶ Y} {g : X' ⟶ Y'} : W f → W g → W (f ⊗ₘ g)
  of_eq {X Y : HandlebodyCat} (h : X = Y) : W (eqToHom h)
  braiding (X Y : HandlebodyCat) : W (β_ X Y).hom
  braidingInv (X Y : HandlebodyCat) : W (β_ X Y).inv
  mul : W mulHandle
  unit : W unitHandle
  comul : W comulHandle
  counit : W counitHandle
  antipode : W antipodeHandle
  antipodeInv : W antipodeInvHandle
  ribbon (s : Bool) : W (ribbonHandleSigned s)
  integral : W integralHandle
  cointegral : W cointegralHandle

theorem ContainsHandles.id {W : MorphismProperty HandlebodyCat} (hW : ContainsHandles W)
    (X : HandlebodyCat) : W (𝟙 X) :=
  hW.of_eq rfl

/-- Below identity diagrams the tangle is that of a morphism with the property. -/
def Absorbed (W : MorphismProperty HandlebodyCat) {N N' : ℕ} (p : Tang N N') : Prop :=
  ∃ (a b : ℕ) (ha : 2 * a = N) (hb : 2 * b = N') (f : (HandlebodyCat.mk a) ⟶ ⟨b⟩),
    W f ∧ idClass a ≫ castEnds ha ≫ p = tangle f ≫ castEnds hb

/-- The minimum, between numbers of ends. -/
abbrev cupTang : Tang 0 2 := cupOne

/-- The maximum, between numbers of ends. -/
abbrev capTang : Tang 2 0 := capOne

/-- The dotted minimum, between numbers of ends. -/
abbrev cointegralTang : Tang 0 2 := cointegralTangle

/-- The dotted maximum, between numbers of ends. -/
abbrev counitTang : Tang 2 0 := counitTangle

/-- The coproduct tangle, between numbers of ends. -/
abbrev comulTang : Tang 2 4 := comulT

/-- The ribbon tangle, between numbers of ends. -/
abbrev ribbonTang (s : Bool) : Tang 2 2 := ribbonTangle s

/-- The maximum between the inner ends of two pairs, between numbers of ends. -/
abbrev mulTang : Tang 4 2 := mulTangle

/-- The action on the first strand of the next pair, between numbers of ends. -/
abbrev actionTang : Tang 4 2 := action strand ▷ strand

variable {W : MorphismProperty HandlebodyCat} {N N' N'' L R : ℕ}

theorem Absorbed.of_represents {X Y : HandlebodyCat} {f : X ⟶ Y} {T : Tang N N'}
    (h : Represents f T) (hf : W f) : Absorbed W T := by
  obtain ⟨hA, hB, e, -⟩ := h
  refine ⟨X.genus, Y.genus, congrArg KirbyTangleCat.ends hA, congrArg KirbyTangleCat.ends hB, f,
    hf, ?_⟩
  rw [e]
  simp

theorem absorbed_castEnds (hW : ContainsHandles W) {a : ℕ} (ha : 2 * a = N) (h : N = N') :
    Absorbed W (castEnds h) := by
  subst h
  refine ⟨a, a, ha, ha, 𝟙 _, hW.id _, ?_⟩
  simp [tangle_id]

theorem Absorbed.comp (hW : ContainsHandles W) {p : Tang N N'} {q : Tang N' N''}
    (hp : Absorbed W p) (hq : Absorbed W q) : Absorbed W (p ≫ q) := by
  obtain ⟨a, b, ha, hb, f, hf, ef⟩ := hp
  obtain ⟨b', d, hb', hd, g, hg, eg⟩ := hq
  obtain rfl : b' = b := by omega
  refine ⟨a, d, ha, hd, f ≫ g, hW.comp hf hg, ?_⟩
  rw [reassoc_of% ef, tangle_comp, Category.assoc, ← eg, ← Category.assoc (tangle f) (idClass b'),
    show tangle f ≫ idClass b' = tangle f from tangle_comp_idClass f]

/-- Tangles that agree below the identity diagrams are absorbed together. -/
theorem Absorbed.of_eq {a : ℕ} (ha : 2 * a = N) {p q : Tang N N'} (hq : Absorbed W q)
    (h : idClass a ≫ castEnds ha ≫ p = idClass a ≫ castEnds ha ≫ q) : Absorbed W p := by
  obtain ⟨a', b, ha', hb, f, hf, e⟩ := hq
  obtain rfl : a' = a := by omega
  exact ⟨a', b, ha', hb, f, hf, h.trans e⟩

theorem pairsTensor_heq {s s' t t' : ℕ} (f : Tang (2 * s) (2 * s')) (g : Tang (2 * t) (2 * t')) :
    HEq (pairsTensor f g) (f ⊗ₘ g) := by
  rw [pairsTensor, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]

theorem pairsTensor_id_left {l a b : ℕ} (g : Tang (2 * a) (2 * b)) :
    pairsTensor (𝟙 (KirbyTangleCat.mk (2 * l))) g =
      place (2 * l) 0 g (by omega) (by omega) := by
  refine eq_of_heq ((pairsTensor_heq _ _).trans ?_)
  rw [id_tensorHom]
  exact (place_right_heq g _ _).symm

theorem pairsTensor_id_right {r a b : ℕ} (g : Tang (2 * a) (2 * b)) :
    pairsTensor g (𝟙 (KirbyTangleCat.mk (2 * r))) =
      place 0 (2 * r) g (by omega) (by omega) := by
  refine eq_of_heq ((pairsTensor_heq _ _).trans ?_)
  rw [tensorHom_id]
  exact (place_left_heq g _ _).symm

/-- Absorbed tangles stand between whole pairs of strands. -/
theorem Absorbed.placed (hW : ContainsHandles W) {n n' l r : ℕ} {p : Tang n n'}
    (hp : Absorbed W p) (hl : L = 2 * l) (hr : R = 2 * r) (h : L + n + R = N)
    (h' : L + n' + R = N') : Absorbed W (place L R p h h') := by
  obtain ⟨a, b, ha, hb, f, hf, e⟩ := hp
  subst hl hr ha hb
  simp only [castEnds_self, Category.id_comp, Category.comp_id] at e
  obtain rfl : N = 2 * (l + a + r) := by omega
  obtain rfl : N' = 2 * (l + b + r) := by omega
  refine ⟨l + a + r, l + b + r, rfl, rfl,
    ((𝟙 (HandlebodyCat.mk l)) ⊗ₘ f) ⊗ₘ 𝟙 (HandlebodyCat.mk r),
    hW.tensor (hW.tensor (hW.id _) hf) (hW.id _), ?_⟩
  simp only [castEnds_self, Category.id_comp, Category.comp_id]
  change _ = pairsTensor (pairsTensor (idClass l) (tangle f)) (idClass r)
  rw [← e, Genera.idClass_pairsTensor_comp, Genera.pairsTensor_comp_idClass, pairsTensor_id_left,
    pairsTensor_id_right, place_place]
  simp

theorem absorbed_xing (hW : ContainsHandles W) {a b i j : ℕ} (ha : a = 2 * i) (hb : b = 2 * j) :
    Absorbed W (xing a b) ∧ Absorbed W (xingInv a b) := by
  subst ha hb
  exact ⟨.of_represents (represents_braiding (X := ⟨i⟩) (Y := ⟨j⟩) rfl rfl).1 (hW.braiding _ _),
    .of_represents (represents_braiding (X := ⟨i⟩) (Y := ⟨j⟩) rfl rfl).2 (hW.braidingInv _ _)⟩

theorem absorbed_cupOne (hW : ContainsHandles W) : Absorbed W cupTang :=
  .of_represents represents_unitHandle hW.unit

theorem absorbed_cointegralTangle (hW : ContainsHandles W) :
    Absorbed W cointegralTang :=
  .of_represents represents_cointegralHandle hW.cointegral

theorem absorbed_counitTangle (hW : ContainsHandles W) : Absorbed W counitTang :=
  .of_represents represents_counitHandle hW.counit

theorem absorbed_comulT (hW : ContainsHandles W) : Absorbed W comulTang :=
  .of_represents represents_comulHandle hW.comul

theorem absorbed_ribbonTangle (hW : ContainsHandles W) (s : Bool) :
    Absorbed W (ribbonTang s) :=
  .of_represents (represents_ribbonHandleSigned s) (hW.ribbon s)

theorem proj_comp_proj_assoc {Z : KirbyTangleCat} (h : pair ⟶ Z) :
    proj ≫ proj ≫ h = proj ≫ h := by
  rw [← Category.assoc, proj_comp_proj]

theorem absorbed_capOne (hW : ContainsHandles W) : Absorbed W capTang := by
  refine Absorbed.of_eq (a := 1) rfl (q := integralT)
    (.of_represents represents_integralHandle hW.integral) ?_
  rw [idClass_one, castEnds_self, Category.id_comp, Category.id_comp, integralT]
  exact (proj_comp_proj_assoc _).symm

theorem absorbed_twist (hW : ContainsHandles W) (s : Bool) :
    Absorbed W (bundleTwist s strand ▷ strand : Tang 2 2) := by
  refine Absorbed.of_eq (a := 1) rfl (absorbed_ribbonTangle hW s) ?_
  rw [idClass_one, castEnds_self, Category.id_comp, Category.id_comp]
  simp only [ribbonTang, ribbonTangle]
  exact (proj_comp_proj_assoc _).symm

/-- Crossings within a pair are absorbed. -/
theorem absorbed_crossing (hW : ContainsHandles W) :
    Absorbed W (xing 1 1 : Tang 2 2) ∧ Absorbed W (xingInv 1 1 : Tang 2 2) := by
  have hS : Absorbed W (antipodeTangle : Tang 2 2) := by
    refine Absorbed.of_eq (a := 1) rfl (q := antipodeT)
      (.of_represents represents_antipodeHandle hW.antipode) ?_
    rw [idClass_one, castEnds_self, Category.id_comp, Category.id_comp, antipodeT,
      ← proj_comp_antipodeTangle]
    exact (proj_comp_proj_assoc _).symm
  have hS' : Absorbed W (antipodeInvTangle : Tang 2 2) := by
    refine Absorbed.of_eq (a := 1) rfl (q := antipodeInvTangle ≫ proj)
      (.of_represents (represents_of_tangle antipodeInvHandle rfl) hW.antipodeInv) ?_
    rw [idClass_one, castEnds_self, Category.id_comp, Category.id_comp,
      ← proj_comp_antipodeInvTangle]
    exact (proj_comp_proj_assoc _).symm
  have h1 : antipodeTangle ≫ bundleTwist false strand ▷ strand = (β_ strand strand).hom := by
    rw [antipodeTangle, show Curl.curlRight strand = bundleTwist true strand from
      (bundleTwist_strand true).symm, Category.assoc, ← comp_whiskerRight,
      show bundleTwist true strand ≫ bundleTwist false strand = 𝟙 _ from
        bundleTwist_strand_comp true, id_whiskerRight, Category.comp_id]
  have h2 : bundleTwist true strand ▷ strand ≫ antipodeInvTangle = (β_ strand strand).inv := by
    rw [antipodeInvTangle, ← Category.assoc, ← comp_whiskerRight,
      show bundleTwist true strand ≫ bundleTwist false strand = 𝟙 _ from
        bundleTwist_strand_comp true, id_whiskerRight, Category.id_comp]
  exact ⟨Eq.mp (congrArg (fun t : Tang 2 2 => Absorbed W t) h1)
      (hS.comp hW (absorbed_twist hW false)),
    Eq.mp (congrArg (fun t : Tang 2 2 => Absorbed W t) h2)
      ((absorbed_twist hW true).comp hW hS')⟩

theorem proj_comp_mulTangle : (proj ⊗ₘ proj) ≫ mulTangle ≫ proj = (proj ⊗ₘ proj) ≫ mulTangle := by
  have e : (proj ⊗ₘ proj) ≫ mulTangle = LoopTurn.bend
      ((α_ pair pair strand).hom ≫ pair ◁ action strand ≫ action strand) := by
    rw [tensorHom_def', Category.assoc,
      show proj ▷ pair ≫ mulTangle = _ from bend_whiskerRight_mulTangle (action strand)]
    simp only [proj, LoopTurn.bend]
    monoidal
  rw [← Category.assoc, e]
  exact isActionFamily_action_action.bend_comp_proj

/-- The maximum between two pairs is absorbed. -/
theorem absorbed_mulTangle (hW : ContainsHandles W) : Absorbed W mulTang := by
  refine Absorbed.of_eq (a := 2) rfl (q := mulT)
    (.of_represents represents_mulHandle hW.mul) ?_
  rw [idClass_two, castEnds_self, Category.id_comp, Category.id_comp, mulT]
  refine proj_comp_mulTangle.symm.trans ?_
  have e : (proj ⊗ₘ proj) ≫ (proj ⊗ₘ proj) = (proj ⊗ₘ proj) := by
    rw [tensorHom_comp_tensorHom, proj_comp_proj]
  exact (congrArg (· ≫ mulTangle ≫ proj) e).symm.trans (Category.assoc _ _ _)

/-- The action on the first strand of the next pair is absorbed. -/
theorem absorbed_action (hW : ContainsHandles W) :
    Absorbed W actionTang := by
  refine Absorbed.of_eq (a := 2) rfl (absorbed_mulTangle hW) ?_
  rw [idClass_two, castEnds_self, Category.id_comp, Category.id_comp]
  have h : (action strand ▷ strand : Tang 4 2) = proj ▷ pair ≫ mulTangle := by
    rw [show proj ▷ pair ≫ mulTangle = _ from bend_whiskerRight_mulTangle (action strand),
      KirbyTangleCat.associator_eq, eqToIso.inv]
    exact (Category.id_comp _).symm
  simp only [actionTang, mulTang]
  rw [h]
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ mulTangle) ?_)
  rw [← tensorHom_id, tensorHom_comp_tensorHom, proj_comp_proj, Category.comp_id]

end HandleCalculus.Strands
