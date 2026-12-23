/-
The integral element and the traded circle before a curled arc.
-/
import Canon.Lemmas.Kirby.Handlebody.TradeFactor
import Canon.Lemmas.Kirby.RelativeHandlebody.ClosedDiagram

/-!
# Arcs over a handle

A handle at the bottom of a relative 2-handlebody is closed by the integral element, an arc through
a dotted unknot, and a handle at the top by the counit; both keep the signature.  All handles at the
bottom or at the top are closed by arcs over them, which may have a curl.  A circle round an arc,
the traded form of the integral element, gives two unknots of opposite framings when it is followed
by an arc with a curl.

## Main definitions

* `Kirby.HandlebodyCat.curledArc b`: an arc over one handle, with a curl of sign `b`.
* `Kirby.HandlebodyCat.arcsOver c n`, `Kirby.HandlebodyCat.arcsUnder n`: arcs over the `n` handles
  at the top, copies of `c`, and under the `n` handles at the bottom.
* `Kirby.HandlebodyCat.tradedHandle`: the traded form of the integral element.

## Main results

* `Kirby.HandlebodyCat.signature_cointegralHandle_comp`,
  `Kirby.HandlebodyCat.signature_comp_counitHandle`: the signature when a handle is closed.
* `Kirby.HandlebodyCat.arcsUnder_arcsOver`: arcs over and under the same handles are unknots.
* `Kirby.HandlebodyCat.tradedHandle_counit`, `Kirby.HandlebodyCat.tradedHandle_arcsOver`: the
  closures of the traded element.
-/

open CategoryTheory MonoidalCategory

namespace Kirby.HandlebodyCat

open KirbyDiagram KirbyTangleCat ActionAlgebra

attribute [local instance] strandPairing

/-- The integral element absorbs curls. -/
theorem cointegralHandle_ribbon (b : Bool) :
    cointegralHandle ≫ ribbonHandleSigned b = cointegralHandle := by
  have h : ribbonHandleSigned b =
      (λ_ one).inv ≫ (unitHandle ≫ ribbonHandleSigned b) ▷ one ≫ mulHandle := by
    rw [comp_whiskerRight, Category.assoc, ribbonHandleSigned_mul, ← Category.assoc (_ ▷ _),
      unitHandle_mul, Iso.inv_hom_id_assoc]
  calc _ = (λ_ (𝟙_ HandlebodyCat)).inv ≫ 𝟙_ _ ◁ cointegralHandle ≫
        (unitHandle ≫ ribbonHandleSigned b) ▷ one ≫ mulHandle := by
        rw [← leftUnitor_inv_naturality_assoc, ← h]
    _ = (unitHandle ≫ ribbonHandleSigned b) ≫ (ρ_ one).inv ≫ one ◁ cointegralHandle ≫
        mulHandle := by
        rw [whisker_exchange_assoc, unitors_inv_equal, ← rightUnitor_inv_naturality_assoc]
    _ = _ := by
        rw [mul_cointegralHandle, Category.assoc, reassoc_of% (ribbonHandleSigned_counit b),
          reassoc_of% unitHandle_counit]

/-- A circle round an arc that closes a handle at the top is an unknot. -/
theorem bentCircle_counit :
    bentHandle (meridianCircle 1) ≫ counitHandle = unitHandle ≫ integralHandle := by
  rw [bentHandle_meridianCircle, ← copairingHandle_counit_right]
  simp only [Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, ← rightUnitor_naturality, unitors_equal]

/-- Two unknots of opposite framings are a circle around an unknot. -/
theorem bentCircle_ribbon_integral :
    bentHandle (meridianCircle 1) ≫ ribbonHandleSigned false ≫ integralHandle =
      (unitHandle ≫ ribbonHandleSigned false ≫ integralHandle) ≫
        unitHandle ≫ ribbonHandleSigned true ≫ integralHandle := by
  have hv : ribbonHandleSigned true ≫ ribbonHandleSigned false = 𝟙 one :=
    ribbonHandleSigned_comp true
  rw [bentHandle_meridianCircle, copairingHandle]
  simp only [Category.assoc]
  rw [← reassoc_of% comulHandle_integral]
  refine congrArg (fun t => unitHandle ≫ ribbonHandleSigned false ≫ comulHandle ≫ t) ?_
  rw [tensorHom_def, Category.assoc, whisker_exchange_assoc, leftUnitor_naturality_assoc,
    reassoc_of% hv, ← rightUnitor_naturality_assoc (ribbonHandleSigned true),
    ← rightUnitor_naturality integralHandle, whisker_exchange_assoc,
    whisker_exchange_assoc]
  monoidal

/-- Joining the bottom ends of a handle by the integral element keeps the signature. -/
theorem signature_cointegralHandle_comp {X Y : HandlebodyCat} (V : X ⊗ one ⟶ Y) :
    signature ((ρ_ X).inv ≫ X ◁ cointegralHandle ≫ V) = signature V := by
  obtain ⟨D, hD⟩ := homMk_surjective (tangle V)
  have h := (represents_rightUnitor (X := X) rfl).2.comp
    ((represents_cointegralHandle.whiskerLeft (Z := X) rfl).comp
      (represents_of_tangle (X := X ⊗ one) V hD.symm))
  obtain ⟨_, _, e, c⟩ := h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e c
  rw [c, Category.assoc, Category.assoc, hD, tangle_comp_idClass, ← hD] at e
  rw [signature_ofTangle hD.symm, ← signature_closeBelow (a := 2 * X.genus) D]
  refine signature_ofTangle (e.trans ?_)
  rw [KirbyTangleCat.rightUnitor_eq, eqToIso.inv]
  exact Category.id_comp _

/-- Joining the top ends of a handle by the counit keeps the signature. -/
theorem signature_comp_counitHandle {X Y : HandlebodyCat} (V : X ⟶ Y ⊗ one) :
    signature (V ≫ Y ◁ counitHandle ≫ (ρ_ Y).hom) = signature V := by
  obtain ⟨D, hD⟩ := homMk_surjective (tangle V)
  have h := (represents_of_tangle (Y := Y ⊗ one) V hD.symm).comp
    ((represents_counitHandle.whiskerLeft (Z := Y) rfl).comp
      (represents_rightUnitor (X := Y) rfl).1)
  obtain ⟨_, _, e, c⟩ := h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e c
  rw [hD, reassoc_of% (idClass_comp_tangle V), ← hD] at e
  rw [signature_ofTangle hD.symm, ← signature_closeAbove (b := 2 * Y.genus) D]
  refine signature_ofTangle (e.trans ?_)
  rw [KirbyTangleCat.rightUnitor_eq, eqToIso.hom]
  exact congrArg (_ ≫ ·) (Category.comp_id _)

/-- An arc over one handle, with a curl of the sign `b`. -/
abbrev curledArc (b : Bool) : one ⟶ 𝟙_ HandlebodyCat :=
  ribbonHandleSigned b ≫ integralHandle

/-- The integral element closes a curled arc to nothing. -/
theorem cointegralHandle_curledArc (b : Bool) : cointegralHandle ≫ curledArc b = 𝟙 _ := by
  rw [curledArc, reassoc_of% cointegralHandle_ribbon b, cointegralHandle_integral]

/-- The unknot with framing `1` or `-1` is a curled arc. -/
theorem ofDiagram_framedUnknot (b : Bool) :
    ofDiagram (g := 0) (h := 0) (framedUnknot b) = unitHandle ≫ curledArc b := by
  refine Represents.eq_of_tangle (represents_of_tangle _ rfl) (represents_framedUnknot b) ?_
  change 𝟙 _ ≫ homMk (framedUnknot b) ≫ 𝟙 _ = _
  rw [Category.id_comp]
  refine (Category.comp_id _).trans ?_
  exact Category.assoc cupOne (bundleTwist b strand ▷ strand) capOne

/-- The unknot with framing `0` is an arc without curls. -/
theorem ofDiagram_cup_cap : ofDiagram (g := 0) (h := 0) (KirbyDiagram.cup.comp KirbyDiagram.cap) =
    unitHandle ≫ integralHandle := by
  refine Represents.eq_of_tangle (represents_of_tangle _ rfl)
    (represents_unitHandle.comp represents_integralHandle) ?_
  change 𝟙 _ ≫ (cupOne ≫ capOne) ≫ 𝟙 _ = _
  rw [Category.id_comp, integralT, ← Category.assoc cupOne proj, cupOne_comp_proj]
  exact Category.comp_id _

/-- Copies of `c` over the `n` handles. -/
def arcsOver (c : one ⟶ 𝟙_ HandlebodyCat) : (n : ℕ) → (HandlebodyCat.mk n ⟶ 𝟙_ HandlebodyCat)
  | 0 => 𝟙 (𝟙_ HandlebodyCat)
  | n + 1 => HandlebodyCat.mk n ◁ c ≫ (ρ_ (HandlebodyCat.mk n)).hom ≫ arcsOver c n

/-- Arcs under the `n` handles. -/
def arcsUnder : (n : ℕ) → (𝟙_ HandlebodyCat ⟶ HandlebodyCat.mk n)
  | 0 => 𝟙 (𝟙_ HandlebodyCat)
  | n + 1 => arcsUnder n ≫ (ρ_ (HandlebodyCat.mk n)).inv ≫ HandlebodyCat.mk n ◁ unitHandle

variable {c : one ⟶ 𝟙_ HandlebodyCat}

/-- The integral element takes away one of the arcs over the handles. -/
theorem cointegralHandle_arcsOver (hc : cointegralHandle ≫ c = 𝟙 _) (n : ℕ) :
    ((ρ_ (HandlebodyCat.mk n)).inv ≫ HandlebodyCat.mk n ◁ cointegralHandle) ≫ arcsOver c (n + 1) =
      arcsOver c n := by
  change (_ ≫ _) ≫ HandlebodyCat.mk n ◁ c ≫ (ρ_ (HandlebodyCat.mk n)).hom ≫ arcsOver c n = _
  rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hc]
  simp

/-- The counit takes away one of the arcs under the handles. -/
theorem arcsUnder_counitHandle (n : ℕ) :
    arcsUnder (n + 1) ≫ HandlebodyCat.mk n ◁ counitHandle ≫ (ρ_ (HandlebodyCat.mk n)).hom =
      arcsUnder n := by
  change (arcsUnder n ≫ (ρ_ (HandlebodyCat.mk n)).inv ≫ HandlebodyCat.mk n ◁ unitHandle) ≫ _ = _
  rw [Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, unitHandle_counit]
  simp

/-- Arcs over and under the same handles are unknots. -/
theorem arcsUnder_arcsOver (c : one ⟶ 𝟙_ HandlebodyCat) (n : ℕ) :
    arcsUnder (n + 1) ≫ arcsOver c (n + 1) = (unitHandle ≫ c) ≫ arcsUnder n ≫ arcsOver c n := by
  change (arcsUnder n ≫ (ρ_ (HandlebodyCat.mk n)).inv ≫ HandlebodyCat.mk n ◁ unitHandle) ≫
    HandlebodyCat.mk n ◁ c ≫ (ρ_ (HandlebodyCat.mk n)).hom ≫ arcsOver c n = _
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, rightUnitor_inv_naturality_assoc,
    ← whisker_exchange_assoc, rightUnitor_naturality_assoc, ← unitors_equal, ← unitors_inv_equal,
    leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc, Category.assoc]

/-- The traded form of the integral element: an arc with a circle round it. -/
abbrev tradedHandle : HandlebodyCat.mk 0 ⟶ HandlebodyCat.mk 0 ⊗ one :=
  (ρ_ (HandlebodyCat.mk 0)).inv ≫ HandlebodyCat.mk 0 ◁ bentHandle (meridianCircle 1)

/-- Closed by the counit, the traded element is an unknot with framing `0`. -/
theorem tradedHandle_counit :
    tradedHandle ≫ HandlebodyCat.mk 0 ◁ counitHandle ≫ (ρ_ (HandlebodyCat.mk 0)).hom =
      arcsUnder 1 ≫ arcsOver integralHandle 1 := by
  change _ = (𝟙 (HandlebodyCat.mk 0) ≫ (ρ_ (HandlebodyCat.mk 0)).inv ≫
    HandlebodyCat.mk 0 ◁ unitHandle) ≫ HandlebodyCat.mk 0 ◁ integralHandle ≫
      (ρ_ (HandlebodyCat.mk 0)).hom ≫ 𝟙 (HandlebodyCat.mk 0)
  simp only [Category.assoc, Category.id_comp, Category.comp_id]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    bentCircle_counit]

/-- Closed by a curled arc, the traded element is a pair of unknots of opposite framings. -/
theorem tradedHandle_arcsOver : tradedHandle ≫ arcsOver (curledArc false) 1 =
    (unitHandle ≫ curledArc false) ≫ unitHandle ≫ curledArc true := by
  change tradedHandle ≫ HandlebodyCat.mk 0 ◁ (ribbonHandleSigned false ≫ integralHandle) ≫
      (ρ_ (HandlebodyCat.mk 0)).hom ≫ 𝟙 (HandlebodyCat.mk 0) = _
  have h (u : 𝟙_ HandlebodyCat ⟶ 𝟙_ HandlebodyCat) :
      (ρ_ (𝟙_ HandlebodyCat)).inv ≫ 𝟙_ HandlebodyCat ◁ u ≫ (ρ_ (𝟙_ HandlebodyCat)).hom = u := by
    rw [← unitors_equal, leftUnitor_naturality, unitors_equal, Iso.inv_hom_id_assoc]
  rw [Category.comp_id, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    bentCircle_ribbon_integral]
  exact h _

end Kirby.HandlebodyCat
