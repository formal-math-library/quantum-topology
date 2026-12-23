/-
Dots at the ends of three stages, read on their stacked words, and the canonical sharing of shifts.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.InnerDots

/-!
# Dots at the ends of a window of three stages

Three stages are their stacked words with the sum of their shifts, so windows of the same words
and the same sum are isomorphic without any choice.  A dot below the lowest stage or above the
highest is the dot of the stack there, as is a dot of the middle stage that leaves.

## Main definitions

* `FoamCat.windowShareIso`: three stages with their shifts shared anew.
* `FoamCat.windowEndDot`: the dot of the stack, in the window.

## Main results

* `FoamCat.windowEndDot_below`, `FoamCat.windowEndDot_above`,
  `FoamCat.LeavesAt.windowEndDot_eq`: the dots of the stages that are end dots.
* `FoamCat.windowEndDot_share`: end dots pass sharing exactly.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n m₁ m₂ c : ℕ} (hₓ hy hz : ℤ) {u w v : List PlanarPiece}
  (hu : wordAfter n u = m₁) (hw : wordAfter m₁ w = m₂) (hv : wordAfter m₂ v = c)

/-- No pieces keep the strands. -/
theorem wordAfter_straight (n : ℕ) : wordAfter n ([] : List PlanarPiece) = n :=
  rfl

/-- **The shifts of three stages shared anew**, the sum unchanged. -/
def windowShareIso {qx qy qz rx ry rz : ℤ} (e : rz + ry + rx = qz + qy + qx) :
    towerArrow k n [(hₓ, qx, u), (hy, qy, w), (hz, qz, v)]
        (towerAfter_triple hₓ hy hz hu hw hv qx qy qz) ≅
      towerArrow k n [(hₓ, rx, u), (hy, ry, w), (hz, rz, v)]
        (towerAfter_triple hₓ hy hz hu hw hv rx ry rz) :=
  windowStackIso hₓ hy hz hu hw hv qx qy qz (qz + qy + qx) rfl ≪≫
    (windowStackIso hₓ hy hz hu hw hv rx ry rz (qz + qy + qx) e).symm

/-- Sharing through any name of the sum. -/
theorem windowShareIso_hom {qx qy qz rx ry rz Q : ℤ} (e : rz + ry + rx = qz + qy + qx)
    (eQ : qz + qy + qx = Q) :
    (windowShareIso (k := k) hₓ hy hz hu hw hv e).hom =
      (windowStackIso hₓ hy hz hu hw hv qx qy qz Q eQ).hom ≫
        (windowStackIso hₓ hy hz hu hw hv rx ry rz Q (e.trans eQ)).inv := by
  subst eQ
  rfl

/-- Sharing nothing. -/
@[simp]
theorem windowShareIso_self {qx qy qz : ℤ} :
    windowShareIso (k := k) hₓ hy hz hu hw hv (rfl : qz + qy + qx = qz + qy + qx) = Iso.refl _ :=
  Iso.self_symm_id _

/-- Sharing twice. -/
theorem windowShareIso_trans {qx qy qz rx ry rz sx sy sz : ℤ}
    (e : rz + ry + rx = qz + qy + qx) (e' : sz + sy + sx = rz + ry + rx) :
    (windowShareIso (k := k) hₓ hy hz hu hw hv e).hom ≫
        (windowShareIso hₓ hy hz hu hw hv e').hom =
      (windowShareIso hₓ hy hz hu hw hv (e'.trans e)).hom := by
  rw [windowShareIso_hom hₓ hy hz hu hw hv e' e, windowShareIso_hom hₓ hy hz hu hw hv e rfl,
    windowShareIso_hom hₓ hy hz hu hw hv (e'.trans e) rfl, Category.assoc, Iso.inv_hom_id_assoc]

/-- **The dot at an end of the stack**, from one triple of shifts to any with two more in all. -/
def windowEndDot {qx qy qz rx ry rz : ℤ} (x : Fin (n + c))
    (e : rz + ry + rx = qz + qy + qx + 2) :
    towerArrow k n [(hₓ, qx, u), (hy, qy, w), (hz, qz, v)]
        (towerAfter_triple hₓ hy hz hu hw hv qx qy qz) ⟶
      towerArrow k n [(hₓ, rx, u), (hy, ry, w), (hz, rz, v)]
        (towerAfter_triple hₓ hy hz hu hw hv rx ry rz) :=
  (windowStackIso hₓ hy hz hu hw hv qx qy qz (qz + qy + qx) rfl).hom ≫
    shiftDot (windowWord k hu hw hv) x (hz + hy + hₓ) (qz + qy + qx) ≫
      (windowStackIso hₓ hy hz hu hw hv rx ry rz (qz + qy + qx + 2) e).inv

/-- **End dots pass sharing exactly.** -/
theorem windowEndDot_share {qx qy qz rx ry rz qx' qy' qz' rx' ry' rz' : ℤ} (x : Fin (n + c))
    (e : rz + ry + rx = qz + qy + qx + 2) (e' : rz' + ry' + rx' = qz' + qy' + qx' + 2)
    (h : qz' + qy' + qx' = qz + qy + qx) (h' : rz' + ry' + rx' = rz + ry + rx) :
    windowEndDot (k := k) hₓ hy hz hu hw hv x e ≫ (windowShareIso hₓ hy hz hu hw hv h').hom =
      (windowShareIso hₓ hy hz hu hw hv h).hom ≫
        windowEndDot hₓ hy hz hu hw hv x e' := by
  have key : ∀ (Q : ℤ) (eQ : qz' + qy' + qx' = Q) (eR : rz' + ry' + rx' = Q + 2),
      windowEndDot (k := k) hₓ hy hz hu hw hv x e' =
        (windowStackIso hₓ hy hz hu hw hv qx' qy' qz' Q eQ).hom ≫
          shiftDot (windowWord k hu hw hv) x (hz + hy + hₓ) Q ≫
            (windowStackIso hₓ hy hz hu hw hv rx' ry' rz' (Q + 2) eR).inv := by
    rintro _ rfl _
    rfl
  rw [key _ h (h'.trans e), windowShareIso_hom hₓ hy hz hu hw hv h' e,
    windowShareIso_hom hₓ hy hz hu hw hv h rfl]
  simp [windowEndDot]

/-- An end dot with the target given by other names. -/
theorem windowEndDot_congr {qx qy qz rx ry rz rx' ry' rz' : ℤ} {x : Fin (n + c)} (e₁ : rx = rx')
    (e₂ : ry = ry') (e₃ : rz = rz') (e : rz + ry + rx = qz + qy + qx + 2)
    (e' : rz' + ry' + rx' = qz + qy + qx + 2) :
    windowEndDot (k := k) hₓ hy hz hu hw hv x e =
      eqToHom (towerArrow_congr rfl _ _) ≫ windowEndDot hₓ hy hz hu hw hv x e' ≫
        eqToHom (towerArrow_congr (by rw [e₁, e₂, e₃]) _ _) := by
  subst e₁ e₂ e₃
  simp

/-- An end dot is fixed by its square with the stack. -/
theorem eq_windowEndDot {qx qy qz rx ry rz Q : ℤ} {x : Fin (n + c)} (eQ : qz + qy + qx = Q)
    (e : rz + ry + rx = Q + 2)
    {f : towerArrow k n [(hₓ, qx, u), (hy, qy, w), (hz, qz, v)]
        (towerAfter_triple hₓ hy hz hu hw hv qx qy qz) ⟶
      towerArrow k n [(hₓ, rx, u), (hy, ry, w), (hz, rz, v)]
        (towerAfter_triple hₓ hy hz hu hw hv rx ry rz)}
    (h : f ≫ (windowStackIso hₓ hy hz hu hw hv rx ry rz (Q + 2) e).hom =
      (windowStackIso hₓ hy hz hu hw hv qx qy qz Q eQ).hom ≫
        shiftDot (windowWord k hu hw hv) x (hz + hy + hₓ) Q) :
    f = windowEndDot hₓ hy hz hu hw hv x (e.trans (by rw [eQ])) := by
  subst eQ
  exact ((Iso.eq_comp_inv _).2 h).trans (Category.assoc _ _ _)

/-- A dot of the middle stage that leaves is an end dot. -/
theorem LeavesAt.windowEndDot_eq {p : Fin (m₁ + m₂)} {x : Fin (n + c)}
    (hp : LeavesAt (k := k) hₓ hy hz hu hw hv p x) (qx qy qz : ℤ) :
    innerDot hₓ hy hz hu hw hv qx qy qz p =
      windowEndDot (k := k) hₓ hy hz hu hw hv (rx := qx) (ry := qy + 2) (rz := qz) x (by omega) :=
  eq_windowEndDot hₓ hy hz hu hw hv rfl (by omega) (hp qx qy qz _ rfl)

/-- **Ends joined in the middle stage are one end dot.** -/
theorem windowEndDot_eq_of_leavesAt {p p' : Fin (m₁ + m₂)} {x x' : Fin (n + c)}
    (hp : LeavesAt (k := k) hₓ hy hz hu hw hv p x)
    (hp' : LeavesAt (k := k) hₓ hy hz hu hw hv p' x')
    (hd : ∀ q, stageDot (k := k) hy q w hw p = stageDot hy q w hw p')
    {qx qy qz rx ry rz : ℤ} (e : rz + ry + rx = qz + qy + qx + 2) :
    windowEndDot (k := k) hₓ hy hz hu hw hv x e = windowEndDot hₓ hy hz hu hw hv x' e := by
  have h : shiftDot (windowWord k hu hw hv) x (hz + hy + hₓ) (qz + qy + qx) =
      shiftDot (windowWord k hu hw hv) x' (hz + hy + hₓ) (qz + qy + qx) := by
    rw [← cancel_epi (windowStackIso (k := k) hₓ hy hz hu hw hv qx qy qz _ rfl).hom,
      ← hp qx qy qz _ rfl, ← hp' qx qy qz _ rfl, innerDot, innerDot, hd]
  rw [windowEndDot, windowEndDot, h]

/-- **A dot below the lowest stage is the dot below the stack.** -/
theorem windowEndDot_below (qx qy qz : ℤ) (i : Fin n) :
    extendAbove (k := k) (B := [(hₓ, qx, u)]) (B' := [(hₓ, qx + 2, u)])
        [(hy, qy, w), (hz, qz, v)] hu hu (towerAfter_upperPair hy hz hw hv qy qz)
        (towerAfter_triple hₓ hy hz hu hw hv qx qy qz)
        (towerAfter_triple hₓ hy hz hu hw hv (qx + 2) qy qz)
        (stageDot hₓ qx u hu (boundaryEquiv n m₁ (Sum.inl i))) =
      windowEndDot hₓ hy hz hu hw hv (rx := qx + 2) (ry := qy) (rz := qz)
        (boundaryEquiv n c (Sum.inl i)) (by omega) :=
  eq_windowEndDot hₓ hy hz hu hw hv rfl (by omega)
    (lowestDot_windowStackIso hₓ hy hz hu hw hv qx qy qz _ rfl i)

/-- **A dot above the highest stage is the dot above the stack.** -/
theorem windowEndDot_above (qx qy qz : ℤ) (i : Fin c)
    (hxy : towerAfter n [(hₓ, qx, u), (hy, qy, w)] = m₂) :
    extendBelow (k := k) (B := [(hz, qz, v)]) (B' := [(hz, qz + 2, v)])
        [(hₓ, qx, u), (hy, qy, w)] hxy hv hv
        (towerAfter_triple hₓ hy hz hu hw hv qx qy qz)
        (towerAfter_triple hₓ hy hz hu hw hv qx qy (qz + 2))
        (stageDot hz qz v hv (boundaryEquiv m₂ c (Sum.inr i))) =
      windowEndDot hₓ hy hz hu hw hv (rx := qx) (ry := qy) (rz := qz + 2)
        (boundaryEquiv n c (Sum.inr i)) (by omega) := by
  refine eq_windowEndDot hₓ hy hz hu hw hv rfl (by omega) ?_
  have hmid : towerArrow k m₁ [(hy, qy, w)] hw ◁
        stageDot (k := k) hz qz v hv (boundaryEquiv m₂ c (Sum.inr i)) ≫
        (stagePairIso hy qy hz (qz + 2) (qz + qy + 2) hw hv (by omega)).hom =
      (stagePairIso hy qy hz qz (qz + qy) hw hv rfl).hom ≫
        shiftDot (pairWord k hw hv) (boundaryEquiv m₁ c (Sum.inr i)) (hz + hy) (qz + qy) :=
    stageDot_pair_above hy qy hz qz (qz + qy) hw hv rfl i
  have hlow : komArrow ((castTop hu (wordComplex k n u)).shift hₓ qx) ◁
      shiftDot (pairWord k hw hv) (boundaryEquiv m₁ c (Sum.inr i)) (hz + hy) (qz + qy) ≫
        (pairArrowIso _ _ hₓ qx (hz + hy) (qz + qy + 2) (qz + qy + qx + 2) (by omega)).hom =
      (pairArrowIso _ _ hₓ qx (hz + hy) (qz + qy) _ rfl).hom ≫
        shiftDot (windowWord k hu hw hv) (boundaryEquiv n c (Sum.inr i)) (hz + hy + hₓ)
          (qz + qy + qx) :=
    shiftDot_pair_above _ _ hₓ qx (hz + hy) (qz + qy) _ rfl i
  have eB := extendBelow_blockArrowIso (k := k) (hₓ, qx, u) (hy, qy, w) (z := (hz, qz, v))
    (z' := (hz, qz + 2, v)) hu hw hv hv hxy (towerAfter_upperPair hy hz hw hv qy qz)
    (towerAfter_upperPair hy hz hw hv qy (qz + 2))
    (towerAfter_triple hₓ hy hz hu hw hv qx qy qz)
    (towerAfter_triple hₓ hy hz hu hw hv qx qy (qz + 2))
    (stageDot hz qz v hv (boundaryEquiv m₂ c (Sum.inr i)))
  rw [windowStackIso_eq hₓ hy hz hu hw hv qx qy (qz + 2) _ (qz + qy + 2) _ (by omega) (by omega),
    windowStackIso_eq hₓ hy hz hu hw hv qx qy qz _ (qz + qy) rfl rfl rfl]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [reassoc_of% eB, ← whiskerLeft_comp_assoc, hmid, whiskerLeft_comp_assoc,
    whisker_exchange_assoc, hlow]

end FoamCat

end
