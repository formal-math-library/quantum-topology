/-
The coupon of a slide at an end of a row.
-/
import Canon.Lemmas.FurtherNotions.KirbyComponent.Carry
import Canon.Lemmas.FurtherNotions.KirbyComponent.Recolour

/-!
# The coupon at an end of a row

Two rows of coloured ends differ in one end, which is plain in one and marked in the other.  With a
bundle in place of each marked strand, the coupon of a slide leads from one row to the other.  It
depends on the numbers of ends on its two sides alone.

## Main definitions

* `FurtherNotions.KirbyComponent.Place`: the place of the coupon in a row.
* `FurtherNotions.KirbyComponent.Place.coupon`: the coupon.

## Main results

* `FurtherNotions.KirbyComponent.Place.coupon_comp_strands`: the coupon moves past parallel strands.
-/

open CategoryTheory MonoidalCategory

namespace FurtherNotions.KirbyComponent

open Kirby Kirby.KirbyTangleCat

/-- The row with the bundle `A` in place of each marked end. -/
def Ends.obj (A : KirbyTangleCat) (u : Ends) : KirbyTangleCat :=
  ⟨u.width A.ends⟩

/-- The class of a coloured diagram with the bundle `A` in place of each marked strand. -/
def Coloured.value (A : KirbyTangleCat) {u v : Ends} (D : Coloured u v) : u.obj A ⟶ v.obj A :=
  homMk (D.realize A.ends)

/-- Two rows that differ in one end, marked in the first row for `b = true` and in the second row
for `b = false`. -/
inductive Place (b : Bool) : Ends → Ends → Type
  | here : Place b (.single b) (.single !b)
  | left {u u' : Ends} (p : Place b u u') (v : Ends) : Place b (u.append v) (u'.append v)
  | right (u : Ends) {v v' : Ends} (p : Place b v v') : Place b (u.append v) (u.append v')

namespace Place

variable (A : KirbyTangleCat) {b : Bool}

/-- The coupon at the end in which the two rows differ. -/
noncomputable def coupon : {u v : Ends} → Place b u v → (u.obj A ⊗ (strand ⊗ A) ⟶ v.obj A)
  | _, _, here => joint A b
  | _, _, left p v => passStrand (β_ (v.obj A) (strand ⊗ A)).hom p.coupon
  | _, _, right u p => onLast (u.obj A) p.coupon

/-- The coupon at an end of a row is carried. -/
theorem isCarried_coupon {u v : Ends} (p : Place b u v) : IsCarried (p.coupon A) := by
  induction p with
  | here => exact isCarried_joint A b
  | left p v ih => exact isCarried_passStrand ih _
  | right u p ih => exact isCarried_onLast ih _

/-- The colours of the ends before the coupon. -/
def before : {u v : Ends} → Place b u v → List Bool
  | _, _, here => []
  | _, _, left p _ => p.before
  | _, _, right u p => u.colours ++ p.before

/-- The colours of the ends after the coupon. -/
def after : {u v : Ends} → Place b u v → List Bool
  | _, _, here => []
  | _, _, left p v => p.after ++ v.colours
  | _, _, right _ p => p.after

/-- The colours of the first row: those before the coupon, `b`, and those after the coupon. -/
theorem colours_source {u v : Ends} (p : Place b u v) :
    u.colours = p.before ++ b :: p.after := by
  induction p with
  | here => rfl
  | left p v ih => simp [Ends.colours, before, after, ih]
  | right u p ih => simp [Ends.colours, before, after, ih]

/-- The colours of the second row: those before the coupon, not `b`, and those after the coupon. -/
theorem colours_target {u v : Ends} (p : Place b u v) :
    v.colours = p.before ++ (!b) :: p.after := by
  induction p with
  | here => rfl
  | left p v ih => simp [Ends.colours, before, after, ih]
  | right u p ih => simp [Ends.colours, before, after, ih]

/-- The number of ends when each marked end is replaced by `k` parallels. -/
def total (k : ℕ) (l : List Bool) : ℕ :=
  (l.map (cond · k 1)).sum

/-- The widths of two rows side by side are added. -/
theorem total_append (k : ℕ) (l l' : List Bool) : total k (l ++ l') = total k l + total k l' := by
  simp [total]

/-- The width of the first row is the sum of the widths before, at and after the coupon. -/
theorem width_source (k : ℕ) {u v : Ends} (p : Place b u v) :
    u.width k = total k p.before + cond b k 1 + total k p.after := by
  rw [Ends.width_eq_sum, p.colours_source]
  simp [total, Nat.add_assoc]

/-- The width of the second row is the sum of the widths before, at and after the coupon. -/
theorem width_target (k : ℕ) {u v : Ends} (p : Place b u v) :
    v.width k = total k p.before + cond (!b) k 1 + total k p.after := by
  rw [Ends.width_eq_sum, p.colours_target]
  simp [total, Nat.add_assoc]

/-- The coupon between `m` ends on its left and `n` ends on its right. -/
noncomputable def between (b : Bool) (m n : ℕ) :
    ((KirbyTangleCat.mk m ⊗ colour A b) ⊗ KirbyTangleCat.mk n) ⊗ (strand ⊗ A) ⟶
      (KirbyTangleCat.mk m ⊗ colour A (!b)) ⊗ KirbyTangleCat.mk n :=
  passStrand (β_ (KirbyTangleCat.mk n) (strand ⊗ A)).hom (onLast (KirbyTangleCat.mk m) (joint A b))

/-- Coupons that agree up to equalities of objects are equal in the heterogeneous sense. -/
theorem heq_of_eq {P P' R R' Z : KirbyTangleCat} (hP : P = P') (hR : R = R') {f : P ⊗ Z ⟶ R}
    {g : P' ⊗ Z ⟶ R'} (e : f = (eqToIso hP).hom ▷ Z ≫ g ≫ (eqToIso hR).inv) : HEq f g := by
  subst hP hR
  simp [e]

/-- Equal coupons stay equal when a strand is put on their right. -/
theorem passStrand_heq {P P' R R' Q Z : KirbyTangleCat} (hP : P = P') (hR : R = R')
    {f : P ⊗ Z ⟶ R} {f' : P' ⊗ Z ⟶ R'} (h : HEq f f') (e : Q ⊗ Z ⟶ Z ⊗ Q) :
    HEq (passStrand e f) (passStrand e f') := by
  subst hP hR h
  rfl

variable {A}

/-- A bundle on the right of the coupon between `m` and `n` ends adds to the ends on the right. -/
theorem heq_passStrand {P R : KirbyTangleCat} (Q : KirbyTangleCat) {m n : ℕ}
    {f : P ⊗ (strand ⊗ A) ⟶ R}
    (hP : P = (KirbyTangleCat.mk m ⊗ colour A b) ⊗ KirbyTangleCat.mk n)
    (hR : R = (KirbyTangleCat.mk m ⊗ colour A (!b)) ⊗ KirbyTangleCat.mk n)
    (h : HEq f (between A b m n)) :
    HEq (passStrand (β_ Q (strand ⊗ A)).hom f) (between A b m (n + Q.ends)) := by
  subst hP hR h
  exact heq_of_eq (congrArg _ (Nat.add_assoc _ _ _)) (congrArg _ (Nat.add_assoc _ _ _))
    (passStrand_tensor (D := KirbyTangleCat.mk n) (E := Q)
      (onLast (KirbyTangleCat.mk m) (joint A b)))

/-- A bundle on the left of the coupon between `m` and `n` ends adds to the ends on the left. -/
theorem heq_onLast {P R : KirbyTangleCat} (Q : KirbyTangleCat) {m n : ℕ}
    {f : P ⊗ (strand ⊗ A) ⟶ R}
    (hP : P = (KirbyTangleCat.mk m ⊗ colour A b) ⊗ KirbyTangleCat.mk n)
    (hR : R = (KirbyTangleCat.mk m ⊗ colour A (!b)) ⊗ KirbyTangleCat.mk n)
    (h : HEq f (between A b m n)) : HEq (onLast Q f) (between A b (Q.ends + m) n) := by
  subst hP hR h
  have e (c : Bool) : Q ⊗ (KirbyTangleCat.mk m ⊗ colour A c) =
      KirbyTangleCat.mk (Q.ends + m) ⊗ colour A c := congrArg _ (Nat.add_assoc _ _ _).symm
  exact (heq_of_eq (congrArg _ (Nat.add_assoc _ _ _).symm)
    (congrArg _ (Nat.add_assoc _ _ _).symm) (onLast_passStrand _ _)).trans
      (passStrand_heq (e b) (e !b) (heq_of_eq (e b) (e !b) (onLast_tensor (joint A b))) _)

variable (A)

/-- The coupon at an end of a row depends on the numbers of ends on its two sides alone. -/
theorem heq_coupon {u v : Ends} (p : Place b u v) :
    HEq (p.coupon A) (between A b (total A.ends p.before) (total A.ends p.after)) := by
  induction p with
  | here =>
    have h (c : Bool) : 𝟙_ KirbyTangleCat ⊗ colour A c = colour A c := congrArg _ (Nat.zero_add _)
    have h₁ : HEq (onLast (𝟙_ KirbyTangleCat) (joint A b)) (joint A b) :=
      heq_of_eq (h b) (h !b) (onLast_unit (joint A b))
    exact ((heq_of_eq (congrArg _ (Nat.add_zero _)) (congrArg _ (Nat.add_zero _))
      (passStrand_unit _)).trans h₁).symm
  | left p v ih =>
    refine (heq_passStrand (v.obj A) (congrArg KirbyTangleCat.mk (p.width_source _))
      (congrArg KirbyTangleCat.mk (p.width_target _)) ih).trans ?_
    rw [after, total_append, total, total, total, ← Ends.width_eq_sum]
    rfl
  | right u p ih =>
    refine (heq_onLast (u.obj A) (congrArg KirbyTangleCat.mk (p.width_source _))
      (congrArg KirbyTangleCat.mk (p.width_target _)) ih).trans ?_
    rw [before, total_append, total, total, total, ← Ends.width_eq_sum]
    rfl

/-- The coupon moves past parallel strands between two rows with the same colours. -/
theorem coupon_comp_strands {u v u' v' : Ends} (p : Place b u v) (q : Place b u' v')
    (h : p.before = q.before) (h' : p.after = q.after) (hu : u.colours = u'.colours)
    (hv : v.colours = v'.colours) :
    p.coupon A ≫ (Coloured.strands hv).value A =
      (Coloured.strands hu).value A ▷ (strand ⊗ A) ≫ q.coupon A := by
  have e : HEq (p.coupon A) (q.coupon A) := by
    refine (p.heq_coupon A).trans ?_
    rw [h, h']
    exact (q.heq_coupon A).symm
  have hU : u.obj A = u'.obj A := congrArg KirbyTangleCat.mk (Ends.width_eq_of_colours hu _)
  have hV : v.obj A = v'.obj A := congrArg KirbyTangleCat.mk (Ends.width_eq_of_colours hv _)
  have e₁ : (Coloured.strands hu).value A = eqToHom hU := homMk_strands _
  have e₂ : (Coloured.strands hv).value A = eqToHom hV := homMk_strands _
  rw [e₁, e₂]
  clear e₁ e₂
  generalize p.coupon A = f at e ⊢
  generalize q.coupon A = g at e ⊢
  generalize u.obj A = U at *
  generalize v.obj A = V at *
  subst hU hV e
  simp

end Place

end FurtherNotions.KirbyComponent
