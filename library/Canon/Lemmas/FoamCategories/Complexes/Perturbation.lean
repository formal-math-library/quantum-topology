/-
The homological perturbation lemma over a preadditive category.
-/
import Canon.Lemmas.FoamCategories.Complexes.Contraction
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Perturbing a partial contraction

A partial contraction can be improved so that the homotopy squares to zero
(`FoamCat.PartialContraction.special`).  If the differential `d₀` of a complex with such a
contraction is changed to a differential `d = d₀ + δ` and the two composites of `δ` with the
homotopy are nilpotent, then the retracts carry a partial contraction of the changed complex
(`FoamCat.Perturbation.contraction`).  For a total complex whose columns collapse this replaces
every column by its retract.
-/

open CategoryTheory HomologicalComplex Limits

noncomputable section

universe v u

namespace FoamCat

variable {V : Type u} [Category.{v} V] [Preadditive V] {ι : Type*} {c : ComplexShape ι}

namespace PartialContraction

variable {K : HomologicalComplex V c} {L : ι → V} (P : PartialContraction K L)

/-- In the image of the differential the homotopy and the differential compose to the
projection away from the retract. -/
theorem d_htpy_d {p q : ι} (hpq : c.Rel p q) :
    K.d p q ≫ P.htpy q p ≫ K.d p q = K.d p q - K.d p q ≫ P.proj q ≫ P.incl q := by
  have h := K.d p q ≫= P.total q
  rw [prevD_eq _ hpq] at h
  have h1 : K.d p q ≫ dNext q P.htpy = 0 := by
    by_cases hq : c.Rel q (c.next q)
    · rw [dNext_eq _ hq, ← Category.assoc, K.d_comp_d, zero_comp]
    · simp [dNext, K.shape _ _ hq]
  simp only [Preadditive.comp_add, h1, zero_add, Category.comp_id] at h
  exact eq_sub_of_add_eq' h

/-- The homotopy contracts the differential: `d h d h = d h`. -/
theorem d_htpy_d_htpy {p q : ι} (hpq : c.Rel p q) :
    K.d p q ≫ P.htpy q p ≫ K.d p q ≫ P.htpy q p = K.d p q ≫ P.htpy q p := by
  have h := P.d_htpy_d hpq =≫ P.htpy q p
  simpa [P.incl_htpy] using h

/-- The homotopy contracts the differential: `h d h d = h d`. -/
theorem htpy_d_htpy_d {p q : ι} (hpq : c.Rel p q) :
    P.htpy q p ≫ K.d p q ≫ P.htpy q p ≫ K.d p q = P.htpy q p ≫ K.d p q := by
  rw [P.d_htpy_d hpq]
  have h : P.htpy q p ≫ K.d p q ≫ P.proj q = 0 := by
    rw [← P.proj_incl_d_proj p q, ← Category.assoc, P.htpy_proj, zero_comp]
  simp [reassoc_of% h]

/-- The image of the homotopy composed with its square between two differentials vanishes. -/
theorem d_htpy_htpy_d {p q r : ι} (hpq : c.Rel p q) (hrp : c.Rel r p) :
    K.d p q ≫ P.htpy q p ≫ P.htpy p r ≫ K.d r p = 0 := by
  have h := (K.d p q ≫ P.htpy q p) ≫= P.total p
  rw [prevD_eq _ hrp, dNext_eq _ hpq] at h
  simp only [Preadditive.comp_add, Category.assoc, Category.comp_id, reassoc_of% P.htpy_proj q p,
    zero_comp, comp_zero, zero_add, P.d_htpy_d_htpy hpq] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

/-- The same retracts with a homotopy of square zero. -/
def special : PartialContraction K L where
  incl := P.incl
  proj := P.proj
  htpy s t := P.htpy s t ≫ K.d t s ≫ P.htpy s t
  htpy_zero s t h := by simp [P.htpy_zero s t h]
  incl_proj := P.incl_proj
  incl_htpy s t := by simp [reassoc_of% P.incl_htpy]
  htpy_proj s t := by simp [P.htpy_proj]
  total p := by
    have h1 : dNext p (fun s t => P.htpy s t ≫ K.d t s ≫ P.htpy s t) = dNext p P.htpy := by
      by_cases hp : c.Rel p (c.next p)
      · rw [dNext_eq _ hp, dNext_eq _ hp]
        exact P.d_htpy_d_htpy hp
      · simp [dNext, K.shape _ _ hp]
    have h2 : prevD p (fun s t => P.htpy s t ≫ K.d t s ≫ P.htpy s t) = prevD p P.htpy := by
      by_cases hp : c.Rel (c.prev p) p
      · rw [prevD_eq _ hp, prevD_eq _ hp]
        simp only [Category.assoc]
        exact P.htpy_d_htpy_d hp
      · simp [prevD, K.shape _ _ hp]
    rw [h1, h2]
    exact P.total p

/-- The homotopy of the improved contraction squares to zero. -/
theorem special_htpy_htpy (s t r : ι) : P.special.htpy s t ≫ P.special.htpy t r = 0 := by
  by_cases h : c.Rel t s ∧ c.Rel r t
  · simp only [special, Category.assoc]
    rw [reassoc_of% P.d_htpy_htpy_d h.1 h.2, zero_comp, comp_zero]
  · rw [not_and_or] at h
    rcases h with h | h
    · simp [special, P.htpy_zero _ _ h]
    · simp [special, P.htpy_zero _ _ h]

end PartialContraction

/-- A complex with a partial contraction, and another differential on the same objects, the two
composites of the difference with the homotopy being nilpotent. -/
structure Perturbation {K₀ : HomologicalComplex V c} {L : ι → V}
    (P : PartialContraction K₀ L) (d : ∀ p q, K₀.X p ⟶ K₀.X q) : Prop where
  shape : ∀ p q, ¬c.Rel p q → d p q = 0
  d_comp_d : ∀ p q r, d p q ≫ d q r = 0
  htpy_htpy : ∀ p q r, P.htpy p q ≫ P.htpy q r = 0
  nilpotent_left : ∀ p, IsNilpotent
    (End.of ((d p (c.next p) - K₀.d p (c.next p)) ≫ P.htpy (c.next p) p))
  nilpotent_right : ∀ p, IsNilpotent
    (End.of (P.htpy p (c.prev p) ≫ (d (c.prev p) p - K₀.d (c.prev p) p)))

namespace Perturbation

variable {K₀ : HomologicalComplex V c} {L : ι → V} {P : PartialContraction K₀ L}
  {d : ∀ p q, K₀.X p ⟶ K₀.X q} (H : Perturbation P d)

/-- The perturbed complex. -/
abbrev source : HomologicalComplex V c where
  X := K₀.X
  d := d
  shape := H.shape
  d_comp_d' p q r _ _ := H.d_comp_d p q r

/-- The change of the differential. -/
def change (_H : Perturbation P d) (p q : ι) : K₀.X p ⟶ K₀.X q := d p q - K₀.d p q

/-- The automorphism `1 + δ h`. -/
def leftIso (p : ι) : K₀.X p ≅ K₀.X p :=
  haveI : IsIso (𝟙 (K₀.X p) + H.change p (c.next p) ≫ P.htpy (c.next p) p) :=
    (isUnit_iff_isIso _).1 (H.nilpotent_left p).isUnit_one_add
  asIso (𝟙 (K₀.X p) + H.change p (c.next p) ≫ P.htpy (c.next p) p)

/-- The automorphism `1 + h δ`. -/
def rightIso (p : ι) : K₀.X p ≅ K₀.X p :=
  haveI : IsIso (𝟙 (K₀.X p) + P.htpy p (c.prev p) ≫ H.change (c.prev p) p) :=
    (isUnit_iff_isIso _).1 (H.nilpotent_right p).isUnit_one_add
  asIso (𝟙 (K₀.X p) + P.htpy p (c.prev p) ≫ H.change (c.prev p) p)

/-- The value of `1 + δ h`. -/
@[simp] theorem leftIso_hom (p : ι) :
    (H.leftIso p).hom = 𝟙 (K₀.X p) + H.change p (c.next p) ≫ P.htpy (c.next p) p := rfl

/-- The value of `1 + h δ`. -/
@[simp] theorem rightIso_hom (p : ι) :
    (H.rightIso p).hom = 𝟙 (K₀.X p) + P.htpy p (c.prev p) ≫ H.change (c.prev p) p := rfl

/-- A map killing the homotopy on its right is fixed by `1 + h δ`. -/
theorem comp_rightIso_inv {W : V} {p : ι} (x : W ⟶ K₀.X p) (hx : ∀ r, x ≫ P.htpy p r = 0) :
    x ≫ (H.rightIso p).inv = x := by
  rw [Iso.comp_inv_eq, rightIso_hom, Preadditive.comp_add, Category.comp_id, ← Category.assoc,
    hx, zero_comp, add_zero]

/-- A map killed by the homotopy on its left is fixed by `1 + δ h`. -/
theorem leftIso_inv_comp {W : V} {p : ι} (x : K₀.X p ⟶ W) (hx : ∀ r, P.htpy r p ≫ x = 0) :
    (H.leftIso p).inv ≫ x = x := by
  rw [Iso.inv_comp_eq, leftIso_hom, Preadditive.add_comp, Category.id_comp, Category.assoc, hx,
    comp_zero, add_zero]

/-- `1 + h δ` and `1 + δ h` are exchanged by the homotopy. -/
theorem rightIso_inv_htpy (q p : ι) :
    (H.rightIso q).inv ≫ P.htpy q p = P.htpy q p ≫ (H.leftIso p).inv := by
  by_cases hpq : c.Rel p q
  · rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, leftIso_hom, rightIso_hom,
      c.next_eq' hpq, c.prev_eq' hpq]
    simp
  · simp [P.htpy_zero q p hpq]

/-- The homotopy is fixed by `1 + δ h` composed on its left. -/
theorem leftIso_inv_htpy (p r : ι) : (H.leftIso p).inv ≫ P.htpy p r = P.htpy p r :=
  H.leftIso_inv_comp _ fun s => H.htpy_htpy s p r

/-- The homotopy is fixed by `1 + h δ` composed on its right. -/
theorem htpy_rightIso_inv (r p : ι) : P.htpy r p ≫ (H.rightIso p).inv = P.htpy r p :=
  H.comp_rightIso_inv _ fun s => H.htpy_htpy r p s

/-- The new inclusion composed with the new projection. -/
theorem incl_isos_proj (p : ι) :
    P.incl p ≫ (H.leftIso p).inv ≫ (H.rightIso p).inv ≫ P.proj p = 𝟙 (L p) := by
  have e : (H.rightIso p).hom ≫ (H.leftIso p).hom = (H.leftIso p).hom + (H.rightIso p).hom -
      𝟙 _ + P.htpy p (c.prev p) ≫ H.change (c.prev p) p ≫ H.change p (c.next p) ≫
        P.htpy (c.next p) p := by
    simp only [leftIso_hom, rightIso_hom, Preadditive.comp_add, Preadditive.add_comp,
      Category.id_comp, Category.comp_id, Category.assoc]
    abel
  have h1 : P.incl p ≫ (H.rightIso p).hom = P.incl p := by
    simp [reassoc_of% P.incl_htpy p (c.prev p)]
  have h2 : (H.leftIso p).hom ≫ P.proj p = P.proj p := by
    simp [P.htpy_proj]
  have h3 : (H.leftIso p).inv ≫ (H.rightIso p).inv =
      (H.leftIso p).inv + (H.rightIso p).inv - 𝟙 _ := by
    have hl : ∀ r, (H.leftIso p).inv ≫ P.htpy p r = P.htpy p r := H.leftIso_inv_htpy p
    have hT : (H.leftIso p).inv ≫ (P.htpy p (c.prev p) ≫ H.change (c.prev p) p) =
        P.htpy p (c.prev p) ≫ H.change (c.prev p) p := by rw [reassoc_of% hl]
    have key : (H.rightIso p).hom - 𝟙 _ = P.htpy p (c.prev p) ≫ H.change (c.prev p) p := by
      simp
    rw [← key] at hT
    simp only [Preadditive.comp_sub, Category.comp_id] at hT
    have := hT =≫ (H.rightIso p).inv
    simp only [Preadditive.sub_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Category.id_comp] at this
    rw [← sub_sub_cancel (H.leftIso p).inv ((H.leftIso p).inv ≫ (H.rightIso p).inv), this]
    abel
  rw [reassoc_of% h3]
  have h1' : P.incl p ≫ (H.rightIso p).inv = P.incl p :=
    H.comp_rightIso_inv _ fun r => P.incl_htpy p r
  have h2' : (H.leftIso p).inv ≫ P.proj p = P.proj p :=
    H.leftIso_inv_comp _ fun r => P.htpy_proj r p
  simp [reassoc_of% h1', h2', P.incl_proj]

/-- **The perturbation lemma**: the retracts carry a partial contraction of the perturbed
complex. -/
def contraction : PartialContraction H.source L where
  incl p := P.incl p ≫ (H.leftIso p).inv
  proj p := (H.rightIso p).inv ≫ P.proj p
  htpy q p := P.htpy q p ≫ (H.leftIso p).inv
  htpy_zero q p h := by simp [P.htpy_zero q p h, source]
  incl_proj p := by
    simpa using H.incl_isos_proj p
  incl_htpy p r := by
    simp only [Category.assoc]
    rw [reassoc_of% H.leftIso_inv_htpy p r, reassoc_of% P.incl_htpy p r, zero_comp]
  htpy_proj q p := by
    rw [← H.rightIso_inv_htpy, Category.assoc, reassoc_of% H.htpy_rightIso_inv q p,
      P.htpy_proj, comp_zero]
  total p := by
    set h' : ∀ s t, K₀.X s ⟶ K₀.X t := fun s t => P.htpy s t ≫ (H.leftIso t).inv
    show ((H.rightIso p).inv ≫ P.proj p) ≫ P.incl p ≫ (H.leftIso p).inv +
      (d p (c.next p) ≫ h' (c.next p) p + h' p (c.prev p) ≫ d (c.prev p) p) = 𝟙 (K₀.X p)
    apply (cancel_epi (H.rightIso p).hom).1
    apply (cancel_mono (H.leftIso p).hom).1
    have e1 : h' p (c.prev p) = (H.rightIso p).inv ≫ P.htpy p (c.prev p) :=
      (H.rightIso_inv_htpy p (c.prev p)).symm
    have e2 : h' (c.next p) p = P.htpy (c.next p) p ≫ (H.leftIso p).inv := rfl
    rw [e1, e2]
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, Iso.inv_hom_id,
      Iso.hom_inv_id_assoc, Category.comp_id]
    have dd : (K₀.d (c.prev p) p + H.change (c.prev p) p) ≫
        (K₀.d p (c.next p) + H.change p (c.next p)) = 0 := by
      simpa [change] using H.d_comp_d (c.prev p) p (c.next p)
    have t : P.proj p ≫ P.incl p + (K₀.d p (c.next p) ≫ P.htpy (c.next p) p +
        P.htpy p (c.prev p) ≫ K₀.d (c.prev p) p) = 𝟙 (K₀.X p) := P.total p
    have hd : ∀ s t, d s t = K₀.d s t + H.change s t := fun s t => by simp [change]
    have dd' := (P.htpy p (c.prev p) ≫= dd) =≫ P.htpy (c.next p) p
    simp only [hd, leftIso_hom, rightIso_hom, Preadditive.comp_add, Preadditive.add_comp,
      Category.assoc, Category.comp_id, Category.id_comp, comp_zero, zero_comp,
      HomologicalComplex.d_comp_d_assoc, zero_add] at dd' ⊢
    have s := congrArg₂ (· + ·) t dd'
    rw [← sub_eq_zero] at s ⊢
    refine Eq.trans ?_ s
    abel

/-- A perturbed complex is homotopy equivalent to a complex on the retracts. -/
def homotopyEquiv : HomotopyEquiv H.source H.contraction.complex := H.contraction.homotopyEquiv

/-- The differential on the retracts. -/
theorem contraction_complex_d (p q : ι) : H.contraction.complex.d p q =
    P.incl p ≫ (H.leftIso p).inv ≫ d p q ≫ (H.rightIso q).inv ≫ P.proj q := by
  show (P.incl p ≫ _) ≫ d p q ≫ ((H.rightIso q).inv ≫ P.proj q) = _
  simp only [Category.assoc]

end Perturbation

end FoamCat
