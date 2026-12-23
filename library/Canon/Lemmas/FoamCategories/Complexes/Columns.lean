/-
Total complexes of bicomplexes whose columns are homotopy equivalent to single objects.
-/
import Canon.Lemmas.FoamCategories.Complexes.Perturbation
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Homology.Single

/-!
# Collapsing the columns of a bicomplex

A homotopy equivalence onto a complex in which it splits strictly gives a partial contraction
(`FoamCat.PartialContraction.ofRetract`); this is the case for every homotopy equivalence onto a
single complex (`FoamCat.comp_eq_id_of_single`).  If each column of a bicomplex with finitely
many non-zero columns is homotopy equivalent to an object `Y a` in degree zero, then the total
complex is homotopy equivalent to a complex with terms `Y a`, whose differentials are the
horizontal ones read through these equivalences
(`FoamCat.exists_homotopyEquiv_total_of_columns`).  A functor sending the terms of a complex
to complexes equivalent to objects thus sends the complex to a complex of these objects.

## Main results

* `FoamCat.exists_homotopyEquiv_total_of_columns`.
-/

open CategoryTheory HomologicalComplex Limits ComplexShape

noncomputable section

universe v u

namespace FoamCat

variable {V : Type u} [Category.{v} V] [Preadditive V]

namespace PartialContraction

variable {ι : Type*} {c : ComplexShape ι} {K M : HomologicalComplex V c} (f : M ⟶ K)
  (g : K ⟶ M)
  (hfg : f ≫ g = 𝟙 M) (h : Homotopy (g ≫ f) (𝟙 K))

/-- The projection away from a strict retract. -/
def coretract (p : ι) : K.X p ⟶ K.X p := 𝟙 (K.X p) - g.f p ≫ f.f p

include hfg in
/-- A partial contraction from a strict retract that is homotopy equivalent to the complex. -/
def ofRetract : PartialContraction K M.X where
  incl := f.f
  proj := g.f
  htpy q p := - (coretract f g q ≫ h.hom q p ≫ coretract f g p)
  htpy_zero q p hpq := by simp [h.zero q p hpq]
  incl_proj p := by rw [← HomologicalComplex.comp_f, hfg, HomologicalComplex.id_f]
  incl_htpy p r := by
    have gf : f.f p ≫ g.f p = 𝟙 (M.X p) := by
      rw [← HomologicalComplex.comp_f, hfg, HomologicalComplex.id_f]
    have e : f.f p ≫ coretract f g p = 0 := by simp [coretract, reassoc_of% gf]
    simp [reassoc_of% e]
  htpy_proj q p := by
    have gf : f.f p ≫ g.f p = 𝟙 (M.X p) := by
      rw [← HomologicalComplex.comp_f, hfg, HomologicalComplex.id_f]
    have e : coretract f g p ≫ g.f p = 0 := by simp [coretract, gf]
    simp [e]
  total p := by
    have dc : ∀ s t, K.d s t ≫ coretract f g t = coretract f g s ≫ K.d s t := fun s t => by
      simp [coretract]
    have gf : f.f p ≫ g.f p = 𝟙 (M.X p) := by
      rw [← HomologicalComplex.comp_f, hfg, HomologicalComplex.id_f]
    have cc : coretract f g p ≫ coretract f g p = coretract f g p := by
      simp [coretract, reassoc_of% gf]
    have e := coretract f g p ≫= (h.comm p) =≫ coretract f g p
    have e₁ : dNext p (fun s t => -(coretract f g s ≫ h.hom s t ≫ coretract f g t)) =
        -(coretract f g p ≫ dNext p h.hom ≫ coretract f g p) := by
      simp [dNext, reassoc_of% dc]
    have e₂ : prevD p (fun s t => -(coretract f g s ≫ h.hom s t ≫ coretract f g t)) =
        -(coretract f g p ≫ prevD p h.hom ≫ coretract f g p) := by
      simp [prevD, dc]
    have z : coretract f g p ≫ g.f p ≫ f.f p ≫ coretract f g p = 0 := by
      simp [coretract, reassoc_of% gf]
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, Preadditive.comp_add,
      Preadditive.add_comp, Category.assoc, Category.id_comp, z, cc] at e
    have hc : coretract f g p = 𝟙 (K.X p) - g.f p ≫ f.f p := rfl
    rw [e₁, e₂, ← neg_add, ← eq_neg_of_add_eq_zero_right e.symm, hc]
    abel

end PartialContraction

variable [HasZeroObject V]

/-- Composites homotopic to the identity of a single complex are equal to it. -/
theorem comp_eq_id_of_single {ι : Type*} [DecidableEq ι] {c : ComplexShape ι} {j : ι} {Y : V}
    {K : HomologicalComplex V c} (f : (single V c j).obj Y ⟶ K) (g : K ⟶ (single V c j).obj Y)
    (h : Homotopy (f ≫ g) (𝟙 _)) : f ≫ g = 𝟙 _ := by
  ext
  have e := h.comm j
  simp [dNext, prevD] at e
  simpa using e

/-- The degree zero component of a map into a single complex. -/
def toY {K : CochainComplex V ℤ} {Y : V} (g : K ⟶ (single V (up ℤ) 0).obj Y) : K.X 0 ⟶ Y :=
  g.f 0 ≫ (singleObjXSelf (up ℤ) 0 Y).hom

/-- The degree zero component of a map out of a single complex. -/
def ofY {K : CochainComplex V ℤ} {Y : V} (f : (single V (up ℤ) 0).obj Y ⟶ K) : Y ⟶ K.X 0 :=
  (singleObjXSelf (up ℤ) 0 Y).inv ≫ f.f 0

section

variable (K : HomologicalComplex₂ V (up ℤ) (up ℤ)) [K.HasTotal (up ℤ)] {Y : ℤ → V}
  (e : ∀ a, HomotopyEquiv (K.X a) ((single V (up ℤ) 0).obj (Y a)))

/-- The total complex without its horizontal differential. -/
abbrev verticalPart : CochainComplex V ℤ where
  X := (K.total (up ℤ)).X
  d := K.D₂ (up ℤ)
  shape := K.D₂_shape (up ℤ)
  d_comp_d' i j k _ _ := K.D₂_D₂ (up ℤ) i j k

/-- The contraction of one column onto its object. -/
def columnContraction (a : ℤ) :
    PartialContraction (K.X a) ((single V (up ℤ) 0).obj (Y a)).X :=
  PartialContraction.special
    (.ofRetract (e a).inv (e a).hom (comp_eq_id_of_single _ _ (e a).homotopyInvHomId)
      (e a).homotopyHomInvId)

omit [K.HasTotal (up ℤ)] in
/-- The inclusion of the contraction of a column. -/
theorem columnContraction_incl (a b : ℤ) :
    (columnContraction K e a).incl b = (e a).inv.f b := rfl

omit [K.HasTotal (up ℤ)] in
/-- The projection of the contraction of a column. -/
theorem columnContraction_proj (a b : ℤ) :
    (columnContraction K e a).proj b = (e a).hom.f b := rfl

/-- The projection of a summand of the total complex onto the collapsed term. -/
def columnProj (a b p : ℤ) (h : a + b = p) : (K.X a).X b ⟶ Y p :=
  if hb : b = 0 then (K.XXIsoOfEq _ _ _ (show a = p by omega) hb).hom ≫ toY (e p).hom else 0

omit [K.HasTotal (up ℤ)] in
/-- The projection of the summand in degree zero of a column. -/
theorem columnProj_zero (a : ℤ) (h : a + 0 = a) :
    columnProj K e a 0 a h = toY (e a).hom := by
  simp [columnProj]

omit [K.HasTotal (up ℤ)] in
/-- The projection of a summand outside degree zero of its column. -/
theorem columnProj_of_ne {a b p : ℤ} (h : a + b = p) (hb : b ≠ 0) :
    columnProj K e a b p h = 0 :=
  dif_neg hb

/-- The contractions of the columns, as one contraction of the vertical part. -/
def verticalContraction : PartialContraction (verticalPart K) Y where
  incl p := ofY (e p).inv ≫ K.ιTotal (up ℤ) p 0 p (add_zero p)
  proj p := K.totalDesc fun a b h => columnProj K e a b p h
  htpy q p := K.totalDesc fun a b _ =>
    a.negOnePow •
      ((columnContraction K e a).htpy b (b - 1) ≫ K.ιTotalOrZero (up ℤ) a (b - 1) p)
  htpy_zero q p h := by
    apply HomologicalComplex₂.total.hom_ext
    intro a b hab
    change a + b = q at hab
    rw [K.ι_totalDesc, comp_zero, K.ιTotalOrZero_eq_zero, comp_zero, smul_zero]
    change a + (b - 1) ≠ p
    intro hp
    exact h (show p + 1 = q by omega)
  incl_proj p := by
    have h := (columnContraction K e p).incl_proj 0
    rw [Category.assoc, K.ι_totalDesc, columnProj_zero]
    rw [columnContraction_incl, columnContraction_proj] at h
    simp [ofY, toY, reassoc_of% h]
  incl_htpy p r := by
    have h := (columnContraction K e p).incl_htpy 0 (-1)
    rw [Category.assoc, K.ι_totalDesc, Linear.comp_units_smul]
    rw [columnContraction_incl] at h
    simp [ofY, reassoc_of% h]
  htpy_proj q p := by
    apply HomologicalComplex₂.total.hom_ext
    intro a b hab
    change a + b = q at hab
    rw [K.ι_totalDesc_assoc, comp_zero, Linear.units_smul_comp, Category.assoc]
    by_cases hp : a + (b - 1) = p
    · rw [K.ιTotalOrZero_eq (up ℤ) a (b - 1) p hp, K.ι_totalDesc]
      by_cases hb : b - 1 = 0
      · obtain rfl : a = p := by omega
        obtain rfl : b = 1 := by omega
        have h := (columnContraction K e a).htpy_proj 1 0
        rw [columnContraction_proj] at h
        simp [columnProj, toY, reassoc_of% h]
      · rw [columnProj_of_ne K e _ hb, comp_zero, smul_zero]
    · rw [K.ιTotalOrZero_eq_zero _ _ _ _ hp, zero_comp, comp_zero, smul_zero]
  total p := by
    apply HomologicalComplex₂.total.hom_ext
    intro a b hab
    change a + b = p at hab
    rw [dNext_eq _ (show (up ℤ).Rel p (p + 1) from rfl),
      prevD_eq _ (show (up ℤ).Rel (p - 1) p from sub_add_cancel p 1)]
    simp only [Preadditive.comp_add, Category.comp_id, K.ι_totalDesc_assoc]
    have hA : K.ιTotal (up ℤ) a b p hab ≫ K.D₂ (up ℤ) p (p + 1) ≫
        (K.totalDesc fun a b _ => a.negOnePow •
          ((columnContraction K e a).htpy b (b - 1) ≫ K.ιTotalOrZero (up ℤ) a (b - 1) p)) =
        (K.X a).d b (b + 1) ≫ (columnContraction K e a).htpy (b + 1) b ≫
          K.ιTotal (up ℤ) a b p hab := by
      rw [K.ι_D₂_assoc, K.d₂_eq (up ℤ) a (show (up ℤ).Rel b (b + 1) from rfl) (p + 1)
        (show a + (b + 1) = p + 1 by omega), Linear.units_smul_comp, Category.assoc,
        K.ι_totalDesc, Linear.comp_units_smul, smul_smul,
        show ComplexShape.ε₂ (up ℤ) (up ℤ) (up ℤ) (a, b) = a.negOnePow from rfl,
        Int.units_mul_self,
        one_smul]
      have key : ∀ b', b' = b → (columnContraction K e a).htpy (b + 1) b' ≫
          K.ιTotalOrZero (up ℤ) a b' p = (columnContraction K e a).htpy (b + 1) b ≫
            K.ιTotal (up ℤ) a b p hab := by
        rintro _ rfl
        rw [K.ιTotalOrZero_eq]
      rw [key _ (add_sub_cancel_right b 1)]
    have hB : ((columnContraction K e a).htpy b (b - 1) ≫
          K.ιTotalOrZero (up ℤ) a (b - 1) (p - 1)) ≫ K.D₂ (up ℤ) (p - 1) p =
        a.negOnePow • ((columnContraction K e a).htpy b (b - 1) ≫ (K.X a).d (b - 1) b ≫
          K.ιTotal (up ℤ) a b p hab) := by
      rw [Category.assoc, K.ιTotalOrZero_eq (up ℤ) a (b - 1) (p - 1) (show a + (b - 1) = p - 1 by
        omega), K.ι_D₂,
        K.d₂_eq (up ℤ) a (show (up ℤ).Rel (b - 1) b from sub_add_cancel b 1) p hab,
        Linear.comp_units_smul]
      rfl
    rw [hA, Linear.units_smul_comp, hB, smul_smul, Int.units_mul_self, one_smul]
    have t := (columnContraction K e a).total b
    rw [dNext_eq _ (show (up ℤ).Rel b (b + 1) from rfl),
      prevD_eq _ (show (up ℤ).Rel (b - 1) b from sub_add_cancel b 1)] at t
    have t' := t =≫ K.ιTotal (up ℤ) a b p hab
    simp only [Preadditive.add_comp, Category.assoc, Category.id_comp] at t'
    refine Eq.trans ?_ t'
    congr 1
    by_cases hb : b = 0
    · subst hb
      obtain rfl : a = p := by omega
      simp [columnProj_zero, toY, ofY, columnContraction_incl, columnContraction_proj]
    · rw [columnProj_of_ne K e _ hb, zero_comp,
        (isZero_single_obj_X (up ℤ) 0 (Y a) b hb).eq_of_tgt
          ((columnContraction K e a).proj b) 0, zero_comp]

variable {lo hi : ℤ} (hK : ∀ a, (a < lo ∨ hi < a) → IsZero (K.X a))

include hK in
omit [HasZeroObject V] [K.HasTotal (up ℤ)] in
/-- The summands of a column outside the range vanish. -/
theorem isZero_X_X {a : ℤ} (h : a < lo ∨ hi < a) (b : ℤ) : IsZero ((K.X a).X b) :=
  (eval V (up ℤ) b).map_isZero (hK a h)

/-- The homotopy of the vertical part on a summand. -/
theorem ι_verticalContraction_htpy (a b q p : ℤ) (hab : a + b = q) :
    K.ιTotal (up ℤ) a b q hab ≫ (verticalContraction K e).htpy q p =
      a.negOnePow • ((columnContraction K e a).htpy b (b - 1) ≫
        K.ιTotalOrZero (up ℤ) a (b - 1) p) :=
  K.ι_totalDesc (c₁₂ := up ℤ) (fun a b _ => a.negOnePow •
    ((columnContraction K e a).htpy b (b - 1) ≫ K.ιTotalOrZero (up ℤ) a (b - 1) p)) a b hab

omit [HasZeroObject V] in
/-- The horizontal differential on a summand. -/
theorem ι_D₁_eq (a b p : ℤ) (h : a + b = p) :
    K.ιTotal (up ℤ) a b p h ≫ K.D₁ (up ℤ) p (p + 1) =
      (K.d a (a + 1)).f b ≫
        K.ιTotal (up ℤ) (a + 1) b (p + 1) (show a + 1 + b = p + 1 by omega) := by
  rw [K.ι_D₁, K.d₁_eq (up ℤ) (show (up ℤ).Rel a (a + 1) from rfl) b (p + 1)
    (show a + 1 + b = p + 1 by omega),
    show ComplexShape.ε₁ (up ℤ) (up ℤ) (up ℤ) (a, b) = 1 from rfl, one_smul]

include hK in
/-- A power of `δ h` vanishes on a summand once it pushes the column out of the range. -/
theorem ι_pow_comp_htpy_eq_zero (p : ℤ) (k : ℕ) :
    ∀ a b (hab : a + b = p), hi < a + k → K.ιTotal (up ℤ) a b p hab ≫
      ((End.of (K.D₁ (up ℤ) p (p + 1) ≫ (verticalContraction K e).htpy (p + 1) p)) ^ k).asHom
        = 0 := by
  induction k with
  | zero =>
    intro a b hab h
    exact (isZero_X_X K hK (Or.inr (by simpa using h)) b).eq_of_src _ _
  | succ k ih =>
    intro a b hab h
    rw [pow_succ, End.mul_def]
    change K.ιTotal (up ℤ) a b p hab ≫
      (K.D₁ (up ℤ) p (p + 1) ≫ (verticalContraction K e).htpy (p + 1) p) ≫ End.asHom
        ((End.of (K.D₁ (up ℤ) p (p + 1) ≫ (verticalContraction K e).htpy (p + 1) p)) ^ k) = 0
    rw [Category.assoc, ← Category.assoc (K.ιTotal (up ℤ) a b p hab), ι_D₁_eq K a b p hab,
      Category.assoc, reassoc_of% ι_verticalContraction_htpy K e, Linear.units_smul_comp,
      Category.assoc,
      K.ιTotalOrZero_eq (up ℤ) (a + 1) (b - 1) p (show a + 1 + (b - 1) = p by omega),
      ih (a + 1) (b - 1) (by omega) (by push_cast at h; omega)]
    simp

include hK in
/-- A power of `h δ` vanishes on a summand once it pushes the column out of the range. -/
theorem ι_pow_htpy_comp_eq_zero (p : ℤ) (k : ℕ) :
    ∀ a b (hab : a + b = p), hi < a + k → K.ιTotal (up ℤ) a b p hab ≫
      ((End.of ((verticalContraction K e).htpy p (p - 1) ≫ K.D₁ (up ℤ) (p - 1) p)) ^ k).asHom
        = 0 := by
  induction k with
  | zero =>
    intro a b hab h
    exact (isZero_X_X K hK (Or.inr (by simpa using h)) b).eq_of_src _ _
  | succ k ih =>
    intro a b hab h
    rw [pow_succ, End.mul_def]
    change K.ιTotal (up ℤ) a b p hab ≫
      ((verticalContraction K e).htpy p (p - 1) ≫ K.D₁ (up ℤ) (p - 1) p) ≫ End.asHom
        ((End.of ((verticalContraction K e).htpy p (p - 1) ≫ K.D₁ (up ℤ) (p - 1) p)) ^ k) = 0
    rw [Category.assoc, reassoc_of% ι_verticalContraction_htpy K e, Linear.units_smul_comp,
      Category.assoc,
      K.ιTotalOrZero_eq (up ℤ) a (b - 1) (p - 1) (show a + (b - 1) = p - 1 by omega)]
    rw [K.ι_D₁_assoc, K.d₁_eq (up ℤ) (show (up ℤ).Rel a (a + 1) from rfl) (b - 1) p
      (show a + 1 + (b - 1) = p by omega), Linear.units_smul_comp, Category.assoc,
      ih (a + 1) (b - 1) (by omega) (by push_cast at h; omega)]
    simp

include hK in
/-- The horizontal differential perturbs the vertical part nilpotently. -/
theorem perturbation : Perturbation (verticalContraction K e) (K.total (up ℤ)).d where
  shape := (K.total (up ℤ)).shape
  d_comp_d := (K.total (up ℤ)).d_comp_d
  htpy_htpy p q r := by
    apply HomologicalComplex₂.total.hom_ext
    intro a b hab
    rw [reassoc_of% ι_verticalContraction_htpy K e, comp_zero, Linear.units_smul_comp,
      Category.assoc]
    by_cases hq : a + (b - 1) = q
    · rw [K.ιTotalOrZero_eq (up ℤ) a (b - 1) q hq, ι_verticalContraction_htpy,
        Linear.comp_units_smul]
      have h := PartialContraction.special_htpy_htpy
        (.ofRetract (e a).inv (e a).hom (comp_eq_id_of_single _ _ (e a).homotopyInvHomId)
          (e a).homotopyHomInvId) b (b - 1) (b - 1 - 1)
      simp [columnContraction, reassoc_of% h]
    · rw [K.ιTotalOrZero_eq_zero _ _ _ _ hq, zero_comp, comp_zero, smul_zero]
  nilpotent_left p := by
    obtain ⟨N, hN⟩ : ∃ N : ℕ, hi < lo + N := ⟨(hi - lo + 1).toNat, by omega⟩
    refine ⟨N, ?_⟩
    rw [show (up ℤ).next p = p + 1 from (up ℤ).next_eq' rfl]
    simp only [HomologicalComplex₂.total_d, add_sub_cancel_right]
    apply HomologicalComplex₂.total.hom_ext
    intro a b hab
    rw [comp_zero]
    by_cases ha : a < lo
    · exact (isZero_X_X K hK (Or.inl ha) b).eq_of_src _ _
    · exact ι_pow_comp_htpy_eq_zero K e hK p N a b hab (by omega)
  nilpotent_right p := by
    obtain ⟨N, hN⟩ : ∃ N : ℕ, hi < lo + N := ⟨(hi - lo + 1).toNat, by omega⟩
    refine ⟨N, ?_⟩
    rw [show (up ℤ).prev p = p - 1 from (up ℤ).prev_eq' (sub_add_cancel p 1)]
    simp only [HomologicalComplex₂.total_d, add_sub_cancel_right]
    apply HomologicalComplex₂.total.hom_ext
    intro a b hab
    rw [comp_zero]
    by_cases ha : a < lo
    · exact (isZero_X_X K hK (Or.inl ha) b).eq_of_src _ _
    · exact ι_pow_htpy_comp_eq_zero K e hK p N a b hab (by omega)

include hK in
/-- The differential that the perturbation lemma puts on the objects `Y`. -/
theorem collapse_d (p : ℤ) :
    (perturbation K e hK).contraction.complex.d p (p + 1) =
      ofY (e p).inv ≫ (K.d p (p + 1)).f 0 ≫ toY (e (p + 1)).hom := by
  set H := perturbation K e hK
  set y := (H.rightIso (p + 1)).inv ≫ (verticalContraction K e).proj (p + 1) with hy
  -- `1 + h δ` fixes the projection on the columns right of the collapsed one
  have hy' : ∀ k : ℕ, ∀ a b (hab : a + b = p + 1), p + 1 ≤ a → hi < a + k →
      K.ιTotal (up ℤ) a b (p + 1) hab ≫ y = columnProj K e a b (p + 1) hab := by
    intro k
    induction k with
    | zero =>
      intro a b hab _ h
      exact (isZero_X_X K hK (Or.inr (by simpa using h)) b).eq_of_src _ _
    | succ k ih =>
      intro a b hab hp h
      have e₁ : K.ιTotal (up ℤ) a b (p + 1) hab ≫ (H.rightIso (p + 1)).hom ≫ y =
          columnProj K e a b (p + 1) hab := by
        rw [hy, Iso.hom_inv_id_assoc]
        exact K.ι_totalDesc (c₁₂ := up ℤ) (fun a b h => columnProj K e a b (p + 1) h) a b hab
      rw [← e₁, Perturbation.rightIso_hom, Preadditive.add_comp, Category.id_comp,
        Preadditive.comp_add, Perturbation.change]
      symm
      rw [add_eq_left, CochainComplex.prev, HomologicalComplex₂.total_d, add_sub_cancel_right]
      simp only [add_sub_cancel_right, Category.assoc]
      rw [reassoc_of% ι_verticalContraction_htpy K e, Linear.units_smul_comp, Category.assoc,
        K.ιTotalOrZero_eq (up ℤ) a (b - 1) p (show a + (b - 1) = p by omega),
        ← Category.assoc (K.ιTotal (up ℤ) a (b - 1) p _), ι_D₁_eq K a (b - 1) p (by omega),
        Category.assoc, ih (a + 1) (b - 1) (by omega) (by omega) (by push_cast at h; omega),
        columnProj_of_ne K e _ (by omega), comp_zero, comp_zero, smul_zero]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ a, p ≤ a → hi < a + N :=
    ⟨(hi - p + 1).toNat, fun a ha => by omega⟩
  have hyv : ∀ a b (hab : a + b = p + 1), p + 1 ≤ a →
      K.ιTotal (up ℤ) a b (p + 1) hab ≫ y = columnProj K e a b (p + 1) hab := fun a b hab ha =>
    hy' N a b hab ha (hN a (by omega))
  set w := (H.leftIso p).inv ≫ (K.total (up ℤ)).d p (p + 1) ≫ y with hw
  -- one step of `d` followed by the projection
  have step : ∀ a b (hab : a + b = p), p < a →
      K.ιTotal (up ℤ) a b p hab ≫ (K.total (up ℤ)).d p (p + 1) ≫ y = 0 := by
    intro a b hab ha
    rw [HomologicalComplex₂.total_d, Preadditive.add_comp, Preadditive.comp_add,
      ← Category.assoc, ι_D₁_eq K a b p hab, Category.assoc, hyv _ _ _ (by omega),
      columnProj_of_ne K e _ (by omega), comp_zero, zero_add, K.ι_D₂_assoc,
      K.d₂_eq (up ℤ) a (show (up ℤ).Rel b (b + 1) from rfl) (p + 1)
        (show a + (b + 1) = p + 1 by omega), Linear.units_smul_comp, Category.assoc,
      hyv _ _ _ (by omega)]
    by_cases hb : b + 1 = 0
    · obtain rfl : a = p + 1 := by omega
      obtain rfl : b = -1 := by omega
      have z : (K.X (p + 1)).d (-1) 0 ≫ toY (e (p + 1)).hom = 0 := by
        rw [toY, ← Category.assoc, ← (e (p + 1)).hom.comm (-1) 0,
          (isZero_single_obj_X (up ℤ) 0 (Y (p + 1)) (-1) (by omega)).eq_of_src
            (((single V (up ℤ) 0).obj (Y (p + 1))).d (-1) 0) 0, comp_zero, zero_comp]
      simp [columnProj, z]
    · rw [columnProj_of_ne K e _ hb, comp_zero, smul_zero]
  -- `1 + δ h` fixes it
  have hw' : ∀ k : ℕ, ∀ a b (hab : a + b = p), p ≤ a → hi < a + k →
      K.ιTotal (up ℤ) a b p hab ≫ w =
        K.ιTotal (up ℤ) a b p hab ≫ (K.total (up ℤ)).d p (p + 1) ≫ y := by
    intro k
    induction k with
    | zero =>
      intro a b hab _ h
      exact (isZero_X_X K hK (Or.inr (by simpa using h)) b).eq_of_src _ _
    | succ k ih =>
      intro a b hab hp h
      have e₁ : (H.leftIso p).hom ≫ w = (K.total (up ℤ)).d p (p + 1) ≫ y := by
        rw [hw, Iso.hom_inv_id_assoc]
      rw [← e₁, Perturbation.leftIso_hom, Preadditive.add_comp, Category.id_comp,
        Preadditive.comp_add, Perturbation.change]
      symm
      rw [add_eq_left, CochainComplex.next, HomologicalComplex₂.total_d, add_sub_cancel_right]
      simp only [Category.assoc]
      rw [← Category.assoc, ι_D₁_eq K a b p hab, Category.assoc,
        reassoc_of% ι_verticalContraction_htpy K e,
        Linear.units_smul_comp, Category.assoc,
        K.ιTotalOrZero_eq (up ℤ) (a + 1) (b - 1) p (show a + 1 + (b - 1) = p by omega),
        ih (a + 1) (b - 1) (by omega) (by omega) (by push_cast at h; omega),
        step (a + 1) (b - 1) (by omega) (by omega), comp_zero, smul_zero, comp_zero]
  rw [Perturbation.contraction_complex_d]
  change (ofY (e p).inv ≫ K.ιTotal (up ℤ) p 0 p (add_zero p)) ≫ w = _
  rw [Category.assoc, hw' N p 0 (add_zero p) le_rfl (hN p le_rfl),
    HomologicalComplex₂.total_d, Preadditive.add_comp, Preadditive.comp_add,
    Preadditive.comp_add, ← Category.assoc (K.ιTotal (up ℤ) p 0 p _), ι_D₁_eq K p 0 p _,
    Category.assoc, hyv _ _ _ le_rfl, columnProj_zero, add_eq_left, K.ι_D₂_assoc,
    K.d₂_eq (up ℤ) p (show (up ℤ).Rel 0 1 from zero_add 1) (p + 1) rfl,
    Linear.units_smul_comp,
    Category.assoc, Linear.comp_units_smul]
  have z : ofY (e p).inv ≫ (K.X p).d 0 1 = 0 := by
    rw [ofY, Category.assoc, (e p).inv.comm 0 1,
      (isZero_single_obj_X (up ℤ) 0 (Y p) 1 (by omega)).eq_of_tgt
        (((single V (up ℤ) 0).obj (Y p)).d 0 1) 0, zero_comp, comp_zero]
  rw [reassoc_of% z, zero_comp, smul_zero]

include hK e in
/-- **Collapsing the columns**: if the columns of a bicomplex with finitely many non-zero ones are
homotopy equivalent to objects in degree zero, the total complex is homotopy equivalent to a
complex of these objects, with the horizontal differentials read through the equivalences. -/
theorem exists_homotopyEquiv_total_of_columns :
    ∃ (C : CochainComplex V ℤ) (η : ∀ p, C.X p ≅ Y p),
      (∀ p, C.d p (p + 1) = (η p).hom ≫ (ofY (e p).inv ≫ (K.d p (p + 1)).f 0 ≫
        toY (e (p + 1)).hom) ≫ (η (p + 1)).inv) ∧
      Nonempty (HomotopyEquiv (K.total (up ℤ)) C) :=
  ⟨(perturbation K e hK).contraction.complex, fun p => Iso.refl _, fun p => by
    simpa using collapse_d K e hK p, ⟨(perturbation K e hK).homotopyEquiv⟩⟩

end

omit [HasZeroObject V] in
/-- **A functor sending the terms to objects**: if a functor to complexes sends every term of a
complex with finitely many non-zero terms to a complex equivalent to an object in degree zero, it
sends the complex to one equivalent to a complex of these objects. -/
theorem exists_homotopyEquiv_total_map {W : Type*} [Category W] [Preadditive W] [HasZeroObject W]
    (G : V ⥤ CochainComplex W ℤ) [G.PreservesZeroMorphisms] (C : CochainComplex V ℤ)
    {lo hi : ℤ}
    (hC : ∀ a, (a < lo ∨ hi < a) → IsZero (C.X a))
    [HomologicalComplex₂.HasTotal ((G.mapHomologicalComplex (up ℤ)).obj C) (up ℤ)]
    {Y : ℤ → W}
    (e : ∀ a, HomotopyEquiv (G.obj (C.X a)) ((single W (up ℤ) 0).obj (Y a))) :
    ∃ (D : CochainComplex W ℤ) (η : ∀ p, D.X p ≅ Y p),
      (∀ p, D.d p (p + 1) = (η p).hom ≫ (ofY (e p).inv ≫ (G.map (C.d p (p + 1))).f 0 ≫
        toY (e (p + 1)).hom) ≫ (η (p + 1)).inv) ∧
      Nonempty (HomotopyEquiv
        (HomologicalComplex₂.total ((G.mapHomologicalComplex (up ℤ)).obj C) (up ℤ)) D) :=
  exists_homotopyEquiv_total_of_columns ((G.mapHomologicalComplex (up ℤ)).obj C) e
    (lo := lo) (hi := hi) fun a ha => G.map_isZero (hC a ha)

end FoamCat
