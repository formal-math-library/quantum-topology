/-
The semion category graded by the group of order two, and its surgery invariant.
-/
import Canon.DefectTQFT.HQFT.SurgeryInvariant
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Canon.Lemmas.ShortProofs.SurgeryInvariant.TernaryLines
import Canon.Lemmas.TensorCat.GCrossed.OfBraidedVecG
import Canon.Lemmas.TensorCat.VecG.Pivotal
import Canon.Lemmas.TensorCat.VecG.RepresentativeFamily

/-!
# Semions graded by the group of order two

`FurtherTheory.Semion.crossed` is the category of vector spaces graded by `ZMod 2` with the
associator `-1` and the self-braiding `i` of its non-trivial line, as a crossed category over this
group.  Its neutral component is the category of vector spaces.

## Main results

* `FurtherTheory.Semion.colouredBraidTrace_eq`: a labelled closed braid has the value `i` to the
  power of the quadratic form of its linking matrix in the labels.
* `FurtherTheory.Semion.xSurgeryValue_eq`: so has the surgery formula.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat DefectTQFT groupCohomology
  groupCohomology.mulAbelianCocycles₃
open CategoryTheory.PivotalCategoryB (scalarTrace scalarDim)
open ReshetikhinTuraev (Component)

namespace FurtherTheory.Semion

/-- The imaginary unit. -/
def unitI : ℂˣ :=
  Units.mk0 Complex.I Complex.I_ne_zero

theorem unitI_pow_four : unitI ^ (2 * 2) = 1 :=
  Units.ext (by simp [unitI])

/-- The group of order two. -/
abbrev Two : Type := Multiplicative (ZMod 2)

/-- The abelian cocycle with associator `-1` and self-braiding `i`. -/
def cocycle : mulAbelianCocycles₃ Two ℂˣ :=
  cyclic unitI unitI_pow_four unitI_pow_four

/-- The semion category. -/
abbrev Lines := VecG ℂ (toCocycle cocycle)

/-- The semion category as a crossed category over the group of order two. -/
abbrev crossed : BraidedGCrossed ℂ Two Lines :=
  VecG.crossedOfHom cocycle (MonoidHom.id Two)

/-- The associator does not change when its first two labels are exchanged. -/
theorem assoc_comm (a b c : Two) :
    (toCocycle cocycle).1 a b c = (toCocycle cocycle).1 b a c := by
  have h : ∀ a b c : ZMod 2,
      2 * (a.val * ((b.val + c.val) / 2)) = 2 * (b.val * ((a.val + c.val) / 2)) := by decide
  exact congrArg (unitI ^ ·) (h a.toAdd b.toAdd c.toAdd)

theorem cocycle_braid (a b : Two) : cocycle.1.2 a b = unitI ^ (a.toAdd.val * b.toAdd.val) := rfl

/-- An object with one basis vector, which has the degree `a`. -/
def IsLine (X : Lines) (a : Two) : Prop :=
  Nonempty (Unique X.ι) ∧ ∀ p, X.deg p = a

/-- All entries of a morphism are equal to a scalar. -/
def HasEntry {X Y : Lines} (f : X ⟶ Y) (v : ℂˣ) : Prop :=
  ∀ p q, VecG.mat f p q = v

variable {X Y Z : Lines} {a b c : Two}

theorem IsLine.subsingleton (h : IsLine X a) : Subsingleton X.ι := by
  obtain ⟨⟨u⟩, -⟩ := h
  infer_instance

theorem IsLine.tensor (hX : IsLine X a) (hY : IsLine Y b) : IsLine (X ⊗ Y) (a * b) := by
  obtain ⟨⟨u⟩, hX⟩ := hX
  obtain ⟨⟨u'⟩, hY⟩ := hY
  exact ⟨⟨{ default := (u.default, u'.default), uniq := fun p => Prod.ext (u.uniq _) (u'.uniq _) }⟩,
    fun p => congrArg₂ (· * ·) (hX p.1) (hY p.2)⟩

theorem isLine_unit : IsLine (𝟙_ Lines) 1 :=
  ⟨⟨inferInstanceAs (Unique PUnit)⟩, fun _ => rfl⟩

theorem HasEntry.comp {f : X ⟶ Y} {g : Y ⟶ Z} {u v : ℂˣ} (hY : IsLine Y b) (hf : HasEntry f u)
    (hg : HasEntry g v) : HasEntry (f ≫ g) (u * v) := fun p q => by
  obtain ⟨⟨i⟩, -⟩ := hY
  rw [VecG.mat_comp_apply, Fintype.sum_unique, hf, hg, Units.val_mul]

theorem hasEntry_id (hX : IsLine X a) : HasEntry (𝟙 X) 1 := fun p q => by
  have := hX.subsingleton
  rw [Subsingleton.elim q p, VecG.mat_id_apply_self, Units.val_one]

theorem hasEntry_eqToHom (hX : IsLine X a) (e : X = Y) : HasEntry (eqToHom e) 1 := by
  subst e
  exact hasEntry_id hX

theorem HasEntry.whiskerRight {f : X ⟶ Y} {v : ℂˣ} (hf : HasEntry f v) (hZ : IsLine Z c) :
    HasEntry (f ▷ Z) v := fun p q => by
  have := hZ.subsingleton
  exact (VecG.mat_whiskerRight f Z p q).trans ((if_pos (Subsingleton.elim _ _)).trans (hf _ _))

theorem HasEntry.whiskerLeft {f : X ⟶ Y} {v : ℂˣ} (hf : HasEntry f v) (hZ : IsLine Z c) :
    HasEntry (Z ◁ f) v := fun p q => by
  have := hZ.subsingleton
  exact (VecG.mat_whiskerLeft Z f p q).trans ((if_pos (Subsingleton.elim _ _)).trans (hf _ _))

theorem hasEntry_associator (hX : IsLine X a) (hY : IsLine Y b) (hZ : IsLine Z c) :
    HasEntry (α_ X Y Z).hom ((toCocycle cocycle).1 a b c) ∧
      HasEntry (α_ X Y Z).inv ((toCocycle cocycle).1 a b c)⁻¹ := by
  have := hX.subsingleton
  have := hY.subsingleton
  have := hZ.subsingleton
  refine ⟨fun p q => ?_, fun p q => ?_⟩
  · rw [VecG.mat_associator_hom, if_pos (Subsingleton.elim _ _), hX.2, hY.2, hZ.2]
  · rw [VecG.mat_associator_inv, if_pos (Subsingleton.elim _ _), hX.2, hY.2, hZ.2]

/-- The scalar of the braiding of two lines. -/
theorem hasEntry_braiding (hX : IsLine X a) (hY : IsLine Y b) :
    HasEntry (β_ X Y).hom (unitI ^ (a.toAdd.val * b.toAdd.val)) ∧
      HasEntry (β_ X Y).inv (unitI ^ (a.toAdd.val * b.toAdd.val))⁻¹ := by
  have := hX.subsingleton
  have := hY.subsingleton
  have := (hX.tensor hY).subsingleton
  have := (hY.tensor hX).subsingleton
  refine ⟨fun p q => ?_, fun p q => ?_⟩
  · rw [VecG.mat_braiding_hom, if_pos (Subsingleton.elim _ _), cocycle_braid, hX.2, hY.2]
  · rw [VecG.braiding_inv_eq, VecG.mat_mono_apply, if_pos (Subsingleton.elim _ _), cocycle_braid,
      hX.2, hY.2]

theorem scalarTrace_of_hasEntry (hX : IsLine X a) {f : X ⟶ X} {v : ℂˣ} (hf : HasEntry f v) :
    scalarTrace ℂ f = v := by
  obtain ⟨⟨u⟩, -⟩ := hX
  rw [VecG.scalarTrace_eq, Matrix.trace, Fintype.sum_unique, Matrix.diag_apply, hf]

theorem scalarDim_of_isLine (hX : IsLine X a) : scalarDim ℂ X = 1 := by
  obtain ⟨⟨u⟩, -⟩ := hX
  rw [VecG.scalarDim_eq, Fintype.card_unique, Nat.cast_one]

section Rows

variable {ι : Type} (d : ι → Two)

/-- The row without its labels by group elements. -/
def components (r : List (Two × ι)) : List (Unit × ι) :=
  r.map fun a => ((), a.2)

theorem components_crossRow : ∀ (i : ℕ) (e : Bool) (r : List (Two × ι)),
    components (crossRow d i e r) = crossRow (fun _ => ()) i e (components r)
  | 0, true, [] => rfl
  | 0, false, [] => rfl
  | 0, true, [_] => rfl
  | 0, false, [_] => rfl
  | 0, true, _ :: _ :: _ => rfl
  | 0, false, _ :: _ :: _ => rfl
  | _ + 1, _, [] => rfl
  | i + 1, e, a :: r => congrArg (((), a.2) :: ·) (components_crossRow i e r)

variable (V : ι → Lines) (hV : ∀ c, IsLine (V c) (d c))

/-- The degree of the object of a row of lines. -/
def rowDeg : List (Two × ι) → Two
  | [] => 1
  | a :: r => d a.2 * rowDeg r

include hV

theorem isLine_rowObj : ∀ r : List (Two × ι), IsLine (rowObj crossed V r) (rowDeg d r)
  | [] => isLine_unit
  | a :: r => IsLine.tensor (X := V a.2) (hV a.2) (isLine_rowObj r)

/-- The exponent of a crossing of two labels. -/
def exponent (e : Bool) (a b : Two) : ℤ :=
  (if e then 1 else -1) * ((a.toAdd.val : ℤ) * b.toAdd.val)

/-- The scalar of a crossing. -/
theorem hasEntry_crossHom (hd : ∀ c, crossed.grading.component (d c) (V c)) :
    ∀ (i : ℕ) (e : Bool) (r : List (Two × ι)) (h : i + 1 < r.length),
      HasEntry (crossHom crossed d V hd i e r)
        (unitI ^ exponent e (d r[i].2) (d r[i + 1].2))
  | _, _, [], h => absurd h (by simp)
  | 0, _, [_], h => absurd h (by simp)
  | 0, true, a :: b :: r, _ => by
    have la := hV a.2
    have lb := hV b.2
    have lr := isLine_rowObj d V hV r
    have h := (hasEntry_associator la lb lr).2.comp ((la.tensor lb).tensor lr)
      (((((hasEntry_braiding la lb).1.comp (lb.tensor la)
        ((hasEntry_id lb).whiskerRight la)).whiskerRight lr).comp
          ((lb.tensor la).tensor lr) (hasEntry_associator lb la lr).1))
    intro p q
    refine (h p q).trans ?_
    rw [assoc_comm (d b.2), mul_one, mul_comm (unitI ^ _), inv_mul_cancel_left]
    refine congrArg Units.val ((zpow_natCast _ _).symm.trans (congrArg (unitI ^ ·) ?_))
    simp [exponent]
  | 0, false, a :: b :: r, _ => by
    have la := hV a.2
    have lb := hV b.2
    have lr := isLine_rowObj d V hV r
    have h := (hasEntry_associator la lb lr).2.comp ((la.tensor lb).tensor lr)
      ((((((hasEntry_eqToHom la rfl).comp la (hasEntry_id la)).whiskerRight lb).comp
        (la.tensor lb) (hasEntry_braiding lb la).2).whiskerRight lr).comp
          ((lb.tensor la).tensor lr) (hasEntry_associator lb la lr).1)
    intro p q
    refine (h p q).trans ?_
    rw [assoc_comm (d b.2), mul_one, one_mul, mul_comm (unitI ^ _)⁻¹, inv_mul_cancel_left]
    refine congrArg Units.val ((congrArg _ (zpow_natCast _ _).symm).trans
      ((zpow_neg _ _).symm.trans (congrArg (unitI ^ ·) ?_)))
    simp [exponent, mul_comm]
  | i + 1, e, a :: r, h =>
    HasEntry.whiskerLeft (Z := V a.2)
      (hasEntry_crossHom hd i e r (by simpa using h)) (hV a.2)

/-- The scalar of a braid word, read from the components along its top row. -/
theorem hasEntry_wordHom (hd : ∀ c, crossed.grading.component (d c) (V c)) {n : ℕ}
    (lab : Fin n → ι) :
    ∀ (w : List (Fin (n - 1) × Bool)) (p : Equiv.Perm (Fin n)) (r : List (Two × ι)),
      components (wordRow d w r) = List.ofFn (fun a => (((), lab (p a)) : Unit × ι)) →
      ∃ N : ℤ, 2 * N = ∑ a, ∑ b, ((d (lab a)).toAdd.val : ℤ) * ((d (lab b)).toAdd.val : ℤ) *
          ReshetikhinTuraev.crossingAux w p a b ∧
        HasEntry (wordHom crossed d V hd w r) (unitI ^ N)
  | [], _, r, _ => ⟨0, by simp [ReshetikhinTuraev.crossingAux], by
    rw [zpow_zero]
    exact hasEntry_id (isLine_rowObj d V hV r)⟩
  | (i, e) :: w, p, r, h => by
    have hw : components (wordRow d w r) = List.ofFn fun a =>
        (((), lab ((p * Braid.BraidGroup.adjSwap n i) a)) : Unit × ι) := by
      rw [← ShortProofs.SurgeryTernary.crossRow_crossRow (fun _ => ()) i.val e
        (components (wordRow d w r)), ← components_crossRow]
      refine (congrArg (crossRow _ i.val e) h).trans ?_
      rw [ShortProofs.SurgeryTernary.crossRow_ofFn _ _ i.val e (by omega)]
      rfl
    have hl : i.val + 1 < (wordRow d w r).length := by
      have := congrArg List.length hw
      rw [components, List.length_map, List.length_ofFn] at this
      omega
    obtain ⟨N, hN, hr⟩ := hasEntry_wordHom hd lab w (p * Braid.BraidGroup.adjSwap n i) r hw
    have key : ∀ (j : ℕ) (hj : j < (wordRow d w r).length) (hj' : j < n),
        (wordRow d w r)[j].2 = lab ((p * Braid.BraidGroup.adjSwap n i) ⟨j, hj'⟩) := by
      intro j hj hj'
      have h1 := List.getElem_of_eq hw (i := j) (by rwa [components, List.length_map])
      rw [List.getElem_ofFn] at h1
      exact (congrArg Prod.snd (List.getElem_map _).symm).trans (congrArg Prod.snd h1)
    refine ⟨N + exponent e (d (wordRow d w r)[i.val].2) (d (wordRow d w r)[i.val + 1].2), ?_, ?_⟩
    · rw [ReshetikhinTuraev.sum_crossingAux_cons, mul_add, hN, key _ _ (by omega),
        key _ _ (by omega)]
      simp only [Equiv.Perm.mul_apply, ShortProofs.SurgeryTernary.adjSwap_eq,
        Equiv.swap_apply_left, Equiv.swap_apply_right, exponent]
      ring
    · rw [zpow_add]
      exact hr.comp (isLine_rowObj d V hV _) (hasEntry_crossHom d V hV hd i.val e _ hl)

end Rows

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The quadratic form of the linking matrix of a closed braid in the labels of its components. -/
def linkingForm (w : List (Fin (n - 1) × Bool)) (d : Component w → Two) : ℤ :=
  ∑ c, ∑ c', ReshetikhinTuraev.linkingMatrix w c c' *
    (((d c).toAdd.val : ℤ) * ((d c').toAdd.val : ℤ))

/-- The value of a closed braid coloured by lines is `i` to the power of the quadratic form of
the linking matrix in the labels of the components. -/
theorem colouredBraidTrace_eq (t : Fin n → Two) (d : Component w → Two) (V : Component w → Lines)
    (hV : ∀ c, IsLine (V c) (d c)) (hd : ∀ c, crossed.grading.component (d c) (V c))
    (ht : wordRow d w (slotRow w t) = slotRow w t) :
    colouredBraidTrace crossed w t d V hd ht = (unitI ^ linkingForm w d : ℂˣ) := by
  have h0 : components (wordRow d w (slotRow w t)) = List.ofFn fun a =>
      (((), Component.mk w ((1 : Equiv.Perm (Fin n)) a)) : Unit × Component w) := by
    rw [ht, components, slotRow, List.map_ofFn]
    rfl
  obtain ⟨N, hN, hr⟩ := hasEntry_wordHom d V hV hd (Component.mk w) w 1 (slotRow w t) h0
  unfold colouredBraidTrace
  rw [scalarTrace_of_hasEntry (isLine_rowObj d V hV _)
    (hr.comp (isLine_rowObj d V hV _) (hasEntry_eqToHom (isLine_rowObj d V hV _)
      (congrArg (rowObj crossed V) ht))), mul_one]
  congr 2
  have key : (∑ a, ∑ b, ((d (Component.mk w a)).toAdd.val : ℤ) *
      ((d (Component.mk w b)).toAdd.val : ℤ) * ReshetikhinTuraev.crossingAux w 1 a b) =
        2 * linkingForm w d := by
    simp only [linkingForm, Finset.mul_sum, ← mul_assoc, ReshetikhinTuraev.two_mul_linkingMatrix,
      Finset.sum_mul]
    refine (ReshetikhinTuraev.sum_sum_sum_sum_ite (Component.mk w) _).symm.trans ?_
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h
    · rw [h.1, h.2, ReshetikhinTuraev.crossing]
      ring
    · simp
  omega

/-- A representative family of a degree consists of one line of this degree. -/
theorem isLine_of_isRepresentativeSimples {a : Two} {N : ℕ} {R : Fin N → Lines}
    (h : crossed.grading.IsRepresentativeSimples ℂ a R) : N = 1 ∧ ∀ i, IsLine (R i) a := by
  obtain ⟨e, he⟩ := VecG.exists_equiv_fibre (MonoidHom.id Two) a h
  have : Unique {g : Two // (MonoidHom.id Two) g = a} :=
    ⟨⟨⟨a, rfl⟩⟩, fun g => Subtype.ext g.2⟩
  refine ⟨by simpa using Fintype.card_congr e, fun i => ?_⟩
  obtain ⟨⟨p, hp⟩, hd⟩ := he i
  exact ⟨⟨⟨⟨p⟩, hp⟩⟩, fun q => (hd q).trans (e i).2⟩

/-- Both Gauss sums of the neutral component are `1`. -/
theorem neutralGaussSum_eq {N : ℕ} {R : Fin N → Lines}
    (hR : crossed.grading.IsRepresentativeSimples ℂ 1 R) (positive : Bool) :
    neutralGaussSum crossed R hR.mem positive = 1 := by
  obtain ⟨rfl, hl⟩ := isLine_of_isRepresentativeSimples hR
  have l0 := hl 0
  have hb : (crossed.trivialBraiding (R 0) (hR.mem 0) (R 0)).hom = (β_ (R 0) (R 0)).hom := by
    rw [BraidedGCrossed.trivialBraiding_hom]
    have hu := BraidedGCrossed.ofBraided_unitIso_hom_app (k := ℂ)
      (VecG.gradingOfHom (MonoidHom.id Two)) (fun g h X hX => by
        simpa [mul_comm] using hX) (R 0)
    erw [hu]
    change (β_ (R 0) (R 0)).hom ≫ 𝟙 _ ▷ _ = _
    rw [id_whiskerRight, Category.comp_id]
  have hinv : (crossed.trivialBraiding (R 0) (hR.mem 0) (R 0)).inv = (β_ (R 0) (R 0)).inv := by
    rw [← cancel_epi (crossed.trivialBraiding (R 0) (hR.mem 0) (R 0)).hom, Iso.hom_inv_id, hb,
      Iso.hom_inv_id]
  have h := hasEntry_braiding l0 l0
  unfold neutralGaussSum
  rw [Fin.sum_univ_one, scalarDim_of_isLine l0, one_mul]
  cases positive
  · rw [cond_false, hinv, scalarTrace_of_hasEntry (l0.tensor l0) h.2]
    simp
  · rw [cond_true, hb, scalarTrace_of_hasEntry (l0.tensor l0) h.1]
    simp

/-- The surgery formula has the value `i` to the power of the quadratic form of the linking
matrix in the labels of the components. -/
theorem xSurgeryValue_eq {N : Two → ℕ} {R : ∀ a, Fin (N a) → Lines}
    (hR : ∀ a, crossed.grading.IsRepresentativeSimples ℂ a (R a)) (t : Fin n → Two)
    (d : Component w → Two) (ht : wordRow d w (slotRow w t) = slotRow w t) :
    xSurgeryValue ℂ crossed 1 N R (fun a => (hR a).mem) w t d ht =
      (unitI ^ linkingForm w d : ℂˣ) := by
  have h1 : ∀ a, Unique (Fin (N a)) := fun a => by
    rw [(isLine_of_isRepresentativeSimples (hR a)).1]
    infer_instance
  unfold xSurgeryValue
  rw [neutralGaussSum_eq (hR 1), one_zpow, one_zpow, one_mul, one_mul, Fintype.sum_unique,
    colouredBraidTrace_eq t d _ fun c => (isLine_of_isRepresentativeSimples (hR (d c))).2 _,
    Finset.prod_eq_one fun c _ => scalarDim_of_isLine
      ((isLine_of_isRepresentativeSimples (hR (d c))).2 _), one_mul]

end FurtherTheory.Semion

end
