import Canon.Lemmas.FurtherTheory.OblomkovSlice.Forms

/-!
# Pullback from the slice and restriction to it

A factorization on the slice pulls back along `p_o` to one on `𝒳_(ℓ+1)` on whose values `G` acts
trivially, and a factorization on `𝒳_(ℓ+1)` restricts to one on the slice.

## Main definitions

* `FurtherTheory.GSlice.slicePullback`: the pullback along `p_o`, as a functor.
* `FurtherTheory.GSlice.slicePullbackHomotopy`: the same on the homotopy categories.
* `FurtherTheory.GSlice.restrictObj`: the restriction of a factorization to the slice.
-/

noncomputable section

open CategoryTheory MatrixFactorization OblomkovRozansky
open LinearAlgebraicGroup (regularFunctions)

namespace FurtherTheory.GSlice

variable {n ℓ : ℕ} {F : (configurationSpace n (ℓ + 1)).Point → ℂ} {F₀ : (sliceSpace n ℓ).Point → ℂ}

/-! ### Pullback -/

section Pullback

variable {X Y : MixedFactorization (sliceSpace n ℓ) F₀}

/-- The pullback of a constant form is constant. -/
theorem extendForm_single_const {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (EquivGroup Unit n (ℓ + 1)) W) (w : W) :
    extendForm (inflateRep ρ) (Forms.single ∅ fun _ => w) = Forms.single ∅ fun _ => w := by
  funext T z
  rw [extendForm_apply, inflateRep_frame, Module.End.one_apply]
  by_cases hT : T = ∅
  · rw [hT, Forms.single_apply_self, Forms.single_apply_self]
  · rw [Forms.single_apply_ne hT, Forms.single_apply_ne hT]
    rfl

/-- The total operator of a pulled back factorization on a pulled back form. -/
theorem totalOp_inflate {m : Finset (Root n (ℓ + 1)) → (sliceSpace n ℓ).Point → X.carrier}
    (hm : m ∈ (sliceSpace n ℓ).cochains X.carrier) :
    (configurationSpace n (ℓ + 1)).totalOp (inflateRep X.rep) X.sign (inflateField X.diff)
        (extendForm (inflateRep X.rep) m) =
      extendForm (inflateRep X.rep) (X.total m) := by
  rw [← extendForm_totalOp (isRationalRep_inflateRep X.rational) (fun _ => X.sign_rep _)
    (isHomogeneous_inflateField X.homogeneous) hm, restrictField_inflateField]
  rfl

/-- A pulled back field on a pulled back form. -/
theorem act_inflate {p : ℤ} {f : (sliceSpace n ℓ).Field X.carrier Y.carrier}
    (hf : (sliceSpace n ℓ).IsHomogeneous X.rep X.sign Y.rep Y.sign p f)
    (m : Finset (Root n (ℓ + 1)) → (sliceSpace n ℓ).Point → X.carrier) :
    (configurationSpace n (ℓ + 1)).act X.sign Y.sign (inflateField f)
        (extendForm (inflateRep X.rep) m) =
      extendForm (inflateRep Y.rep) ((sliceSpace n ℓ).act X.sign Y.sign f m) := by
  rw [← extendForm_act (ρ' := inflateRep Y.rep) (fun _ => X.sign_rep _) (fun _ => Y.sign_rep _)
    (isHomogeneous_inflateField hf), restrictField_inflateField]

variable (hF : ∀ z, F₀ (toSlice z) = F z)

variable (X) in
/-- The pullback of a factorization along `p_o`. -/
def inflateObj : MixedFactorization (configurationSpace n (ℓ + 1)) F where
  carrier := X.carrier
  rep := inflateRep X.rep
  rational := isRationalRep_inflateRep X.rational
  sign := X.sign
  sign_sign := X.sign_sign
  sign_rep _ := X.sign_rep _
  diff := inflateField X.diff
  homogeneous := isHomogeneous_inflateField X.homogeneous
  filtered := by
    obtain ⟨N, Φ, h0, hN, ha, hrep, hsign, hd⟩ := X.filtered
    exact ⟨N, Φ, h0, hN, ha, fun k h => hrep k _, hsign, fun T hT z => hd T hT _⟩
  total_total := EquivariantFactorization.total_total_of_const
    (isRationalRep_inflateRep X.rational) X.sign_sign
    (isHomogeneous_inflateField X.homogeneous).regular
    (isHomogeneous_inflateField X.homogeneous).parity fun w => by
      have hw := BorelSpace.const_mem_cochains (S := sliceSpace n ℓ) w
      rw [← extendForm_single_const X.rep w, totalOp_inflate hw,
        totalOp_inflate (X.total_mem_cochains hw),
        show X.total (X.total _) = _ from X.total_total _ hw]
      funext T z
      rw [extendForm_apply, BorelSpace.potentialMul, BorelSpace.potentialMul, map_smul, hF]
      rfl

/-- The pullback of a map along `p_o`. -/
def inflateMap (f : X ⟶ Y) : inflateObj X hF ⟶ inflateObj Y hF where
  field := inflateField f.field
  homogeneous := isHomogeneous_inflateField f.homogeneous
  comm := EquivariantFactorization.comm_of_const (isRationalRep_inflateRep X.rational)
    (isRationalRep_inflateRep Y.rational) X.sign_sign Y.sign_sign
    (isHomogeneous_inflateField f.homogeneous).regular
    (isHomogeneous_inflateField f.homogeneous).parity
    (isHomogeneous_inflateField X.homogeneous).parity
    (isHomogeneous_inflateField Y.homogeneous).parity fun (w : X.carrier) => by
      have hw := BorelSpace.const_mem_cochains (S := sliceSpace n ℓ) w
      show (configurationSpace n (ℓ + 1)).act X.sign Y.sign (inflateField f.field)
          ((configurationSpace n (ℓ + 1)).totalOp (inflateRep X.rep) X.sign (inflateField X.diff)
            (Forms.single ∅ fun _ => w)) =
        (configurationSpace n (ℓ + 1)).totalOp (inflateRep Y.rep) Y.sign (inflateField Y.diff)
          ((configurationSpace n (ℓ + 1)).act X.sign Y.sign (inflateField f.field)
            (Forms.single ∅ fun _ => w))
      rw [← extendForm_single_const X.rep w, totalOp_inflate hw, act_inflate f.homogeneous,
        act_inflate f.homogeneous, f.comm _ hw,
        totalOp_inflate (BorelSpace.act_mem_cochains f.homogeneous.regular hw)]

/-- The pullback of the identity is the identity. -/
theorem inflateField_idField (W : Type*) [AddCommGroup W] [Module ℂ W] :
    inflateField ((sliceSpace n ℓ).idField W) = (configurationSpace n (ℓ + 1)).idField W := by
  funext T z
  by_cases hT : T = ∅
  · rw [inflateField, BorelSpace.idField, BorelSpace.idField, hT, Forms.single_apply_self,
      Forms.single_apply_self]
  · rw [inflateField, BorelSpace.idField, BorelSpace.idField, Forms.single_apply_ne hT,
      Forms.single_apply_ne hT]
    rfl

/-- The pullback of factorizations along `p_o`, with the trivial action of `G` on their values. -/
def slicePullback : MixedFactorization (sliceSpace n ℓ) F₀ ⥤
    MixedFactorization (configurationSpace n (ℓ + 1)) F where
  obj X := inflateObj X hF
  map f := inflateMap hF f
  map_id X := EquivariantFactorization.Hom.ext (inflateField_idField X.carrier)
  map_comp _ _ := EquivariantFactorization.Hom.ext rfl

/-- Homotopic maps have homotopic pullbacks. -/
theorem homotopic_slicePullback {f g : X ⟶ Y} (h : EquivariantFactorization.homotopic f g) :
    EquivariantFactorization.homotopic ((slicePullback hF).map f) ((slicePullback hF).map g) := by
  obtain ⟨k, hk, e⟩ := h
  have hfg := (isHomogeneous_inflateField f.homogeneous).add
    (isHomogeneous_inflateField g.homogeneous).neg
  rw [← sub_eq_add_neg] at hfg
  refine ⟨inflateField k, isHomogeneous_inflateField hk,
    EquivariantFactorization.homotopy_of_const (isRationalRep_inflateRep X.rational)
      (isRationalRep_inflateRep Y.rational) X.sign_sign Y.sign_sign hfg.parity
      (isHomogeneous_inflateField hk).regular (isHomogeneous_inflateField hk).parity
      (isHomogeneous_inflateField X.homogeneous).parity
      (isHomogeneous_inflateField Y.homogeneous).parity fun (w : X.carrier) => ?_⟩
  have hw := BorelSpace.const_mem_cochains (S := sliceSpace n ℓ) w
  show (configurationSpace n (ℓ + 1)).act X.sign Y.sign (inflateField (f.field - g.field))
      (Forms.single ∅ fun _ => w) =
    (configurationSpace n (ℓ + 1)).totalOp (inflateRep Y.rep) Y.sign (inflateField Y.diff)
        ((configurationSpace n (ℓ + 1)).act X.sign Y.sign (inflateField k)
          (Forms.single ∅ fun _ => w)) +
      (configurationSpace n (ℓ + 1)).act X.sign Y.sign (inflateField k)
        ((configurationSpace n (ℓ + 1)).totalOp (inflateRep X.rep) X.sign (inflateField X.diff)
          (Forms.single ∅ fun _ => w))
  have hfg' := f.homogeneous.add g.homogeneous.neg
  rw [← sub_eq_add_neg] at hfg'
  rw [← extendForm_single_const X.rep w, totalOp_inflate hw, act_inflate hfg', act_inflate hk,
    act_inflate hk, totalOp_inflate (BorelSpace.act_mem_cochains hk.regular hw), e _ hw, map_add]

/-- The pullback of factorizations along `p_o`, on the homotopy categories. -/
def slicePullbackHomotopy : LargeHomotopyCategory (sliceSpace n ℓ) F₀ (split := false) ⥤
    LargeHomotopyCategory (configurationSpace n (ℓ + 1)) F (split := false) :=
  CategoryTheory.Quotient.lift _ (slicePullback hF ⋙ CategoryTheory.Quotient.functor _)
    fun _ _ _ _ h => CategoryTheory.Quotient.sound _ (homotopic_slicePullback hF h)

end Pullback

/-! ### Restriction -/

section Restriction

variable {X Y : MixedFactorization (configurationSpace n (ℓ + 1)) F}

/-- The total operator of a restriction keeps regular forms regular. -/
theorem totalOp_restrict_mem {m : Finset (Root n (ℓ + 1)) → (sliceSpace n ℓ).Point → X.carrier}
    (hm : m ∈ (sliceSpace n ℓ).cochains X.carrier) :
    (sliceSpace n ℓ).totalOp (restrictRep X.rep) X.sign (restrictField X.diff) m ∈
      (sliceSpace n ℓ).cochains X.carrier :=
  add_mem (BorelSpace.ceOn_mem_cochains (isRationalRep_restrictRep X.rational) hm)
    (BorelSpace.act_mem_cochains (isHomogeneous_restrictField X.homogeneous).regular hm)

/-- The total operator of a restricted factorization. -/
theorem extendForm_totalOp_restrict
    {m : Finset (Root n (ℓ + 1)) → (sliceSpace n ℓ).Point → X.carrier}
    (hm : m ∈ (sliceSpace n ℓ).cochains X.carrier) :
    extendForm X.rep
        ((sliceSpace n ℓ).totalOp (restrictRep X.rep) X.sign (restrictField X.diff) m) =
      X.total (extendForm X.rep m) :=
  extendForm_totalOp X.rational X.sign_rep X.homogeneous hm

/-- The action of a restricted field. -/
theorem extendForm_act_restrict {p : ℤ}
    {f : (configurationSpace n (ℓ + 1)).Field X.carrier Y.carrier}
    (hf : (configurationSpace n (ℓ + 1)).IsHomogeneous X.rep X.sign Y.rep Y.sign p f)
    (m : Finset (Root n (ℓ + 1)) → (sliceSpace n ℓ).Point → X.carrier) :
    extendForm Y.rep ((sliceSpace n ℓ).act X.sign Y.sign (restrictField f) m) =
      (configurationSpace n (ℓ + 1)).act X.sign Y.sign f (extendForm X.rep m) :=
  extendForm_act X.sign_rep Y.sign_rep hf

variable (hF : ∀ z, F₀ (toSlice z) = F z)

variable (X) in
/-- The restriction of a factorization to the slice. -/
def restrictObj : MixedFactorization (sliceSpace n ℓ) F₀ where
  carrier := X.carrier
  rep := restrictRep X.rep
  rational := isRationalRep_restrictRep X.rational
  sign := X.sign
  sign_sign := X.sign_sign
  sign_rep _ := X.sign_rep _
  diff := restrictField X.diff
  homogeneous := isHomogeneous_restrictField X.homogeneous
  filtered := by
    obtain ⟨N, Φ, h0, hN, ha, hrep, hsign, hd⟩ := X.filtered
    exact ⟨N, Φ, h0, hN, ha, fun k h => hrep k _, hsign, fun T hT z => hd T hT _⟩
  total_total m hm := extendForm_injective (ρ := X.rep) (by
    rw [extendForm_totalOp_restrict (totalOp_restrict_mem hm), extendForm_totalOp_restrict hm,
      show X.total (X.total _) = _ from X.total_total _ (extendForm_mem_cochains X.rational hm)]
    funext T z
    rw [extendForm_apply, BorelSpace.potentialMul, BorelSpace.potentialMul, map_smul, hF]
    rfl)

end Restriction

end FurtherTheory.GSlice
