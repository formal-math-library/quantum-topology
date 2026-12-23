import Canon.Lemmas.FurtherTheory.OblomkovSlice.Space
import Canon.MatrixFactorization.Equivariant.Linear
import Canon.MatrixFactorization.Equivariant.Strict

/-!
# Forms on the slice and forms fixed by `G`

A form on the slice with values in a representation of `G × B^(ℓ+1) × T_sc` extends to exactly one
form on `𝒳_(ℓ+1)` that `G` fixes.  Extension commutes with the Chevalley–Eilenberg differentials and
with the fields of operators that `G` fixes.

## Main definitions

* `FurtherTheory.GSlice.restrictRep`, `FurtherTheory.GSlice.restrictField`: the restriction of a
  representation and of a field to the slice.
* `FurtherTheory.GSlice.inflateRep`, `FurtherTheory.GSlice.inflateField`: a representation and a
  field on the slice pulled back along `p_o`, with the trivial action of `G`.
* `FurtherTheory.GSlice.extendForm`: the extension of a form on the slice.
-/

noncomputable section

open MatrixFactorization OblomkovRozansky
open LinearAlgebraicGroup (regularFunctions)

namespace FurtherTheory.GSlice

variable {n ℓ : ℕ} {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

/-! ### Representations -/

/-- A representation restricted to the stabilizer of the slice. -/
abbrev restrictRep (ρ : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n (ℓ + 1)) W) :
    Representation ℂ (EquivGroup Unit n (ℓ + 1)) W :=
  ρ.comp (stabilize n ℓ)

/-- A representation of `B^(ℓ+1) × T_sc`, with the trivial action of `G`. -/
abbrev inflateRep (ρ : Representation ℂ (EquivGroup Unit n (ℓ + 1)) W) :
    Representation ℂ (EquivGroup (GL (Fin n) ℂ) n (ℓ + 1)) W :=
  ρ.comp (forgetG n (ℓ + 1))

/-- The restriction of a rational representation is rational. -/
theorem isRationalRep_restrictRep
    {ρ : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n (ℓ + 1)) W}
    (hρ : IsRationalRep (regularFunctions (Fin n) ℂ) ρ) :
    IsRationalRep unitFunctions (restrictRep ρ) := fun w =>
  comp_mem_regularMaps (stabilize n ℓ) (fun _ => comp_stabilize_mem) (hρ w)

/-- A rational representation stays rational with the trivial action of `G`. -/
theorem isRationalRep_inflateRep {ρ : Representation ℂ (EquivGroup Unit n (ℓ + 1)) W}
    (hρ : IsRationalRep unitFunctions ρ) :
    IsRationalRep (regularFunctions (Fin n) ℂ) (inflateRep ρ) := fun w =>
  comp_mem_regularMaps (forgetG n (ℓ + 1)) (fun _ => comp_forgetG_mem) (hρ w)

/-- The element `g₁` acts trivially on an inflated representation. -/
theorem inflateRep_frame (ρ : Representation ℂ (EquivGroup Unit n (ℓ + 1)) W)
    (z : (configurationSpace n (ℓ + 1)).Point) : inflateRep ρ (frame z) = 1 :=
  map_one ρ

/-! ### Fields of operators -/

/-- A field of operators restricted to the slice. -/
def restrictField (f : (configurationSpace n (ℓ + 1)).Field W W') : (sliceSpace n ℓ).Field W W' :=
  fun T p => f T (ofSlice p)

/-- A field of operators on the slice, pulled back along `p_o`. -/
def inflateField (f : (sliceSpace n ℓ).Field W W') : (configurationSpace n (ℓ + 1)).Field W W' :=
  fun T z => f T (toSlice z)

/-- The restriction of a pulled back field is the field. -/
theorem restrictField_inflateField (f : (sliceSpace n ℓ).Field W W') :
    restrictField (inflateField f) = f :=
  funext fun T => funext fun p => congrArg (f T) (toSlice_ofSlice p)

/-- The stabilizer of the slice, in the torus. -/
def stabilizeStrong (s : StrongGroup Unit n (ℓ + 1)) : StrongGroup (GL (Fin n) ℂ) n (ℓ + 1) :=
  (borelDiag (s.2.1 0), s.2)

/-- The embedding of the stabilizer carries the torus to the torus. -/
theorem stabilize_strongIncl (s : StrongGroup Unit n (ℓ + 1)) :
    stabilize n ℓ (strongIncl Unit n (ℓ + 1) s) =
      strongIncl (GL (Fin n) ℂ) n (ℓ + 1) (stabilizeStrong s) :=
  rfl

/-- Forgetting `G` carries the torus to the torus. -/
theorem forgetG_strongIncl (s : StrongGroup (GL (Fin n) ℂ) n (ℓ + 1)) :
    forgetG n (ℓ + 1) (strongIncl (GL (Fin n) ℂ) n (ℓ + 1) s) =
      strongIncl Unit n (ℓ + 1) ((), s.2) :=
  rfl

/-- The weight of a monomial does not depend on the component in `G`. -/
theorem monomialWeight_snd (T : Finset (Root n ℓ)) (s : StrongGroup (GL (Fin n) ℂ) n ℓ) :
    monomialWeight Unit T ((), s.2) = monomialWeight (GL (Fin n) ℂ) T s := by
  simp only [monomialWeight, MonoidHom.finsetProd_apply]
  rfl

variable {ρ : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n (ℓ + 1)) W}
  {ρ' : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n (ℓ + 1)) W'} {σ : W →ₗ[ℂ] W}
  {σ' : W' →ₗ[ℂ] W'} {p : ℤ}

/-- The restriction of a homogeneous field is homogeneous. -/
theorem isHomogeneous_restrictField {f : (configurationSpace n (ℓ + 1)).Field W W'}
    (hf : (configurationSpace n (ℓ + 1)).IsHomogeneous ρ σ ρ' σ' p f) :
    (sliceSpace n ℓ).IsHomogeneous (restrictRep ρ) σ (restrictRep ρ') σ' p (restrictField f) where
  regular T w := comp_mem_regularMaps ofSlice (fun _ => comp_ofSlice_mem) (hf.regular T w)
  parity T z w := hf.parity T _ w
  equivariant s T z w := by
    rw [restrictField, restrictField, ofSlice_smul, MonoidHom.comp_apply, MonoidHom.comp_apply,
      stabilize_strongIncl, hf.equivariant, ← monomialWeight_snd]
    rfl

/-- The pullback of a homogeneous field is homogeneous. -/
theorem isHomogeneous_inflateField {ρ : Representation ℂ (EquivGroup Unit n (ℓ + 1)) W}
    {ρ' : Representation ℂ (EquivGroup Unit n (ℓ + 1)) W'} {f : (sliceSpace n ℓ).Field W W'}
    (hf : (sliceSpace n ℓ).IsHomogeneous ρ σ ρ' σ' p f) :
    (configurationSpace n (ℓ + 1)).IsHomogeneous (inflateRep ρ) σ (inflateRep ρ') σ' p
      (inflateField f) where
  regular T w := comp_mem_regularMaps toSlice (fun _ => comp_toSlice_mem) (hf.regular T w)
  parity T z w := hf.parity T _ w
  equivariant s T z w := by
    rw [inflateField, inflateField, toSlice_smul, MonoidHom.comp_apply, MonoidHom.comp_apply,
      forgetG_strongIncl, hf.equivariant, monomialWeight_snd]

/-- A homogeneous field at a point is the conjugate of its value on the slice. -/
theorem apply_frame {f : (configurationSpace n (ℓ + 1)).Field W W'}
    (hf : (configurationSpace n (ℓ + 1)).IsHomogeneous ρ σ ρ' σ' p f) (T : Finset (Root n (ℓ + 1)))
    (z : (configurationSpace n (ℓ + 1)).Point) (w : W) :
    f T z (ρ (frame z) w) = ρ' (frame z) (restrictField f T (toSlice z) w) := by
  let s : StrongGroup (GL (Fin n) ℂ) n (ℓ + 1) := (ConfigPoint.g z 0, 1, 1)
  have hs : strongIncl _ n (ℓ + 1) s = frame z :=
    Prod.ext rfl (Prod.ext (funext fun _ => map_one borelDiag) rfl)
  have h := hf.equivariant s T (ofSlice (toSlice z)) w
  rw [hs, frame_smul_ofSlice, show monomialWeight (GL (Fin n) ℂ) T s = 1 by
    simp [monomialWeight, rootWeight, s]] at h
  simpa [s, restrictField] using h

/-! ### Extension of forms -/

variable (ρ) in
/-- The form on `𝒳_(ℓ+1)` that `G` fixes and that has the values of the given form on the slice. -/
def extendForm : (Finset (Root n (ℓ + 1)) → (sliceSpace n ℓ).Point → W) →ₗ[ℂ]
    Finset (Root n (ℓ + 1)) → (configurationSpace n (ℓ + 1)).Point → W where
  toFun m T z := ρ (frame z) (m T (toSlice z))
  map_add' _ _ := funext fun _ => funext fun _ => map_add _ _ _
  map_smul' c _ := funext fun _ => funext fun _ => map_smul _ c _

variable {m : Finset (Root n (ℓ + 1)) → (sliceSpace n ℓ).Point → W}

/-- The value of an extended form. -/
theorem extendForm_apply (T : Finset (Root n (ℓ + 1)))
    (z : (configurationSpace n (ℓ + 1)).Point) :
    extendForm ρ m T z = ρ (frame z) (m T (toSlice z)) :=
  rfl

/-- An extended form has the given values on the slice. -/
theorem extendForm_ofSlice (T : Finset (Root n (ℓ + 1))) (p : (sliceSpace n ℓ).Point) :
    extendForm ρ m T (ofSlice p) = m T p := by
  rw [extendForm_apply, toSlice_ofSlice, frame_ofSlice, map_one, Module.End.one_apply]

/-- A form on the slice is determined by its extension. -/
theorem extendForm_injective : Function.Injective (extendForm (ℓ := ℓ) ρ) := fun m m' h =>
  funext fun T => funext fun p => by
    rw [← extendForm_ofSlice (ρ := ρ) (m := m), h, extendForm_ofSlice]

/-- The extension of a regular form is regular. -/
theorem extendForm_mem_cochains (hρ : IsRationalRep (regularFunctions (Fin n) ℂ) ρ)
    (hm : m ∈ (sliceSpace n ℓ).cochains W) :
    extendForm ρ m ∈ (configurationSpace n (ℓ + 1)).cochains W := fun T =>
  BorelSpace.apply_mem_regularMaps (S := configurationSpace n (ℓ + 1))
    (fun w => comp_mem_regularMaps frame (fun _ => comp_frame_mem) (hρ w))
    (comp_mem_regularMaps toSlice (fun _ => comp_toSlice_mem) (hm T))

/-- Extension commutes with the product by a generator. -/
theorem extendForm_ext (a : Root n (ℓ + 1)) :
    extendForm ρ (Forms.ext a m) = Forms.ext a (extendForm ρ m) := by
  funext T z
  rw [extendForm_apply, Forms.ext_apply, Forms.ext_apply]
  split_ifs
  · exact map_smul _ _ _
  · exact map_zero _

/-- Extension commutes with the contraction by a generator. -/
theorem extendForm_int (a : Root n (ℓ + 1)) :
    extendForm ρ (Forms.int a m) = Forms.int a (extendForm ρ m) := by
  funext T z
  simp only [extendForm_apply, Forms.int]
  split_ifs
  · exact map_zero _
  · exact map_smul _ _ _

/-- The Lie algebras of the unipotent radicals act in the same way on both. -/
theorem extendForm_lieForm (hρ : IsRationalRep (regularFunctions (Fin n) ℂ) ρ) (a : Root n (ℓ + 1))
    (hm : m ∈ (sliceSpace n ℓ).cochains W) :
    extendForm ρ ((sliceSpace n ℓ).lieForm (restrictRep ρ) a m) =
      (configurationSpace n (ℓ + 1)).lieForm ρ a (extendForm ρ m) := by
  funext T
  let L : ((sliceSpace n ℓ).Point → W) →ₗ[ℂ] ((configurationSpace n (ℓ + 1)).Point → W) :=
    { toFun := fun f z => ρ (frame z) (f (toSlice z))
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun c _ => funext fun _ => map_smul _ c _ }
  have h := curveDeriv_linearMap L (BorelSpace.curve_mem (isRationalRep_restrictRep hρ) a (hm T))
  refine h.symm.trans (congrArg curveDeriv (funext fun t => funext fun z => ?_))
  have hu : forgetG n (ℓ + 1) (rootSubgroup a t) = rootSubgroup a t := rfl
  have e := mul_frame (rootSubgroup a t) ((rootSubgroup (G := GL (Fin n) ℂ) a t)⁻¹ • z)
  rw [smul_inv_smul, hu] at e
  rw [BorelSpace.mapRep_apply, extendForm_apply, toSlice_smul, map_inv, hu,
    ← Module.End.mul_apply, ← map_mul, e, map_mul]
  rfl

/-- Extension commutes with the bracket terms of the differential. -/
theorem extendForm_bracketForm (a : Root n (ℓ + 1)) :
    extendForm ρ ((sliceSpace n ℓ).bracketForm a m) =
      (configurationSpace n (ℓ + 1)).bracketForm a (extendForm ρ m) := by
  simp only [BorelSpace.bracketForm, map_sum, extendForm_ext, extendForm_int]

/-- The Chevalley–Eilenberg differentials correspond. -/
theorem extendForm_ce (hρ : IsRationalRep (regularFunctions (Fin n) ℂ) ρ)
    (hm : m ∈ (sliceSpace n ℓ).cochains W) :
    extendForm ρ ((sliceSpace n ℓ).ce (restrictRep ρ) m) =
      (configurationSpace n (ℓ + 1)).ce ρ (extendForm ρ m) := by
  simp only [BorelSpace.ce, BorelSpace.ceOn, map_sum, map_sub, extendForm_ext,
    extendForm_lieForm hρ _ hm, extendForm_bracketForm]

/-- The actions of homogeneous fields correspond. -/
theorem extendForm_act (hσ : ∀ h w, σ (ρ h w) = ρ h (σ w)) (hσ' : ∀ h w, σ' (ρ' h w) = ρ' h (σ' w))
    {f : (configurationSpace n (ℓ + 1)).Field W W'}
    (hf : (configurationSpace n (ℓ + 1)).IsHomogeneous ρ σ ρ' σ' p f) :
    extendForm ρ' ((sliceSpace n ℓ).act σ σ' (restrictField f) m) =
      (configurationSpace n (ℓ + 1)).act σ σ' f (extendForm ρ m) := by
  have key : ∀ (k : ℕ) U z w, (conjParity σ σ' ^ k) (f U z) (ρ (frame z) w) =
      ρ' (frame z) ((conjParity σ σ' ^ k) (restrictField f U (toSlice z)) w) := by
    intro k U z
    induction k with
    | zero => exact apply_frame hf U z
    | succ k ih =>
      intro w
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, conjParity_apply,
        conjParity_apply, hσ, ih, hσ']
  funext T z
  simp only [extendForm_apply, BorelSpace.act, Forms.mul, map_sum, map_smul]
  exact Finset.sum_congr rfl fun U _ => congrArg _ (key _ U z _).symm

/-- The total operators correspond. -/
theorem extendForm_totalOp (hρ : IsRationalRep (regularFunctions (Fin n) ℂ) ρ)
    (hσ : ∀ h w, σ (ρ h w) = ρ h (σ w)) {d : (configurationSpace n (ℓ + 1)).Field W W}
    (hd : (configurationSpace n (ℓ + 1)).IsHomogeneous ρ σ ρ σ p d)
    (hm : m ∈ (sliceSpace n ℓ).cochains W) :
    extendForm ρ ((sliceSpace n ℓ).totalOp (restrictRep ρ) σ (restrictField d) m) =
      (configurationSpace n (ℓ + 1)).totalOp ρ σ d (extendForm ρ m) := by
  rw [BorelSpace.totalOp, map_add, extendForm_ce hρ hm, extendForm_act hσ hσ hd]
  rfl

end FurtherTheory.GSlice
