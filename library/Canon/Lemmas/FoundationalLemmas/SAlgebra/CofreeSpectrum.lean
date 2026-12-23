import Canon.Lemmas.FoundationalLemmas.SphereLSpectrum.Levels
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# The cofree spectrum on a monoid with zero

For a monoid with zero `M` the levels `V ↦ (V^⊥ → M)`, indiscrete, form a spectrum: the structure
maps send `(f, a)` to `z ↦ f (a + z)`. `SAlgebra/CofreeMonoid` gives it the structure of an
`𝕃`-spectrum with a product.

## Main results

* `FoundationalLemmas.CofreeMonoid.spectrum`: the spectrum.
-/

universe u w

open CategoryTheory OnePoint Topology CoordinateFree FoundationalLemmas.SphereLSpectrum

noncomputable section

namespace FoundationalLemmas.CofreeMonoid

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

variable (M : Type w) [MonoidWithZero M]

/-- The functions `U → M` that vanish off the orthogonal complement of `V`. -/
@[ext]
structure Level (V : allLevels U) : Type (max u w) where
  /-- The function. -/
  val : U → M
  /-- It vanishes off `V^⊥`. -/
  eq_zero : ∀ x, x ∉ V.1ᗮ → val x = 0

/-- The topology of a level. -/
instance (V : allLevels U) : TopologicalSpace (Level M V) := ⊤

variable {M}

/-- An extension by zero vanishes off the image. -/
theorem extend_eq_zero {α β : Type*} {g : α → β} (f : α → M) {x : β} (h : ¬∃ a, g a = x) :
    Function.extend g f (0 : β → M) x = 0 :=
  Function.extend_apply' f (0 : β → M) x h

namespace Level

variable {V W : allLevels U}

/-- The zero function. -/
protected def zero (V : allLevels U) : Level M V := ⟨0, fun _ _ => rfl⟩

open Classical in
/-- The structure map on a finite point: `z ↦ f (a + z)` on `W^⊥`. -/
def shift (f : Level M V) (W : allLevels U) (a : U) : Level M W :=
  ⟨fun z => if z ∈ W.1ᗮ then f.val (a + z) else 0, fun _ hz => if_neg hz⟩

/-- The values of a shift on `W^⊥`. -/
theorem shift_val_of_mem (f : Level M V) {a z : U} (hz : z ∈ W.1ᗮ) :
    (f.shift W a).val z = f.val (a + z) := if_pos hz

/-- The values of a shift off `W^⊥`. -/
theorem shift_val_of_notMem (f : Level M V) {a z : U} (hz : z ∉ W.1ᗮ) :
    (f.shift W a).val z = 0 := if_neg hz

/-- Functions at equal levels are equal if they have equal values. -/
theorem heq_of_val (h : V = W) {f : Level M V} {f' : Level M W} (hf : f.val = f'.val) :
    f ≍ f' := by
  subst h
  exact heq_of_eq (Level.ext hf)

end Level

/-! ### The spectrum -/

variable (M) in
/-- The prespectrum `V ↦ (V^⊥ → M)`, with indiscrete levels. -/
def prespectrum : Prespectrum.{u, max u w} (allLevels U) where
  space V := Level M V
  base V := Level.zero V
  structureMap V W _ :=
    ⟨fun p => p.2.elim (Level.zero W) fun a => p.1.shift W a.1, continuous_top⟩
  structureMap_base V W _ a := by
    induction a using OnePoint.rec with
    | infty => rfl
    | coe a =>
      refine Level.ext (funext fun z => ?_)
      by_cases hz : z ∈ W.1ᗮ
      · exact (Level.shift_val_of_mem _ hz).trans rfl
      · exact Level.shift_val_of_notMem _ hz
  structureMap_infty _ _ _ _ := rfl
  structureMap_self V f := by
    refine Level.ext (funext fun z => ?_)
    change (f.shift V 0).val z = _
    by_cases hz : z ∈ V.1ᗮ
    · rw [f.shift_val_of_mem hz, zero_add]
    · rw [f.shift_val_of_notMem hz, f.eq_zero z hz]
  structureMap_trans V₁ V₂ V₃ _ h₂₃ f a b := by
    refine Level.ext (funext fun z => ?_)
    change ((f.shift V₂ a.1).shift V₃ b.1).val z = (f.shift V₃ (a.1 + b.1)).val z
    by_cases hz : z ∈ V₃.1ᗮ
    · rw [Level.shift_val_of_mem _ hz,
        Level.shift_val_of_mem _ (add_mem b.2.2 (Submodule.orthogonal_le h₂₃ hz)),
        Level.shift_val_of_mem _ hz, add_assoc]
    · rw [Level.shift_val_of_notMem _ hz, Level.shift_val_of_notMem _ hz]

/-- The inverse of the adjoint structure map: the function on `V^⊥` made of the functions on
`W^⊥`, one for each point of `W ∩ V^⊥`. -/
def glue (V W : allLevels U)
    (φ : ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) ((prespectrum M).base W))
    (h : V.1 ≤ W.1) : Level M V :=
  haveI : FiniteDimensional ℝ W.1 := W.2
  haveI := Classical.propDecidable
  { val := fun x =>
      if hx : x ∈ V.1ᗮ then
        (φ.1 (OnePoint.some ⟨W.1.starProjection x, W.1.starProjection_apply_mem x, by
          have := sub_mem hx (Submodule.orthogonal_le h
            (W.1.sub_starProjection_mem_orthogonal x))
          simpa using this⟩)).val (x - W.1.starProjection x)
      else 0
    eq_zero := fun _ hx => dif_neg hx }

/-- The prespectrum `V ↦ (V^⊥ → M)` is a spectrum. -/
theorem isSpectrum_prespectrum : Prespectrum.IsSpectrum (prespectrum (U := U) M) := by
  intro V W h
  have : FiniteDimensional ℝ W.1 := W.2
  let e : (prespectrum M).space V ≃
      ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) ((prespectrum M).base W) :=
    { toFun := (prespectrum M).adjointStructureMap V W h
      invFun := fun φ => glue V W φ h
      left_inv := fun (f : Level M V) => by
        refine Level.ext (funext fun x => ?_)
        by_cases hx : x ∈ V.1ᗮ
        · refine (dif_pos hx).trans ?_
          change (f.shift W _).val _ = _
          rw [Level.shift_val_of_mem _ (W.1.sub_starProjection_mem_orthogonal x)]
          exact congrArg f.val (add_sub_cancel (W.1.starProjection x) x)
        · exact (dif_neg hx).trans (f.eq_zero x hx).symm
      right_inv := fun φ => by
        refine Subtype.ext (ContinuousMap.ext fun a => ?_)
        induction a using OnePoint.rec with
        | infty => exact φ.2.symm
        | coe a =>
          refine Level.ext (funext fun z => ?_)
          change ((glue V W φ h).shift W a.1).val z = _
          by_cases hz : z ∈ W.1ᗮ
          · have hp : W.1.starProjection (a.1 + z) = a.1 := by
              rw [map_add, Submodule.starProjection_eq_self_iff.2 a.2.1,
                (W.1.starProjection_apply_eq_zero_iff).2 hz, add_zero]
            rw [Level.shift_val_of_mem _ hz]
            refine (dif_pos (add_mem a.2.2 (Submodule.orthogonal_le h hz))).trans ?_
            congr 1
            · congr 1
              exact congrArg OnePoint.some (Subtype.ext hp)
            · rw [hp, add_sub_cancel_left]
          · rw [Level.shift_val_of_notMem _ hz]
            exact ((φ.1 (OnePoint.some a)).eq_zero z hz).symm }
  exact (Homeomorph.mk e (((prespectrum M).structureMap V W h).curry.continuous.subtype_mk _)
    continuous_top).isHomeomorph

variable (M) in
/-- The spectrum `V ↦ (V^⊥ → M)`. -/
def spectrum : Spectrum.{u, max u w} (allLevels U) := ⟨prespectrum M, isSpectrum_prespectrum⟩

end FoundationalLemmas.CofreeMonoid

end
