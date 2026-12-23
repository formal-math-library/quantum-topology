import Canon.Lemmas.FurtherTheory.OblomkovSlice.Pointwise
import Canon.Lemmas.FurtherTheory.OblomkovSlice.Pullback

/-!
# The slice of the action of `G` and factorizations

The pullback along the projection `p_o` of `𝒳_(ℓ+1)` to the slice of the action of `G` is an
equivalence between the homotopy categories of factorizations.  In particular the factorizations of
the potential of `𝒳_2` are those of the potential of `𝒳_2°`.

## Main results

* `FurtherTheory.GSlice.isEquivalence_slicePullbackHomotopy`: the equivalence.
-/

noncomputable section

open CategoryTheory MatrixFactorization OblomkovRozansky

namespace FurtherTheory.GSlice

variable {n ℓ : ℕ} {F : (configurationSpace n (ℓ + 1)).Point → ℂ} {F₀ : (sliceSpace n ℓ).Point → ℂ}
  (hF : ∀ z, F₀ (toSlice z) = F z)

/-- A field between pulled back factorizations that `G` fixes is pulled back. -/
theorem inflateField_restrictField {X Y : MixedFactorization (sliceSpace n ℓ) F₀} {p : ℤ}
    {f : (configurationSpace n (ℓ + 1)).Field X.carrier Y.carrier}
    (hf : (configurationSpace n (ℓ + 1)).IsHomogeneous (inflateRep X.rep) X.sign (inflateRep Y.rep)
      Y.sign p f) : inflateField (restrictField f) = f :=
  funext fun T => funext fun z => LinearMap.ext fun w => by
    have h := apply_frame hf T z w
    rw [inflateRep_frame, inflateRep_frame] at h
    exact h.symm

/-- Every map between pulled back factorizations is pulled back. -/
instance : (slicePullback hF).Full where
  map_surjective {X Y} f := by
    have hf : (configurationSpace n (ℓ + 1)).IsHomogeneous (inflateRep X.rep) X.sign
      (inflateRep Y.rep) Y.sign 0 f.field := f.homogeneous
    have hf₀ : (sliceSpace n ℓ).IsHomogeneous X.rep X.sign Y.rep Y.sign 0 (restrictField f.field) :=
      isHomogeneous_restrictField hf
    refine ⟨⟨restrictField f.field, hf₀, fun m hm => ?_⟩,
      EquivariantFactorization.Hom.ext (inflateField_restrictField hf)⟩
    refine extendForm_injective (ρ := inflateRep Y.rep) ?_
    have e := f.comm _ (extendForm_mem_cochains (isRationalRep_inflateRep X.rational) hm)
    change (configurationSpace n (ℓ + 1)).act X.sign Y.sign f.field
        ((configurationSpace n (ℓ + 1)).totalOp (inflateRep X.rep) X.sign (inflateField X.diff)
          (extendForm (inflateRep X.rep) m)) =
      (configurationSpace n (ℓ + 1)).totalOp (inflateRep Y.rep) Y.sign (inflateField Y.diff)
        ((configurationSpace n (ℓ + 1)).act X.sign Y.sign f.field
          (extendForm (inflateRep X.rep) m)) at e
    rw [totalOp_inflate hm, ← inflateField_restrictField hf, act_inflate hf₀, act_inflate hf₀,
      totalOp_inflate (BorelSpace.act_mem_cochains hf₀.regular hm)] at e
    exact e

/-- Maps with homotopic pullbacks are homotopic. -/
theorem homotopic_of_slicePullback {X Y : MixedFactorization (sliceSpace n ℓ) F₀}
    {f g : X ⟶ Y} (h : EquivariantFactorization.homotopic ((slicePullback hF).map f)
      ((slicePullback hF).map g)) : EquivariantFactorization.homotopic f g := by
  obtain ⟨k, hk, e⟩ := h
  have hk' : (configurationSpace n (ℓ + 1)).IsHomogeneous (inflateRep X.rep) X.sign
    (inflateRep Y.rep) Y.sign (-1) k := hk
  have hk₀ : (sliceSpace n ℓ).IsHomogeneous X.rep X.sign Y.rep Y.sign (-1) (restrictField k) :=
    isHomogeneous_restrictField hk'
  refine ⟨restrictField k, hk₀, fun m hm => extendForm_injective (ρ := inflateRep Y.rep) ?_⟩
  have e' := e _ (extendForm_mem_cochains (isRationalRep_inflateRep X.rational) hm)
  change (configurationSpace n (ℓ + 1)).act X.sign Y.sign (inflateField (f.field - g.field))
      (extendForm (inflateRep X.rep) m) =
    (configurationSpace n (ℓ + 1)).totalOp (inflateRep Y.rep) Y.sign (inflateField Y.diff)
        ((configurationSpace n (ℓ + 1)).act X.sign Y.sign k (extendForm (inflateRep X.rep) m)) +
      (configurationSpace n (ℓ + 1)).act X.sign Y.sign k
        ((configurationSpace n (ℓ + 1)).totalOp (inflateRep X.rep) X.sign (inflateField X.diff)
          (extendForm (inflateRep X.rep) m)) at e'
  have hfg := f.homogeneous.add g.homogeneous.neg
  rw [← sub_eq_add_neg] at hfg
  rw [totalOp_inflate hm, ← inflateField_restrictField hk', act_inflate hk₀, act_inflate hk₀,
    act_inflate hfg, totalOp_inflate (BorelSpace.act_mem_cochains hk₀.regular hm), ← map_add] at e'
  exact e'

/-- The action of the group element `g₁` of a point on a representation. -/
def frameEquiv {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n (ℓ + 1)) W)
    (z : (configurationSpace n (ℓ + 1)).Point) : W ≃ₗ[ℂ] W :=
  LinearEquiv.ofLinearMap (ρ (frame z)) (ρ (frame z)⁻¹)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl)

/-- The action of `g₁` carries the pullback of a form to its extension. -/
theorem frameEquiv_extendForm {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n (ℓ + 1)) W)
    (ρ₀ : Representation ℂ (EquivGroup Unit n (ℓ + 1)) W)
    (m : Finset (Root n (ℓ + 1)) → (sliceSpace n ℓ).Point → W) :
    (fun T z => frameEquiv ρ z (extendForm (inflateRep ρ₀) m T z)) = extendForm ρ m := by
  funext T z
  rw [extendForm_apply, inflateRep_frame, Module.End.one_apply]
  rfl

/-- The total operator of a pullback on a constant form. -/
theorem total_inflateObj_const (X : MixedFactorization (sliceSpace n ℓ) F₀) (w : X.carrier) :
    (inflateObj X hF).total (Forms.single ∅ fun _ => w) =
      extendForm (inflateRep X.rep) (X.total (Forms.single ∅ fun _ => w)) := by
  rw [← totalOp_inflate (BorelSpace.const_mem_cochains w), extendForm_single_const]
  rfl

/-- Every factorization is the pullback of its restriction to the slice. -/
def slicePullbackRestrictIso (Y : MixedFactorization (configurationSpace n (ℓ + 1)) F) :
    (slicePullback hF).obj (restrictObj Y hF) ≅ Y :=
  pointwiseIso (X := inflateObj (restrictObj Y hF) hF) (frameEquiv Y.rep)
    (fun w => comp_mem_regularMaps frame (fun _ => comp_frame_mem) (Y.rational w))
    (fun w => comp_mem_regularMaps (fun z => (frame z)⁻¹) (fun _ => comp_frame_inv_mem)
      (Y.rational w))
    (fun z w => Y.sign_rep (frame z) w)
    (fun s z w => by
      have e := congrArg (fun h => Y.rep h w) (mul_frame (strongIncl _ n (ℓ + 1) s) z)
      simp only [map_mul] at e
      exact e.symm)
    (fun (w : Y.carrier) => by
      refine (congrArg (fun M => fun T z => frameEquiv Y.rep z (M T z))
        (total_inflateObj_const hF (restrictObj Y hF) w)).trans
          ((frameEquiv_extendForm Y.rep _ _).trans
            ((extendForm_totalOp_restrict (X := Y) (BorelSpace.const_mem_cochains w)).trans
              (congrArg Y.total ?_)))
      rw [← frameEquiv_extendForm Y.rep (restrictRep Y.rep), extendForm_single_const]
      rfl)

instance : (slicePullbackHomotopy hF).Full where
  map_surjective {X Y} f := by
    obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective
      (X := (slicePullback hF).obj X.as) (Y := (slicePullback hF).obj Y.as) f
    obtain ⟨f₀, rfl⟩ := (slicePullback hF).map_surjective g
    exact ⟨(CategoryTheory.Quotient.functor _).map f₀, rfl⟩

instance : (slicePullbackHomotopy hF).Faithful where
  map_injective {X Y} f g h := by
    obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective
      (X := X.as) (Y := Y.as) f
    obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective
      (X := X.as) (Y := Y.as) g
    exact CategoryTheory.Quotient.sound _ (homotopic_of_slicePullback hF
      ((CategoryTheory.Quotient.functor_map_eq_iff _ _ _).1 h))

instance : (slicePullbackHomotopy hF).EssSurj where
  mem_essImage Y := ⟨(CategoryTheory.Quotient.functor _).obj (restrictObj Y.as hF),
    ⟨(CategoryTheory.Quotient.functor _).mapIso (slicePullbackRestrictIso hF Y.as)⟩⟩

/-- **The pullback along the projection to the slice is an equivalence of the homotopy
categories.** -/
instance isEquivalence_slicePullbackHomotopy : (slicePullbackHomotopy hF).IsEquivalence where

end FurtherTheory.GSlice
