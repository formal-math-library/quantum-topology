import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.AbsorbedFermion
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.CellsOver
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.CellTwists

/-!
# Values of the cells of the fermion

In the delooping over a fermion, the fermion has cells at every object over an endomorphism of a
half-braided object. Their values and their twists are signs. A homomorphism of data takes these
cells to such cells.

## Main results

* `FurtherProofs.EmergentFermions.FermionDelooping.value_loopCell`,
  `FurtherProofs.EmergentFermions.FermionDelooping.twists_loopCell`
* `FurtherProofs.EmergentFermions.FermionDatum.Hom.cellAtOver_loopCell`
-/

universe w v u

open CategoryTheory MonoidalCategory Limits HigherFusion StatementNotions
open StatementNotions.Supercocycle StatementNotions.Supersimplex

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]

/-- An endomorphism is its twist past the unit. -/
theorem twists_unit {X : M} (s : X ⟶ X) :
    Twists ((ρ_ X).hom ▷ 𝟙_ M ≫ (ρ_ X).hom ≫ s ≫ (λ_ X).inv ≫ (λ_ (𝟙_ M ⊗ X)).inv) s := by
  refine twists_iff.2 ?_
  rw [braiding_tensorUnit_right]
  monoidal

variable [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M} {P : LineCrossing F}

open StepDelooping

namespace FermionDelooping

variable {K : Type w} [Group K] {c : CentralInvolution K} {x : AssociatorCochain c} {u : K}
  (hu : x.IsTrivialAt u) (b : K → ZMod 2)

noncomputable instance (A : FermionDelooping F c) : IsLine (loop F A) := ⟨1, Iso.refl _⟩

@[simp] theorem charge_loop (A : FermionDelooping F c) : IsLine.charge (loop F A) = 1 := rfl

/-- The value of a cell of the fermion is its sign. -/
theorem value_loopCell (k : FermionDelooping F c) :
    Value (loopCell P hu b k).hom (sign (b k.elt)) := by
  let p : F.line 1 ≅ F.line 1 := Iso.refl _
  have h := ((FermionLines.HasValue.rightUnitor p).whiskerRight F.unit).comp
    ((FermionLines.HasValue.rightUnitor p).comp (((FermionLines.HasValue.id p).smul
      (root (2 * (2 * lift (b k.elt))) : ℂˣ)).comp ((FermionLines.HasValue.inv (f := λ_ (F.line 1))
        (FermionLines.HasValue.leftUnitor p) (one_mul 1)).comp
          (FermionLines.HasValue.inv (f := λ_ (𝟙_ M ⊗ F.line 1))
            (FermionLines.HasValue.leftUnitor (F.prodIso F.unit p)) (one_mul 1)))))
  rw [sign_eq_root]
  simp only [one_mul, mul_one] at h
  exact h

/-- The twist of a cell of the fermion is its sign. -/
theorem twists_loopCell (k : FermionDelooping F c) :
    Twists (mor (loopCell P hu b k).hom) (sign (b k.elt) • 𝟙 (F.line 1)) := by
  rw [sign_eq_root]
  exact twists_unit _

end FermionDelooping

open FermionDelooping

namespace FermionDatum.Hom

variable [TensorCat.IsFusion ℂ M] (hF : F.IsIsing) {d d' : FermionDatum} (E : d.Hom d')
  {u : d.group} {u' : d'.group} {e : (⟨u'⟩ : FermionDelooping F d'.involution) ⟶
    (E.homData P).obj ⟨u⟩} (he : Bicategory.IsEquivalence e)
include hF he

/-- The fermion lies over the fermion along a homomorphism of data. -/
theorem nonempty_over_loop : Nonempty (loop F ⟨u'⟩ ≫ e ≅ e ≫ (E.homData P).map (loop F ⟨u⟩)) := by
  obtain ⟨_⟩ := nonempty_isLine hF d'.ne_one he
  exact ⟨lineIso (add_comm _ _) 1⟩

/-- **A homomorphism of data takes the cells of the fermion to cells of the fermion.** The signs of
these cells differ by the twist of the homomorphism. -/
theorem cellAtOver_loopCell {hu : d.cochain.IsTrivialAt u} {hu' : d'.cochain.IsTrivialAt u'}
    (sq : BraidSquares (E.homData P) e (strictCells P hu).app (strictCells P hu').app)
    (n : loop F ⟨u'⟩ ≫ e ≅ e ≫ (E.homData P).map (loop F ⟨u⟩)) {b : d.group → ZMod 2}
    {b' : d'.group → ZMod 2} {k : FermionDelooping F d.involution}
    (hb : b' (E.map k.elt) = b k.elt + E.cochain.twist k.elt) :
    CellAtOver sq sq n (𝟙 _) (loopCell P hu' b' ((E.homData P).obj k)) (loopCell P hu b k) := by
  obtain ⟨_⟩ := nonempty_isLine hF d'.ne_one he
  have := TensorCat.IsFusion.simple_unit ℂ M
  have h₀ : ¬ IsZero (𝟙_ M) := Simple.not_isZero _
  obtain ⟨-, z, hz⟩ := Value.exists_units n
  obtain ⟨-, y, hy⟩ := Value.exists_units (sq (𝟙 ((E.homData P).obj k)))
  refine (Value.eq_iff h₀ (((value_loopCell hu' b' _).whiskerRight _).comp (E.value_compOver P hy
    (E.value_tensorSquare P h₀ (E.value_idOver P _) hz))) ((E.value_compOver P
      (E.value_tensorSquare P h₀ hz (E.value_idOver P _)) hy).comp
        ((E.value_map₂ P (value_loopCell hu b k)).whiskerLeft _))).2 ?_
  have h := E.charge_eq_of_braidSquares sq k.elt
  have h' := sign_mul_self (E.cochain.twist k.elt)
  simp only [hb, h, charge_loop, charge_id, elt_obj, sign_add, mul_zero, zero_mul, mul_one,
    one_mul, add_zero, zero_add]
  linear_combination (sign (b k.elt) * y * sign (E.cochain.charge k.elt u) * z : ℂ) * h'

end FermionDatum.Hom

end FurtherProofs.EmergentFermions
