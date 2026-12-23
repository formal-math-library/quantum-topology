import Canon.Lemmas.HigherFusion.FusionTwo.Module.PrismCancel
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.CommutingRetract
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.TransparentPair

/-!
# Points that commute with the Müger centre

Let `c` be an object with a half-braiding in a fusion 2-category, and `q` a point of `c` with right
adjoint `m`. The half-braiding makes `q ≫ m` an object half-braided with the endomorphisms of the
unit. An endomorphism that commutes with `q` passes `q ≫ m` by the braiding. So if `q` commutes with
the Müger centre, then it has, after an endomorphism of the unit, a summand that commutes with all
endomorphisms of the unit.

## Main results

* `FurtherProofs.EmergentFermions.exists_commuting_retract_of_transparent`
-/

universe w₀ w v u

open CategoryTheory Bicategory Limits HigherFusion TensorCat

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} {c : M}

/-- An endomorphism of the unit that commutes with a point passes the point followed by its adjoint
by the braiding. -/
theorem loopSquares_eq_endSwap
    (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit)
    {N : ObjectProperty (EndMonoidal MC.tensorUnit.unit)}
    (u : TwoHalfBraiding MC MC.tensorUnit.unit) (h : TwoHalfBraiding MC c)
    {q : MC.tensorUnit.unit ⟶ c} {m : c ⟶ MC.tensorUnit.unit}
    (hq : CommutesWith N u.squares h.squares q)
    {σ : ∀ p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit, p ≫ q ≫ m ≅ (q ≫ m) ≫ p}
    {e : (u.app MC.tensorUnit.unit ≫ MC.tensorUnit.rApp MC.tensorUnit.unit) ≫ q ≫ m ≅
      ((MC.tensorHom q (𝟙 _) ≫ h.app MC.tensorUnit.unit) ≫ MC.tensorHom (𝟙 _) m) ≫
        MC.tensorUnit.rApp MC.tensorUnit.unit}
    (he : ∀ p, SquareComm
      (pasteNat (pasteNat (u.squares p) (UnitBraiding.rightSquare MC.tensorUnit p)) (σ p))
      (pasteNat (pasteNat (pasteNat (MC.tensorInterchange q p).symm (h.squares p))
        (MC.tensorInterchange p m)) (UnitBraiding.rightSquare MC.tensorUnit p)) e.hom e.hom)
    {p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit} (hp : N p) :
    σ p = MC.tensorUnit.endSwap θ p (q ≫ m) := by
  let U := MC.tensorUnit
  let I := U.unit
  obtain ⟨γ, hγ⟩ := hq
  have hγ' : SquareComm (pasteNat (MC.tensorInterchange q p).symm (h.squares p))
    (pasteNat (u.squares p) (MC.tensorInterchange p q)) γ.hom γ.hom := hγ p hp
  let e' : ((MC.tensorHom q (𝟙 _) ≫ h.app I) ≫ MC.tensorHom (𝟙 _) m) ≫ U.rApp I ≅
      (u.app I ≫ U.rApp I) ≫ q ≫ m :=
    whiskerRightIso (whiskerRightIso γ _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (leftComp I q m).symm) (U.rApp I) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (UnitBraiding.leftSquare U θ (q ≫ m)) ≪≫ (α_ _ _ _).symm
  have he' : SquareComm
      (pasteNat (pasteNat (pasteNat (MC.tensorInterchange q p).symm (h.squares p))
        (MC.tensorInterchange p m)) (UnitBraiding.rightSquare U p))
      (pasteNat (pasteNat (u.squares p) (UnitBraiding.rightSquare U p))
        (U.endSwap θ p (q ≫ m))) e'.hom e'.hom :=
    (((hγ'.whiskerRight _).comp ((SquareComm.associator_hom _ _ _).comp
      ((leftComp_inv_interchange p q m).whiskerLeft _))).whiskerRight _).comp <|
        (SquareComm.associator_hom _ _ _).comp <|
          ((squareComm_leftSquare U θ p).whiskerLeft _).comp (SquareComm.associator_inv _ _ _)
  have hl : IsEquivalence (u.app I ≫ U.rApp I) := by
    obtain ⟨E, hE⟩ := u.isEquivalence I
    exact (show IsEquivalence (u.braid.app I) from hE ▸ ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩).comp
      (HigherFusion.isEquivalence_app U.rightUnitor I).1
  obtain ⟨r, ⟨η⟩, ⟨ε⟩⟩ := id hl
  let ω : q ≫ m ≅ q ≫ m := (whiskerLeftIsoEquiv η ε _ _).symm (e ≪≫ e')
  have hω : (u.app I ≫ U.rApp I) ◁ ω.hom = e.hom ≫ e'.hom :=
    congrArg Iso.hom ((whiskerLeftIsoEquiv η ε _ _).apply_symm_apply (e ≪≫ e'))
  have h₁ : SquareComm (σ p) (U.endSwap θ p (q ≫ m)) ω.hom ω.hom :=
    .of_isEquivalence_whiskerLeft hl _ (hω ▸ (he p).comp he')
  have h₂ : p ◁ ω.hom ≫ (U.endSwap θ p (q ≫ m)).hom = (U.endSwap θ p (q ≫ m)).hom ≫ ω.hom ▷ p :=
    (UnitBraiding.endSwapBraided U θ).braiding_naturality_right p ω.hom
  exact Iso.ext ((cancel_mono (ω.hom ▷ p)).1 (h₁.symm.trans h₂))

variable {k : Type w₀} [Field k] [IsAlgClosed k] [CharZero k] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] [IsFusion k (EndMonoidal MC.tensorUnit.unit)]

/-- **Every point of a half-braided object that commutes with the Müger centre** has, after an
endomorphism of the unit, a summand that commutes with all endomorphisms of the unit. -/
theorem exists_commuting_retract_of_transparent (hC : IsFusionTwoCategory k MC)
    (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit)
    (u : TwoHalfBraiding MC MC.tensorUnit.unit) {c : M} (h : TwoHalfBraiding MC c)
    {q : MC.tensorUnit.unit ⟶ c} (hq : ¬ IsZero q)
    (hq' : letI := UnitBraiding.endSwapBraided MC.tensorUnit θ
      CommutesWith (mugerCenter (EndMonoidal MC.tensorUnit.unit)) u.squares h.squares q) :
    ∃ (a : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) (q₀ : MC.tensorUnit.unit ⟶ c),
      ¬ IsZero q₀ ∧ Nonempty (Retract q₀ (a ≫ q)) ∧ CommutesWith ⊤ u.squares h.squares q₀ := by
  let _ := hC.isLinear.toLocallyLinear
  have hS := hC.isFiniteSemisimpleTwoCategory
  obtain ⟨m, ⟨adj⟩⟩ := (hS.hasAdjoints q).1
  obtain ⟨σ, h₁, h₂, e, he⟩ := exists_loopSquares θ u h q m
  let _ := UnitBraiding.endSwapBraided MC.tensorUnit θ
  obtain ⟨a, b, κ, hκ₀, hκ⟩ := exists_pair_of_transparent (k := k)
    (A := (q ≫ m : EndMonoidal MC.tensorUnit.unit)) σ h₁ h₂
    (fun p hp => congrArg Iso.hom (loopSquares_eq_endSwap θ u h hq' he hp))
    fun hz => unit_ne_zero (k := k) adj hq (hz.eq_of_tgt _ _)
  obtain ⟨a', ⟨adj'⟩⟩ := (hS.hasAdjoints a).2
  obtain ⟨K, hK, hK'⟩ := exists_passingMorphism (N := ⊤) hC.isLinear θ u h adj he adj' hκ₀
    fun p _ => by
      simp only [SquareComm, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom, Category.assoc]
      exact hκ p
  exact ⟨b, exists_retract_of_passingMorphism hC u h hK hK'⟩

end FurtherProofs.EmergentFermions
