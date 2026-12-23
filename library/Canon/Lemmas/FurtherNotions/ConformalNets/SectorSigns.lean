/-
Signs of sectors that respect tensor products.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.CentreRank
import Canon.Lemmas.FurtherNotions.ConformalNets.ConstantFinite
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalTensor
import Canon.Lemmas.FieldTheoryResults.ConformalNets.NegatedMorphism
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorCategories.Sectors
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Signs of sectors

A sector gets the sign `-1` when the exponent of two in the dimension of the centre of its white net
is odd. These dimensions multiply under tensor products, so the signs are a symmetric monoidal
automorphism of the identity functor of sectors, and it lies over identities of defects.

## Main definitions

* `FurtherNotions.ConformalNets.signIso`: the automorphism.

## Main results

* `FurtherNotions.ConformalNets.isMonoidal_signIso`: it is monoidal.
-/

open CategoryTheory MonoidalCategory ConformalNet VonNeumannAlgebra FieldTheoryResults.ConformalNets
open VonNeumannAlgebra.HilbertTensor

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

attribute [local instance] SectorObj.monoidalCategory SectorObj.symmetricCategory

variable (T : SpatialTensor) {H H' K K' : SectorObj}

/-- The negative of a morphism of sectors tensored with another. -/
theorem map_negHom_left (f : H ⟶ H') (g : K ⟶ K') : T.map₂ (negHom f) g = negHom (T.map₂ f g) :=
  SectorObj.hom_ext ((T.upper_map₂ _ _).trans (T.upper_map₂ f g).symm)
    ((T.lower_map₂ _ _).trans (T.lower_map₂ f g).symm)
    (SectorObj.operator_ext (T.space₂ H K) fun v w => by
      rw [T.map_apply₂]
      show _ = -(T.map₂ f g).toCLM _
      rw [T.map_apply₂, ← map_neg]
      congr 1
      show tensorVector (-(f.toCLM v)) _ = _
      rw [← neg_one_smul ℂ, smul_tensorVector, neg_one_smul])

/-- A morphism of sectors tensored with the negative of another. -/
theorem map_negHom_right (f : H ⟶ H') (g : K ⟶ K') : T.map₂ f (negHom g) = negHom (T.map₂ f g) :=
  SectorObj.hom_ext ((T.upper_map₂ _ _).trans (T.upper_map₂ f g).symm)
    ((T.lower_map₂ _ _).trans (T.lower_map₂ f g).symm)
    (SectorObj.operator_ext (T.space₂ H K) fun v w => by
      rw [T.map_apply₂]
      show _ = -(T.map₂ f g).toCLM _
      rw [T.map_apply₂, ← map_neg]
      congr 1
      show tensorVector _ (-(g.toCLM w)) = _
      rw [← neg_one_smul ℂ, tensorVector_smul, neg_one_smul])

/-- The exponent of two in the dimension of the centre of a net. -/
def exponent (A : Net) : ℕ := padicValNat 2 (centreRank A)

/-- Isomorphic nets have one exponent. -/
theorem exponent_congr {A B : Net} (α : NetIso A B) : exponent A = exponent B :=
  congrArg (padicValNat 2) (finrank_center_congr
    (AlgEquiv.ofBijective (α.hom upperHalf).toStarAlgHom.toAlgHom (α.bijective upperHalf)))

/-- The exponents add up under tensor products. -/
theorem exponent_net {A B : FiniteNet} (hA : centreRank A.net ≠ 0) (hB : centreRank B.net ≠ 0) :
    exponent (T.net A B).net = exponent A.net + exponent B.net :=
  (congrArg (padicValNat 2) (centreRank_tensorProduct (T.product₀ A B) A.isConformal A.isFinite
    B.isConformal B.isFinite)).trans (padicValNat.mul hA hB)

/-- Minus one on the sectors whose white net has an odd exponent, and one on the others. -/
def signHom (H : SectorObj) : H ⟶ H := if Even (exponent H.src.net) then 𝟙 H else negHom (𝟙 H)

/-- The signs are natural. -/
theorem comp_signHom (f : H ⟶ K) : f ≫ signHom K = signHom H ≫ f := by
  have h : exponent H.src.net = exponent K.src.net := exponent_congr f.src
  rw [signHom, signHom, h]
  split_ifs
  · rw [Category.comp_id, Category.id_comp]
  · rw [comp_negHom, negHom_comp, Category.comp_id, Category.id_comp]

/-- The signs square to one. -/
theorem signHom_comp_signHom (H : SectorObj) : signHom H ≫ signHom H = 𝟙 H := by
  rw [signHom]
  split_ifs
  · exact Category.comp_id _
  · rw [comp_negHom, negHom_comp, negHom_negHom, Category.comp_id]

/-- The signs lie over identities of the upper defects. -/
theorem upper_signHom (H : SectorObj) : SectorObj.upperFunctor.map (signHom H) = 𝟙 _ := by
  rw [signHom]
  split_ifs <;> rfl

/-- The signs lie over identities of the lower defects. -/
theorem lower_signHom (H : SectorObj) : SectorObj.lowerFunctor.map (signHom H) = 𝟙 _ := by
  rw [signHom]
  split_ifs <;> rfl

/-- **The signs as an automorphism of the identity functor of sectors.** -/
def signIso : 𝟭 SectorObj ≅ 𝟭 SectorObj :=
  NatIso.ofComponents (fun H => ⟨signHom H, signHom H, signHom_comp_signHom H,
    signHom_comp_signHom H⟩) fun f => comp_signHom f

/-- A sector over a net with zero centre is zero. -/
theorem subsingleton_space (h : centreRank H.src.net = 0) :
    Subsingleton H.sector.sector.space := by
  have hJ : (⟨-3 / 2, -1, by norm_num⟩ : Interval).IsWhite := ⟨by norm_num, by norm_num⟩
  have := subsingleton_of_centreRank_eq_zero H.src.isFinite h ⟨-3 / 2, -1, by norm_num⟩
  refine subsingleton_of_forall_eq 0 fun v => ?_
  have h1 := _root_.map_one (H.sector.sector.white _ hJ)
  rw [Subsingleton.elim (1 : (H.src.net.alg _).Elements) 0, _root_.map_zero] at h1
  exact (DFunLike.congr_fun h1 v).symm

/-- The sign of a tensor product is the tensor product of the signs. -/
theorem map_signHom (H K : SectorObj) :
    T.map₂ (signHom H) (signHom K) = signHom (T.obj₂ H K) := by
  by_cases h : centreRank H.src.net = 0 ∨ centreRank K.src.net = 0
  · refine SectorObj.hom_ext ?_ ?_ (SectorObj.operator_ext (T.space₂ H K) fun v w => ?_)
    · rw [T.upper_map₂, upper_signHom, upper_signHom, upper_signHom]
      exact T.map_id₁ _ _
    · rw [T.lower_map₂, lower_signHom, lower_signHom, lower_signHom]
      exact T.map_id₁ _ _
    · have hvw : tensorVector v w = 0 := by
        rcases h with h | h
        · have := subsingleton_space h
          rw [Subsingleton.elim v ((0 : ℂ) • v), smul_tensorVector, zero_smul]
        · have := subsingleton_space h
          rw [Subsingleton.elim w ((0 : ℂ) • w), tensorVector_smul, zero_smul]
      rw [hvw, map_zero, map_zero, map_zero]
  · obtain ⟨hH, hK⟩ := not_or.1 h
    have h' : exponent (T.obj₂ H K).src.net = exponent H.src.net + exponent K.src.net :=
      exponent_net T hH hK
    simp only [signHom, h', Nat.even_add]
    by_cases h₁ : Even (exponent H.src.net) <;> by_cases h₂ : Even (exponent K.src.net) <;>
      simp only [h₁, h₂, if_true, if_false, iff_true, iff_false, not_true, map_negHom_left,
        map_negHom_right, negHom_negHom, T.map_id₂]

/-- The centre of the trivial net is a line. -/
theorem centreRank_trivial : centreRank Net.trivial = 1 :=
  have : Nontrivial (Net.trivial.alg upperHalf).Elements :=
    (nontrivial_elements_iff (Net.trivial.alg upperHalf).alg).2 (inferInstanceAs (Nontrivial ℂ))
  centreRank_eq_one isIrreducible_trivial

/-- The sign of the unit is one. -/
theorem signHom_unit : signHom SectorObj.unit = 𝟙 SectorObj.unit := by
  refine if_pos ?_
  have h : centreRank SectorObj.unit.src.net = 1 := centreRank_trivial
  rw [exponent, h, padicValNat_one_right]
  exact Even.zero

/-- The exponent of a net with two trivial summands is odd. -/
theorem not_even_exponent {A : Net} (h : A.IsDirectSum fun _ : Fin 2 => Net.trivial) :
    ¬Even (exponent A) := by
  rw [exponent, centreRank_of_isDirectSum h fun _ => isIrreducible_trivial, centreRank_trivial]
  simp

/-- **The signs are monoidal.** -/
theorem isMonoidal_signIso : NatTrans.IsMonoidal signIso.hom where
  unit := by
    show 𝟙 _ ≫ signHom SectorObj.unit = 𝟙 _
    rw [signHom_unit]
    exact Category.comp_id _
  tensor H K := by
    show 𝟙 _ ≫ signHom (SectorObj.tensor H K) = SectorObj.tensorMap (signHom H) (signHom K) ≫ 𝟙 _
    exact (Category.id_comp _).trans
      ((map_signHom spatialTensor H K).symm.trans (Category.comp_id _).symm)

end FurtherNotions.ConformalNets
