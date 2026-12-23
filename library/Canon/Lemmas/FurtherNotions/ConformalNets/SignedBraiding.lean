/-
Signs in the braiding of sectors.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.SectorSigns
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorCategories.Sectors
import Canon.Lemmas.VonNeumann.Separability

/-!
# Signs in the braiding of sectors

As for super vector spaces, the braiding of two sectors can be given the sign `-1` when both are
odd. This is another symmetric monoidal structure on sectors with the same tensor products, and it
lies over the same braidings of defects.

## Main definitions

* `FurtherNotions.ConformalNets.signedBraiding`: the braiding with signs.
* `FurtherNotions.ConformalNets.signedSymmetry`: the symmetric monoidal structure.

## Main results

* `FurtherNotions.ConformalNets.signedBraiding_lineSector_ne`: on an odd line the braiding is not the
  identity.
-/

open CategoryTheory MonoidalCategory ConformalNet VonNeumannAlgebra FieldTheoryResults.ConformalNets
open GroupVonNeumann VonNeumannAlgebra.HilbertTensor
open FieldTheoryResults.ConformalNets.SectorObj (upperFunctor lowerFunctor)

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable (T : SpatialTensor) {H H' K K' L : SectorObj}

/-- The braiding of two sectors, with the sign `-1` when both have odd exponents. -/
def signedBraiding (H K : SectorObj) : T.obj₂ H K ⟶ T.obj₂ K H :=
  if Even (exponent H.src.net) ∨ Even (exponent K.src.net) then T.braiding₂ H K
  else negHom (T.braiding₂ H K)

/-- It lies over the braiding of the upper defects. -/
theorem upper_signedBraiding (H K : SectorObj) : upperFunctor.map (signedBraiding T H K) =
    T.braiding₁ (upperFunctor.obj H) (upperFunctor.obj K) := by
  rw [signedBraiding, ← T.upper_braiding₂]
  split_ifs <;> rfl

/-- It lies over the braiding of the lower defects. -/
theorem lower_signedBraiding (H K : SectorObj) : lowerFunctor.map (signedBraiding T H K) =
    T.braiding₁ (lowerFunctor.obj H) (lowerFunctor.obj K) := by
  rw [signedBraiding, ← T.lower_braiding₂]
  split_ifs <;> rfl

/-- The signed braiding is natural. -/
theorem signedBraiding_natural (f : H ⟶ H') (g : K ⟶ K') :
    T.map₂ f g ≫ signedBraiding T H' K' = signedBraiding T H K ≫ T.map₂ g f := by
  have h : exponent H.src.net = exponent H'.src.net := exponent_congr f.src
  have h' : exponent K.src.net = exponent K'.src.net := exponent_congr g.src
  rw [signedBraiding, signedBraiding, h, h']
  split_ifs
  · exact T.braiding_natural₂ f g
  · rw [comp_negHom, negHom_comp, T.braiding_natural₂]

/-- The signed braiding is symmetric. -/
theorem signedBraiding_signedBraiding (H K : SectorObj) :
    signedBraiding T H K ≫ signedBraiding T K H = 𝟙 (T.obj₂ H K) := by
  simp only [signedBraiding, or_comm (a := Even (exponent K.src.net))]
  split_ifs
  · exact T.braiding_braiding₂ H K
  · rw [comp_negHom, negHom_comp, negHom_negHom, T.braiding_braiding₂]

/-- The dimensions of the centres of the white nets multiply. -/
theorem centreRank_obj (H K : SectorObj) : centreRank (T.obj₂ H K).src.net =
    centreRank H.src.net * centreRank K.src.net :=
  centreRank_tensorProduct (T.product₀ H.src K.src) H.src.isConformal H.src.isFinite
    K.src.isConformal K.src.isFinite

/-- The signed braiding satisfies the hexagon. -/
theorem hexagon_signedBraiding (H K L : SectorObj) :
    T.associator₂ H K L ≫ signedBraiding T H (T.obj₂ K L) ≫ T.associator₂ K L H =
      T.map₂ (signedBraiding T H K) (𝟙 L) ≫ T.associator₂ K H L ≫
        T.map₂ (𝟙 K) (signedBraiding T H L) := by
  have hx := T.hexagon₂ H K L
  by_cases h : centreRank H.src.net * centreRank K.src.net * centreRank L.src.net = 0
  · have := subsingleton_space (H := T.obj₂ (T.obj₂ H K) L) (by
      rw [centreRank_obj, centreRank_obj, h])
    refine SectorObj.hom_ext ?_ ?_ (ContinuousLinearMap.ext fun v => ?_)
    · have := congrArg upperFunctor.map hx
      simp only [Functor.map_comp, T.upper_map₂, upper_signedBraiding, T.upper_braiding₂] at this ⊢
      exact this
    · have := congrArg lowerFunctor.map hx
      simp only [Functor.map_comp, T.lower_map₂, lower_signedBraiding, T.lower_braiding₂] at this ⊢
      exact this
    · rw [Subsingleton.elim v 0, map_zero, map_zero]
  · obtain ⟨⟨hH, hK⟩, hL⟩ : (centreRank H.src.net ≠ 0 ∧ centreRank K.src.net ≠ 0) ∧
        centreRank L.src.net ≠ 0 := by
      simpa only [mul_eq_zero, not_or, ne_eq] using h
    have h' : exponent (T.obj₂ K L).src.net = exponent K.src.net + exponent L.src.net :=
      exponent_net T hK hL
    simp only [signedBraiding, h', Nat.even_add]
    by_cases h₁ : Even (exponent H.src.net) <;> by_cases h₂ : Even (exponent K.src.net) <;>
      by_cases h₃ : Even (exponent L.src.net) <;>
      simp only [h₁, h₂, h₃, or_false, or_true, if_true, if_false, iff_true, iff_false, not_true,
        map_negHom_left, map_negHom_right, negHom_negHom, comp_negHom, negHom_comp, hx]

/-- The signed braiding as an isomorphism. -/
def signedBraidingIso (H K : SectorObj) : T.obj₂ H K ≅ T.obj₂ K H :=
  ⟨signedBraiding T H K, signedBraiding T K H, signedBraiding_signedBraiding T H K,
    signedBraiding_signedBraiding T K H⟩

/-- **Sectors with the signed braiding are a symmetric monoidal category.** -/
abbrev signedSymmetry : @SymmetricCategory SectorObj _ T.monoidalCategory₂ :=
  letI := T.monoidalCategory₂
  { braiding := signedBraidingIso T
    braiding_naturality_right := fun H _ _ g => signedBraiding_natural T (𝟙 H) g
    braiding_naturality_left := fun f L => signedBraiding_natural T f (𝟙 L)
    hexagon_forward := hexagon_signedBraiding T
    hexagon_reverse := fun H K L => by
      have h : α_ L H K ≪≫ signedBraidingIso T L (H ⊗ K) ≪≫ α_ H K L =
          whiskerRightIso (signedBraidingIso T L H) K ≪≫ α_ H L K ≪≫
            whiskerLeftIso H (signedBraidingIso T L K) := Iso.ext (hexagon_signedBraiding T L H K)
      have h' := congrArg Iso.inv h
      simp only [Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc] at h'
      exact h'
    symmetry := signedBraiding_signedBraiding T }

/-- The centre of the constant net of functions on a finite set has the dimension of the set. -/
theorem centreRank_constantNet (ι : Type) [DecidableEq ι] [Fintype ι] :
    centreRank (constantNet ι) = Fintype.card ι := by
  let e : (SubsetNet.alg ι).Elements →ₗ[ℂ] (ι → ℂ) :=
    LinearMap.pi fun k => (SubsetNet.value k).toAlgHom.toLinearMap
  have he : Function.Bijective e := by
    refine ⟨fun x y h => isCoordinates_value.ext fun k => congrFun h k, fun c => ?_⟩
    obtain ⟨x, hx⟩ := (isCoordinates_value (R := ι)).exists_eq c (∑ k, ‖c k‖) fun k =>
      Finset.single_le_sum (f := fun k => ‖c k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
    exact ⟨x, funext hx⟩
  have hc : Subalgebra.center ℂ (SubsetNet.alg ι).Elements = ⊤ :=
    top_unique fun x _ => Subalgebra.mem_center_iff.2 fun y => isCoordinates_value.comm y x
  show Module.finrank ℂ (Subalgebra.center ℂ (SubsetNet.alg ι).Elements) = _
  rw [hc, (Subalgebra.topEquiv (R := ℂ)).toLinearEquiv.finrank_eq,
    (LinearEquiv.ofBijective e he).finrank_eq, Module.finrank_fintype_fun_eq_card]

/-- The net of functions on two points. -/
def twoPoints : FiniteNet :=
  ⟨constantNet Bool, isConformal_constantNet, isFinite_constantNet Bool⟩

/-- A line on which the functions on two points act by their values at the first one. -/
def lineSector : SectorObj :=
  ⟨twoPoints, twoPoints, Defect.identity twoPoints, Defect.identity twoPoints,
    ⟨pointSector (fun _ : Unit => (constantPoint true).identity)
      (fun _ => (constantPoint true).identity) (fun _ => rfl) fun _ => rfl,
      OperatorSeparability.separableSpace_lp Unit⟩⟩

/-- Vectors of a line are tensored in either order. -/
theorem tensorVector_line (ξ η : GroupL2 Unit) : tensorVector ξ η = tensorVector η ξ := by
  have h : ∀ ξ : GroupL2 Unit, ∃ c : ℂ, ξ = c • lp.single 2 () 1 := fun ξ =>
    ⟨ξ (), lp.ext (funext fun _ => by
      rw [lp.coeFn_smul, Pi.smul_apply, lp.single_apply_self, smul_eq_mul, mul_one])⟩
  obtain ⟨a, rfl⟩ := h ξ
  obtain ⟨b, rfl⟩ := h η
  rw [smul_tensorVector, smul_tensorVector, tensorVector_smul, tensorVector_smul, smul_comm]

/-- The braiding of the line with itself is the identity. -/
theorem braiding_lineSector :
    (T.braiding₂ lineSector lineSector).toCLM = ContinuousLinearMap.id ℂ _ :=
  SectorObj.operator_ext (T.space₂ lineSector lineSector) fun ξ η =>
    (T.braiding_apply₂ ξ η).trans (congrArg _ (tensorVector_line η ξ))

/-- **With signs it is not**, for the line is odd. -/
theorem signedBraiding_lineSector_ne :
    (signedBraiding T lineSector lineSector).toCLM ≠ ContinuousLinearMap.id ℂ _ := fun hS => by
  have h : ¬Even (exponent lineSector.src.net) := by
    show ¬Even (padicValNat 2 (centreRank (constantNet Bool)))
    rw [centreRank_constantNet]
    simp
  rw [signedBraiding, if_neg (by simpa using h)] at hS
  let e : GroupL2 Unit := lp.single 2 () 1
  let v := (T.space₂ lineSector lineSector).symm (tensorVector e e)
  have hv : v = -v := (DFunLike.congr_fun hS v).symm.trans
    (congrArg Neg.neg (DFunLike.congr_fun (braiding_lineSector T) v))
  have h₀ := congrArg (T.space₂ lineSector lineSector) hv
  rw [map_neg, LinearIsometryEquiv.apply_symm_apply] at h₀
  have h₁ : tensorVector e e = 0 := (smul_eq_zero.1 ((two_smul ℂ (tensorVector e e)).trans
    (add_eq_zero_iff_eq_neg.2 h₀))).resolve_left two_ne_zero
  have hn : ‖tensorVector e e‖ = 1 := by
    rw [norm_tensorVector, lp.norm_single (by norm_num), norm_one, mul_one]
  rw [h₁, norm_zero] at hn
  exact zero_ne_one hn

end FurtherNotions.ConformalNets
