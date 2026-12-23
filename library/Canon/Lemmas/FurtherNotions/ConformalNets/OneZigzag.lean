/-
Two defects that satisfy one of the duality equations and not the other.
-/
import Canon.Lemmas.ConformalNet.Dual.IdentityDefect
import Canon.Lemmas.ConformalNet.Dual.IdentitySectorInvertible
import Canon.Lemmas.ConformalNet.FusionActions
import Canon.Lemmas.ConformalNet.LineTensor
import Canon.Lemmas.ConformalNet.TrivialNet
import Canon.Lemmas.ConformalNet.ZeroDefect
import Canon.Lemmas.FurtherNotions.ConformalNets.Coordinate
import Canon.Lemmas.FurtherNotions.ConformalNets.DualityChoices

/-!
# One of the duality equations does not give the other

The scalars on which the two-point net acts by its first coordinate are a defect to and from the
trivial net. The composite over the two-point net is the identity defect of the trivial net, so one
of the two zigzags of a duality holds. In the other one the second projection vanishes, which it
does not on the identity defect of the two-point net.

## Main results

* `FurtherNotions.ConformalNets.Coordinate.satisfiesZigzag`,
  `FurtherNotions.ConformalNets.Coordinate.satisfiesZigzag'`: the zigzag at the trivial net.
* `FurtherNotions.ConformalNets.Coordinate.not_satisfiesZigzag`,
  `FurtherNotions.ConformalNets.Coordinate.not_satisfiesZigzag'`: the one at the two-point net.
-/

open VonNeumannAlgebra ConformalNet ConformalNet.TwistedTwoPoint ConformalNet.TensorUnit
  ConformalNet.BiInterval

noncomputable section

namespace FurtherNotions.ConformalNets.Coordinate

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  nontrivial_scalarAlgebra

/-- The projection on the second coordinate. -/
def second : Plane.diag.toStarSubalgebra := 1 - ⟨Plane.first, Plane.first_mem_diag⟩

/-- Its first entry is zero. -/
theorem entryMap_second : entryMap second = 0 := by
  show algebraMap ℂ _ (Plane.entry 0 second) = 0
  rw [show Plane.entry 0 second = 0 from by
    rw [second, map_sub, map_one]
    exact (by simp [Plane.first] : 1 - Plane.mat Plane.first 0 0 = 0), map_zero]

/-- It is not zero. -/
theorem second_ne_zero : second ≠ 0 := fun h => by
  have h1 : Plane.entry 1 second = 0 := by rw [h, map_zero]
  rw [second, map_sub, map_one] at h1
  exact one_ne_zero (α := ℂ)
    ((by simp [Plane.first] : (1 : ℂ) = 1 - Plane.mat Plane.first 1 1).trans h1)

/-- A central element of the second factor is central in the tensor product. -/
theorem commute_rightFactor {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {n : N.toStarSubalgebra}
    (hn : ∀ y, Commute n y) (z : (spatialTensor M N).toStarSubalgebra) :
    Commute (rightFactor M n) z := by
  have h : rightAmp n.1 ∈ (spatialTensor M N).commutant := by
    rw [HilbertTensor.rightAmp_eq_map]
    exact map_mem_commutant_spatialTensor (one_mem _) (mem_commutant_iff.2
      fun y hy => congrArg Subtype.val (hn ⟨y, hy⟩).eq.symm)
  exact Subtype.ext (mem_commutant_iff.1 h z.1 z.2).symm

/-- **The zigzag at the two-point net** fails: the second projection vanishes on the fusion. -/
theorem not_satisfiesZigzag' :
    ¬ Net.SatisfiesZigzag' (unitLeft twoPointNet) (unitRight twoPointNet) toLine fromLine := by
  rintro ⟨P, κ, ρ, π, π', X, Y, tX, tY, F, φ, H, hκ, hρ, hass, -, hH⟩
  choose p hp using fun J => (π.bijective J).2 (rightFactor _ second)
  have hp' : ∀ J, π'.iso J (p J) = rightFactor _ second :=
    fun J => (hass J).2.2 second (p J) second (hp J) rfl
  have hmap : ∀ {I J : Interval} (f : Interval.Emb I J), P.map f (p I) = p J := fun {I J} f =>
    (π.bijective J).1 ((π.map_right f _ _ (hp I)).trans (hp J).symm)
  have hX : ∀ {J L : Interval} {I : BiInterval} (g : WhiteEmb J I) (g' : BlackEmb L I),
      X.white g second = X.black g' (p L) := fun {J L I} g g' =>
    (tX.bijective I).1 ((tX.white_right g second second (hκ J second)).trans
      (tX.black_right g' _ second (hp L)).symm)
  have hY : ∀ {J : Interval} {I : BiInterval} (g : WhiteEmb J I), Y.white g (p J) = 0 :=
    fun {J I} g => (tY.bijective I).1 ((tY.white_right g _ second (hp' J)).trans
      (((congrArg (rightFactorHom _ _).toStarAlgHom entryMap_second).trans (map_zero _)).trans
        (map_zero (tY.iso I).toStarAlgHom).symm))
  obtain ⟨H₀, K₀, -, -, G, ψ, hψ, -, hl, -⟩ := φ.realised
  let J : Interval := ⟨-1, -1 / 2, by norm_num⟩
  let L : Interval := ⟨1 / 6, 1 / 3, by norm_num⟩
  let M : Interval := ⟨1 / 6, 5 / 3, by norm_num⟩
  let g : WhiteEmb J standard := WhiteEmb.incl (by norm_num [J, standard]) (by norm_num [J])
  let g' : WhiteEmb J standard.leftPart :=
    WhiteEmb.incl (by norm_num [J, standard, leftPart]) (by norm_num [J])
  have hL : L.IsBlack := ⟨by norm_num [L], by norm_num [L]⟩
  have hM : M.IsBlack := ⟨by norm_num [M], by norm_num [M]⟩
  let l : BlackEmb L standard.leftPart := BlackEmb.incl hL.1 (by norm_num [L, standard, leftPart])
  have h1 : H₀.upper _ isUpper_leftPart (X.white g' second) =
      H₀.black _ isBlack_gluingBlack (p gluingBlack) := by
    rw [hX g' l, H₀.upper_black hL isUpper_leftPart, ← H₀.black_incl hL hM (by norm_num [L, M])
      (by norm_num [L, M]), ← H₀.black_incl isBlack_gluingBlack hM (by norm_num [gluingBlack, M])
      (by norm_num [gluingBlack, M]), hmap, hmap]
  have h2 : K₀.white _ isWhite_gluingWhite (p gluingWhite) = 0 := by
    let I : BiInterval := ⟨⟨-5 / 3, 1 / 3, by norm_num⟩, by norm_num, by norm_num, true⟩
    have hI : I.IsUpper := ⟨rfl, by norm_num [I], by norm_num [I]⟩
    rw [← K₀.upper_white isWhite_gluingWhite hI (by norm_num [I, gluingWhite]), hY, map_zero]
  have h3 : φ.left standard (X.white g' second) = 0 := by
    have hc : (p gluingInterval : (P.alg gluingInterval).space →L[ℂ] _) ∈
        (P.alg gluingInterval).alg.commutant := mem_commutant_iff.2 fun y hy =>
      congrArg Subtype.val ((π.bijective gluingInterval).1 (by
        rw [map_mul, map_mul]
        show π.iso gluingInterval ⟨y, hy⟩ * π.iso gluingInterval (p gluingInterval) =
          π.iso gluingInterval (p gluingInterval) * π.iso gluingInterval ⟨y, hy⟩
        rw [hp]
        exact (commute_rightFactor (Plane.diag_mul_comm second) _).eq.symm) :
          (⟨y, hy⟩ : (P.alg gluingInterval).alg.toStarSubalgebra) * p gluingInterval =
            p gluingInterval * ⟨y, hy⟩)
    have h0 := G.product.left_eq_zero (x := X.white g' second) (n := p gluingInterval) hc
      (h1.trans (congrArg (H₀.black _ isBlack_gluingBlack) (hmap toGluingBlack)).symm)
      ((congrArg (K₀.white _ isWhite_gluingWhite) (hmap toGluingWhite)).trans h2)
    refine hψ (Eq.trans (G.product.ext_tmul fun ξ η => ?_) (map_zero ψ).symm)
    let ξ' : G.std.boundedVectors H₀.firstBimodule :=
      ⟨_, Sector.upper_comp_mem_boundedVectors G (X.white g' second) ξ⟩
    exact (hl _ ξ ξ' η rfl).trans ((G.product.left_tmul _ ξ ξ' η rfl).symm.trans
      (congrArg (fun T : G.space →L[ℂ] G.space => T (G.product.tmul ξ η)) h0))
  have h4 : F.white g second = 0 := (φ.left_white g g' (fun _ => rfl) second).symm.trans h3
  let J' : Interval := ⟨-3 / 2, -1, by norm_num⟩
  let N : Interval := ⟨-3 / 2, -1 / 2, by norm_num⟩
  have hJ : J.IsWhite := ⟨by norm_num [J], by norm_num [J]⟩
  have hJ' : J'.IsWhite := ⟨by norm_num [J'], by norm_num [J']⟩
  have hN : N.IsWhite := ⟨by norm_num [N], by norm_num [N]⟩
  have h5 : H.white J hJ second = 0 :=
    (H.upper_white hJ isUpper_standard (by norm_num [J, standard]) second).symm.trans
      ((congrArg (H.upper _ isUpper_standard) h4).trans (map_zero _))
  have h6 : H.white J' hJ' second = 0 :=
    (H.white_incl hJ' hN (by norm_num [J', N]) (by norm_num [J', N]) second).symm.trans
      ((H.white_incl hJ hN (by norm_num [J, N]) (by norm_num [J, N]) second).trans h5)
  have h7 : (H.toBimodule.right second).unop = 0 := by
    refine Eq.trans ?_ h6
    exact H.lower_white hJ' isLower_standard_reverse (by norm_num [J', standard, reverse]) second
  obtain ⟨K, V, W, -, hW, hW'⟩ := hH
  have hsec : ∀ y : Plane.diag.toStarSubalgebra, Commute second y := Plane.diag_mul_comm second
  have h8 : (W.toBimodule.right second).unop = 0 :=
    hW.right_eq_zero (n := 0) (fun y => Commute.zero_left y)
      (congrArg MulOpposite.unop (map_zero K.toBimodule.right)) (h7.trans (map_zero _).symm)
  exact second_ne_zero (hW'.left_injective
    (((hW'.right_eq_left hsec).symm.trans h8).trans (map_zero _).symm))

/-- On the trivial net the two units agree. -/
theorem unitLeft_trivial : unitLeft Net.trivial = unitRight Net.trivial :=
  DualityWitnesses.tensorProduct_ext fun I _ => (unitRight_trivial I _).symm

/-- Exchanging the factors exchanges the two units. -/
theorem swap_unitLeft (A : Net) : (unitLeft A).swap = unitRight A :=
  DualityWitnesses.tensorProduct_ext fun _ _ => (unitLeft A).swap_iso_eq_leftFactor_iff.2 rfl

/-- Exchanging the factors exchanges the two units. -/
theorem swap_unitRight (A : Net) : (unitRight A).swap = unitLeft A := by
  rw [← swap_unitLeft, swap_swap]

/-- The two trivial factors are compatibly bracketed. -/
theorem isAssociated_units (A : Net) : Net.TensorProduct.IsAssociated (unitLeft A) (unitRight A)
    (unitRight A) (unitLeft A) := fun I => by
  refine ⟨fun x a p ha hp => ?_, fun y a p b ha hp hb => ?_, fun z p b hp hb => ?_⟩
  · rw [show p = a from injective_leftFactorHom hp]
    exact ha
  · rw [show p = a from injective_leftFactorHom hp, show b = y from injective_leftFactorHom hb]
    exact ha
  · rw [show p = b from injective_leftFactorHom (hp.trans hb.symm)]
    rfl

/-- **The zigzag at the trivial net** holds. -/
theorem satisfiesZigzag :
    Net.SatisfiesZigzag (unitLeft twoPointNet) (unitRight twoPointNet) toLine fromLine := by
  have h : BicolouredNet.TensorProduct (unitRight Net.trivial) (unitLeft twoPointNet)
      (BicolouredNet.identity Net.trivial) fromLine fromLine := by
    have h := (LineTensor.defectUnitRight fromLine).swap
    rwa [swap_unitRight, swap_unitRight, unitLeft_trivial] at h
  have h' : BicolouredNet.TensorProduct (unitRight twoPointNet) (unitLeft Net.trivial) toLine
      (BicolouredNet.identity Net.trivial) toLine := by
    rw [unitLeft_trivial]
    exact LineTensor.defectUnitRight toLine
  have hV : ZeroDefect.lineSector₀.IsVacuum :=
    ⟨ScalarBimodule.standard, LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl, fun _ _ => rfl⟩
  exact ⟨twoPointNet, unitRight _, unitLeft _, unitRight _, unitLeft _, fromLine, toLine, h, h',
    BicolouredNet.identity _, fusion, ZeroDefect.lineSector₀, fun _ _ => rfl, fun _ _ => rfl,
    isAssociated_units _, Net.isConformal_trivial.isDefect_identity,
    hV.isInvertible_congrUpper (DefectIso.refl _)⟩

/-- The same two defects with the factors exchanged: the second zigzag holds. -/
theorem satisfiesZigzag' :
    Net.SatisfiesZigzag' (unitRight twoPointNet) (unitLeft twoPointNet) toLine fromLine := by
  have h := satisfiesZigzag'_swap satisfiesZigzag
  rwa [swap_unitLeft, swap_unitRight] at h

/-- The same two defects with the factors exchanged: the first zigzag fails. -/
theorem not_satisfiesZigzag :
    ¬ Net.SatisfiesZigzag (unitRight twoPointNet) (unitLeft twoPointNet) toLine fromLine := by
  intro h
  have h' := satisfiesZigzag'_swap h
  rw [swap_unitRight, swap_unitLeft] at h'
  exact not_satisfiesZigzag' h'

end FurtherNotions.ConformalNets.Coordinate
