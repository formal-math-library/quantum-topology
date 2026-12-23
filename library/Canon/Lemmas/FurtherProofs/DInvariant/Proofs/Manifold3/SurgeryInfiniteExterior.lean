import Canon.Lemmas.Knot.MeridianHomology
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.RelativeRestriction
import Canon.Lemmas.SingularCohomology.Connecting

/-!
# The complement of a knot in a rational homology sphere

The angle about the knot is a class of degree one of the punctured tube.  As the manifold has no
rational classes of degree two, it is the sum of classes of the complement and of the tube, and
the latter vanish on the meridian: so some rational class of the complement is not zero there.

## Main results

* `FurtherProofs.DInvariant.Knot.Tube.infinite_abelianization_compl_range`: the abelianised group
  is infinite. -/

open scoped Manifold ContDiff

open Set Topology AlgebraicTopology

noncomputable section

namespace FurtherProofs.DInvariant.Knot.Tube

open _root_.Knot _root_.Knot.Tube

open FurtherProofs.DInvariant

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {n : ℕ} {L : Link (𝓡 3) Y n}

/-- **The complement of a knot in a rational homology sphere has infinite first homology.** -/
theorem infinite_abelianization_compl_range (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (o : Manifold.Orientation (𝓡 3) Y) (T : Tube L) (i : Fin n) (b : ↥(Set.range (L i))ᶜ) :
    Infinite (Abelianization (FundamentalGroup ↥(Set.range (L i))ᶜ b)) := by
  have := hY.subsingleton_singularCohomologyB_two o
  obtain ⟨-, hT2, hcpt, -, hconn, -⟩ := hY
  have := hT2
  have := hconn
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) Y
  let U : Set Y := (Set.range (L i))ᶜ
  let V : Set Y := Set.range (T i)
  have hU : IsOpen U := isOpen_compl_range L i
  have hV : IsOpen V := (T.isOpenMap i).isOpen_range
  have : PathConnectedSpace U :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_compl_range i)
  have hne : ∀ v : ↥(U ∩ V), T.discCoord i ⟨v.1, v.2.2⟩ ≠ 0 := fun v =>
    T.discCoord_ne_zero i _ v.2.1
  let ang : C(↥(U ∩ V), Circle) :=
    ⟨fun v => ⟨T.discCoord i ⟨v.1, v.2.2⟩ / ‖T.discCoord i ⟨v.1, v.2.2⟩‖,
        mem_sphere_zero_iff_norm.2 (by
          rw [norm_div, Complex.norm_real, norm_norm,
            div_self (norm_ne_zero_iff.2 (hne v))])⟩, by
      have hc : Continuous fun v : ↥(U ∩ V) => T.discCoord i ⟨v.1, v.2.2⟩ :=
        (T.continuous_discCoord i).comp (continuous_subtype_val.subtype_mk _)
      exact (hc.div (Complex.continuous_ofReal.comp hc.norm) fun v =>
        Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne v))).subtype_mk _⟩
  let j : C(Circle, ↥(U ∩ V)) :=
    ⟨fun z => ⟨T i (0, z), T.apply_mem_compl_range i 0 (Circle.coe_ne_zero z),
      mem_range_self _⟩,
      ((T.continuous i).comp
        (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  have hang : ang.comp j = ContinuousMap.id Circle := by
    refine ContinuousMap.ext fun z => Subtype.ext ?_
    show T.discCoord i (T.rangeMap i (0, (z : ℂ))) / ‖T.discCoord i (T.rangeMap i (0, (z : ℂ)))‖ = z
    rw [discCoord_rangeMap, Circle.norm_coe, Complex.ofReal_one, div_one]
  let c : singularCohomologyB ℚ Circle ℚ 1 := (singularCohomologyOneCircle ℚ ℚ).symm 1
  obtain ⟨γ, hγ⟩ := IsMayerVietorisLift.exists_left (R := ℚ) hU hV (T.compl_range_union_range i)
    (singularCohomologyB.map ℚ ℚ 1 ang c)
  obtain rfl : γ = 0 := Subsingleton.elim _ _
  obtain ⟨α, β, hαβ⟩ := hγ.exists_of_eq_zero
  let jU : C(Circle, U) := (inclusionMap Set.inter_subset_left).comp j
  let g : C(ℂ, V) := ⟨fun w => T.rangeMap i (0, w),
    ((T.continuous i).comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let incl : C(Circle, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  have : Subsingleton (singularCohomologyB ℚ ℂ ℚ 1) := subsingleton_singularCohomology_one ℚ ℂ ℚ
  have hval : singularCohomologyB.map ℚ ℚ 1 jU α = c := by
    have h := congrArg (singularCohomologyB.map ℚ ℚ 1 j) hαβ
    rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← singularCohomologyB.map_comp, ← singularCohomologyB.map_comp,
      ← singularCohomologyB.map_comp, hang, singularCohomologyB.map_id,
      show (inclusionMap Set.inter_subset_right).comp j = g.comp incl from rfl,
      singularCohomologyB.map_comp ℚ ℚ 1 g incl, LinearMap.comp_apply,
      Subsingleton.elim (singularCohomologyB.map ℚ ℚ 1 g β) 0, map_zero, add_zero] at h
    exact h
  have hone := singularCohomologyOneCircle_apply ℚ ℚ (singularCohomologyB.map ℚ ℚ 1 jU α)
  rw [hval, LinearEquiv.apply_symm_apply] at hone
  rw [← hval, singularCohomologyOneEquivHom_map, AddMonoidHom.comp_apply] at hone
  let φ := singularCohomologyOneEquivHom ℚ U ℚ (jU (Circle.exp 0)) α
  have hinf : Infinite (Abelianization (FundamentalGroup U (jU (Circle.exp 0)))) := by
    refine not_finite_iff_infinite.1 fun hfin => ?_
    let ψ : FundamentalGroup U (jU (Circle.exp 0)) →* Multiplicative ℚ :=
      MonoidHom.mk' (fun x => Multiplicative.ofAdd (φ (Additive.ofMul x))) fun x y =>
        congrArg Multiplicative.ofAdd (map_add φ _ _)
    set x := FundamentalGroup.map jU (Circle.exp 0)
      ((Circle.fundamentalGroupEquiv (Circle.exp 0)).symm (Multiplicative.ofAdd 1))
    obtain ⟨m, hm, hmx⟩ := isOfFinOrder_iff_pow_eq_one.1
      (isOfFinOrder_of_finite (Abelianization.of x))
    have h := congrArg (Abelianization.lift ψ) hmx
    rw [map_pow, Abelianization.lift_apply_of, map_one] at h
    have h' : m • φ (Additive.ofMul x) = 0 := congrArg Multiplicative.toAdd h
    rw [smul_eq_zero] at h'
    exact one_ne_zero (hone.trans (h'.resolve_left hm.ne'))
  exact ((FundamentalGroup.fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath (jU (Circle.exp 0)) b)).abelianizationCongr).toEquiv.infinite_iff.1
      hinf

end FurtherProofs.DInvariant.Knot.Tube

end
