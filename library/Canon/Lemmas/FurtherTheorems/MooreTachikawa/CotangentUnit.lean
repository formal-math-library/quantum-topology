/-
The cotangent bundle of a group acts as the identity on moment algebras.
-/
import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Correspondence
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.CotangentGraph
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Hamiltonian

/-!
# The unit law

Let a group `G` act on a moment algebra `M` by a Hamiltonian action.  On the zero locus of the
moment map of the diagonal `G` on `T*G × M` the fibre coordinate is the moment map of `M`, and an
invariant function there is determined by its restriction to the unit of `G`.  So the reduction is
`M`.

## Main results

* `FurtherTheorems.MooreTachikawa.Correspondence.IsTrivialization.isReduction`: the unit law.
-/

noncomputable section

open TensorProduct HopfAlgebra WithConv ComplexAlgebraicGroup
open LaurentPolynomial (T)

namespace FurtherTheorems.MooreTachikawa.Correspondence.IsTrivialization

variable {G : ComplexAlgebraicGroup} {C : Correspondence G G}
  {e : G.CotangentFunctions ≃ₐ[ℂ] C.carrier} {S R : Type} [Monoid S] [AddCommGroup R] [Module ℂ R]
  {ad : S →* Module.End ℂ R} {M : MomentAlgebra (adProd (adjoint G) ad)}

/-- The points of the group act on functions on the graph by the action on `M` and translation. -/
theorem toGraph_act (he : C.IsTrivialization e) {a : HamiltonianAction M.poisson G}
    (ha : ∀ g : WithConv G.Point, a.act g.ofConv = M.act (g, 1)) (g : WithConv G.Point)
    (z : C.carrier ⊗[ℂ] M.carrier) :
    toGraph e a.comoment ((C.toMoment.tensor M).act ((1, g), (g, 1)) z) =
      Algebra.TensorProduct.map (a.act g.ofConv) (rightShift g.ofConv)
        (toGraph e a.comoment z) := by
  refine DFunLike.congr_fun (cotangentProduct_algHom_ext e
    (F := (toGraph e a.comoment).comp ((C.toMoment.tensor M).act ((1, g), (g, 1))))
    (F' := (Algebra.TensorProduct.map (a.act g.ofConv) (rightShift g.ofConv)).comp
      (toGraph e a.comoment)) (fun f ↦ ?_) (fun η ↦ ?_) fun x ↦ ?_) z
  all_goals
    rw [AlgHom.comp_apply, AlgHom.comp_apply, MomentAlgebra.tensor_act,
      Algebra.TensorProduct.map_tmul, toMoment_act_right, ← ha]
  · rw [he.target_base, map_one, toGraph_base, toGraph_base, Algebra.TensorProduct.map_tmul,
      map_one]
  · rw [he.target_fibre, map_one, toGraph_fibre, toGraph_fibre, Algebra.TensorProduct.map_tmul,
      map_one, a.act_comoment_adjoint]
  · rw [map_one, toGraph_one_tmul, toGraph_one_tmul, Algebra.TensorProduct.map_tmul, map_one]

/-- The points of the group act on functions constant along the fibres in the same way. -/
theorem fromGraph_act (he : C.IsTrivialization e) {a : HamiltonianAction M.poisson G}
    (ha : ∀ g : WithConv G.Point, a.act g.ofConv = M.act (g, 1)) (g : WithConv G.Point)
    (u : M.carrier ⊗[ℂ] G.functions) :
    (C.toMoment.tensor M).act ((1, g), (g, 1)) (fromGraph e M.carrier u) =
      fromGraph e M.carrier
        (Algebra.TensorProduct.map (a.act g.ofConv) (rightShift g.ofConv) u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul x f =>
    rw [fromGraph_tmul, MomentAlgebra.tensor_act, Algebra.TensorProduct.map_tmul,
      toMoment_act_right, ← ha, he.target_base, Algebra.TensorProduct.map_tmul, fromGraph_tmul]

/-- The source translates the functions on the graph. -/
theorem toGraph_source (he : C.IsTrivialization e) (φ : G.LieAlg →ₗ[ℂ] M.carrier)
    (g : WithConv G.Point) (z : C.carrier ⊗[ℂ] M.carrier) :
    toGraph e φ ((C.toMoment.tensor M).act ((g, 1), 1) z) =
      Algebra.TensorProduct.map (AlgHom.id ℂ _) (leftShift (pointInv g.ofConv))
        (toGraph e φ z) := by
  refine DFunLike.congr_fun (cotangentProduct_algHom_ext e
    (F := (toGraph e φ).comp ((C.toMoment.tensor M).act ((g, 1), 1)))
    (F' := (Algebra.TensorProduct.map (AlgHom.id ℂ _) (leftShift (pointInv g.ofConv))).comp
      (toGraph e φ)) (fun f ↦ ?_) (fun η ↦ ?_) fun x ↦ ?_) z
  all_goals
    rw [AlgHom.comp_apply, AlgHom.comp_apply, MomentAlgebra.tensor_act,
      Algebra.TensorProduct.map_tmul, toMoment_act_left, map_one]
  · rw [he.source_base, toGraph_base, toGraph_base, Algebra.TensorProduct.map_tmul, map_one]
  · rw [he.source_fibre, toGraph_fibre, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
  · rw [show M.act ((g, 1), 1).2 = 1 from map_one M.act, AlgHom.one_apply, toGraph_one_tmul,
      Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]

/-- An operator on the product that fixes the group, scales the fibres as the moments of `M` and
acts on `M` commutes with the restriction to the unit. -/
theorem toUnit_map {φ : G.LieAlg →ₗ[ℂ] M.carrier} {F : C.carrier →ₐ[ℂ] C.carrier}
    {F' : M.carrier →ₐ[ℂ] M.carrier} {c : ℂ} (hb : ∀ f, F (e (baseFunction f)) = e (baseFunction f))
    (hf : ∀ η, F (e (fibreFunction η)) = c • e (fibreFunction η)) (hφ : ∀ η, F' (φ η) = c • φ η)
    (z : C.carrier ⊗[ℂ] M.carrier) :
    toUnit e φ (Algebra.TensorProduct.map F F' z) = F' (toUnit e φ z) := by
  refine DFunLike.congr_fun (cotangentProduct_algHom_ext e
    (F := (toUnit e φ).comp (Algebra.TensorProduct.map F F')) (F' := F'.comp (toUnit e φ))
    (fun f ↦ ?_) (fun η ↦ ?_) fun x ↦ ?_) z
  all_goals rw [AlgHom.comp_apply, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, map_one]
  · rw [hb, toUnit_base, AlgHom.commutes]
  · rw [hf, ← smul_tmul', map_smul, toUnit_fibre, hφ]
  · rw [toUnit_one_tmul, toUnit_one_tmul]

/-- A function on `X × G` that the group fixes is determined at the unit. -/
theorem evalPoint_eq {a : HamiltonianAction M.poisson G} {u : M.carrier ⊗[ℂ] G.functions}
    (hu : ∀ g : G.Point, Algebra.TensorProduct.map (a.act g) (rightShift g) u = u) (h : G.Point) :
    evalPoint _ h u = a.act (pointInv h) (evalPoint _ unitPoint u) := by
  conv_lhs => rw [← hu (pointInv h), evalPoint_map]
  refine congrArg (fun p ↦ a.act (pointInv h) (evalPoint _ p u)) (AlgHom.ext fun f ↦ ?_)
  rw [AlgHom.comp_apply, apply_rightShift, toConv_pointInv, mul_inv_cancel]
  rfl

/-- The functions that vanish on the graph, for a reduced algebra. -/
theorem toGraph_eq_zero_iff [IsReduced M.carrier] [Algebra.Smooth ℂ G.functions]
    (he : C.IsTrivialization e) {φ : G.LieAlg →ₗ[ℂ] M.carrier} (hφ : ∀ ξ, φ ξ = M.moment (ξ, 0))
    (z : C.carrier ⊗[ℂ] M.carrier) : (toGraph e φ z = 0 ↔ z ∈ (C.toMoment.tensor M).momentIdeal
      (Set.range fun ξ : G.LieAlg ↦ ((0, ξ), (ξ, 0)))) ∧ (toGraph e φ z = 0 ↔
        z ∈ ((C.toMoment.tensor M).momentIdeal
          (Set.range fun ξ : G.LieAlg ↦ ((0, ξ), (ξ, 0)))).radical) := by
  have h : (C.toMoment.tensor M).momentIdeal (Set.range fun ξ : G.LieAlg ↦ ((0, ξ), (ξ, 0))) =
      Ideal.span (Set.range fun η ↦ 1 ⊗ₜ[ℂ] φ η - e (fibreFunction η) ⊗ₜ[ℂ] 1) := by
    rw [MomentAlgebra.momentIdeal, ← Set.range_comp]
    refine congrArg (fun v ↦ Ideal.span (Set.range v)) (funext fun η ↦ ?_)
    simp [he.target_comoment, hφ, sub_eq_neg_add]
  rw [h]
  refine ⟨MooreTachikawa.toGraph_eq_zero_iff e φ z, fun h ↦ Ideal.le_radical
    ((MooreTachikawa.toGraph_eq_zero_iff e φ z).1 h), fun ⟨k, hk⟩ ↦ evalPoint_ext fun g ↦ ?_⟩
  rw [map_zero]
  refine IsReduced.eq_zero _ ⟨k, ?_⟩
  rw [← map_pow, ← map_pow, (MooreTachikawa.toGraph_eq_zero_iff e _ _).2 hk, map_zero]

/-- The reduction of the product of `T*G` and `M` by the diagonal group is `M`. -/
theorem isReduction [IsReduced M.carrier] (he : C.IsTrivialization e)
    (hM : M.IsHamiltonian (fun g : WithConv G.Point ↦ (g, 1)) fun ξ ↦ (ξ, 0))
    (hs : ∀ c ξ, M.scale c (M.moment (ξ, 0)) = c (T 2) • M.moment (ξ, 0)) :
    (C.toMoment.tensor M).IsReduction (Set.range fun g : WithConv G.Point ↦ ((1, g), (g, 1)))
      (Set.range fun ξ : G.LieAlg ↦ ((0, ξ), (ξ, 0))) M (fun s ↦ ((s.1, 1), (1, s.2)))
      fun r ↦ ((r.1, 0), (0, r.2)) := by
  have := G.finiteType
  have := smooth_of_finiteType_of_charZero ℂ G.functions
  have hd := C.isHamiltonian_target.tensor hM
  obtain ⟨a, ha, hm⟩ := hM
  let P := C.toMoment.tensor M
  let t := Set.range fun g : WithConv G.Point ↦
    (((1, g), (g, 1)) : (WithConv G.Point × WithConv G.Point) × (WithConv G.Point × S))
  let φ := a.comoment
  have hker := he.toGraph_eq_zero_iff hm
  have hlift : ∀ u, (∀ g : G.Point, Algebra.TensorProduct.map (a.act g) (rightShift g) u = u) →
      fromGraph e _ u ∈ P.fixed t := fun u hu ↦ MomentAlgebra.mem_fixed.2 (by
    rintro _ ⟨g, rfl⟩
    rw [he.fromGraph_act ha, hu])
  have hfixed : ∀ z ∈ P.fixed t, ∀ g : G.Point,
      Algebra.TensorProduct.map (a.act g) (rightShift g) (toGraph e φ z) = toGraph e φ z :=
    fun z hz g ↦ by
      rw [← he.toGraph_act ha (toConv g), MomentAlgebra.mem_fixed.1 hz _ ⟨_, rfl⟩]
  refine .of_algHom (toUnit e φ) ?_ ?_ (fun x ↦ ?_) (fun z hz ↦ ?_) (fun z hz w hw ↦ ?_)
    (fun s z hz ↦ ?_) (fun c z _ ↦ ?_) fun r ↦ ?_
  · rintro _ ⟨g, rfl⟩ s
    simp [Commute, SemiconjBy]
  · rintro _ ⟨g, rfl⟩ r
    simp
  · have hx : ∀ h, evalPoint _ h (Algebra.TensorProduct.map (AlgHom.id ℂ _)
        (antipodeAlgHom ℂ G.functions) (a.coaction.coact x)) = a.act (pointInv h) x := fun h ↦ by
      rw [evalPoint_map, AlgHom.id_apply]
      exact a.evalPoint_coact _ x
    refine ⟨_, hlift (Algebra.TensorProduct.map (AlgHom.id ℂ _) (antipodeAlgHom ℂ G.functions)
      (a.coaction.coact x)) fun g ↦ evalPoint_ext fun h ↦ ?_, ?_⟩
    · rw [evalPoint_map, hx, hx, a.act_act]
      refine congrArg (fun p ↦ a.act p x) (congrArg ofConv ?_)
      have : toConv (h.comp (rightShift g)) = toConv h * toConv g :=
        WithConv.ofConv_injective (AlgHom.ext fun f ↦ apply_rightShift g h f)
      rw [toConv_pointInv, this, mul_inv_rev, mul_inv_cancel_left]
      rfl
    · rw [toUnit_apply, toGraph_fromGraph, hx]
      exact (congrArg (fun p ↦ a.act p x) (congrArg ofConv inv_one)).trans (a.act_unitPoint x)
  · rw [← (hker z).2]
    refine ⟨fun h ↦ evalPoint_ext fun g ↦ ?_, fun h ↦ by rw [toUnit_apply, h, map_zero]⟩
    rw [evalPoint_eq (hfixed z hz), ← toUnit_apply, h, map_zero, map_zero]
  · have hzero : ∀ x ∈ P.momentIdeal (Set.range fun ξ : G.LieAlg ↦ ((0, ξ), (ξ, 0))),
        toUnit e φ x = 0 := fun x hx ↦ by rw [toUnit_apply, (hker x).1.2 hx, map_zero]
    have hI : ∀ z, z - fromGraph e _ (toGraph e φ z) ∈
        P.momentIdeal (Set.range fun ξ : G.LieAlg ↦ ((0, ξ), (ξ, 0))) := fun z ↦
      (hker _).1.1 (by rw [map_sub, toGraph_fromGraph, sub_self])
    have h₁ := hzero _ (hd.bracket_mem hz (hI w))
    have h₂ := hzero _ (hd.bracket_mem (hlift _ (hfixed w hw)) (hI z))
    rw [map_sub, map_sub, sub_eq_zero] at h₁ h₂
    rw [h₁, P.poisson.bracket_swap, map_neg, h₂, ← map_neg, ← P.poisson.bracket_swap]
    exact toUnit_bracket e φ he.bracket_base _ _
  · have hz' : P.act (1, (1, s.2)) z ∈ P.fixed t := MomentAlgebra.act_mem_fixed (by
      rintro _ ⟨g, rfl⟩
      simp [Commute, SemiconjBy]) hz
    have hs₁ : P.act ((s.1, 1), (1, s.2)) z = P.act ((s.1, 1), 1) (P.act (1, (1, s.2)) z) := by
      rw [← AlgHom.mul_apply, ← map_mul, Prod.mk_mul_mk, one_mul, mul_one]
    have hs₂ : toUnit e φ (P.act (1, (1, s.2)) z) = M.act (1, s.2) (toUnit e φ z) := by
      refine toUnit_map (c := 1) (F := C.toMoment.act 1) (fun f ↦ ?_) (fun η ↦ ?_) (fun η ↦ ?_) z
      · rw [map_one, AlgHom.one_apply]
      · rw [map_one, AlgHom.one_apply, one_smul]
      · rw [show φ η = _ from hm η, M.act_moment, one_smul]
        simp
    have hs₃ : M.act s = (a.act s.1.ofConv).comp (M.act (1, s.2)) := by
      rw [ha]
      exact (congrArg M.act (by simp)).trans (map_mul M.act (s.1, 1) (1, s.2))
    rw [hs₁, toUnit_apply, he.toGraph_source, evalPoint_map, AlgHom.id_apply,
      evalPoint_eq (hfixed _ hz'), ← toUnit_apply, hs₂, hs₃]
    refine congrArg (fun p ↦ a.act p _) (congrArg ofConv ?_)
    have : toConv (unitPoint.comp (leftShift (pointInv s.1.ofConv))) = s.1⁻¹ * 1 :=
      WithConv.ofConv_injective (AlgHom.ext fun f ↦ apply_leftShift_pointInv s.1.ofConv unitPoint f)
    show (toConv (unitPoint.comp (leftShift (pointInv s.1.ofConv))))⁻¹ = s.1
    rw [this, mul_one, inv_inv]
  · refine toUnit_map (he.scaling_base c) (he.scaling_fibre c) (fun η ↦ ?_) z
    rw [show φ η = _ from hm η, hs]
  · have h := evalPoint_toGraph e φ unitPoint (e.symm (C.source.comoment r.1))
    rw [e.apply_symm_apply, he.source_comoment, SymmetricAlgebra.lift_ι_apply, ← toUnit_apply,
      show pointInv (unitPoint (G := G)) = unitPoint from congrArg ofConv inv_one,
      show PointDerivation.adjoint (unitPoint (G := G)) r.1 = r.1 from
        PointDerivation.adjoint_one r.1, show φ r.1 = _ from hm r.1] at h
    rw [MomentAlgebra.tensor_moment, map_add, toUnit_one_tmul]
    refine (congrArg (· + _) ((congrArg (fun y ↦ toUnit e φ (y ⊗ₜ 1)) ?_).trans h)).trans ?_
    · simp
    · rw [← map_add]
      simp

end FurtherTheorems.MooreTachikawa.Correspondence.IsTrivialization
