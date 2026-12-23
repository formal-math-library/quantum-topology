/-
The automorphism of a fundamental group attached to a homeomorphism and a path.
-/
import Canon.Geometry.Manifold.GeometricStructure.Basic
import Canon.Lemmas.FundamentalGroup.OuterAut
import Canon.Lemmas.Topology.CircleClass

/-!
# Homeomorphisms acting on a fundamental group through a path

For a homeomorphism `f` and a path from `f x` to `x`, `Homeomorph.mulAutFundamentalGroup` is the
induced automorphism at `x`.  A change of path multiplies it by a conjugation, it is multiplicative
for the composite paths, and along a homotopy it is carried by the track of the base point.
-/

namespace Homeomorph

variable {M : Type*} [TopologicalSpace M] {x : M}

/-- The automorphism sends the class of a loop `a` to that of `γ⁻¹ · (f ∘ a) · γ`. -/
theorem mulAutFundamentalGroup_concatMk (f : M ≃ₜ M) (γ : Path (f x) x) (a : Path x x) :
    f.mulAutFundamentalGroup γ (FundamentalGroup.Concat.mk a) =
      FundamentalGroup.Concat.mk (γ.symm.trans ((a.map f.continuous).trans γ)) := by
  change MulOpposite.op (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
    ((FundamentalGroupoid.map (f : C(M, M))).map
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a)))) = _
  unfold FundamentalGroup.fundamentalGroupMulEquivOfPath
  rfl

/-- Loops of one homotopy class are one element. -/
theorem concatMk_eq_concatMk {a b : Path x x}
    (h : Path.Homotopic.Quotient.mk a = Path.Homotopic.Quotient.mk b) :
    FundamentalGroup.Concat.mk a = FundamentalGroup.Concat.mk b := by
  rw [FundamentalGroup.Concat.mk, h]
  rfl

/-- Two paths give automorphisms that differ by a conjugation. -/
theorem mulAutFundamentalGroup_change_path (f : M ≃ₜ M) (γ γ' : Path (f x) x) :
    f.mulAutFundamentalGroup γ =
      MulAut.conj (FundamentalGroup.Concat.mk (γ.symm.trans γ')) * f.mulAutFundamentalGroup γ' := by
  refine MulEquiv.ext fun y => ?_
  obtain ⟨a, ha⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath y.unop)
  obtain rfl : FundamentalGroup.Concat.mk a = y := by rw [FundamentalGroup.Concat.mk, ha]; rfl
  rw [MulAut.mul_apply, MulAut.conj_apply, mulAutFundamentalGroup_concatMk,
    mulAutFundamentalGroup_concatMk, FundamentalGroup.Concat.inv_mk,
    FundamentalGroup.Concat.mk_mul_mk, FundamentalGroup.Concat.mk_mul_mk]
  refine concatMk_eq_concatMk ?_
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans_eq,
    Path.Homotopic.Quotient.symm_symm_eq, Path.Homotopic.Quotient.trans_symm_trans]

/-- A composite acts, along the composite path, as the composite of the automorphisms. -/
theorem mulAutFundamentalGroup_comp (f g : M ≃ₜ M) (γ : Path (f x) x) (δ : Path (g x) x) :
    (f * g).mulAutFundamentalGroup ((δ.map f.continuous).trans γ) =
      f.mulAutFundamentalGroup γ * g.mulAutFundamentalGroup δ := by
  refine MulEquiv.ext fun y => ?_
  obtain ⟨a, ha⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath y.unop)
  obtain rfl : FundamentalGroup.Concat.mk a = y := by rw [FundamentalGroup.Concat.mk, ha]; rfl
  rw [MulAut.mul_apply, mulAutFundamentalGroup_concatMk g, mulAutFundamentalGroup_concatMk f]
  refine (mulAutFundamentalGroup_concatMk (f * g) ((δ.map f.continuous).trans γ) a).trans
    (concatMk_eq_concatMk ?_)
  change Path.Homotopic.Quotient.mk (((δ.map f.continuous).trans γ).symm.trans
    (((a.map g.continuous).map f.continuous).trans ((δ.map f.continuous).trans γ))) = _
  simp only [Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans_eq]

/-- Homotopic homeomorphisms act alike, along the track of the base point. -/
theorem mulAutFundamentalGroup_of_homotopy {f g : M ≃ₜ M}
    (H : ContinuousMap.Homotopy (f : C(M, M)) (g : C(M, M))) (δ : Path (g x) x) :
    f.mulAutFundamentalGroup ((H.evalAt x).trans δ) = g.mulAutFundamentalGroup δ := by
  refine MulEquiv.ext fun y => MulOpposite.unop_injective ?_
  change FundamentalGroup.fundamentalGroupMulEquivOfPath ((H.evalAt x).trans δ) _ =
    FundamentalGroup.fundamentalGroupMulEquivOfPath δ (FundamentalGroup.map (g : C(M, M)) x y.unop)
  rw [FundamentalGroup.map_eq_mulEquivOfPath_of_homotopy H x]
  exact FundamentalGroup.fundamentalGroupMulEquivOfPath_trans _ _ _

end Homeomorph
