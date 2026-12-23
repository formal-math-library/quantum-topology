/-
The extremal form and the denominators on the line through the neutral element.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Eigenforms.Top
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Extremal.Multiplicity
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Extremal.Scaling

/-!
# The line through the neutral element

Let `(h, e, f)` be a principal triple with `h` in the Lie algebra of a torus.  The point of the
Kostant slice with the invariants of `t h` is `e + t² f`, and the extremal form of an irreducible
representation is there an eigenvector for a simple eigenvalue.  So its values scale like powers of
`t`.  The denominators are products of roots and do not vanish at `h`.

## Main results

* `FurtherTheory.GinzburgKazhdan.apply_symm_apply_pointAct_smul`: scaling of the extremal form.
* `FurtherTheory.GinzburgKazhdan.eval_smul_denom`: scaling of the denominators.
* `FurtherTheory.GinzburgKazhdan.eval_denom_ne_zero`: they do not vanish.
-/

noncomputable section

open CategoryTheory ComplexAlgebraicGroup HopfAlgebra LieAlgebra Module RootPairing RootPairing.Base
  SatakeCategory TensorProduct WithConv

namespace FurtherTheory.GinzburgKazhdan

open KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : ComplexAlgebraicGroup} [IsSemisimple ℂ G.LieAlg]
  [ConnectedSpace (PrimeSpectrum G.functions)] {X : Type} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {φ : G.functions →ₐc[ℂ] AddMonoidAlgebra ℂ X} {ι Y : Type*} [AddCommGroup Y]
  [Fintype ι] {R : RootDatum ι X Y} [R.IsReduced] {F : RootDecomposition φ R} {b : R.Base}
  {y : PointDerivation ℂ (AddMonoidAlgebra ℂ X)} {e f : G.LieAlg} (hF : IsPrincipalFrame F b y e)
  (hehf : IsPrincipalSl2Triple e (PointDerivation.map φ y) f)
  (hS : HasAbelianCentralisers (kostantSlice hehf)) {V : FDComod ℂ G.functions} {m : X} {x : V}
  {ψ : V →ₗ[ℂ] ℂ} (hψ : IsLowestForm φ y m x ψ)

include hF hψ

omit [IsSemisimple ℂ G.LieAlg] [ConnectedSpace (PrimeSpectrum G.functions)] [Module.Finite ℤ X]
  [Fintype ι] [R.IsReduced] in
/-- The vector of lowest weight is killed by the lowering operators. -/
theorem IsLowestForm.isSingular_opposite (T : TriangularFrame φ b) :
    (T.weightRep V).opposite.IsSingular (-m) x where
  mem := by
    change x ∈ FDComod.weightSpace φ V (- -m)
    have h := FDComod.act_weightFunctional_mem φ V m x
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hψ.weightSpace_le h)
    have h1 := apply_act_weightFunctional hψ.apply_lieAction_map x
    rw [← ha, map_smul, hψ.apply_eq_one, smul_eq_mul, mul_one] at h1
    rw [← ha, h1, one_smul] at h
    rwa [neg_neg]
  e_eq_zero i := by
    refine hψ.lieAction_eq_zero _ (weightPiece_le_lowerPart _ le_rfl ?_)
    have h := hF.root_eq i i.2
    obtain ⟨l, rfl⟩ := exists_torusVector_eq y
    rw [characterDifferential_torusVector] at h
    rw [mem_weightPiece_halfNeutral, map_torusVector, T.lie_torus_f, h]
    norm_num

/-- The extremal form at a multiple `t h` of the neutral element is an eigenvector of `e + t² f`. -/
theorem apply_pointAct_torusFamily_smul (t : ℂ) (u : V) :
    ψ (pointAct V (torusFamily hF hehf (t • y)) ((V.lieAction e + t ^ 2 • V.lieAction f) u)) =
      t * WeightRep.height b m * ψ (pointAct V (torusFamily hF hehf (t • y)) u) := by
  have he : e ∈ lowerPart (k := ℂ) (halfNeutral ℂ (-PointDerivation.map φ y)) (-1) :=
    weightPiece_le_lowerPart _ le_rfl (f_mem_weightPiece hehf.1.symm)
  rw [← map_smul, ← map_add, ← killingVector_slicePoint_smul hF hehf, pointAct_lieAction,
    adjoint_torusFamily, map_add, LinearMap.add_apply, map_add, hψ.apply_lieAction_eq_zero e he,
    zero_add, hψ.apply_lieAction_map, map_smul, smul_eq_mul, characterDifferential_eq_height hF]

/-- **Scaling of the extremal form.** -/
theorem apply_symm_apply_pointAct_smul [Simple V] (T : TriangularFrame φ b)
    {c : V ≃ₗ[ℂ] Dual ℂ V} (hc : ∀ u v, c (V.lieAction (PointDerivation.map φ y) u) v =
      -c u (V.lieAction (PointDerivation.map φ y) v)) {q : ℂ → Dual ℂ V}
    (hq : ∀ t, q t = ψ ∘ₗ pointAct V (torusFamily hF hehf (t • y))) {t : ℂ} (ht : t ≠ 0) :
    q t (c.symm (q t)) = t ^ (-WeightRep.height b m) * q 1 (c.symm (q 1)) := by
  have hx0 : x ≠ 0 := fun h ↦ by simpa [h] using hψ.apply_eq_one
  have hx := hψ.isSingular_opposite hF T
  have hxm : x ∈ FDComod.weightSpace φ V m := by
    have h : x ∈ FDComod.weightSpace φ V (- -m) := hx.mem
    rwa [neg_neg] at h
  have hqx (t) : q t x = 1 := by
    rw [hq, LinearMap.comp_apply, pointAct_torusFamily hF hehf hψ.lieAction_eq_zero,
      hψ.apply_eq_one]
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq t⁻¹ two_pos
  refine apply_symm_eq_of_eigenforms (E := V.lieAction e) (F := V.lieAction f)
    (fun v ↦ ?_) (fun v ↦ ?_) (iSup_eigenspace_lieAction_map_eq_top hF V) hc
    (lieAction_map_eq_height_smul hF hxm) ?_ (fun u ↦ ?_) (hqx 1) (r := r)
    (by rw [hr, inv_mul_cancel₀ ht]) (fun u ↦ ?_) (hqx t)
  · have h := TriangularFrame.lieAction_lie_apply V (PointDerivation.map φ y) e v
    rw [hehf.1.lie_h_e_smul ℂ, map_smul, LinearMap.smul_apply] at h
    rw [h, add_sub_cancel]
  · have h := TriangularFrame.lieAction_lie_apply V (PointDerivation.map φ y) f v
    rw [hehf.1.lie_lie_smul_f ℂ, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply] at h
    rw [sub_eq_add_neg, h, add_sub_cancel]
  · rw [← map_add]
    exact rootMultiplicity_charpoly_le_one hF hehf hx hx0
  · have h := apply_pointAct_torusFamily_smul hF hehf hψ 1 u
    rw [one_pow, one_smul ℂ (V.lieAction f), one_mul] at h
    rw [hq]
    exact h
  · rw [hq]
    exact apply_pointAct_torusFamily_smul hF hehf hψ t u

omit hF hψ

omit [Module.Free ℤ X] [Module.Finite ℤ X] [R.IsReduced] in
/-- The height of a dominant weight is the sum of its positive values at the coroots. -/
theorem height_eq_sum_toNat {c : X} (i : DominantCoset b c) :
    WeightRep.height b i.1 = ∑ a, ((R.coroot' a i.1).toNat : ℤ) := by
  classical
  have h : WeightRep.height b i.1 = ∑ a with b.flip.IsPos a, R.coroot' a i.1 := by
    rw [WeightRep.height, twoRho, map_sum]
    rfl
  rw [h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs with ha
  · exact (Int.toNat_of_nonneg (b.flip.root'_nonneg_of_isPos i.2.1 ha)).symm
  · have h1 := b.flip.root'_nonneg_of_isPos i.2.1 ((IsPos.neg_iff_not b.flip a).2 ha)
    have h2 : R.flip.root' (R.flip.reflectionPerm a a) i.1 = -R.coroot' a i.1 := by
      simp [RootPairing.root', RootPairing.coroot']
    rw [Int.toNat_of_nonpos (neg_nonneg.1 (h2 ▸ h1)), Int.natCast_zero]

variable [Fintype (torusWeylGroup φ)] {c : X}
  {S : WeightSystem (SliceRing (kostantSlice hehf)) (CartanRing hehf φ)
    (CentraliserAlgebra (kostantSlice hehf)) (torusWeylGroup φ) (DominantCoset b c)}
  (hdenom : ∀ i, S.denom i = ∏ᶠ a, CartanRing.linear hehf φ (characterDifferential (R.root a)) ^
    (R.coroot' a i.1).toNat) {i : DominantCoset b c}

include hdenom

/-- The denominators are homogeneous. -/
theorem eval_smul_denom (t : ℂ) (z : PointDerivation ℂ (AddMonoidAlgebra ℂ X)) :
    CartanRing.eval (t • z) (S.denom i) =
      t ^ (∑ a, (R.coroot' a i.1).toNat) * CartanRing.eval z (S.denom i) := by
  rw [hdenom, finprod_eq_prod_of_fintype, map_prod, map_prod, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ ↦ by
    rw [map_pow, map_pow, CartanRing.eval_linear, CartanRing.eval_linear, map_smul, smul_eq_mul,
      mul_pow]

include hF in
/-- The denominators do not vanish on the orbit of the neutral element. -/
theorem eval_denom_ne_zero (w : torusWeylGroup φ) : CartanRing.eval (w • y) (S.denom i) ≠ 0 := by
  obtain ⟨v, hv, h⟩ := exists_differentialHom_comp_eq F b w⁻¹
  obtain ⟨σ, hσ⟩ := b.flip.exists_perm_of_mem_coweightWeyl hv
  rw [hdenom, finprod_eq_prod_of_fintype, map_prod]
  refine Finset.prod_ne_zero_iff.2 fun a _ ↦ ?_
  have h1 : characterDifferential (R.root a) (w • y) = characterDifferential (R.root (σ a)) y := by
    have h2 := h (R.root a) y
    rw [inv_inv] at h2
    exact h2.trans (congrArg (fun m ↦ differentialHom ℂ X m y) (hσ a).1.symm)
  rw [map_pow, CartanRing.eval_linear, h1, hF.root_eq_height]
  exact pow_ne_zero _ (mul_ne_zero two_ne_zero (Int.cast_ne_zero.2 (b.height_ne_zero _)))

end FurtherTheory.GinzburgKazhdan
