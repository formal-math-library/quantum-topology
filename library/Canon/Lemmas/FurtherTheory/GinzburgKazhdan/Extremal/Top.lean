/-
The extremal form of an irreducible representation is a top component.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Extremal.Constant
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Extremal.Denominator
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Extremal.Line

/-!
# The extremal form as a top component

Let `V` be the irreducible representation with highest weight `i`.  The extremal form on its lattice
over the Kostant slice is the top component at `i` of a form with values in the functions on the
slice.  Indeed the contravariant form of `V` gives a perfect balanced form on the lattice.  The
coefficient of its top component divides the denominator, a homogeneous function, and the quotient
has the same degree on a line.  So the coefficient is a constant.

## Main results

* `FurtherTheory.GinzburgKazhdan.exists_hasTop_extremalForm`: the form.
-/

noncomputable section

open CategoryTheory ComplexAlgebraicGroup HopfAlgebra LieAlgebra Module RootPairing RootPairing.Base
  SatakeCategory TensorProduct

namespace FurtherTheory.GinzburgKazhdan

open KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : ComplexAlgebraicGroup} [IsSemisimple ℂ G.LieAlg]
  [ConnectedSpace (PrimeSpectrum G.functions)] {X : Type} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {φ : G.functions →ₐc[ℂ] AddMonoidAlgebra ℂ X} {ι Y : Type*} [AddCommGroup Y]
  [Finite ι] {R : RootDatum ι X Y} [R.IsReduced] {F : RootDecomposition φ R} {b : R.Base}
  {y : PointDerivation ℂ (AddMonoidAlgebra ℂ X)} {e f : G.LieAlg} (hF : IsPrincipalFrame F b y e)
  (hehf : IsPrincipalSl2Triple e (PointDerivation.map φ y) f)
  (hS : HasAbelianCentralisers (kostantSlice hehf)) {V : FDComod ℂ G.functions}
  [Fintype (torusWeylGroup φ)] {c : X}
  {S : WeightSystem (SliceRing (kostantSlice hehf)) (CartanRing hehf φ)
    (CentraliserAlgebra (kostantSlice hehf)) (torusWeylGroup φ) (DominantCoset b c)}

/-- **The extremal form is a top component.** -/
theorem exists_hasTop_extremalForm
    (hchar : ∀ i, S.char i = character hehf φ (weightVector F i.1))
    (hdenom : ∀ i, S.denom i = ∏ᶠ a,
      CartanRing.linear hehf φ (characterDifferential (R.root a)) ^ (R.coroot' a i.1).toNat)
    {m : X} {x : V} {ψ : V →ₗ[ℂ] ℂ} (hψ : IsLowestForm φ y m x ψ) {i : DominantCoset b c}
    {w : torusWeylGroup φ} (hw : w • weightVector F m = weightVector F i.1) [Simple V]
    {T : TriangularFrame φ b} {v : V} (hv : (T.weightRep V).IsSingular i.1 v) (hv0 : v ≠ 0) :
    ∃ z : Lattice hS V →ₗ[SliceRing (kostantSlice hehf)] SliceRing (kostantSlice hehf),
      S.HasTop i (extendForm (CartanRing hehf φ) z) (conjForm w (extremalForm hF hehf hS ψ)) := by
  have := Fintype.ofFinite ι
  let p := conjForm w (extremalForm hF hehf hS ψ)
  have hp : S.IsTopForm i p := isTopForm_conjForm_extremalForm hF hehf hS hchar hψ hw
  have hp1 : p (Lattice.const hS V x) = 1 := conjForm_extremalForm_const hF hehf hS hψ
  -- the contravariant form and its top component
  obtain ⟨θ, -, hθh, -, hθ, -, hθS⟩ := exists_groupInvolution hehf
  obtain ⟨c, hc⟩ := exists_contravariantForm T hθ V
  obtain ⟨C, hC, -⟩ := Lattice.exists_balancedForm hS V c fun s hs y hy u v ↦ by
    rw [hc, lie_eq_neg_of_mem_kostantSlice hehf hθ hθS hs hy, map_neg, LinearMap.neg_apply,
      map_neg, neg_neg]
  obtain ⟨a, ha⟩ := WeightSystem.exists_hasTop_smul_tensorForm hp hp1 C
    (fun z ↦ mem_weightForms_of_isSingular hF hehf hS hchar hv hv0 _)
    fun q hq ↦ ⟨_, eq_smul_conjForm_extremalForm hF hehf hS hchar hψ hw hq.1⟩
  -- dual bases
  let B := finBasis ℂ V
  let B₁ : Basis _ (SliceRing (kostantSlice hehf)) (Lattice hS V) := B.baseChange _
  have hB₁ (j) : B₁ j = Lattice.const hS V (B j) := B.baseChange_apply _ j
  have hB (j) (u : Lattice hS V) :
      C (Lattice.const hS V (c.symm (B.coord j)) ⊗ₜ u) = B₁.repr u j := by
    refine LinearMap.congr_fun (f := pullForm (TensorProduct.mk _ _ _ (Lattice.const hS V
      (c.symm (B.coord j)))) C) (g := B₁.coord j) (B₁.ext fun k ↦ ext_sliceEval fun s ↦ ?_) u
    have h (v : V) : valueAt s (Lattice.const hS V v) = v := Lattice.value_const hS V s v
    rw [pullForm_apply, TensorProduct.mk_apply, hB₁, hC, h, h, c.apply_symm_apply, ← hB₁,
      B₁.coord_apply, B.coord_apply, B₁.repr_self, B.repr_self, Finsupp.single_apply,
      Finsupp.single_apply, apply_ite (sliceEval s), map_one, map_zero]
  let g := ∑ j, p (B₁ j) * p (Lattice.const hS V (c.symm (B.coord j)))
  have hdiv : a * g = S.denom i := WeightSystem.mul_sum_eq_denom hp hp1 ha B₁ hB
  -- the quotient on the line through the neutral element
  let q (t : ℂ) : Dual ℂ V := ψ ∘ₗ pointAct V (torusFamily hF hehf (t • y))
  have hg (t : ℂ) : CartanRing.eval (t • w • y) g = q t (c.symm (q t)) := by
    have h (v : V) : CartanRing.eval (t • w • y) (p (Lattice.const hS V v)) = q t v := by
      rw [smul_comm, conjForm_apply, CartanRing.eval_smul, inv_smul_smul, eval_extremalForm,
        Lattice.value_const]
      rfl
    have h1 := congrArg (fun l ↦ q t (c.symm l)) (B.sum_dual_apply_smul_coord (q t))
    simp only [map_sum, map_smul, smul_eq_mul] at h1
    simp only [g, map_sum, map_mul, hB₁, h, h1]
  have hcy (u v) : c (V.lieAction (PointDerivation.map φ y) u) v =
      -c u (V.lieAction (PointDerivation.map φ y) v) := by rw [hc, hθh]
  have hm : -WeightRep.height b m = ∑ a, ((R.coroot' a i.1).toNat : ℤ) :=
    (height_eq_neg_height hF hcy (hψ.isSingular_opposite hF T)
      (fun h ↦ by simpa [h] using hψ.apply_eq_one) hv hv0).symm.trans (height_eq_sum_toNat i)
  obtain ⟨r, hr, hra⟩ := FunctionRing.exists_eq_algebraMap (K := ℂ) hdiv
    (eval_smul_denom hehf hdenom) (eval_denom_ne_zero hF hehf hdenom w) fun t ht ↦ by
      have h := apply_symm_apply_pointAct_smul hF hehf hψ T hcy (q := q) (fun _ ↦ rfl) ht
      rw [hm, ← hg, ← hg, one_smul, ← Nat.cast_sum, zpow_natCast] at h
      exact h
  replace hra : a = algebraMap ℂ (CartanRing hehf φ) r := hra
  exact WeightSystem.exists_hasTop_of_mul_eq_one hp hp1 ha
    (r := algebraMap ℂ (SliceRing (kostantSlice hehf)) r⁻¹) (by
      rw [hra, ← IsScalarTower.algebraMap_apply, ← map_mul, inv_mul_cancel₀ hr, map_one])

end FurtherTheory.GinzburgKazhdan
