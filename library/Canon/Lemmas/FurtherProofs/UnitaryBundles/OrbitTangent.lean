/-
Tangent vectors at a closed orbit on which the stabiliser acts trivially.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.OrbitDimension
import Canon.Lemmas.FurtherProofs.CompactFactors.Products
import Canon.Lemmas.ShortProofs.GoodLocus.FreeOrbit

/-!
# Tangent vectors of closed orbits

Let a connected linearly reductive group act on an affine scheme in characteristic zero.  At a point
with a closed orbit whose stabiliser acts trivially, the tangent vectors that kill the invariants
are the derivatives of the action.

## Main results

* `RightComodule.IsAlgebraCoaction.exists_pointDerivation_of_isClosedOrbit`.
-/

noncomputable section

open AffineGroup Coalgebra HopfAlgebra Module ShortProofs.GoodLocus TensorProduct

variable {k H B : Type*} [Field k] [CommRing H] [IsDomain H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing B] [Algebra k B] {P : RightComodule k H B}
  {hP : P.IsAlgebraCoaction}

namespace ShortProofs.GoodLocus.ActionMatrix

variable [IsAlgClosed k] {ι : Type*} [Fintype ι] (M : ActionMatrix hP ι)

/-- The coaction on the generators. -/
theorem coact_gen (j : ι) : P.coact (M.gen j) = ∑ i, M.gen i ⊗ₜ[k] M.mat i j := by
  refine TensorProduct.ext_of_forall_map (φ := fun φ : Module.Dual k B ↦ φ)
    (ψ := fun g : Points k H k ↦ g.hom.toLinearMap) (fun v w h ↦ ?_)
    (fun v w h ↦ ext_points (congrFun h)) fun φ g ↦ ?_
  · exact sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff k _).1 fun φ ↦ by
      rw [map_sub, sub_eq_zero]
      exact congrFun h φ)
  · have h1 (z : B ⊗[k] H) : LinearMap.mul' k k (TensorProduct.map φ g.hom.toLinearMap z) =
        φ (TensorProduct.rid k B (g.hom.toLinearMap.lTensor B z)) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul v w => simp [mul_comm]
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [h1, ← RightComodule.reynolds_apply, ← RightComodule.IsAlgebraCoaction.point_apply hP,
      M.point_gen]
    simp [mul_comm]

variable [CharZero k] [Algebra.FiniteType k B]

/-- The matrix of the inverse is a function on a closed orbit on which the stabiliser acts
trivially. -/
theorem antipode_mat_mem_range {x : B →ₐ[k] k} (hc : IsClosedOrbit hP x)
    (hs : HasTrivialStabilizer hP x) (i j : ι) :
    antipode k (M.mat i j) ∈ (orbitMap hP x).range := by
  classical
  let R := (orbitMap hP x).range
  let N : Matrix ι ι R := Matrix.of fun i j ↦ ⟨M.mat i j, mat_mem_range M hc hs i j⟩
  have hinv (g : Points k H k) : M.mat.map g⁻¹.hom * M.mat.map g.hom = 1 := by
    rw [← M.map_mul_points, inv_mul_cancel, M.map_one_point]
  have hmap (g : Points k H k) : (g.hom.comp R.val).mapMatrix N = M.mat.map g.hom := rfl
  have hN : IsUnit N.det := by
    by_contra h
    obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits h
    have : Algebra.FiniteType k R :=
      .of_surjective (orbitMap hP x).rangeRestrict (orbitMap hP x).rangeRestrict_surjective
    obtain ⟨f, hf⟩ := Unicity.exists_algHom_ker_eq (k := k) m
    obtain ⟨g, hg⟩ := hc (f.comp (orbitMap hP x).rangeRestrict) fun a ha ↦
      (congrArg f (Subtype.ext ha)).trans (map_zero f)
    have hfg : f = g.hom.comp R.val := AlgHom.ext fun r ↦ by
      obtain ⟨a, rfl⟩ := (orbitMap hP x).rangeRestrict_surjective r
      exact (DFunLike.congr_fun hg a).trans (apply_orbitMap hP x g a).symm
    have h1 : f N.det = 0 := RingHom.mem_ker.1 (hf.symm ▸ hmem)
    rw [hfg, AlgHom.map_det, hmap] at h1
    simpa [h1] using congrArg Matrix.det (hinv g)
  have h1 : antipode k (M.mat i j) = (N⁻¹ i j : H) := ext_points fun g ↦ by
    have h2 : (g.hom.comp R.val).mapMatrix N * (g.hom.comp R.val).mapMatrix N⁻¹ = 1 := by
      rw [← map_mul, Matrix.mul_nonsing_inv _ hN, map_one]
    exact congrArg (fun A : Matrix ι ι k ↦ A i j) (left_inv_eq_right_inv (hinv g) h2)
  exact h1 ▸ (N⁻¹ i j).2

end ShortProofs.GoodLocus.ActionMatrix

namespace RightComodule.IsAlgebraCoaction

variable {x : B →ₐ[k] k}

/-- The inverses of the coefficients of the translates of a function are functions on a closed orbit
on which the stabiliser acts trivially. -/
theorem lTensor_antipode_coact_mem [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k B]
    (hc : IsClosedOrbit hP x) (hs : HasTrivialStabilizer hP x) (b : B) :
    (antipode k).lTensor B (P.coact b) ∈
      LinearMap.range ((P.orbitForm x.toLinearMap).lTensor B) := by
  obtain ⟨d, ⟨M⟩⟩ := exists_actionMatrix hP
  let f : B →ₐ[k] B ⊗[k] H :=
    (Algebra.TensorProduct.map (AlgHom.id k B) (antipodeAlgHom k H)).comp hP.algHom
  let o : B ⊗[k] B →ₐ[k] B ⊗[k] H := Algebra.TensorProduct.map (AlgHom.id k B) (hP.orbitHom x)
  have h : Algebra.adjoin k (Set.range M.gen) ≤ o.range.comap f := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    choose a ha using fun i ↦ M.antipode_mat_mem_range hc hs i j
    refine ⟨∑ i, M.gen i ⊗ₜ a i, ?_⟩
    have h1 : f (M.gen j) = ∑ i, M.gen i ⊗ₜ antipode k (M.mat i j) :=
      (congrArg (Algebra.TensorProduct.map (AlgHom.id k B) (antipodeAlgHom k H))
        (M.coact_gen j)).trans (by rw [map_sum]; rfl)
    refine Eq.trans ?_ h1.symm
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (M.gen i ⊗ₜ[k] ·) (ha i)
  exact h (M.adjoin_gen.ge trivial)

include hP in
/-- Independent tangent vectors of an orbit are at most as many as the dimension of the group
without that of the stabiliser. -/
theorem card_add_finrank_lieStabilizer_le_of_linearIndependent [CharZero k] {ι : Type*} [Fintype ι]
    {φ : ι → B →ₗ[k] k} (hφ : LinearIndependent k φ)
    (hmul : ∀ i a b, φ i (a * b) = x a * φ i b + x b * φ i a)
    (hker : ∀ i b, P.orbitForm x.toLinearMap b = 0 → φ i b = 0) :
    Fintype.card ι + finrank k (P.lieStabilizer x.toLinearMap) ≤
      finrank k (PointDerivation k H) := by
  classical
  choose b hb using fun i ↦ LinearMap.flip_surjective_iff₁.2
    (linearIndependent_iff_injective_fintypeLinearCombination.1 hφ) (LinearMap.proj i)
  have hψ (i) : φ i ∈ LinearMap.range (P.orbitForm x.toLinearMap).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    exact (Submodule.mem_dualAnnihilator _).2 (hker i)
  choose ψ hψ using hψ
  let o := hP.orbitHom x
  let E (i) : H →ₗ[k] H :=
    TensorProduct.lid k H ∘ₗ (ψ i).rTensor H ∘ₗ comul (R := k) (A := H)
  have hE (i a) : E i (o a) = P.orbitForm (φ i) a := by
    change TensorProduct.lid k H ((ψ i).rTensor H (comul (P.orbitForm x.toLinearMap a))) = _
    rw [← rTensor_orbitForm_coact, ← LinearMap.rTensor_comp_apply, ← hψ]
    rfl
  let D (i) : Derivation k o.range H := .mk' (E i ∘ₗ o.range.val.toLinearMap) fun r s ↦ by
    obtain ⟨a, rfl⟩ := o.rangeRestrict_surjective r
    obtain ⟨c, rfl⟩ := o.rangeRestrict_surjective s
    change E i (o a * o c) = o a * E i (o c) + o c * E i (o a)
    rw [← map_mul, hE, hE, hE, orbitForm_mul hP (hmul i), mul_comm (P.orbitForm (φ i) a)]
    rfl
  refine card_add_finrank_lieStabilizer_le (b := b) ?_
  refine AlgebraicIndependent.map' (f := o.range.val) (x := fun i ↦ o.rangeRestrict (b i))
    (BundleQuotient.algebraicIndependent_of_det_ne_zero (D := D) fun h ↦ ?_) Subtype.val_injective
  have h1 : (Bialgebra.counitAlgHom k H).mapMatrix
      (Matrix.of fun i j ↦ D i (o.rangeRestrict (b j))) = 1 := by
    ext i j
    refine (congrArg (counit (R := k)) (hE i (b j))).trans ?_
    rw [counit_orbitForm]
    have := LinearMap.congr_fun (hb j) (Pi.single i 1)
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using this
  simpa [h1, h] using AlgHom.map_det (Bialgebra.counitAlgHom k H)
    (Matrix.of fun i j ↦ D i (o.rangeRestrict (b j)))

/-- **A tangent vector that kills the invariants is tangent to the orbit**, if this is closed and
the stabiliser acts trivially. -/
theorem exists_pointDerivation_of_isClosedOrbit [IsAlgClosed k] [CharZero k]
    [Algebra.FiniteType k B] {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) (hc : IsClosedOrbit hP x)
    (hs : HasTrivialStabilizer hP x) {δ : B →ₗ[k] k}
    (hδ : ∀ a b, δ (a * b) = x a * δ b + x b * δ a) (h : ∀ b ∈ P.invariants, δ b = 0) :
    ∃ ξ : PointDerivation k H, ∀ b, δ b = x (P.lieAction ξ b) := by
  let L : PointDerivation k H →ₗ[k] B →ₗ[k] k :=
    LinearMap.lcomp k k (P.orbitForm x.toLinearMap) ∘ₗ PointDerivation.toForm k H
  suffices δ ∈ LinearMap.range L by
    obtain ⟨ξ, rfl⟩ := this
    refine ⟨ξ, fun b ↦ ?_⟩
    rw [lieAction_apply, convAction_eq_reynolds]
    exact (apply_reynolds P x.toLinearMap b).symm
  by_contra hδ'
  obtain ⟨S, hS⟩ := (P.lieStabilizer x.toLinearMap).exists_isCompl
  let e := finBasis k S
  have h1 : LinearIndependent k fun i ↦ L (e i) :=
    e.linearIndependent.map' (L ∘ₗ S.subtype) ((LinearMap.ker_eq_bot').2 fun ξ hξ ↦
      Subtype.ext (Submodule.disjoint_def.1 hS.disjoint _ hξ ξ.2))
  have h2 : LinearIndependent k fun o : Option _ ↦ o.elim δ fun i ↦ L (e i) :=
    linearIndependent_option.2 ⟨h1, fun h ↦ hδ' (Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      exact ⟨_, rfl⟩) h)⟩
  have h3 := card_add_finrank_lieStabilizer_le_of_linearIndependent (hP := hP) (x := x) h2 ?_ ?_
  · have := Submodule.finrank_add_eq_of_isCompl hS
    rw [Fintype.card_option, Fintype.card_fin] at h3
    omega
  · rintro (_ | i) a b
    · exact hδ a b
    · change PointDerivation.toForm k H (e i) (hP.orbitHom x (a * b)) = _
      rw [map_mul, PointDerivation.toForm_mul, hP.orbitHom_apply, hP.orbitHom_apply,
        counit_orbitForm, counit_orbitForm, mul_comm _ (x.toLinearMap b)]
      rfl
  · rintro (_ | i) b hb
    · exact eq_zero_of_orbitForm_eq_zero hP hδ hμ h hb (lTensor_antipode_coact_mem hc hs b)
    · exact (congrArg (PointDerivation.toForm k H (e i)) hb).trans (map_zero _)

end RightComodule.IsAlgebraCoaction
