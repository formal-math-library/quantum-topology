/-
Orbits in the closure of an orbit have a smaller dimension.
-/
import Canon.Lemmas.Hopf.CartierReduced
import Canon.Lemmas.FurtherProofs.BundleQuotient.Independence
import Canon.Lemmas.FurtherProofs.BundleQuotient.Translate
import Canon.Lemmas.SatakeTheory.PinningPart2.DistributionsPoints

/-!
# Dimensions of orbits

Let a connected affine algebraic group over an algebraically closed field of characteristic zero act
on an affine scheme.  The transcendence degree of the functions on the orbit of a point is the
dimension of the group minus that of the stabiliser, so a point of the closure of the orbit whose
stabiliser is not larger lies in the orbit.

## Main definitions

* `RightComodule.lieStabilizer`: the Lie algebra of the stabiliser of a point.

## Main results

* `RightComodule.card_add_finrank_lieStabilizer_le`,
  `RightComodule.exists_algebraicIndependent_orbitForm`: the dimension of an orbit.
* `RightComodule.IsAlgebraCoaction.IsOrbitLimit.exists_translate`: a point of the closure of an
  orbit with a stabiliser of the same dimension lies in the orbit.
-/

noncomputable section

open Coalgebra HopfAlgebra Module TensorProduct WithConv

namespace RightComodule

open BundleQuotient

variable {k H B : Type*} [Field k] [CommRing H] [HopfAlgebra k H]

section LieStabilizer

variable [AddCommGroup B] [Module k B] (P : RightComodule k H B)

/-- The Lie algebra of the stabiliser of a linear form. -/
def lieStabilizer (x : B →ₗ[k] k) : Submodule k (PointDerivation k H) :=
  LinearMap.ker (LinearMap.lcomp k k (P.orbitForm x) ∘ₗ PointDerivation.toForm k H)

variable {P}

theorem mem_lieStabilizer {x : B →ₗ[k] k} {ξ : PointDerivation k H} :
    ξ ∈ P.lieStabilizer x ↔ ∀ b, x (P.lieAction ξ b) = 0 := by
  refine LinearMap.ext_iff.trans (forall_congr' fun b ↦ ?_)
  rw [lieAction_apply, convAction_eq_reynolds, apply_reynolds]
  rfl

/-- Independent functions on an orbit are at most as many as the dimension of the group without that
of the stabiliser. -/
theorem card_add_finrank_lieStabilizer_le [CharZero k] [IsDomain H] [Algebra.FiniteType k H]
    {ι : Type*} [Fintype ι] {x : B →ₗ[k] k} {b : ι → B}
    (hb : AlgebraicIndependent k fun i ↦ P.orbitForm x (b i)) :
    Fintype.card ι + finrank k (P.lieStabilizer x) ≤ finrank k (PointDerivation k H) := by
  classical
  let L := FractionRing H
  let η : WithConv (H →ₐ[k] L) := toConv (IsScalarTower.toAlgHom k H L)
  obtain ⟨η', hη', hη⟩ := SatakeTheory.exists_pointConv_inverse η
  let β : WithConv (H →ₗ[k] k) →ₗ[k] WithConv (H →ₗ[k] L) :=
    LinearMap.mulRight k (SatakeTheory.pointConv η) ∘ₗ (SatakeTheory.baseConv k H L).toLinearMap
  let T : PointDerivation k H →ₗ[k] ι → L := LinearMap.pi fun i ↦
    LinearMap.applyₗ (P.orbitForm x (b i)) ∘ₗ (WithConv.linearEquiv k _).toLinearMap ∘ₗ β ∘ₗ
      (WithConv.linearEquiv k _).symm.toLinearMap ∘ₗ PointDerivation.toForm k H
  have hT : P.lieStabilizer x ≤ LinearMap.ker T := fun ξ hξ ↦ funext fun i ↦ by
    let f : H →ₗ[k] L := Algebra.linearMap k L ∘ₗ PointDerivation.toForm k H ξ
    have hf : f ∘ₗ P.orbitForm x = 0 := by
      ext b
      exact (congrArg (algebraMap k L) (LinearMap.congr_fun hξ b)).trans (map_zero _)
    change LinearMap.mul' k L
      (TensorProduct.map f η.ofConv.toLinearMap (comul (P.orbitForm x (b i)))) = 0
    rw [← rTensor_orbitForm_coact, LinearMap.map_rTensor, hf]
    simp
  have hspan : Submodule.span L (LinearMap.range T : Set (ι → L)) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun L ι).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨D, hD⟩ := exists_derivation_apply_eq (hb.map' (f := IsScalarTower.toAlgHom k H L)
      (IsFractionRing.injective H L)) (Pi.single j (1 : L))
    let F : WithConv (H →ₗ[k] L) := toConv (D.toLinearMap ∘ₗ η.ofConv.toLinearMap)
    have hF : SatakeTheory.IsDerivationAt (SatakeTheory.pointConv η) F := fun a c ↦ by
      refine (congrArg D (map_mul η.ofConv a c)).trans ((D.leibniz _ _).trans ?_)
      rw [smul_eq_mul, smul_eq_mul, mul_comm (η.ofConv c)]
      rfl
    have hF' := hF.convMul_inv hη'
    obtain ⟨n, ξ, r, -, hr⟩ := SatakeTheory.exists_eq_sum_smul_baseConv ⊤ _ fun φ ↦
      ⟨_, trivial, hF'.toConvLieHom_toPointDerivation φ⟩
    have h1 : F = ∑ l, r l • β (toConv (PointDerivation.toForm k H (ξ l))) := by
      rw [← mul_one F, ← hη, ← mul_assoc, hr, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ smul_mul_assoc _ _ _
    have h2 : Pi.basisFun L ι j = ∑ l, r l • T (ξ l) := funext fun i ↦ by
      rw [Pi.basisFun_apply, ← hD, Finset.sum_apply]
      exact (congrArg (fun F : WithConv (H →ₗ[k] L) ↦ F (P.orbitForm x (b i))) h1).trans
        (by simp [T])
    rw [h2]
    exact sum_mem fun l _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have h1 : Fintype.card ι ≤ finrank k (LinearMap.range T) := by
    let e := Module.finBasis k (LinearMap.range T)
    have he : Submodule.span k (Set.range fun i ↦ (e i : ι → L)) = LinearMap.range T := by
      rw [Set.range_comp' _ e, ← Submodule.coe_subtype, ← Submodule.map_span, e.span_eq,
        Submodule.map_top, Submodule.range_subtype]
    rw [← he, Submodule.span_span_of_tower] at hspan
    simpa using finrank_le_of_span_eq_top hspan
  have h2 := LinearMap.finrank_range_add_finrank_ker T
  have h3 := Submodule.finrank_mono hT
  omega

/-- Some independent functions on an orbit are as many as the dimension of the group without that of
the stabiliser. -/
theorem exists_algebraicIndependent_orbitForm [CharZero k] [IsDomain H] [Algebra.FiniteType k H]
    (P : RightComodule k H B) (x : B →ₗ[k] k) :
    ∃ (n : ℕ) (b : Fin n → B), (AlgebraicIndependent k fun i ↦ P.orbitForm x (b i)) ∧
      n + finrank k (P.lieStabilizer x) = finrank k (PointDerivation k H) := by
  obtain ⟨S, hS⟩ := (P.lieStabilizer x).exists_isCompl
  let e := Module.finBasis k S
  let p : S →ₗ[k] B →ₗ[k] k :=
    LinearMap.lcomp k k (P.orbitForm x) ∘ₗ PointDerivation.toForm k H ∘ₗ S.subtype
  have hp : Function.Injective p := (injective_iff_map_eq_zero p).2 fun ξ hξ ↦
    Subtype.ext (Submodule.disjoint_def.1 hS.disjoint _ hξ ξ.2)
  choose b hb using fun i ↦ LinearMap.flip_surjective_iff₁.2 hp (e.coord i)
  choose D hD using exists_leftInvariantDerivation (k := k) (H := H)
  refine ⟨_, b, algebraicIndependent_of_det_ne_zero (D := fun i ↦ D (e i)) fun h ↦ ?_, ?_⟩
  · have h1 : (Bialgebra.counitAlgHom k H).mapMatrix
        (Matrix.of fun i j ↦ D (e i) (P.orbitForm x (b j))) = 1 := by
      ext i j
      refine (hD _ _).trans ((LinearMap.congr_fun (hb j) (e i)).trans ?_)
      simp [Matrix.one_apply, Finsupp.single_apply]
    simpa [h1, h] using AlgHom.map_det (Bialgebra.counitAlgHom k H)
      (Matrix.of fun i j ↦ D (e i) (P.orbitForm x (b j)))
  · rw [add_comm]
    exact Submodule.finrank_add_eq_of_isCompl hS

end LieStabilizer

namespace IsAlgebraCoaction

variable [CommRing B] [Algebra k B] {P : RightComodule k H B} (hP : P.IsAlgebraCoaction)

/-- The orbit map of a rational point, on functions. -/
def orbitHom (x : B →ₐ[k] k) : B →ₐ[k] H :=
  (Algebra.TensorProduct.lid k H).toAlgHom.comp
    ((Algebra.TensorProduct.map x (AlgHom.id k H)).comp hP.algHom)

theorem orbitHom_apply (x : B →ₐ[k] k) (b : B) : hP.orbitHom x b = P.orbitForm x.toLinearMap b :=
  rfl

/-- The left translate of a function on an orbit. -/
theorem leftShift_orbitHom (x : B →ₐ[k] k) (g : H →ₐ[k] k) (b : B) :
    leftShift g (hP.orbitHom x b) = P.orbitForm (g.comp (hP.orbitHom x)).toLinearMap b := by
  change TensorProduct.lid k H (g.toLinearMap.rTensor H (comul (P.orbitForm x.toLinearMap b))) = _
  rw [← rTensor_orbitForm_coact, ← LinearMap.rTensor_comp_apply]
  rfl

variable {hP} {x z : B →ₐ[k] k}

/-- Functions that vanish on an orbit vanish on the orbits in its closure. -/
theorem IsOrbitLimit.orbitHom_eq_zero (h : hP.IsOrbitLimit x z) {b : B} (hb : hP.orbitHom x b = 0) :
    hP.orbitHom z b = 0 := by
  have h1 : z.toLinearMap ∈ (LinearMap.ker (P.orbitForm x.toLinearMap)).dualAnnihilator := by
    refine (Submodule.mem_dualAnnihilator _).2 fun b hb ↦ ?_
    have h2 := h (1 ⊗ₜ b) ?_
    · simpa using h2
    · have h3 : Algebra.TensorProduct.map x (AlgHom.id k H) (P.coact b) = 0 :=
        (Algebra.TensorProduct.lid k H).injective (hb.trans (map_zero _).symm)
      rw [orbitMap_tmul, h3, mul_zero]
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at h1
  obtain ⟨f, hf⟩ := h1
  have h2 := congrArg (fun c ↦ TensorProduct.lid k H (f.rTensor H (comul (R := k) c))) hb
  rw [orbitHom_apply, ← rTensor_orbitForm_coact, ← LinearMap.rTensor_comp_apply] at h2
  rw [orbitHom_apply, ← hf]
  exact h2.trans (by simp)

/-- **An orbit in the closure of another one has a smaller dimension**: a point of the closure whose
stabiliser is not larger lies in the orbit. -/
theorem IsOrbitLimit.exists_translate [IsAlgClosed k] [CharZero k] [IsDomain H]
    [Algebra.FiniteType k H] (h : hP.IsOrbitLimit x z)
    (hdim : finrank k (P.lieStabilizer z.toLinearMap) ≤
      finrank k (P.lieStabilizer x.toLinearMap)) :
    ∃ g : H →ₐ[k] k,
      (Algebra.TensorProduct.lift x g fun _ _ ↦ Commute.all _ _).comp hP.algHom = z := by
  have hker : RingHom.ker (hP.orbitHom x) = RingHom.ker (hP.orbitHom z) := by
    refine le_antisymm (fun b ↦ h.orbitHom_eq_zero) fun c hc ↦ by_contra fun hc' ↦ ?_
    obtain ⟨n, b, hb, hn⟩ := P.exists_algebraicIndependent_orbitForm z.toLinearMap
    have h1 := card_add_finrank_lieStabilizer_le (algebraicIndependent_option_elim
      (θ := hP.orbitHom x) (θ' := hP.orbitHom z) (fun b ↦ h.orbitHom_eq_zero) hb hc' hc)
    rw [Fintype.card_option, Fintype.card_fin] at h1
    omega
  obtain ⟨g, g', hg⟩ := exists_algHom_comp_eq hker
  refine ⟨(toConv g * toConv (pointInv g')).ofConv, AlgHom.ext fun b ↦ ?_⟩
  have h1 (g : H →ₐ[k] k) : Algebra.TensorProduct.lift x g (fun _ _ ↦ Commute.all _ _) =
      g.comp ((Algebra.TensorProduct.lid k H).toAlgHom.comp
        (Algebra.TensorProduct.map x (AlgHom.id k H))) := by
    ext <;> simp
  have h2 := apply_leftShift g (pointInv g') (hP.orbitHom x b)
  rw [leftShift_orbitHom, hg, ← leftShift_orbitHom, apply_leftShift, toConv_pointInv,
    mul_inv_cancel] at h2
  rw [h1]
  exact h2.symm.trans (P.counit_orbitForm z.toLinearMap b)

end IsAlgebraCoaction

end RightComodule
