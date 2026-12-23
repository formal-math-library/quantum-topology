/-
Parabolic subalgebras of the adjoint bundle that are not constant.
-/
import Canon.Lemmas.FurtherNotions.Ramanathan.TorsorPoint

/-!
# Parabolic subalgebras that are not constant

A point of a torsor over a function field identifies the adjoint bundle with the Lie algebra of the
group with functions as coefficients.  If the group is reductive and not a torus, then some
parabolic subalgebra at another point is not stable under a given linear map of the field of
functions that vanishes on the constants, applied to the coefficients.

## Main results

* `HopfAlgebra.exists_adjoint_eq_sub_smul`: exponentials on an eigenvector and its partner.
* `HopfAlgebra.AffineTorsor.exists_lieValue_notMem`: the theorem.
-/

noncomputable section

open CurveTorsor Module RootPairing SatakeTheory.Parabolic WithConv
open scoped TensorProduct

universe u

namespace HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The exponentials of an eigenvector `x` of `h` fix `x` and move `h` along `x`. -/
theorem exists_adjoint_eq_sub_smul {k H : Type u} [Field k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] {h x : PointDerivation k H} {a : k} (ha : a ≠ 0)
    (hx : ⁅h, x⁆ = a • x) (s : k) : ∃ g : WithConv (H →ₐ[k] k),
      lieAdjointRepresentation k H g x = x ∧
        lieAdjointRepresentation k H g h = h - (s * a) • x := by
  have hxh : ⁅x, h⁆ = -(a • x) := by rw [← hx, lie_skew]
  refine ⟨toConv (expPoint x (exists_iterate_invariantDerivation_eq_zero ha hx) s),
    ?_, ?_⟩
  · rw [lieAdjointRepresentation_apply, ofConv_toConv,
      PointDerivation.adjoint_expPoint_of_field x x _ s (N := 1) (lie_self x)]
    simp
  · rw [lieAdjointRepresentation_apply, ofConv_toConv,
      PointDerivation.adjoint_expPoint_of_field x h _ s (N := 2) (by simp [hxh])]
    simp [Finset.sum_range_succ, hxh, smul_smul, sub_eq_add_neg]

/-- A reductive group whose Lie algebra is not commutative has a root. -/
theorem RootDecomposition.nonempty_of_lie_ne_zero {k H X : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [AddCommGroup X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι Y : Type*}
    [AddCommGroup Y] {R : RootDatum ι X Y} (D : RootDecomposition φ R) {x y : PointDerivation k H}
    (h : ⁅x, y⁆ ≠ 0) : Nonempty ι := by
  by_contra hι
  have := not_nonempty_iff.1 hι
  have htop := D.span_eq_top
  rw [Set.range_eq_empty, Submodule.span_empty, sup_bot_eq] at htop
  obtain ⟨l, rfl⟩ := LinearMap.range_eq_top.1 htop x
  obtain ⟨m, rfl⟩ := LinearMap.range_eq_top.1 htop y
  exact h (lie_torusLie_torusLie _ _)

namespace AffineTorsor

variable {k H F X : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Field F] [Algebra k F]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- **Parabolic subalgebras that are not constant.** A reductive group whose Lie algebra is not
commutative has a parabolic subgroup such that the sections of the adjoint bundle of a torsor with
values in its Lie algebra at some point of the torsor are not stable under a given map of the
functions that vanishes on the constants, applied to the coefficients at another point. -/
theorem exists_lieValue_notMem (Q : AffineTorsor k H F) (p : Q.A →ₐ[F] F) {d : ℕ}
    (e : Basis (Fin d) k (PointDerivation k H)) (hH : IsReductive k H) (P : BorelTorus k H X)
    {x y : PointDerivation k H} (hxy : ⁅x, y⁆ ≠ 0) {f : F →ₗ[k] F} (h1 : f 1 = 0) {t : F}
    (ht : f t ≠ 0) :
    ∃ (p' : Q.A →ₐ[F] F) (l : X →+ ℤ) (a : Q.rows (adjointCoeff e)),
      Q.lieValue p' e a ∈ LinearMap.range ((PointDerivation.map (Bialgebra.Quotient.mkBialgHom
        (R := k) (attractorIdeal (innerAction P.torus) l))).toLinearMap.baseChange F) ∧
      ∀ a' : Q.rows (adjointCoeff e),
        (∀ j, p ((a' : Fin d → Q) j) = f (p ((a : Fin d → Q) j))) →
          Q.lieValue p' e a' ∉ LinearMap.range ((PointDerivation.map
            (Bialgebra.Quotient.mkBialgHom (R := k)
              (attractorIdeal (innerAction P.torus) l))).toLinearMap.baseChange F) := by
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : IsReduced H := isReduced_of_charZero (k := k)
  obtain ⟨ι, _, R, -, _, ⟨D⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun _ hξ ↦
    hH.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus hξ
  obtain ⟨i⟩ := D.nonempty_of_lie_ne_zero hxy
  let l : X →+ ℤ := -(R.coroot' i).toAddMonoidHom
  have hl : l (R.root i) = -2 := by
    simp [l]
  let h := torusLie P.torus ((Int.castAddHom k).comp l)
  let x := D.rootVec i
  have hx : ⁅extend F h, extend F x⁆ = (-2 : F) • extend F x := by
    rw [← extend_lie, D.lie_torus, extend_smul, AddMonoidHom.comp_apply, hl]
    congr 1
    simp [map_ofNat (algebraMap k F) 2]
  obtain ⟨g, hgx, hgh⟩ := exists_adjoint_eq_sub_smul (by simp) hx t
  let p' := Q.translate p g
  let a := (Q.lieAt p' e).symm (extend F h)
  have ha : Q.lieAt p' e a = extend F h := LinearEquiv.apply_symm_apply _ _
  have hq := toSubmodule_idealLie_attractor D l
  refine ⟨p', l, a, ?_, fun a' ha' hz ↦ ?_⟩
  · rw [mem_range_baseChange_map_iff]
    refine Submodule.subset_span ⟨h, ?_, ha.symm⟩
    exact hq.ge (D.torusLie_mem _ _)
  · rw [mem_range_baseChange_map_iff] at hz
    have hE (c : F) (y : PointDerivation k H) :
        extendLinearEquiv F (c ⊗ₜ y) = c • extend F y := by
      rw [← extendLinearEquiv_tmul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have h2 : Q.lieValue p e a = 1 ⊗ₜ h + (2 * t) ⊗ₜ x := by
      refine (extendLinearEquiv F).injective ((Q.lieAt_eq_adjoint p e g a).trans ?_)
      rw [ha, hgh, map_add, hE, hE, one_smul, mul_neg, neg_smul, sub_neg_eq_add, mul_comm]
    have h3 : Q.lieValue p e a' = (2 * f t) ⊗ₜ x := by
      have h4 := congrArg (f.rTensor (PointDerivation k H)) ((Q.lieValue_apply p e a).symm.trans h2)
      simp only [Q.lieValue_apply, ha']
      simpa [h1, two_mul] using h4
    have h4 : Q.lieAt p' e a' = (2 * f t) • extend F x := by
      refine (Representation.apply_bijective (lieAdjointRepresentation F (F ⊗[k] H)) g).1 ?_
      rw [← Q.lieAt_eq_adjoint p e g, map_smul, hgx, ← hE]
      exact congrArg (extendLinearEquiv F) h3
    have h5 : extend F x ∈ (D.extension F).torusRootSpan {i | 0 ≤ l (R.root i)} := by
      rw [D.torusRootSpan_extension F, ← hq]
      refine (Submodule.smul_mem_iff _ (mul_ne_zero two_ne_zero ht)).1 ?_
      exact h4 ▸ hz
    refine (D.extension F).rootVec_ne_zero i ?_
    exact Submodule.disjoint_def.1 ((D.extension F).isCompl_torusRootSpan_rootSpan l).disjoint _ h5
      ((D.extension F).rootVec_mem_rootSpan (by simp [hl]))

end AffineTorsor

end HopfAlgebra
