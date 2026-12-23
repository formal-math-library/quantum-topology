import Canon.ClassicalLanglands.BunBorel
import Canon.Lemmas.Hopf.GeometricPoints
import Canon.Lemmas.Hopf.SubgroupPoints
import Canon.Lemmas.Hopf.UnipotentPoints

/-!
# A group equal to its maximal torus

When the functions on the group restrict injectively to the maximal torus, the group is that
torus: it is its own Borel subgroup, and the unipotent radical is trivial.

## Main results

* `HopfAlgebra.BorelTorus.borel_eq_bot_of_injective`: the Borel subgroup is the whole group.
* `HopfAlgebra.BorelTorus.radical_eq_ker_counit`: the unipotent radical is trivial.
* `HopfAlgebra.BorelTorus.isIso_torusInclusion`, `HopfAlgebra.BorelTorus.isIso_borelInclusion`,
  `HopfAlgebra.BorelTorus.radicalInclusion_eq_one`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj

namespace HopfAlgebra.BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}

/-- The Borel subgroup is the whole group. -/
theorem borel_eq_bot_of_injective (hinj : Function.Injective P.torus) : P.borel = ⊥ :=
  le_bot_iff.1 fun _ hx ↦
    hinj ((RingHom.mem_ker.1 (P.borel_le_ker_torus hx)).trans (map_zero P.torus).symm)

/-- The characters are group-like functions on the group. -/
theorem exists_groupLike_of_injective (hinj : Function.Injective P.torus) (x : X) :
    ∃ g : H, P.torus g = AddMonoidAlgebra.single x 1 ∧ Coalgebra.comul (R := k) g = g ⊗ₜ[k] g ∧
      Coalgebra.counit (R := k) g = 1 := by
  obtain ⟨g, hg⟩ := P.torus_surjective (AddMonoidAlgebra.single x 1)
  refine ⟨g, hg, ?_, ?_⟩
  · refine TensorProduct.map_injective_of_flat_flat
      (P.torus : H →ₗc[k] AddMonoidAlgebra k X).toLinearMap
      (P.torus : H →ₗc[k] AddMonoidAlgebra k X).toLinearMap hinj hinj ?_
    rw [TensorProduct.map_tmul]
    refine (CoalgHomClass.map_comp_comul_apply P.torus g).trans ?_
    change Coalgebra.comul (P.torus g) = P.torus g ⊗ₜ[k] P.torus g
    rw [hg]
    simp
  · have e := CoalgHomClass.counit_comp_apply P.torus g
    rw [hg, AddMonoidAlgebra.counit_single, CommSemiring.counit_apply] at e
    exact e.symm

/-- Maps of algebras out of the functions on the group are determined on the characters. -/
theorem algHom_ext_of_injective (hinj : Function.Injective P.torus) {A : Type*} [Semiring A]
    [Algebra k A] {f f' : H →ₐ[k] A}
    (h : ∀ (x : X) (g : H), P.torus g = AddMonoidAlgebra.single x 1 → f g = f' g) : f = f' := by
  let φ : H ≃ₐ[k] AddMonoidAlgebra k X :=
    AlgEquiv.ofBijective (P.torus : H →ₐ[k] AddMonoidAlgebra k X) ⟨hinj, P.torus_surjective⟩
  refine AlgHom.ext fun c ↦ ?_
  obtain ⟨c, rfl⟩ := φ.symm.surjective c
  induction c using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single x a =>
    rw [show (AddMonoidAlgebra.single x a : AddMonoidAlgebra k X) =
        a • AddMonoidAlgebra.single x 1 by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one], map_smul, map_smul, map_smul,
      h x _ (φ.apply_symm_apply _)]

/-- A unipotent point of a torus is the unit. -/
theorem eq_counit_of_isUnipotentPoint_torus (hinj : Function.Injective P.torus) {h : H →ₐ[k] k}
    (hh : IsUnipotentPoint k h) : h = Bialgebra.counitAlgHom k H := by
  refine algHom_ext_of_injective hinj fun x g hg ↦ ?_
  obtain ⟨g', hg', hcomul, hcounit⟩ := exists_groupLike_of_injective hinj x
  obtain rfl : g' = g := hinj (hg'.trans hg.symm)
  rw [Bialgebra.counitAlgHom_apply, hcounit]
  have hρ : rightTranslation k h g' = h g' • g' := by
    simp [rightTranslation, hcomul]
  have key : ∀ j : ℕ,
      (((rightTranslation k h).toLinearMap - 1) ^ j) g' = (h g' - 1) ^ j • g' := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Module.End.mul_apply, HopfPoint.sub_one_apply, hρ,
        show h g' • g' - g' = (h g' - 1) • g' by rw [sub_smul, one_smul], map_smul, ih, smul_smul,
        pow_succ, mul_comm]
  obtain ⟨m, hm⟩ := hh g'
  rw [key, smul_eq_zero] at hm
  rcases hm with hm | hm
  · exact sub_eq_zero.mp (pow_eq_zero_iff'.mp hm).1
  · have := congrArg P.torus hm
    rw [hg, map_zero] at this
    exact absurd this (AddMonoidAlgebra.single_ne_zero.2 one_ne_zero)

/-- The unipotent radical is trivial. -/
theorem radical_eq_ker_counit (hinj : Function.Injective P.torus) :
    P.radical = RingHom.ker (Bialgebra.counitAlgHom k H) := by
  obtain ⟨-, hI, -, hu⟩ := P.isUnipotentRadical.1
  have : Algebra.Smooth k (H ⧸ P.radical) := hI.2.1
  refine le_antisymm ?_ fun c hc ↦ HopfPoint.mem_of_forall_algHom_eq_zero (K := k) fun h hh ↦ ?_
  · intro c hc
    exact RingHom.mem_ker.2 (hI.1.counit_eq_zero hc)
  · rw [eq_counit_of_isUnipotentPoint_torus hinj (hu h hh)]
    exact hc

/-- The torus is the Borel subgroup. -/
theorem isIso_torusInclusion (hinj : Function.Injective P.torus) : IsIso P.torusInclusion := by
  have h : Function.Bijective (Ideal.Quotient.liftₐ P.borel
      (P.torus : H →ₐ[k] AddMonoidAlgebra k X) P.borel_le_ker_torus) :=
    ⟨RingHom.lift_injective_of_ker_le_ideal P.borel _
      (((RingHom.injective_iff_ker_eq_bot _).1 hinj).le.trans bot_le),
      Ideal.Quotient.lift_surjective_of_surjective P.borel _ P.torus_surjective⟩
  have : IsIso (CommRingCat.ofHom (Ideal.Quotient.liftₐ P.borel
      (P.torus : H →ₐ[k] AddMonoidAlgebra k X) P.borel_le_ker_torus).toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).2 h
  have : IsIso ((Over.forget _).map P.torusInclusion) := inferInstanceAs (IsIso (Spec.map _))
  exact isIso_of_reflects_iso P.torusInclusion (Over.forget _)

/-- The Borel subgroup is the group. -/
theorem isIso_borelInclusion (hinj : Function.Injective P.torus) : IsIso P.borelInclusion := by
  have h : Function.Bijective (Ideal.Quotient.mkₐ k P.borel) :=
    ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ by
      have hx' := Ideal.Quotient.eq_zero_iff_mem.1 hx
      rwa [borel_eq_bot_of_injective hinj, Ideal.mem_bot] at hx', Ideal.Quotient.mk_surjective⟩
  have : IsIso (CommRingCat.ofHom (Ideal.Quotient.mkₐ k P.borel).toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).2 h
  have : IsIso ((Over.forget _).map P.borelInclusion) := inferInstanceAs (IsIso (Spec.map _))
  exact isIso_of_reflects_iso P.borelInclusion (Over.forget _)

/-- The inclusion of the radical is the constant map at the unit. -/
theorem radicalInclusion_eq_one (hinj : Function.Injective P.torus) :
    P.radicalInclusion = 1 := by
  have e : (WithConv.toConv (Ideal.Quotient.factorₐ k P.isUnipotentRadical.1.1) :
      WithConv (H ⧸ P.borel →ₐ[k] H ⧸ P.radical)) = 1 := by
    refine WithConv.ofConv_injective (Ideal.Quotient.algHom_ext _ (AlgHom.ext fun c ↦ ?_))
    rw [AlgHom.convOne_def]
    change Ideal.Quotient.mk P.radical c =
      algebraMap k (H ⧸ P.radical) (Coalgebra.counit (R := k) c)
    rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq, radical_eq_ker_counit hinj,
      RingHom.mem_ker]
    simp
  exact (congrArg Spec.mapMulEquiv e).trans (map_one _)

/-- The adjoint action of the torus on its Lie algebra is trivial. -/
theorem pointConjugation_eq_id (hinj : Function.Injective P.torus) (p : H →ₐ[k] k) :
    pointConjugation p = AlgHom.id k H := by
  refine algHom_ext_of_injective hinj fun x g hg ↦ ?_
  obtain ⟨g', hg', hcomul, hcounit⟩ := exists_groupLike_of_injective hinj x
  obtain rfl : g' = g := hinj (hg'.trans hg.symm)
  have hr : rightShift (pointInv p) g' = pointInv p g' • g' := by simp [rightShift, hcomul]
  have hl : leftShift p g' = p g' • g' := by simp [leftShift, hcomul]
  rw [pointConjugation, AlgHom.comp_apply, hr, map_smul, hl, smul_smul, AlgHom.id_apply]
  have h1 : pointInv p g' * p g' = 1 := by
    change p (HopfAlgebra.antipode k g') * p g' = 1
    rw [← map_mul]
    have e := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := k) g'
    rw [hcomul, LinearMap.rTensor_tmul, LinearMap.mul'_apply, hcounit, map_one] at e
    rw [e, map_one]
  rw [h1, one_smul]

/-- A torus has no roots. -/
theorem roots_eq_empty_of_injective [CharZero k] (hinj : Function.Injective P.torus) :
    P.roots = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun α ⟨hα, hw⟩ ↦ hw ((Submodule.eq_bot_iff _).2 ?_)
  intro ξ hξ
  by_contra hne
  refine hα (eq_of_forall_character (k := k) fun s ↦ ?_)
  have h := P.mem_weightSpace.mp hξ s
  have hid : PointDerivation.adjoint (P.torusPoint s) ξ = ξ := PointDerivation.ext fun f ↦ by
    rw [PointDerivation.adjoint_apply, pointConjugation_eq_id hinj, AlgHom.id_apply]
  rw [hid, eq_comm] at h
  have h1 : s (Multiplicative.ofAdd α) = 1 :=
    smul_left_injective k hne (h.trans (one_smul k ξ).symm)
  rw [h1, ofAdd_zero, map_one]

/-- A torus has no positive coroots. -/
theorem positiveCoroots_eq_empty_of_injective [CharZero k] (hinj : Function.Injective P.torus) :
    P.positiveCoroots = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun l ⟨α, hα, _⟩ ↦ ?_
  have := P.positiveRoots_subset hα
  rw [roots_eq_empty_of_injective hinj] at this
  exact this.elim

end HopfAlgebra.BorelTorus
