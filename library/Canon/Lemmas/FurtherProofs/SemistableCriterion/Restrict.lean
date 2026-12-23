/-
Subbundles and quotient bundles as lattice families.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.RiemannRoch
import Canon.Lemmas.LanglandsStatement.LocalSystems.ConnectionCurve
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Adapted

/-!
# Subbundles and quotients

A subspace of the generic fibre of a vector bundle on a curve cuts out a subbundle and a quotient
bundle.  Their Euler characteristics add up, and both are compatible with twists.

## Main definitions

* `CurveField.restrict`, `CurveField.quotient`.

## Main results

* `CurveField.chi_restrict_add_chi_quotient`, `CurveField.chi_twist_eq`.
-/

open AlgebraicSet Module

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {V : Type*} [AddCommGroup V] [Module k V]
  [Module K V] [IsScalarTower k K V]

/-- The saturated subbundle of a subspace of the generic fibre. -/
def restrict (L : Place k K → Submodule k V) (W : Submodule K V) (x : Place k K) :
    Submodule k W :=
  (L x).comap (W.subtype.restrictScalars k)

/-- The quotient bundle of a subspace of the generic fibre. -/
def quotient (L : Place k K → Submodule k V) (W : Submodule K V) (x : Place k K) :
    Submodule k (V ⧸ W) :=
  (L x).map (W.mkQ.restrictScalars k)

/-- Membership in the subbundle. -/
@[simp]
theorem mem_restrict {L : Place k K → Submodule k V} {W : Submodule K V} {x : Place k K} {w : W} :
    w ∈ restrict L W x ↔ (w : V) ∈ L x :=
  Iff.rfl

/-- The subbundle of the lattices of an adapted basis. -/
theorem restrict_eq_basisLattice {m n : Type*} [Fintype m] {L : Place k K → Submodule k V}
    {W : Submodule K V} {x : Place k K} {b : Basis (m ⊕ n) K V} (h : IsAdapted W b)
    (hb : L x = basisLattice b x) : restrict L W x = basisLattice h.subBasis x := by
  rw [restrict, hb, h.comap_basisLattice]

/-- The quotient of the lattices of an adapted basis. -/
theorem quotient_eq_basisLattice {m n : Type*} [Fintype n] {L : Place k K → Submodule k V}
    {W : Submodule K V} {x : Place k K} {b : Basis (m ⊕ n) K V} (h : IsAdapted W b)
    (hb : L x = basisLattice b x) : quotient L W x = basisLattice h.quotBasis x := by
  rw [quotient, hb, h.map_basisLattice]

/-- A lattice family has adapted bases at all places. -/
theorem IsLatticeFamily.exists_isAdapted {L : Place k K → Submodule k V} (hL : IsLatticeFamily L)
    (W : Submodule K V) (x : Place k K) :
    ∃ b : Basis (Fin (finrank K W) ⊕ Fin (finrank K (V ⧸ W))) K V,
      IsAdapted W b ∧ L x = basisLattice b x := by
  obtain ⟨b, hb⟩ := hL.exists_basis x
  obtain ⟨b', hb', h⟩ := CurveField.exists_isAdapted W b x
  exact ⟨b', hb', hb.trans h⟩

variable [IsAlgClosed k] [IsCurveField k K] [FiniteDimensional K V]
  {L : Place k K → Submodule k V}

/-- Subbundles are lattice families. -/
theorem IsLatticeFamily.restrict (hL : IsLatticeFamily L) (W : Submodule K V) :
    IsLatticeFamily (restrict L W) := by
  have h := isAdapted_sumQuot (Module.finBasis K W) (Module.finBasis K (V ⧸ W))
  refine ⟨fun x => ?_, h.subBasis, (hL.finite_setOf_ne _).subset fun x hx hb =>
    hx (restrict_eq_basisLattice h hb)⟩
  obtain ⟨b, hb, hbx⟩ := hL.exists_isAdapted W x
  exact ⟨_, restrict_eq_basisLattice hb hbx⟩

/-- Quotient bundles are lattice families. -/
theorem IsLatticeFamily.quotient (hL : IsLatticeFamily L) (W : Submodule K V) :
    IsLatticeFamily (quotient L W) := by
  have h := isAdapted_sumQuot (Module.finBasis K W) (Module.finBasis K (V ⧸ W))
  refine ⟨fun x => ?_, h.quotBasis, (hL.finite_setOf_ne _).subset fun x hx hb =>
    hx (quotient_eq_basisLattice h hb)⟩
  obtain ⟨b, hb, hbx⟩ := hL.exists_isAdapted W x
  exact ⟨_, quotient_eq_basisLattice hb hbx⟩

/-- **The Euler characteristics of a subbundle and of its quotient add up.** -/
theorem chi_restrict_add_chi_quotient (hL : IsLatticeFamily L) (W : Submodule K V) :
    chi (CurveField.restrict L W) + chi (CurveField.quotient L W) = chi L := by
  have h := isAdapted_sumQuot (Module.finBasis K W) (Module.finBasis K (V ⧸ W))
  choose b hb hbx using hL.exists_isAdapted W
  obtain ⟨-, -, h1⟩ := chi_eq _ b hbx (hL.finite_setOf_ne ((finBasis K W).sumQuot (finBasis K _)))
  obtain ⟨-, h2, h3⟩ := chi_eq h.subBasis (fun x => (hb x).subBasis)
    (fun x => restrict_eq_basisLattice (hb x) (hbx x)) ((hL.restrict W).finite_setOf_ne _)
  obtain ⟨-, h4, h5⟩ := chi_eq h.quotBasis (fun x => (hb x).quotBasis)
    (fun x => quotient_eq_basisLattice (hb x) (hbx x)) ((hL.quotient W).finite_setOf_ne _)
  have h6 : ∀ x, ord x (((finBasis K W).sumQuot (finBasis K (V ⧸ W))).det (b x)) =
      ord x (h.subBasis.det (hb x).subBasis) + ord x (h.quotBasis.det (hb x).quotBasis) :=
    fun x => by
      rw [h.det (hb x), ord_mul x (h.subBasis.isUnit_det _).ne_zero
        (h.quotBasis.isUnit_det _).ne_zero]
  rw [h1, h3, h5, finsum_congr h6, finsum_add_distrib h2 h4, Fintype.card_sum]
  push_cast
  ring

omit [FiniteDimensional K V] in
/-- **The Euler characteristic of a twist.** -/
theorem chi_twist_eq (hL : IsLatticeFamily L) (E : Place k K →₀ ℤ) :
    chi (twist L E) = chi L + finrank K V * degree E := by
  obtain ⟨b, hb⟩ := hL.exists_generic
  choose bx hbx using hL.exists_basis
  choose π hπ0 hπ using fun x : Place k K => exists_ord_eq_one x
  have hu : ∀ x, π x ^ (-E x) ≠ 0 := fun x => zpow_ne_zero _ (hπ0 x)
  let bE := fun x => (bx x).map (LinearEquiv.smulOfUnit (Units.mk0 _ (hu x)))
  have hbE : ∀ x, twist L E x = basisLattice (bE x) x := fun x =>
    twist_eq_basisLattice (hbx x) (hu x) (by rw [ord_zpow, hπ, mul_one])
  obtain ⟨-, h1, h2⟩ := chi_eq b bx hbx hb
  have hord : ∀ x, ord x (b.det (bE x)) = ord x (b.det (bx x)) + -(finrank K V * E x) :=
    fun x => by
    rw [show (bE x : Fin (finrank K V) → V) = fun i => π x ^ (-E x) • bx x i from rfl,
      (b.det).map_smul_univ, smul_eq_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ord_mul x (pow_ne_zero _ (hu x)) (b.isUnit_det (bx x)).ne_zero, ← zpow_natCast, ← zpow_mul,
      ord_zpow, hπ]
    ring
  have hdeg : ∑ᶠ x, E x = degree E :=
    finsum_eq_sum_of_support_subset _ fun x hx => Finsupp.mem_support_iff.2 hx
  rw [(chi_eq b bE hbE ((hL.twist E).finite_setOf_ne b)).2.2, h2, finsum_congr hord,
    finsum_add_distrib h1 (E.hasFiniteSupport.subset fun x hx h => hx (by simp [h])),
    finsum_neg_distrib, ← mul_finsum, hdeg]
  ring

omit [IsAlgClosed k] [IsCurveField k K] [FiniteDimensional K V] in
/-- The twist of a subbundle is the subbundle of the twist. -/
theorem twist_restrict (L : Place k K → Submodule k V) (W : Submodule K V) (E : Place k K →₀ ℤ) :
    twist (CurveField.restrict L W) E = CurveField.restrict (twist L E) W :=
  rfl

omit [IsAlgClosed k] [IsCurveField k K] [FiniteDimensional K V] in
/-- The twist of a quotient is the quotient of the twist. -/
theorem twist_quotient (hL : IsLatticeFamily L) (W : Submodule K V) (E : Place k K →₀ ℤ) :
    twist (CurveField.quotient L W) E = CurveField.quotient (twist L E) W := by
  funext x
  refine Submodule.ext fun v => ⟨fun hv => ?_, ?_⟩
  · obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
    have hf0 : π ^ E x ≠ 0 := zpow_ne_zero _ hπ0
    have hf : ord x (π ^ E x) = E x := by rw [ord_zpow, hπ, mul_one]
    obtain ⟨u, hu, huv⟩ := hv (π ^ E x) (Or.inr hf.ge)
    refine ⟨(π ^ E x)⁻¹ • u, fun f hfx => ?_, ?_⟩
    · rw [smul_smul]
      have h := mul_mem_ordGE hfx (Or.inr (ord_inv x _).ge : (π ^ E x)⁻¹ ∈ ordGE x (-ord x _))
      rw [hf, add_neg_cancel, ordGE_zero] at h
      exact hL.smul_mem h hu
    · rw [LinearMap.coe_restrictScalars] at huv ⊢
      rw [map_smul, huv, inv_smul_smul₀ hf0]
  · rintro ⟨v, hv, rfl⟩ f hf
    exact ⟨f • v, hv f hf, W.mkQ.map_smul f v⟩

end CurveField
