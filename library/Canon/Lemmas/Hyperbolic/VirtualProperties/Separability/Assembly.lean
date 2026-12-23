/-
LERF for closed hyperbolic 3-manifold groups: the assembly.
-/
import Canon.GroupTheory.QuasiconvexSubgroup
import Canon.GroupTheory.WordHyperbolic
import Canon.Lemmas.GroupTheory.SubgroupSeparable.Basic
import Canon.Lemmas.GroupTheory.WordHyperbolicCriteria
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.Closed
import Canon.Topology.SpecialCubeComplex
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Data.ZMod.Basic

/-!
# Separability in closed hyperbolic 3-manifold groups

A residually finite group in which the quasiconvex subgroups are virtual retracts and every
other finitely generated subgroup is a virtual fibre subgroup is LERF.  For a closed hyperbolic
3-manifold this is applied to a special subgroup of finite index.

## Main results

* `Group.isLERF_of_isQuasiconvex_or_ker`
* `Hyperbolic.isLERF_fundamentalGroup_of_special`
-/

/-- The infinite cyclic group is residually finite. -/
theorem Multiplicative.residuallyFinite_int : Group.ResiduallyFinite (Multiplicative ℤ) := by
  refine Group.residuallyFinite_of_forall_exists_finite_monoidHom fun g hg => ?_
  refine ⟨Multiplicative (ZMod (g.toAdd.natAbs + 1)), inferInstance, inferInstance,
    AddMonoidHom.toMultiplicative (Int.castAddHom _), fun h => hg ?_⟩
  have h0 : ((g.toAdd : ℤ) : ZMod (g.toAdd.natAbs + 1)) = 0 := congrArg Multiplicative.toAdd h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  have h1 := Int.natAbs_dvd_natAbs.2 h0
  simp only [Int.natAbs_natCast] at h1
  refine Multiplicative.toAdd.injective (Int.natAbs_eq_zero.1 ?_)
  by_contra h2
  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h2) h1) (Nat.not_succ_le_self _)

/-- A residually finite group is LERF if its quasiconvex subgroups for a generating set are
virtual retracts and every other finitely generated subgroup contains with finite index the
kernel of a homomorphism from a subgroup of finite index to the infinite cyclic group. -/
theorem Group.isLERF_of_isQuasiconvex_or_ker {G : Type*} [Group G] [Group.ResiduallyFinite G]
    {S : Set G} (hret : ∀ H : Subgroup G, H.IsQuasiconvex S → H.IsVirtualRetract)
    (hdich : ∀ H : Subgroup G, H.FG → ¬ H.IsQuasiconvex S →
      ∃ (K : Subgroup G) (f : K →* Multiplicative ℤ), K.FiniteIndex ∧
        f.ker.map K.subtype ≤ H ∧ (f.ker.map K.subtype).IsFiniteRelIndex H) :
    Group.IsLERF G := by
  have := Multiplicative.residuallyFinite_int
  refine Group.isLERF_of_isVirtualRetract_or_ker (Q := Multiplicative ℤ) fun H hH => ?_
  by_cases hq : H.IsQuasiconvex S
  exacts [Or.inl (hret H hq), Or.inr (hdich H hH hq)]

namespace Hyperbolic

/-- A finite-index subgroup of the fundamental group of a closed hyperbolic 3-manifold is
word-hyperbolic: it still has a cobounded orbit. -/
theorem isWordHyperbolic_of_finiteIndex {M : Type} [TopologicalSpace M] [CompactSpace M]
    (S : CompleteStructure M) (m : M) (H : Subgroup (FundamentalGroup M m)) [H.FiniteIndex] :
    Group.IsWordHyperbolic H := by
  obtain ⟨e⟩ := S.nonempty_mulEquiv_fundamentalGroup m
  set o := UpperHalfSpace.mk 0 1 one_pos
  obtain ⟨D, hD⟩ := S.exists_dist_orbit_le o
  obtain ⟨E, hE⟩ := (Set.finite_range
    fun q : FundamentalGroup M m ⧸ H => dist ((e q.out⁻¹).1 o) o).bddAbove
  refine Group.isWordHyperbolic_of_orbit ((S.Γ.subtype.comp e.toMonoidHom).comp H.subtype)
    (o := o) dist_add_dist_le_max (by norm_num)
    (fun a b => (exists_segment a b).imp fun f hf =>
      ⟨hf.1, hf.2.1, fun s _ t _ => hf.2.2 s t⟩)
    (D := E + D) (fun p => ?_) (fun r => ?_)
  · obtain ⟨γ, hγ⟩ := hD p
    -- correct the element near `p` by a coset representative into `H`
    set g := e.symm γ
    set q : FundamentalGroup M m ⧸ H := QuotientGroup.mk g⁻¹
    have hq : g * q.out ∈ H := by
      have h := QuotientGroup.eq.1 (QuotientGroup.out_eq' q)
      have h' := H.inv_mem h
      rwa [mul_inv_rev, inv_inv, inv_inv] at h'
    refine ⟨⟨g * q.out, hq⟩, ?_⟩
    change dist p ((e (g * q.out)).1 o) ≤ E + D
    have h2 : dist ((e g).1 o) ((e (g * q.out)).1 o) ≤ E := by
      rw [map_mul, Subgroup.coe_mul, IsometryEquiv.mul_apply, IsometryEquiv.dist_eq]
      refine le_trans (le_of_eq ?_) (hE ⟨q, rfl⟩)
      simp only [map_inv, Subgroup.coe_inv]
      rw [← ((e q.out : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace).dist_eq
        ((((e q.out : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace))⁻¹ o) o,
        IsometryEquiv.apply_inv_self]
    rw [show e g = γ from e.apply_symm_apply γ] at h2
    calc dist p ((e (g * q.out)).1 o) ≤ dist p (γ.1 o) + _ := dist_triangle _ _ _
      _ ≤ D + E := add_le_add hγ h2
      _ = E + D := add_comm _ _
  · exact ((S.finite_dist_orbit_le o r).preimage
      (e.injective.comp H.subtype_injective).injOn).subset fun g hg => hg

/-- The fundamental group of a closed hyperbolic 3-manifold is LERF, given that it is residually
finite, that a subgroup of finite index is the group of a special cube complex whose quasiconvex
subgroups are virtual retracts, and the dichotomy between quasiconvex and virtual fibre
subgroups. -/
theorem isLERF_fundamentalGroup_of_special {M X : Type} [TopologicalSpace M] [CompactSpace M]
    [TopologicalSpace X] (hM : Nonempty (CompleteStructure M)) (m : M) (x : X)
    [Group.ResiduallyFinite (FundamentalGroup M m)] {H₀ : Subgroup (FundamentalGroup M m)}
    [H₀.FiniteIndex] (e : H₀ ≃* FundamentalGroup X x)
    (hspecial : Group.IsWordHyperbolic (FundamentalGroup X x) →
      ∀ S : Set (FundamentalGroup X x), S.Finite → Subgroup.closure S = ⊤ →
        ∀ H : Subgroup (FundamentalGroup X x), H.IsQuasiconvex S → H.IsVirtualRetract)
    (hdich : ∀ (S : Set (FundamentalGroup X x)) (H : Subgroup (FundamentalGroup X x)),
      S.Finite → Subgroup.closure S = ⊤ → H.FG → ¬ H.IsQuasiconvex S →
        ∃ (K : Subgroup (FundamentalGroup X x)) (f : K →* Multiplicative ℤ), K.FiniteIndex ∧
          f.ker.map K.subtype ≤ H ∧ (f.ker.map K.subtype).IsFiniteRelIndex H) :
    Group.IsLERF (FundamentalGroup M m) := by
  obtain ⟨S⟩ := hM
  have hfg : Group.FG (FundamentalGroup M m) := by
    obtain ⟨T, hT, hgen, -⟩ := S.isWordHyperbolic_fundamentalGroup m
    exact Group.fg_iff.2 ⟨T, hgen, hT⟩
  have : Group.FG H₀ := Subgroup.fg_of_index_ne_zero _
  have : Group.FG (FundamentalGroup X x) :=
    Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  obtain ⟨T, hgen, hT⟩ := Group.fg_iff.1 ‹Group.FG (FundamentalGroup X x)›
  have : Group.ResiduallyFinite (FundamentalGroup X x) :=
    Group.residuallyFinite_iff_exists_finiteIndex.2 fun g hg => by
      obtain ⟨N, hN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem (e.symm g) (by simpa using hg)
      exact ⟨(N.toSubgroup).map e.toMonoidHom,
        Subgroup.finiteIndex_iff.2 (by
          rw [show e.toMonoidHom = (e : H₀ →* FundamentalGroup X x) from rfl,
            Subgroup.index_map_equiv]; exact N.isFiniteIndex'.index_ne_zero),
        fun ⟨y, hy, hye⟩ => hN (by
          rw [← hye, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
          exact hy)⟩
  have hX : Group.IsLERF (FundamentalGroup X x) :=
    Group.isLERF_of_isQuasiconvex_or_ker (hspecial ((isWordHyperbolic_of_finiteIndex S m H₀).of_mulEquiv e) T hT hgen)
      fun H hH hq => hdich T H hT hgen hH hq
  exact (hX.of_mulEquiv e.symm).of_finiteIndex

end Hyperbolic
