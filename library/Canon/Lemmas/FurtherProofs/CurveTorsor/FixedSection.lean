/-
A section of the invariants that is fixed by the automorphisms of the field.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Descent.Extension
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Regular.Semisimple
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Section.Triple
import Canon.Lemmas.FurtherProofs.CurveTorsor.ExtendLie
import Canon.Lemmas.FurtherProofs.CurveTorsor.Rank

/-!
# A section of the invariants over an extension of the field

Let `G = Spec H` be a connected semisimple group over `k`, and `Ω` an algebraically closed extension
of `k`. Kostant's slice through a principal nilpotent element of `Lie G` meets each class of
elements of `Lie G` over `Ω` with the same invariants once. As the slice is defined over `k`, the
element in it is fixed by all automorphisms of `Ω` over `k` that fix the invariants.

## Main results

* `CurveTorsor.exists_principalTriple`: principal triples.
* `CurveTorsor.exists_fixed_slice`: the section.
-/

open WithConv Module HopfAlgebra FurtherTheory FurtherTheory.KostantSection SatakeTheory TensorProduct

universe u

namespace CurveTorsor

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [LieAlgebra.IsKilling k (PointDerivation k H)]

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- The rank of the Lie algebra is the dimension of a maximal torus. -/
theorem rank_eq {X Y : Type u} {ι : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    [AddCommGroup Y] [Finite ι] {φ : H →ₐc[k] AddMonoidAlgebra k X} {R : RootDatum ι X Y}
    (F : RootDecomposition φ R) : LieAlgebra.rank k (PointDerivation k H) =
      finrank k (LinearMap.range (torusLieHom φ)) := by
  refine F.rank_le.antisymm ?_
  obtain ⟨δ, hδ, -, hreg⟩ := exists_invariant_isRegular (k := k) (H := H)
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isRegular k (PointDerivation k H)
  obtain ⟨g, y, hy⟩ := exists_apply_mem_of_isRegular (ρ := lieAdjointRepresentation k H)
    hasExponentials_adjointRepresentation
    (fun g : WithConv (H →ₐ[k] k) => PointDerivation.adjoint_bracket g.ofConv) F.isRootSpanned hx
  have hr : LieAlgebra.IsRegular k (PointDerivation.map φ y) := (hreg _).1 <| by
    rw [show PointDerivation.map φ y = lieAdjointRepresentation k H g x from hy, hδ.2]
    exact (hreg x).2 hx
  rw [← (LieAlgebra.isRegular_iff_finrank_engel_eq_rank k _).1 hr, range_torusLieHom]
  exact Submodule.finrank_mono fun z hz => (LieSubalgebra.mem_engel_iff ..).2 ⟨1, by
    rw [pow_one]
    exact F.isRootSpanned.lie_eq_zero ⟨_, y, rfl⟩ ⟨z, hz⟩⟩

/-- A connected semisimple group that is not trivial has a principal triple. -/
theorem exists_principalTriple [Nontrivial (PointDerivation k H)] :
    ∃ h e f : PointDerivation k H, IsSl2Triple h e f ∧
      finrank k (LinearMap.ker (LieAlgebra.ad k (PointDerivation k H) e)) =
        LieAlgebra.rank k (PointDerivation k H) := by
  have hH : IsReductive k H := isReductive_of_isSemisimple
  obtain ⟨X, _, _, _, ⟨P⟩⟩ := hH.exists_pinning
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun ξ hξ ↦
    hH.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus hξ
  obtain ⟨b, -, hb⟩ := F.exists_hasBasedRootDatum
  have : Nonempty ι := by
    by_contra h
    have := not_nonempty_iff.1 h
    have h1 := F.span_eq_top
    rw [Set.range_eq_empty, Submodule.span_empty, sup_bot_eq, range_torusLieHom] at h1
    obtain ⟨x, hx⟩ := exists_ne (0 : PointDerivation k H)
    have h2 : x ∈ LieAlgebra.center k (PointDerivation k H) := fun y ↦
      F.isRootSpanned.lie_eq_zero ⟨y, h1 ▸ Submodule.mem_top⟩ ⟨x, h1 ▸ Submodule.mem_top⟩
    rw [LieAlgebra.center_eq_bot] at h2
    exact hx h2
  have := Fintype.ofFinite ι
  obtain ⟨f, t⟩ := exists_principal_triple hH hb
  refine ⟨_, _, f, t, ?_⟩
  rw [rank_eq F]
  refine (finrank_centralizer_principalNilpotent hH hb).trans ?_
  rw [← (LinearEquiv.ofInjective _ (torusLieHom_injective P.torus P.torus_surjective)).finrank_eq,
    ← ((addMonoidHomLequivInt k : (X →+ k) ≃ₗ[k] X →ₗ[ℤ] k).symm).finrank_eq,
    ← ((Module.Free.chooseBasis ℤ X).constr k).finrank_eq, Module.finrank_fintype_fun_eq_card,
    finrank_eq_card_basis (Module.Free.chooseBasis ℤ X)]

variable (Ω : Type u) [Field Ω] [Algebra k Ω]

omit [LieAlgebra.IsKilling k (PointDerivation k H)] in
variable (k H) in
/-- A connected group stays connected after an extension of scalars. -/
theorem connectedSpace_tensorProduct :
    ConnectedSpace (PrimeSpectrum (Ω ⊗[k] H)) := by
  have := isDomain_of_connectedSpace k H
  have := CurveField.Descent.isDomain_tensorProduct k (FractionRing H) Ω
  have h : Function.Injective (Algebra.TensorProduct.map (AlgHom.id Ω Ω)
      (IsScalarTower.toAlgHom k H (FractionRing H))) :=
    Module.Flat.lTensor_preserves_injective_linearMap
      (IsScalarTower.toAlgHom k H (FractionRing H)).toLinearMap (IsFractionRing.injective H _)
  have := h.isDomain
  infer_instance

/-- **A section of the invariants.** Each element of the Lie algebra over `Ω` has the invariants of
one that is fixed by all automorphisms of `Ω` under which its invariants do not change. -/
theorem exists_fixed_slice [IsAlgClosed Ω] (ξ : PointDerivation Ω (Ω ⊗[k] H)) :
    ∃ η, (∀ P ∈ (lieAdjointRepresentation Ω (Ω ⊗[k] H)).polynomialInvariantFunctions, P ξ = P η) ∧
      ∀ σ : Ω ≃ₐ[k] Ω,
        (∀ P ∈ (lieAdjointRepresentation Ω (Ω ⊗[k] H)).polynomialInvariantFunctions,
          P (twistLie σ ξ) = P ξ) → twistLie σ η = η := by
  have := isKilling (k := k) (H := H) Ω
  have := connectedSpace_tensorProduct k H Ω
  have := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  cases subsingleton_or_nontrivial (PointDerivation k H)
  · have := (extendEquiv (k := k) (H := H) Ω).toLinearEquiv.toEquiv.symm.subsingleton
    exact ⟨ξ, fun _ _ => rfl, fun σ _ => Subsingleton.elim _ _⟩
  obtain ⟨h, e, f, t, he⟩ := exists_principalTriple (k := k) (H := H)
  let E := extendEquiv (k := k) (H := H) Ω
  have hE : ∀ x, E (1 ⊗ₜ x) = extend Ω x := extendLinearEquiv_tmul Ω
  have t' : IsSl2Triple (extend Ω h) (extend Ω e) (extend Ω f) := by
    refine ⟨(linearIndependent_extend Ω (b := fun _ : Unit => h)
      (.of_subsingleton () t.h_ne_zero)).ne_zero (), ?_, ?_, ?_⟩
    · rw [← extend_lie, t.lie_e_f]
    · rw [← extend_lie, t.lie_h_e_nsmul, two_nsmul, two_nsmul, extend_add]
    · rw [← extend_lie, t.lie_h_f_nsmul, two_nsmul, two_nsmul, ← extend_add, ← neg_one_smul k,
        extend_smul, map_neg, map_one, neg_one_smul]
  have he' : finrank Ω (LinearMap.ker (LieAlgebra.ad Ω (PointDerivation Ω (Ω ⊗[k] H))
      (extend Ω e))) = LieAlgebra.rank Ω (PointDerivation Ω (Ω ⊗[k] H)) := by
    rw [← hE, finrank_ker_ad_apply, finrank_ker_ad_tmul, he, ← rank_tensorProduct Ω,
      rank_eq_of_equiv E]
  obtain ⟨s, ⟨hs, hP⟩, hu⟩ := existsUnique_slice t' he' ξ
  refine ⟨extend Ω e + s, fun P hP' => (hP P hP').symm, fun σ hσ => ?_⟩
  rw [twistLie_add, twistLie_extend, hu (twistLie σ s) ⟨?_, fun P hP' => ?_⟩]
  · rw [← twistLie_extend Ω σ f, ← twistLie_lie, hs]
    exact lie_ext fun a => by simp
  · have h1 := hP _ (twist_mem_polynomialInvariantFunctions σ hP')
    rw [← hσ P hP', ← σ.symm.injective.eq_iff, ← h1, twistLie_add, twistLie_extend]

end CurveTorsor
