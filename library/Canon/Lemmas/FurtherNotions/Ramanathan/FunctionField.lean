/-
Parabolic subalgebras of a reductive group over a function field.
-/
import Canon.Lemmas.FurtherNotions.Ramanathan.SplitGroup
import Canon.Lemmas.SatakeTheory.Parabolic.IsParabolic

/-!
# Parabolic subalgebras over a function field

Let `G` be a connected reductive group over an algebraically closed field `k` of characteristic zero
and let `F` be a field over `k`.  Let the trace form of a representation of the Lie algebra over `F`
be non-degenerate.  A subalgebra over `F` that contains its orthogonal, by nilpotent elements, is
conjugate under `G(F)` to the Lie algebra of a parabolic subgroup over `k`.

## Main results

* `HopfAlgebra.RootDecomposition.torusRootSpan_extension`: Lie algebras over `F`.
* `HopfAlgebra.IsReductive.exists_eq_map_idealLie_attractor`: the theorem.
-/

noncomputable section

open CurveTorsor Module RootPairing SatakeTheory.Parabolic
open scoped TensorProduct

universe u

namespace HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (F : Type u) [Field F] [Algebra k F]

/-- The torus and the root lines of a set of roots, after an extension of the field. -/
theorem RootDecomposition.torusRootSpan_extension {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι Y : Type*}
    [AddCommGroup Y] {R : RootDatum ι X Y} (D : RootDecomposition φ R) (S : Set ι) :
    (D.extension F).torusRootSpan S =
      Submodule.span F (extend F '' (D.torusRootSpan S : Set (PointDerivation k H))) := by
  refine le_antisymm (sup_le ?_ (Submodule.span_le.2 ?_)) (Submodule.span_le.2 ?_)
  · rintro _ ⟨l, rfl⟩
    rw [torusLieHom_apply]
    induction mem_span_range_comp (k := k) F l using Submodule.span_induction with
    | mem l hl =>
      obtain ⟨l, rfl⟩ := hl
      exact Submodule.subset_span ⟨_, D.torusLie_mem S l, (torusLie_extensionTorus F φ l).symm⟩
    | zero => rw [← torusLieHom_apply, map_zero]; exact zero_mem _
    | add l m _ _ hl hm => rw [← torusLieHom_apply, map_add]; exact add_mem hl hm
    | smul c l _ hl => rw [← torusLieHom_apply, map_smul]; exact Submodule.smul_mem _ c hl
  · rintro _ ⟨i, hi, rfl⟩
    exact Submodule.subset_span ⟨_, Submodule.mem_sup_right (D.rootVec_mem_rootSpan hi), rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨_, ⟨l, rfl⟩, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
    rw [extend_add]
    refine add_mem (Submodule.mem_sup_left ⟨_, torusLie_extensionTorus F φ l⟩)
      (Submodule.mem_sup_right ?_)
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    | zero =>
      rw [← zero_smul k (0 : PointDerivation k H), extend_smul, map_zero, zero_smul]
      exact zero_mem _
    | add y z _ _ hy hz =>
      exact extend_add F y z ▸ add_mem (hy (Submodule.mem_sup.2 ⟨_, ⟨l, rfl⟩, y, ‹_›, rfl⟩))
        (hz (Submodule.mem_sup.2 ⟨_, ⟨l, rfl⟩, z, ‹_›, rfl⟩))
    | smul c y _ hy =>
      exact extend_smul F c y ▸ Submodule.smul_mem _ _
        (hy (Submodule.mem_sup.2 ⟨_, ⟨l, rfl⟩, y, ‹_›, rfl⟩))

variable {F} [CharZero k] [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] {V : Type*}
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {f : PointDerivation F (F ⊗[k] H) →ₗ⁅F⁆ Module.End F V}

/-- **Parabolic subalgebras over a function field.** Let the trace form of a representation be
non-degenerate.  A subalgebra that contains its orthogonal, and whose orthogonal acts by nilpotent
endomorphisms, is conjugate to the Lie algebra of a parabolic subgroup over the small field. -/
theorem IsReductive.exists_eq_map_idealLie_attractor (hH : IsReductive k H) (P : BorelTorus k H X)
    (hf : ∀ x, (∀ y, LinearMap.trace F V (f x * f y) = 0) → x = 0)
    {q : LieSubalgebra F (PointDerivation F (F ⊗[k] H))}
    (hq : ∀ x, (∀ y ∈ q, LinearMap.trace F V (f x * f y) = 0) → x ∈ q ∧ IsNilpotent (f x)) :
    ∃ (g : WithConv (F ⊗[k] H →ₐ[F] F)) (l : X →+ ℤ), q.toSubmodule =
      (Submodule.span F (extend F '' (idealLie k (attractorIdeal (innerAction P.torus) l) :
        Set (PointDerivation k H)))).map (lieAdjointRepresentation F (F ⊗[k] H) g) := by
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : IsReduced H := isReduced_of_charZero (k := k)
  obtain ⟨ι, _, R, -, _, ⟨D⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun _ hξ ↦
    hH.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus hξ
  let Ω := AlgebraicClosure F
  have := connectedSpace_tensorProduct k H Ω
  have : ConnectedSpace (PrimeSpectrum (Ω ⊗[F] (F ⊗[k] H))) :=
    (PrimeSpectrum.homeomorphOfRingEquiv
      (Algebra.TensorProduct.cancelBaseChange k F Ω Ω H).toRingEquiv).symm.connectedSpace_iff.1 this
  obtain ⟨g, l, h⟩ := (D.extension F).exists_eq_map_torusRootSpan (Ω := Ω) (fun a ha ↦ by
    obtain ⟨p, hp⟩ := exists_rationalPoint_apply_ne_zero F (fun a ha ↦ by
      by_contra! h
      exact ha (OpenOrbit.eq_zero_of_forall_point (k := k) _ h)) ha
    exact ⟨_, hp⟩) hf hq
  refine ⟨g, l, ?_⟩
  rw [h, RootDecomposition.torusRootSpan_extension F, ← toSubmodule_idealLie_attractor D]
  rfl

end HopfAlgebra
