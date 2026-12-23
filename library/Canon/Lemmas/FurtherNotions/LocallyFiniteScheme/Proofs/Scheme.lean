import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.DerivedGeometry.CoherentSheaves
import Canon.Lemmas.DerivedGeometry.SmoothPoints.AffineOpens
import Canon.Lemmas.InfinityCat.StronglyInitialFullSubcomplex
import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.Proofs.Affine
import Canon.Lemmas.FurtherNotions.LocallyFiniteType.Proofs.SpecLaft

/-!
# Schemes with affine opens almost of finite type

Over a field of characteristic zero, a quasi-compact derived scheme whose affine opens have algebras
almost of finite type is locally almost of finite type as a prestack: it is convergent, and its
points on `n`-truncated algebras commute with filtered colimits. One finite affine cover is enough.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry I*, Chapter 2,
Proposition 3.5.3.

## Main results

* `FurtherNotions.LocallyFiniteScheme.isLocallyAlmostOfFiniteType_of_cover`
* `FurtherNotions.LocallyFiniteScheme.isLocallyAlmostOfFiniteType_of_isQuasiCompactScheme`
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace FurtherNotions.LocallyFiniteScheme

open DerivedGeometry DerivedGeometry.animatedAlgebras DerivedGeometry.Prestack

/-- A quasi-compact derived scheme is covered by a positive number of affine opens. -/
theorem exists_cover_succ {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}
    (hY : IsQuasiCompactScheme Y) :
    ∃ (N : ℕ) (P : Fin (N + 1) → Set (Y.points _⦋0⦌)),
      (∀ i, IsZariskiOpen (animatedAlgebras.piZero k) Y.proj (P i) ∧ IsAffineSubprestack (P i)) ∧
        ∀ z, IsField (pointRing (animatedAlgebras.piZero k) Y.proj z) → ∃ i, z ∈ P i := by
  obtain ⟨hW, n, P, hP, hcov⟩ := hY
  cases n with
  | succ N => exact ⟨N, P, hP, hcov⟩
  | zero =>
    obtain ⟨w, hw⟩ := exists_isStronglyInitial_of_forall_not_isField (isEquivalence_toAnimated k) hW
      fun z hz => (hcov z hz).choose.elim0
    exact ⟨0, fun _ => Set.univ, fun _ => ⟨isZariskiOpen_univ _ _,
      ⟨w, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 trivial⟩,
        InfinityCat.IsStronglyInitial.fullSubcomplex hw _⟩,
      fun _ _ => ⟨0, trivial⟩⟩

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

/-- **A scheme with one finite affine cover by algebras almost of finite type** is locally almost of
finite type. -/
theorem isLocallyAlmostOfFiniteType_of_cover (hY : IsDerivedStack Y.obj) {N : ℕ}
    {P : Fin (N + 1) → Set (Y.points _⦋0⦌)}
    (hP : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) Y.proj (P i))
    (hcov : ∀ z, IsField (pointRing (animatedAlgebras.piZero k) Y.proj z) → ∃ i, z ∈ P i)
    {w : ∀ i, (InfinityCat.fullSubcomplex Y.points (P i) : SSet.{u + 1}) _⦋0⦌}
    (hw : ∀ i, InfinityCat.IsStronglyInitial (w i))
    (hf : ∀ i, IsAlmostFiniteType (Y.proj.app _ (w i).1)) : IsLocallyAlmostOfFiniteType Y := by
  have hT := isEquivalence_toAnimated k
  refine ⟨LanglandsSpectral.isConvergent_of_isPostnikovLocal hT
    (isPostnikovLocal_of_isQuasiCompactScheme hT
      ⟨hY, N + 1, P, fun i => ⟨hP i, w i, hw i⟩, hcov⟩), fun n =>
      preservesFilteredColimitsOfTruncated_iff.2 ?_⟩
  exact isFinitaryAt_of_cover hT hY hP hcov fun i z hz => isFinitaryAt_of_isAffineSubprestack (hP i)
    (hw i) (LocallyFiniteType.isLocallyAlmostOfFiniteType_spec (hf i)) hz

/-- **A quasi-compact derived scheme with affine opens almost of finite type** is locally almost of
finite type. -/
theorem isLocallyAlmostOfFiniteType_of_isQuasiCompactScheme (hY : IsQuasiCompactScheme Y)
    (hf : ∀ y, IsAffineOpenPoint Y y → IsAlmostFiniteType (Y.proj.app _ y)) :
    IsLocallyAlmostOfFiniteType Y := by
  obtain ⟨N, P, hP, hcov⟩ := exists_cover_succ hY
  choose hP w hw using hP
  exact isLocallyAlmostOfFiniteType_of_cover hY.1 hP hcov hw fun i =>
    hf _ ⟨P i, hP i, (w i).2, hw i⟩

end FurtherNotions.LocallyFiniteScheme
