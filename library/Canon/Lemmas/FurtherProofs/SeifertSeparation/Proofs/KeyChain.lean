/-
Every Seifert fibred integral homology sphere is a surgery on the key chain.
-/
import Canon.Lemmas.Aarhus.SeifertHomology
import Canon.Lemmas.FurtherTheory.KeyChainInvariants
import Canon.Lemmas.FurtherTheory.KeyChainLens.Dunk
import Canon.Lemmas.Knot.KeyChainLinking
import Canon.Lemmas.Manifold3.SurgeryGroupLink
import Canon.Lemmas.FurtherProofs.SeifertSeparation.BaseGenus
import Canon.Lemmas.FurtherProofs.SeifertSeparation.KeyLinking
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Manifold3.HomologySphere
import Canon.Manifold3.SeifertInvariants.Proofs
import Canon.Manifold3.SeifertInvariants.Proofs.MarkedPresentation.Exists
import Canon.Surgery.UnknotCharacterisation.Proofs.Diffeomorph

/-!
# Seifert fibred homology spheres are surgeries on the key chain

The base of a Seifert fibred integral homology sphere is a sphere, because the fundamental group of
the base is a quotient of that of the manifold.  So the manifold has the same normalised Seifert
invariants as a surgery on the key chain, and is this surgery.

## Main results

* `FurtherProofs.SeifertSeparation.diffeomorphic_of_hasInvariants`: the invariants determine the
  oriented manifold up to diffeomorphism.
* `FurtherProofs.SeifertSeparation.exists_isChainSurgery`: the surgery.
* `FurtherProofs.SeifertSeparation.abs_euler_mul_prod`: the rational Euler number.
-/

open scoped Manifold ContDiff
open Manifold3 FurtherTheory.KeyChainLens

noncomputable section

namespace FurtherProofs.SeifertSeparation

attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The base of a Seifert fibred integral homology sphere is a sphere. -/
theorem base_eq_sphere (hM : IsIntegralHomologySphere (𝓡 3) M) {S : SeifertFibration M}
    {I : SeifertSymbol} (hI : S.HasInvariants o I) : I.orientableBase = true ∧ I.genus = 0 := by
  obtain ⟨-, _, _, -, _, hH⟩ := hM
  obtain ⟨r, α, β, -, ⟨D⟩⟩ := NormalSurfaces.SeifertClass.exists_markedPresentation hI
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  have hab := (Hurewicz.subsingleton_homology_one_iff ULift.moduleEquiv (D.basePoint : M)).1 hH
  have hg : I.genus = 0 := genus_eq_zero fun f => by
    have h1 : Abelianization.lift (f.comp D.presentation.symm.toMonoidHom) = 1 :=
      MonoidHom.ext fun x => by rw [Subsingleton.elim x 1, map_one, map_one]
    refine MonoidHom.ext fun x => ?_
    have h2 := DFunLike.congr_fun h1 (Abelianization.of (D.presentation x))
    simpa using h2
  refine ⟨?_, hg⟩
  by_contra hb
  have h1 := hI.1
  rw [if_neg hb, hg] at h1
  exact absurd h1.1 (lt_irrefl 0)

/-- **The Seifert invariants determine the manifold**: closed connected smooth manifolds with Seifert
fibrations of the same invariants are related by an orientation-preserving diffeomorphism. -/
theorem diffeomorphic_of_hasInvariants [T2Space M] [CompactSpace M] [ConnectedSpace M] {N : Type}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    [T2Space N] [CompactSpace N] [ConnectedSpace N] {o' : Manifold.Orientation (𝓡 3) N}
    {S : SeifertFibration M} {S' : SeifertFibration N} {I : SeifertSymbol}
    (hI : S.HasInvariants o I) (hI' : S'.HasInvariants o' I) : o.Diffeomorphic o' := by
  obtain ⟨h, hh, -⟩ := hI.exists_homeomorph hI'
  exact diffeomorphic_of_homeomorphPreserves hh

/-- **Every Seifert fibred integral homology sphere is a surgery on the key chain**, with the
coefficients given by the normalised Seifert invariants. -/
theorem exists_isChainSurgery (hM : IsIntegralHomologySphere (𝓡 3) M)
    (S : SeifertFibration M) (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (n : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ) (b : ℤ),
      (∀ i, 0 < q i ∧ q i < p i ∧ IsCoprime (p i : ℤ) (q i)) ∧
        S.HasInvariants o ⟨b, true, 0, Finset.univ.val.map fun i => (p i, q i)⟩ ∧
          IsChainSurgery (Fin.cons (-b) fun i => (p i : ℤ)) (Fin.cons 1 q) o := by
  obtain ⟨-, _, _, -, _, -⟩ := id hM
  obtain ⟨⟨b, ε, g, P⟩, ⟨hn, hI⟩, -⟩ := (existsUnique_normalised_invariants_proved o S).2.2
  obtain ⟨rfl, rfl⟩ : ε = true ∧ g = 0 := base_eq_sphere hM hI
  obtain ⟨r, p, q, rfl⟩ : ∃ (r : ℕ) (p : Fin r → ℕ) (q : Fin r → ℤ),
      P = Finset.univ.val.map fun i => (p i, q i) := by
    obtain ⟨r, V, σ, β, -, -, -, -, -, hp⟩ := hI.2
    exact ⟨r, fun i => (V i.succ).α, fun i => β i.succ, hp⟩
  have hq : ∀ i, 0 < q i ∧ q i < p i ∧ IsCoprime (p i : ℤ) (q i) := fun i =>
    hn (p i, q i) (show (p i, q i) ∈ Finset.univ.val.map fun i => (p i, q i) from
      Multiset.mem_map_of_mem (fun i => (p i, q i)) (Finset.mem_univ_val i))
  refine ⟨r, p, q, b, hq, hI, ?_⟩
  obtain ⟨N, hN⟩ := FurtherTheory.KeyChainLens.exists_isChainSurgery
    (p := Fin.cons (-b) fun i => (p i : ℤ)) (q := Fin.cons 1 q)
    (Fin.cases isCoprime_one_right fun i => (hq i).2.2)
  obtain ⟨T, hT, hN'⟩ := id hN
  obtain ⟨S', hS'⟩ := FurtherTheory.KeyChainInvariants.exists_hasInvariants_keyChain
    (fun i => by have := hq i; omega) hT hN'
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := hN'.pathConnectedSpace
  obtain ⟨φ, hφ⟩ := diffeomorphic_of_hasInvariants hS' hI
  exact hN.of_diffeomorph φ hφ

/-- **The rational Euler number** of a homology sphere that is a surgery on the key chain. -/
theorem abs_euler_mul_prod (hM : IsIntegralHomologySphere (𝓡 3) M) {n : ℕ} {p : Fin n → ℕ}
    {q : Fin n → ℤ} {b : ℤ} (hp : ∀ i, p i ≠ 0)
    (h : IsChainSurgery (Fin.cons (-b) fun i => (p i : ℤ)) (Fin.cons 1 q) o) :
    |(b : ℚ) + ∑ i, (q i : ℚ) / p i| * ∏ i, (p i : ℚ) = 1 := by
  obtain ⟨-, -, -, -, -, hH⟩ := hM
  obtain ⟨T, hT, h⟩ := h
  have h1 := h.firstHomologyOrder_of_star (Knot.linkingNumber_keyChain_zero_succ n)
    (fun i j hij => linkingNumber_keyChain_succ_succ hij) hT
    (fun i => Int.natCast_ne_zero.2 (hp i))
  rw [firstHomologyOrder, Nat.card_of_subsingleton 0, Nat.cast_one] at h1
  rw [← abs_neg, h1]
  simp only [Int.cast_natCast, Nat.abs_cast, Int.cast_neg]
  ring_nf

end FurtherProofs.SeifertSeparation

end
