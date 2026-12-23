/-
Free compositions of the proofs and the official Fuss–Catalan subfactors.
-/
import Canon.Lemmas.Links2.Proofs.FussCatalan.PlanarImage
import Canon.Lemmas.Links2.Proofs.FussCatalan.SmallTower
import Canon.Lemmas.Links2.Proofs.FussCatalan.TowerChange
import Canon.Lemmas.Links2.Proofs.Subfactor.RelativeCommutantLattice
import Canon.Subfactor.Extremal.Proofs.TowerPlanar
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.CompositeModels
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FreeClass

/-!
# Free compositions

The proofs call an inclusion a free composition with loop values `a`, `b` when one of its Jones
towers has the Fuss–Catalan planar algebra as planar algebra. This is the official Fuss–Catalan
subfactor of the indices `b²` and `a²`. For the values `√2` and the golden ratio the proofs also
speak of the inclusions and the lattices with its standard invariant.

## Main results

* `Published2.Links.FussCatalan.isFreeComposition_iff`, `isFreeComposition_iff_small`
* `Published2.Links.FussCatalan.hasFreeInvariant_iff`
* `Published2.Links.FussCatalan.isFreeRealised_iff`
-/

namespace Published2.Links.FussCatalan

open PlanarAlgebraB Subfactor TemperleyLiebB FarTopology.Subfactor
open FarTopology.Subfactor.FreeComposition
open scoped goldenRatio

universe u v w

section Tower

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {δ : ℝ}
  {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {B' : Type v} [Ring B'] [StarRing B'] [Algebra ℂ B'] [StarModule ℂ B']
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
  {T' : ℕ → StarSubalgebra ℂ B'} {e' : ℕ → B'} {tr' : B' →ₗ[ℂ] ℂ}
  {incl : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1))}
  {Φ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
    (fun k => relativeCommutant (T 0) (T k)) incl}

/-- If the planar algebra of one Jones tower is the Fuss–Catalan planar algebra, then so is that of
every other. -/
theorem exists_isFussCatalan {k : ℕ} [NeZero k] {c : Fin k → ℂ}
    {Ψ : ∀ n, FussCatalan ℂ c n →ₗ[ℂ] relativeCommutant (T 0) (T n)}
    (hΦ : IsTowerPlanarAlgebra N M δ T e tr Φ) (hΨ : IsFussCatalan c Φ Ψ)
    (hJ' : IsJonesTower N M T' e' tr') :
    ∃ (incl' : ∀ k, relativeCommutant (T' 0) (T' k) →ₐ[ℂ] relativeCommutant (T' 0) (T' (k + 1)))
      (Φ' : Presentation ℂ (fun k => relativeCommutant (T' 0) (T' k))
        (fun k => relativeCommutant (T' 0) (T' k)) incl')
      (Ψ' : ∀ n, FussCatalan ℂ c n →ₗ[ℂ] relativeCommutant (T' 0) (T' n)),
      IsTowerPlanarAlgebra N M δ T' e' tr' Φ' ∧ IsFussCatalan c Φ' Ψ' := by
  obtain ⟨incl', Φ', hΦ', -⟩ :=
    exists_isTowerPlanarAlgebra_of_isExtremal hΦ.1.2.1 hΦ.1.2.2.1 hΦ.1.2.2.2 hJ'
  obtain ⟨θ, hθ⟩ := exists_starAlgEquiv_toFun hΦ hΦ'
  refine ⟨incl', Φ', fun n => (θ n).toAlgEquiv.toLinearMap.comp (Ψ n), hΦ',
    ⟨?_, fun n w hw => ?_⟩, fun n x => ?_, fun n => (θ n).surjective.comp (hΨ.surjective n),
    fun n x => ?_⟩
  · show θ 0 (Ψ 0 1) = 1
    rw [hΨ.isPlanarMorphism.1, map_one]
  · show θ n (Ψ n _) = _
    rw [hΨ.isPlanarMorphism.2, hθ, TangleB.relabel_relabel]
    rfl
  · show θ n (Ψ n _) = star (θ n (Ψ n x))
    rw [hΨ.map_adjoint, map_star]
  · rw [← hΨ.map_eq_zero_iff]
    exact map_eq_zero_iff (θ n) (θ n).injective

end Tower

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {a b : ℝ}

/-- An inclusion is a free composition of the proofs with positive loop values `a`, `b` exactly if
it is the official Fuss–Catalan subfactor of the indices `b²`, `a²` and the larger factor has a copy
in the lowest universe. -/
theorem isFreeComposition_iff_small (ha : 0 < a) (hb : 0 < b) :
    IsFreeComposition a b N M ↔
      IsFussCatalanSubfactor (b ^ 2) (a ^ 2) N M ∧ Small.{0} M.toStarSubalgebra := by
  rw [IsFussCatalanSubfactor, Real.sqrt_sq ha.le, Real.sqrt_sq hb.le, mul_comm b a]
  constructor
  · rintro ⟨B, _, _, _, _, T, e, tr, incl, Φ, Ψ, h⟩
    obtain ⟨hΦ, hΨ⟩ := isFussCatalanImage_iff.1 h
    obtain ⟨hJ, hext, hδ, hidx⟩ := hΦ.1
    obtain ⟨B', i₁, i₂, i₃, i₄, T', e', tr', hJ'⟩ :=
      (exists_presentation_relativeCommutant_proved.{u, 0} N M hext.1 hext.2.1 hext.2.2.1 hext
        (a * b) hδ hidx).1
    exact ⟨⟨B', i₁, i₂, i₃, i₄, T', e', tr', exists_isFussCatalan hΦ hΨ hJ'⟩,
      small_of_isJonesTower hJ⟩
  · rintro ⟨⟨B, _, _, _, _, T, e, tr, incl, Φ, Ψ, hΦ, hΨ⟩, _⟩
    obtain ⟨B', i₁, i₂, i₃, i₄, T', e', tr', hJ'⟩ := exists_isJonesTower_small.{u, 0} hΦ.1.1
    obtain ⟨incl', Φ', Ψ', h⟩ := exists_isFussCatalan hΦ hΨ hJ'
    exact ⟨B', i₁, i₂, i₃, i₄, T', e', tr', incl', Φ', Ψ', isFussCatalanImage_iff.2 h⟩

/-- **On a Hilbert space of the lowest universe the free compositions of the proofs** with positive
loop values `a`, `b` are the official Fuss–Catalan subfactors of the indices `b²`, `a²`. -/
theorem isFreeComposition_iff {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} (ha : 0 < a) (hb : 0 < b) :
    IsFreeComposition a b N M ↔ IsFussCatalanSubfactor (b ^ 2) (a ^ 2) N M :=
  (isFreeComposition_iff_small ha hb).trans (and_iff_left inferInstance)

/-- Every free composition of the proofs has the standard invariant of every official Fuss–Catalan
subfactor of the same indices. -/
theorem haveIsomorphicStandardInvariants {K : Type v} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {P Q : VonNeumannAlgebra K} (ha : 0 < a) (hb : 0 < b)
    (h : IsFreeComposition a b N M) (h' : IsFussCatalanSubfactor (b ^ 2) (a ^ 2) P Q) :
    HaveIsomorphicStandardInvariants N M P Q := by
  rw [IsFussCatalanSubfactor, Real.sqrt_sq ha.le, Real.sqrt_sq hb.le, mul_comm b a] at h'
  obtain ⟨B, _, _, _, _, T, e, tr, incl, Φ, Ψ, hI⟩ := h
  obtain ⟨B', _, _, _, _, T', e', tr', incl', Φ', Ψ', hI'⟩ := h'
  have hJ := hI.planar.1.1
  have hJ' := hI'.1.1.1
  obtain ⟨𝔄, i₁, i₂, i₃, i₄, G, hG⟩ := SmallIndexSubfactors.exists_standardInvariant
    hJ.isIIOneFactor_fst hJ.isIIOneFactor_snd hJ.le hJ.index_ne_top
  obtain ⟨𝔅, j₁, j₂, j₃, j₄, G', hG'⟩ := SmallIndexSubfactors.exists_standardInvariant
    hJ'.isIIOneFactor_fst hJ'.isIIOneFactor_snd hJ'.le hJ'.index_ne_top
  exact ⟨𝔄, 𝔅, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, G, G', hG, hG',
    ((isomorphic_lattice_of_isStandardInvariant hJ hG).symm.trans
      (hI.isomorphic_lattice (isFussCatalanImage_iff.2 hI'))).trans
      (isomorphic_lattice_of_isStandardInvariant hJ' hG')⟩

/-- **The inclusions with the invariant of the free composition** in the proofs are those whose
standard invariant is isomorphic or dual to that of an official Fuss–Catalan subfactor of the
indices `2` and `φ²`, for the golden ratio `φ`. -/
theorem hasFreeInvariant_iff : HasFreeInvariant N M ↔
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (P Q : VonNeumannAlgebra K), IsFussCatalanSubfactor 2 (φ ^ 2) P Q ∧
        (HaveIsomorphicStandardInvariants P Q N M ∨ HaveDualStandardInvariants P Q N M) := by
  have h2 : 0 < √2 := Real.sqrt_pos.2 two_pos
  have h2' : √2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  constructor
  · rintro ⟨K, i₁, i₂, i₃, P, Q, hfree, -, h⟩
    exact ⟨K, i₁, i₂, i₃, P, Q,
      h2' ▸ ((isFreeComposition_iff_small Real.goldenRatio_pos h2).1 hfree).1, h⟩
  · rintro ⟨K, _, _, _, P, Q, hPQ, h⟩
    obtain ⟨K₀, i₁, i₂, i₃, P₀, Q₀, hfree, hN, hM, hirr, hidx, -, -, hT⟩ :=
      exists_models_three_add_sqrt_five.{u} (Or.inr ⟨rfl, rfl⟩)
    have hiso : HaveIsomorphicStandardInvariants P₀ Q₀ P Q :=
      haveIsomorphicStandardInvariants Real.goldenRatio_pos h2 hfree (by rwa [h2'])
    refine ⟨K₀, i₁, i₂, i₃, P₀, Q₀, hfree, ⟨hN, hM, hirr, hidx, hT⟩,
      h.imp (fun h => ?_) fun h => ?_⟩
    · exact SmallIndexSubfactors.haveIsomorphic_trans hiso h
    · obtain ⟨-, 𝔅, -, -, -, -, j₁, j₂, j₃, j₄, -, G, -, hG, -⟩ := id h
      exact SmallIndexSubfactors.haveDual_congr h (SmallIndexSubfactors.haveIsomorphic_symm hiso)
        ⟨𝔅, 𝔅, j₁, j₂, j₃, j₄, j₁, j₂, j₃, j₄, G, G, hG, hG,
          SmallIndexSubfactors.standardInvariant_isomorphic hG hG⟩

/-- **The lattices realised by a free composition** in the proofs are the standard invariants of the
official Fuss–Catalan subfactors of the indices `2` and `φ²`, for the golden ratio `φ`. -/
theorem isFreeRealised_iff {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    (L : LambdaLattice 𝔄) : IsFreeRealised.{u} L ↔
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (N M : VonNeumannAlgebra K), IsFussCatalanSubfactor 2 (φ ^ 2) N M ∧
        IsStandardInvariant N M L.toCommutingSquareLattice := by
  have h2 : 0 < √2 := Real.sqrt_pos.2 two_pos
  have h2' : √2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  constructor
  · rintro ⟨K, i₁, i₂, i₃, N, M, hfree, h⟩
    exact ⟨K, i₁, i₂, i₃, N, M,
      h2' ▸ ((isFreeComposition_iff_small Real.goldenRatio_pos h2).1 hfree).1, h⟩
  · rintro ⟨K, _, _, _, N, M, hNM, hL⟩
    obtain ⟨K₀, i₁, i₂, i₃, N₀, M₀, hfree, -⟩ :=
      exists_models_three_add_sqrt_five.{u} (Or.inr ⟨rfl, rfl⟩)
    have hiso : HaveIsomorphicStandardInvariants N₀ M₀ N M :=
      haveIsomorphicStandardInvariants Real.goldenRatio_pos h2 hfree (by rwa [h2'])
    obtain ⟨𝔅, ℭ, _, _, _, _, _, _, _, _, G, G', hG, hG', hiso⟩ := hiso
    refine ⟨K₀, i₁, i₂, i₃, N₀, M₀, hfree, ?_⟩
    obtain ⟨B, _, _, _, _, T, e, tr, hJ, -⟩ := hG.2
    have h := (RelativeCommutantLattice.isStandardInvariant_iff_isomorphic_lattice hJ G).1 hG
    exact (RelativeCommutantLattice.isStandardInvariant_iff_isomorphic_lattice hJ _).2
      (((SmallIndexSubfactors.standardInvariant_isomorphic hL hG').trans hiso.symm).trans h)

end Published2.Links.FussCatalan
