/-
The Seifert manifolds over the sphere with three slopes as Seifert fibred manifolds.
-/
import Canon.Lemmas.FurtherTheory.SeifertThree.Filling
import Canon.Lemmas.FurtherTheory.SeifertThree.Multiplicities
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold3.DehnFillingUnique
import Canon.Lemmas.Manifold3.SeifertBlocks.Fibration
import Canon.Lemmas.Manifold3.SeifertBlocks.KeyChain
import Canon.Lemmas.Manifold3.SeifertFibred.ExistsNormalised
import Canon.Lemmas.Surface.PuncturedPlaneSphere

/-!
# Three slopes over the sphere

The manifold `M(0, 0; q₀, q₁, q₂)` has Seifert blocks with the slopes `q i`, hence a Seifert
fibration over the sphere whose exceptional fibres have the denominators of the slopes as
multiplicities.

## Main results

* `FurtherTheory.exists_seifertBlocks_of_isSeifertManifold`
* `FurtherTheory.exists_hasInvariants_of_isSeifertManifold`
-/

open Manifold3 Topology
open scoped Manifold ContDiff

namespace FurtherTheory

/-- The data of a Seifert manifold determine it up to homeomorphism. -/
private theorem nonempty_homeomorph {g : ℤ} {b : ℕ} {r : List ℚ} {X X' : Type*}
    [TopologicalSpace X] [TopologicalSpace X'] (h : IsSeifertManifold g b r X)
    (h' : IsSeifertManifold g b r X') : Nonempty (X ≃ₜ X') := by
  obtain ⟨Y, _, j, f, hj, hf, hker⟩ := h
  obtain ⟨Y', _, j', f', hj', hf', hker'⟩ := h'
  obtain ⟨e, he⟩ := hj.exists_homeomorph hj'
  exact ⟨hf.homeomorphOfKerEq (hf'.comp e.isQuotientMap) fun y y' => by
    simp only [Function.comp_apply, hker, hker', ← he, e.injective.eq_iff]⟩

/-- **Blocks from three slopes.** The manifold `M(0, 0; q₀, q₁, q₂)` is a closed manifold with
Seifert blocks of the slopes `q i`. -/
theorem exists_seifertBlocks_of_isSeifertManifold (q : Fin 3 → ℚ) {X : Type*} [TopologicalSpace X]
    (h : IsSeifertManifold 0 0 [q 0, q 1, q 2] X) :
    T2Space X ∧ CompactSpace X ∧ ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) X)
      (_ : IsManifold (𝓡 3) ∞ X) (o : Manifold.Orientation (𝓡 3) X) (a b : Fin 3 → ℤ),
      Nonempty (SeifertBlocks o (fun i => (q i).num) (fun i => ((q i).den : ℤ)) a b) := by
  have hq : ∀ i, IsCoprime (q i).num ((q i).den : ℤ) := fun i =>
    Int.isCoprime_iff_nat_coprime.2 (by simpa using (q i).reduced)
  choose u v huv using hq
  obtain ⟨M, _, _, _, _, _, o, ⟨B⟩⟩ := KeyChain.exists_seifertBlocks (fun i => (q i).num)
    (fun i => ((q i).den : ℤ)) (fun i => -v i) u fun i => by linarith [huv i]
  have hM := isSeifertManifold_of_seifertBlocks B fun i => by exact_mod_cast (q i).pos
  simp only [Int.cast_natCast, Rat.num_div_den] at hM
  obtain ⟨e⟩ := nonempty_homeomorph h hM
  refine ⟨e.symm.t2Space, e.symm.compactSpace, ?_⟩
  let _ := e.chartedSpacePullback (H := EuclideanSpace ℝ (Fin 3))
  have := e.isManifold_pullback (𝓡 3) ∞
  let Φ := e.diffeomorphPullback (𝓡 3) ∞
  have hΦ := o.preserves_comap Φ (Φ.contMDiff.of_le (by simp))
    fun x => (Φ.isLocalDiffeomorph x).bijective_mfderiv (by simp)
  exact ⟨_, inferInstance, _, _, _, ⟨B.map Φ.symm hΦ.diffeomorph_symm⟩⟩

/-- **Three slopes over the sphere.** The manifold `M(0, 0; q₀, q₁, q₂)` has a Seifert fibration
over the sphere whose normalised symbol has the denominators of the slopes as multiplicities. -/
theorem exists_hasInvariants_of_isSeifertManifold (q : Fin 3 → ℚ) {X : Type*} [TopologicalSpace X]
    (h : IsSeifertManifold 0 0 [q 0, q 1, q 2] X) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) X) (_ : IsManifold (𝓡 3) 1 X)
      (o : Manifold.Orientation (𝓡 3) X) (S : SeifertFibration X) (I : SeifertSymbol),
      I.IsNormalised ∧ S.HasInvariants o I ∧ I.orientableBase = true ∧ I.genus = 0 ∧
        I.pairs.map Prod.fst = (Finset.univ.val.map fun i => (q i).den).filter (· ≠ 1) := by
  obtain ⟨_, _, _, _, o, a, b, ⟨B⟩⟩ := exists_seifertBlocks_of_isSeifertManifold q h
  obtain ⟨S, V, ⟨e⟩, -, hα, hV, hreg⟩ := B.exists_seifertFibration_tubes
    (fun i => by exact_mod_cast (q i).pos) (SeifertBlocks.isOrientableManifold_of_orientation o)
  have hB : ConnectedSpace (Quotient S.fibres) :=
    e.symm.surjective.connectedSpace e.symm.continuous
  have : ConnectedSpace X := by
    refine connectedSpace_iff_univ.2 (IsCoinducing.isConnected_preimage_of_isClosed (fun y => ?_)
      S.isOpenQuotientMap_fibreMk.isQuotientMap.isCoinducing isClosed_univ isConnected_univ)
    obtain ⟨x, rfl⟩ := S.fibreMk_surjective y
    obtain ⟨c⟩ := S.isCircle _ (S.fibres.mem_classes x)
    rw [show S.fibreMk ⁻¹' {S.fibreMk x} = {z | S.fibres z x} from
      Set.ext fun z => S.fibreMk_eq_iff]
    exact isConnected_iff_connectedSpace.2 (c.symm.surjective.connectedSpace c.symm.continuous)
  obtain ⟨I, ⟨hI, hS⟩, -⟩ := S.existsUnique_normalised o
  obtain ⟨h1, h2⟩ := Surface.closedType_unique (b := I.orientableBase) (b' := true) hS.1
    (Surface.isOfType_onePoint_complex.of_homeomorph e.symm)
  refine ⟨_, inferInstance, o, S, I, hI, hS, h1, h2, ?_⟩
  rw [map_fst_pairs_eq hS (V := fun i : Fin 3 => V i.succ)
    (fun i k hik => hV ((Fin.succ_injective 3).ne hik)) hreg]
  simp only [fun i => Int.natCast_inj.1 (hα i)]

end FurtherTheory
