/-
The projections and inclusions of the factors of a group on the complexifications.
-/
import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.Lemmas.FurtherProofs.CompactFactors.Products
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Lie.Ideal

/-!
# Factors of the complexification

If a group is a product, the projections to the factors and the inclusions of the factors extend to
the complexifications, and the Lie algebra of a factor is an ideal.

## Main results

* `FurtherProofs.CompactFactors.exists_factorMaps`
* `FurtherProofs.CompactFactors.exists_lieIdeal_eq_range`
-/

open Coalgebra HopfAlgebra WithConv

namespace FurtherProofs.CompactFactors

variable {J : Type*}

/-- The projections to the factors and the inclusions of the factors, on the complexifications. -/
theorem exists_factorMaps [DecidableEq J] {G : Type*} [Group G] [TopologicalSpace G] {A : Type*}
    [CommRing A] [HopfAlgebra ℂ A] {ι : G →* WithConv (A →ₐ[ℂ] ℂ)} {K : J → Type*}
    [∀ j, Group (K j)] [∀ j, TopologicalSpace (K j)] {B : J → Type*} [∀ j, CommRing (B j)]
    [∀ j, HopfAlgebra ℂ (B j)] {κ : ∀ j, K j →* WithConv (B j →ₐ[ℂ] ℂ)} (hι : IsComplexification ι)
    (hκ : ∀ j, IsComplexification (κ j)) (e : G ≃ₜ* ∀ j, K j) :
    ∃ (p : ∀ j, B j →ₐc[ℂ] A) (s : ∀ j, A →ₐc[ℂ] B j),
      (∀ j g x, (ι g).ofConv (p j x) = (κ j (e g j)).ofConv x) ∧ (∀ j x, s j (p j x) = x) ∧
      ∀ i j, i ≠ j → ∀ x, s i (p j x) = algebraMap ℂ (B i) (counit x) := by
  choose p hp using fun j => exists_bialgHom hι (hκ j) (q := (Pi.evalMonoidHom K j).comp
    e.toMulEquiv.toMonoidHom) ((continuous_apply j).comp e.continuous)
  choose s hs using fun j => exists_bialgHom (hκ j) hι (q := e.symm.toMulEquiv.toMonoidHom.comp
    (MonoidHom.mulSingle K j)) (e.symm.continuous.comp (continuous_mulSingle j))
  have hsp (i j k x) : (κ i k).ofConv (s i (p j x)) = (κ j (Pi.mulSingle i k j)).ofConv x := by
    rw [hs, hp]
    exact congrArg (fun k => (κ j (k j)).ofConv x) (e.apply_symm_apply _)
  refine ⟨p, s, hp, fun j x => (hκ j).injective (funext fun k => (hsp j j k x).trans ?_),
    fun i j hij x => (hκ i).injective (funext fun k => (hsp i j k x).trans ?_)⟩
  · rw [Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne hij.symm, map_one]
    exact ((κ i k).ofConv.commutes _).symm

variable {k A : Type*} [Field k] [CommRing A] [HopfAlgebra k A] {B : J → Type*}
  [∀ j, CommRing (B j)] [∀ j, HopfAlgebra k (B j)] {p : ∀ j, B j →ₐc[k] A} {s : ∀ j, A →ₐc[k] B j}

/-- Point derivations with the same values on the images of homomorphisms into `A` are equal, if
points of `A` with values in the dual numbers are. -/
theorem pointDerivation_ext
    (hp : ∀ v w : A →ₐ[k] DualNumber k, (∀ j x, v (p j x) = w (p j x)) → v = w)
    {D D' : PointDerivation k A}
    (h : ∀ j, PointDerivation.map (p j) D = PointDerivation.map (p j) D') : D = D' := by
  let f (D : PointDerivation k A) : A →ₐ[k] DualNumber k :=
    AlgHom.ofLinearMap
      ((TrivSqZeroExt.inlAlgHom k k k).toLinearMap ∘ₗ counit (R := k) (A := A) +
        (TrivSqZeroExt.inrHom k k) ∘ₗ (PointDerivation.toForm k A D))
      (by simp [PointDerivation.toForm_one]) fun a b => by
        ext <;> simp [PointDerivation.toForm_mul, mul_comm]
  have hf (D a) : (f D a).snd = PointDerivation.toForm k A D a := by simp [f]
  have hf' (D a) : (f D a).fst = counit (R := k) a := by simp [f]
  refine PointDerivation.ext fun a => ?_
  rw [← hf, ← hf, hp (f D) (f D') fun j x => TrivSqZeroExt.ext (by rw [hf', hf']) ?_]
  rw [hf, hf, ← PointDerivation.toForm_map, h, PointDerivation.toForm_map]

/-- The Lie algebra of a factor is an ideal: the common kernel of the maps to the other factors. -/
theorem exists_lieIdeal_eq_range
    (hp : ∀ v w : A →ₐ[k] DualNumber k, (∀ j x, v (p j x) = w (p j x)) → v = w)
    (hps : ∀ j x, s j (p j x) = x)
    (hps' : ∀ i j, i ≠ j → ∀ x, s i (p j x) = algebraMap k (B i) (counit x)) (j : J) :
    ∃ I : LieIdeal k (PointDerivation k A),
      (I : Set (PointDerivation k A)) = Set.range (PointDerivation.map (s j)) := by
  have h0 (i) (hi : i ≠ j) (η) : PointDerivation.map (p i) (PointDerivation.map (s j) η) = 0 :=
    PointDerivation.ext fun x => by
      rw [PointDerivation.toForm_map, PointDerivation.toForm_map, hps' j i hi.symm,
        Algebra.algebraMap_eq_smul_one, map_smul, PointDerivation.toForm_one, smul_zero, map_zero,
        LinearMap.zero_apply]
  refine ⟨⨅ i : {i // i ≠ j}, (PointDerivation.map (p i)).ker, Set.ext fun D => ?_⟩
  rw [SetLike.mem_coe, LieSubmodule.mem_iInf]
  refine ⟨fun h => ⟨PointDerivation.map (p j) D, pointDerivation_ext hp fun i => ?_⟩, ?_⟩
  · rcases eq_or_ne i j with rfl | hi
    · exact PointDerivation.ext fun x => by
        rw [PointDerivation.toForm_map, PointDerivation.toForm_map, hps]
    · rw [h0 i hi]
      exact (h ⟨i, hi⟩).symm
  · rintro ⟨η, rfl⟩ i
    exact h0 i i.2 η

end FurtherProofs.CompactFactors
