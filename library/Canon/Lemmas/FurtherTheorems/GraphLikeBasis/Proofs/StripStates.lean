/-
The maps of the Temperley-Lieb category at a banded point, followed by the passage to vectors.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DiagramReading
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.Turnbacks

/-!
# The vectors after a map in the strip over a banded point

A planar matching from `m` to `n` points with an arc between two of the `n` points has an arc
between two neighbours.  Drawn in the strip over a banded point it makes turnbacks at the boundary,
and their vectors are zero.  So only the identity matchings count for the vectors if `m ≤ n`.  The
Jones–Wenzl idempotents see the other side of the morphisms in the same way.

## Main results

* `FurtherTheorems.GraphLikeBasis.toState_comp_stripMap_of_lt`
* `FurtherTheorems.GraphLikeBasis.toState_comp_stripMap`
* `FurtherTheorems.GraphLikeBasis.sum_jonesWenzl_comp_eq_zero`
* `FurtherTheorems.GraphLikeBasis.sum_jonesWenzl_comp`
-/

noncomputable section

open CategoryTheory Function FurtherNotions.PointAction Sum TemperleyLiebB
open Canon (PlanarMatching)
open Canon.TL (basis diagram)
open TemperleyLiebB.Diagram (toMatching)
open WRT (BandedPoints PointStateSpace)

namespace FurtherTheorems.GraphLikeBasis

variable {m n : ℕ}

/-- The generators of the Temperley-Lieb algebra as matchings. -/
theorem toMatching_cupCap (r : ℕ) (hr : r + 1 < n) :
    toMatching (Diagram.cupCap r hr) = PlanarMatching.capCup ⟨r, by omega⟩ := by
  have h : IsCupCapAt (PlanarMatching.capCupPartner ⟨r, by omega⟩ : Fin n ⊕ Fin n → _) r :=
    ⟨hr, by simp [PlanarMatching.capCupPartner], by simp [PlanarMatching.capCupPartner],
      fun k hk hk' => by simp [PlanarMatching.capCupPartner, Fin.ext_iff, hk, hk']⟩
  exact PlanarMatching.ext (IsCupCapAt.eq (isPairing_cupCapPartner r hr)
    (toMatching.symm (PlanarMatching.capCup _)).isPairing (isCupCapAt_cupCapPartner r hr) h)

section Strip

variable {S : BordismB.ExtendedSurface} {B : BandedPoints S} (i : Fin B.count) (c : Fin B.count → ℕ)
  {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {δ : ℂ}
  (hδ : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (hδ0 : δ ≠ 0) (hodd : Odd p)
include hδ hδ0 hodd

/-- The vector after a cap with its cup is zero. -/
theorem toState_comp_stripMap_capCup (r : Fin (n - 1)) :
    toState p A _ ∘ₗ stripMap i c hp hA n n (diagram δ (PlanarMatching.capCup r)) = 0 := by
  refine raw_hom_ext fun F => ?_
  have hn : update c i n i = n := update_self ..
  obtain ⟨G, ⟨ε, hε, hG⟩, h⟩ := (stripMap_capCup hp hA hδ hδ0 hodd (i := i) (c := c)
    (k := ⟨r, by omega⟩) (k' := ⟨r + 1, by omega⟩) r rfl rfl).1 F
  rw [LinearMap.comp_apply, h]
  exact PointStateSpace.mk_eq_zero_of_hasTurnback ⟨i, _, _, ε, rfl, hε, hG⟩

/-- The vector after a matching with an arc at the boundary is zero. -/
theorem toState_comp_stripMap_diagram {D : Diagram m n} (hD : ∃ b b', D.1 (inr b) = inr b') :
    toState p A _ ∘ₗ stripMap i c hp hA m n (diagram δ (toMatching D)) = 0 := by
  obtain ⟨b, b', hb⟩ := hD
  obtain ⟨r, hr, hD⟩ := D.2.exists_inr_succ hb
  have h := diagram_comp (δ := δ) (toMatching D) (toMatching (Diagram.cupCap r hr))
  rw [Diagram.loopCount_toMatching, ← Diagram.toMatching_comp, D.comp_cupCap_of_top_arc r hr hD,
    D.loops_cupCap_of_top_arc r hr hD, pow_one, toMatching_cupCap] at h
  rw [← inv_smul_smul₀ hδ0 (diagram δ (toMatching D)), ← h, map_smul,
    stripMap_comp i c hp hA hδ hδ0, LinearMap.comp_smul, ← LinearMap.comp_assoc,
    toState_comp_stripMap_capCup i c hp hA hδ hδ0 hodd, LinearMap.zero_comp, smul_zero]

/-- **Fewer strands inside than at the boundary** give the vector zero. -/
theorem toState_comp_stripMap_of_lt (hmn : m < n) (g : Canon.TLCat.of δ m ⟶ Canon.TLCat.of δ n) :
    toState p A _ ∘ₗ stripMap i c hp hA m n g = 0 := by
  induction g using hom_induction with
  | zero => simp
  | add f g hf hg => rw [map_add, LinearMap.comp_add, hf, hg, add_zero]
  | smul r D =>
  obtain ⟨D, rfl⟩ := toMatching.surjective D
  rw [map_smul, LinearMap.comp_smul, toState_comp_stripMap_diagram i c hp hA hδ hδ0 hodd
    (exists_inr_inr_of_lt D.2.1 hmn), smul_zero]

/-- **As many strands inside as at the boundary**: only the coefficient of the identity counts. -/
theorem toState_comp_stripMap (g : Canon.TLCat.of δ n ⟶ Canon.TLCat.of δ n) :
    toState p A _ ∘ₗ stripMap i c hp hA n n g =
      (basis δ n n).repr g (PlanarMatching.id n) • toState p A _ := by
  induction g using hom_induction with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, LinearMap.comp_add, hf, hg, map_add, Finsupp.add_apply, add_smul]
  | smul r D =>
  obtain ⟨D, rfl⟩ := toMatching.surjective D
  classical
  have h : (basis δ n n).repr (diagram δ (toMatching D)) (PlanarMatching.id n) =
      if D = Diagram.id n then 1 else 0 := by
    rw [← Diagram.toMatching_id]
    refine (Finsupp.single_apply).trans ?_
    simp only [toMatching.injective.eq_iff]
  rw [map_smul, LinearMap.comp_smul, map_smul, Finsupp.smul_apply, smul_assoc, h]
  congr 1
  split_ifs with hD
  · subst hD
    rw [Diagram.toMatching_id, one_smul]
    exact congrArg (_ ∘ₗ ·) (stripMap_id i c hp hA hδ hδ0 n)
  · rw [toState_comp_stripMap_diagram i c hp hA hδ hδ0 hodd (D.exists_inr_inr_of_ne_id hD),
      zero_smul]

end Strip

section JonesWenzl

variable {K : Type} [Field K] {δ : K}
  (hΔ : ∀ l, l < m → (Polynomial.Chebyshev.S K l).eval δ ≠ 0)
include hΔ

/-- **The Jones–Wenzl idempotents kill** the morphisms to fewer points. -/
theorem sum_jonesWenzl_comp_eq_zero (hnm : n < m) (g : Canon.TLCat.of δ m ⟶ Canon.TLCat.of δ n) :
    (∑ D, (TL.basis K δ m).repr (jonesWenzl K δ m) D • diagram δ (toMatching D)) ≫ g = 0 := by
  obtain ⟨x, rfl⟩ := (reading δ m n).surjective g
  obtain ⟨J, hJ⟩ : ∃ J : TLCat.obj K δ m ⟶ TLCat.obj K δ m, J = jonesWenzl K δ m := ⟨_, rfl⟩
  have hΔ' := fun l hl => (hΔ l hl).isUnit
  have h : J ≫ x = 0 := hJ ▸ compose_eq_zero_of_lt'
    (fun h => by simpa using hΔ' 1 (by omega)) hnm (jonesWenzl K δ m)
    (fun a ha => gen_mul_jonesWenzl hΔ' a ha) x
  rw [← reading_eq_sum hJ, ← reading_comp, h, map_zero]

/-- **The Jones–Wenzl idempotents absorb** the endomorphisms. -/
theorem sum_jonesWenzl_comp (g : Canon.TLCat.of δ m ⟶ Canon.TLCat.of δ m) :
    (∑ D, (TL.basis K δ m).repr (jonesWenzl K δ m) D • diagram δ (toMatching D)) ≫ g =
      (basis δ m m).repr g (PlanarMatching.id m) •
        ∑ D, (TL.basis K δ m).repr (jonesWenzl K δ m) D • diagram δ (toMatching D) := by
  obtain ⟨x, rfl⟩ := (reading δ m m).surjective g
  obtain ⟨J, hJ⟩ : ∃ J : TLCat.obj K δ m ⟶ TLCat.obj K δ m, J = jonesWenzl K δ m := ⟨_, rfl⟩
  have hΔ' := fun l hl => (hΔ l hl).isUnit
  have h : J ≫ x = TL.eps K δ m x • J := hJ ▸ mul_jonesWenzl hΔ' x
  rw [← reading_eq_sum hJ, ← reading_comp, h, map_smul]
  rfl

end JonesWenzl

end FurtherTheorems.GraphLikeBasis
