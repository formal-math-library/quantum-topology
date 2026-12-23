/-
Lemmas only: maps of hat chains as sums over all generators.
-/
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.PlusCycles

/-!
# Maps of hat chains as sums

A chain of the level zero on a set of generators is a function on all generators, and the value of a
map of such chains is a finite sum over the generators.

## Main results

* `FurtherProofs.OpenBook.levelMap_hat_apply`: the value of a map.
* `FurtherProofs.OpenBook.mem_range_levelMap_hat`: the chains in the range of a map.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels
open FurtherProofs.ContactClass FurtherProofs.FloerNaturality FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (discs)
open FloerTheory.TriangleEdges (cornerSum)

noncomputable section

namespace FurtherProofs.OpenBook

section Sums

variable {G G' : Type*} [Fintype G] [Finite G'] (c : G → G' → ℤ → ZMod 2) {S : Set G} {S' : Set G'}

omit [Fintype G] [Finite G'] in
/-- The products with one generator of the level zero in the corner. -/
theorem cornerSum_single_zero {B : Type*} (a : G → B → G' → ℤ → ZMod 2) (y : B) (x : G) (v : G')
    (n : ℤ) : cornerSum a (Finsupp.single (y, ⟨0, mem_Iic.2 le_rfl⟩) 1) x v n = a x y v n := by
  simp [cornerSum]

/-- **The value of a map of hat chains.** -/
theorem levelMap_hat_apply (v : S × Flavour.hat.levels →₀ ZMod 2) (y : S')
    (k : Flavour.hat.levels) :
    levelMap (restrictCoeff c S S') Flavour.hat.levels v (y, k) =
      ∑ x, hatPart S v x * c x y 0 := by
  classical
  have : Finite S' := Finite.of_injective (fun x : S' => (x : G')) Subtype.val_injective
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v v' h h' => simp [h, h', add_mul, Finset.sum_add_distrib]
  | single p r =>
    rw [← Finsupp.smul_single_one, map_smul, map_smul, Finsupp.smul_apply,
      levelMap_hat_single_apply, hatPart_single, smul_eq_mul]
    simp [Finsupp.single_apply, restrictCoeff]

/-- The value of a map to all hat chains. -/
theorem hatPart_levelMap (v : S × Flavour.hat.levels →₀ ZMod 2) (y : G') :
    hatPart univ (levelMap (restrictCoeff c S univ) Flavour.hat.levels v) y =
      ∑ x, hatPart S v x * c x y 0 :=
  (hatPart_apply (⟨y, trivial⟩ : (univ : Set G'))).trans (levelMap_hat_apply c v _ _)

/-- **The chains in the range** of a map of all hat chains. -/
theorem mem_range_levelMap_hat (v : ↥(univ : Set G') × Flavour.hat.levels →₀ ZMod 2) :
    v ∈ LinearMap.range (levelMap (restrictCoeff c univ univ) Flavour.hat.levels) ↔
      ∃ u : G → ZMod 2, ∀ y, hatPart univ v y = ∑ x, u x * c x y 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨hatPart univ u, hatPart_levelMap c u⟩
  · rintro ⟨u, hu⟩
    obtain ⟨w, hw⟩ := exists_hatPart_eq (S := (univ : Set G))
      (t := Finsupp.equivFunOnFinite.symm u) fun _ _ => trivial
    refine ⟨w, Finsupp.ext fun ⟨y, k, hk⟩ => ?_⟩
    obtain rfl : k = 0 := hk
    rw [levelMap_hat_apply, hw, ← hatPart_apply, hu]
    rfl

end Sums

section Cycles

variable {N : ℕ} {D : MultiDiagram N} {i j : Fin N} {hij : i ≠ j} {S : Set (D.Generator i j)}

/-- The generators of a homogeneous chain are joined by classes. -/
theorem IsHomogeneousChain.exists_class (hk : D.k = 1) (m : Fin D.k) {n : ℕ}
    {v : S × Flavour.hat.levels →₀ ZMod 2} (hv : IsHomogeneousChain (D.pair i j hij) n v)
    {p q : D.Generator i j} (hp : hatPart S v p ≠ 0) (hq : hatPart S v q ≠ 0) :
    ∃ (φ : D.DiscClass p q) (k l : ℤ),
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ (2 * l + n * k) ∧
        IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) φ l := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have hS : ∀ {p : D.Generator i j}, hatPart S v p ≠ 0 →
      ∃ hp : p ∈ S, ((⟨p, hp⟩ : S), (⟨0, rfl⟩ : Flavour.hat.levels)) ∈ v.support := fun {p} hp => by
    by_cases h : p ∈ S
    · exact ⟨h, Finsupp.mem_support_iff.2 ((hatPart_apply (⟨p, h⟩ : S)).symm.trans_ne hp)⟩
    · exact absurd (hatPart_of_notMem h) hp
  obtain ⟨_, hp⟩ := hS hp
  obtain ⟨_, hq⟩ := hS hq
  obtain ⟨k, φ, μ, l, hμ, hl, e⟩ := hv _ hp _ hq
  let _ : Unique (Fin D.k) := ⟨⟨m⟩, fun _ => Subsingleton.elim _ _⟩
  refine ⟨φ, k, l m, ?_, hl m⟩
  rwa [e, maslovDifference, Fintype.sum_unique, show default = m from rfl, add_sub_cancel]

/-- A cycle on a closed set of generators is a cycle of the complex of all generators. -/
theorem sum_hatPart_mul_discs [Fintype (D.Generator i j)] {m : Fin D.k}
    (hS : IsClassClosed (D.pair i j hij) S) {P : D.PathOn} {x : S × Flavour.hat.levels →₀ ZMod 2}
    (hx : pathDifferential m .hat S P x = 0) (y : D.Generator i j) :
    ∑ p, hatPart S x p * discs m P p y 0 = 0 := by
  by_cases hy : y ∈ S
  · exact (levelMap_hat_apply (discs m P) x (⟨y, hy⟩ : S) ⟨0, rfl⟩).symm.trans
      (DFunLike.congr_fun hx _)
  · refine Finset.sum_eq_zero fun p _ => ?_
    by_contra h
    refine hy ((hS p y (FlavourLevels.nonempty_cls_of_count_ne_zero (D := D.pair i j hij)
      (right_ne_zero_of_mul h))).1 ?_)
    by_contra hp
    exact left_ne_zero_of_mul h (hatPart_of_notMem hp)

end Cycles

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
