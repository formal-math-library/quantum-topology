/-
The Drinfeld lattice of the h-adic quantum group by its defects at sets of legs.
-/
import Canon.Export.QuantumGroup.DrinfeldTraceVanishing.Proofs
import Canon.Other.Proofs.Lemmas.Algebra.SubsetDefect
import Canon.Other.Proofs.Lemmas.Algebra.TensorLegs.Words

/-!
# The Drinfeld lattice by the defects at sets of legs

The official Drinfeld lattice asks that the `n`-th defect be divisible by `h ^ n`.  The defect at a
set `S` of legs of a larger completed tensor power is the defect with `|S|` legs, placed in the legs
of `S`, so it is divisible by `h ^ |S|` for the elements of the lattice.

## Main definitions

* `Published2.Links.DrinfeldLattice.place`: a completed tensor power in some of the legs of another
  one.

## Main statements

* `Published2.Links.DrinfeldLattice.place_qMap`: the defects are placed.
* `Published2.Links.DrinfeldLattice.strongLattice_eq_drinfeldLattice`: the two conditions agree.
-/

noncomputable section

open PowerSeries QuantumGroup Export Export.DrinfeldLattice
open scoped TensorProduct

namespace Published2.Links.DrinfeldLattice

section Place

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A] {m n : ℕ}

/-- A completed tensor power in some of the legs of another one. -/
def place (σ : Fin m ↪ Fin n) : Power k A m →ₐ[k⟦X⟧] Power k A n :=
  Hadic.completionMap k (Canon.placeLegs (k := k⟦X⟧) (A := A) σ)

/-- The value of `place` at a pure tensor. -/
theorem place_pure (σ : Fin m ↪ Fin n) (e : Fin m → A) :
    place σ (pure k e) = pure k (Function.extend σ e 1) := by
  refine (Hadic.completionMap_toCompletion k _ _).trans ?_
  rw [Canon.LegMerge.placeLegs_tprod_extend]

/-- The sum over the legs `l` of `T` of the pure tensors with `x` in the leg `l`, `b` in the legs of
`T` before it and `c` in those after it. -/
def legSum (T : Finset (Fin n)) (b x c : A) : Power k A n :=
  ∑ l ∈ T, pure k fun j => if j = l then x else if j ∈ T then if j < l then b else c else 1

/-- The sum over all legs goes to the sum over the legs that are kept. -/
theorem gMap_sum (ε : A →ₐ[k⟦X⟧] k⟦X⟧) (T : Finset (Fin n)) {b x c : A} (hb : ε b = 1)
    (hx : ε x = 0) (hc : ε c = 1) :
    gMap ε T (∑ l : Fin n, pure k fun j => if j < l then b else if j = l then x else c) =
      legSum T b x c := by
  classical
  have h1 : ∀ {y : A}, ε y = 1 → augUnit k ε y = 1 := fun hy => by
    rw [augUnit_apply, hy, map_one]
  rw [map_sum, legSum, ← Finset.sum_subset (Finset.subset_univ T) fun l _ hl => ?_]
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [gMap_pure]
    congr 1 with j
    by_cases hj : j = l
    · subst hj
      simp [hl]
    · simp only [if_neg hj]
      split_ifs <;> simp [h1 hb, h1 hc]
  · rw [gMap_pure]
    refine (congrArg (Hadic.toCompletion k _) (MultilinearMap.map_coord_zero _ l ?_)).trans
      (map_zero _)
    rw [if_neg hl, if_neg (lt_irrefl l), if_pos rfl, augUnit_apply, hx, map_zero]

/-- The sums over legs are placed. -/
theorem place_legSum (σ : Fin m ↪ Fin n) (hσ : StrictMono σ) (T : Finset (Fin m)) (b x c : A) :
    place σ (legSum (k := k) T b x c) = legSum (T.map σ) b x c := by
  rw [legSum, legSum, map_sum, Finset.sum_map]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [place_pure]
  congr 1 with j
  by_cases hj : ∃ i, σ i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [σ.injective.extend_apply]
    simp [hσ.lt_iff_lt]
  · rw [Function.extend_apply' _ _ _ hj, if_neg fun h => hj ⟨l, h.symm⟩,
      if_neg fun h => hj (by simpa using (Finset.mem_map.1 h).imp fun i hi => hi.2), Pi.one_apply]

/-- A map that places the values of `gMap` places those of `qMap`. -/
theorem place_qMap (ε : A →ₐ[k⟦X⟧] k⟦X⟧) (σ : Fin m ↪ Fin n) {u : Power k A m} {v : Power k A n}
    (h : ∀ T, place σ (gMap ε T u) = gMap ε (T.map σ) v) (S : Finset (Fin m)) :
    place σ (qMap ε S u) = qMap ε (S.map σ) v := by
  classical
  refine (Canon.subsetDefect_eq_of_sum_powerset (g := fun T => gMap ε (T.map σ) v)
    (f := fun T => place σ (qMap ε T u)) fun U _ => ?_).symm.trans
      (Canon.subsetDefect_eq_of_sum_powerset (f := fun T => qMap ε (T.map σ) v) fun U _ => ?_)
  · rw [← map_sum, sum_powerset_qMap, h]
  · rw [← sum_powerset_qMap, Finset.map_eq_image, Finset.powerset_image,
      Finset.sum_image fun a _ b _ hab => Finset.image_injective σ.injective hab]
    simp only [Finset.map_eq_image]

end Place

section Quantum

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {C : CartanDatum I} {t : k⟦X⟧}
  {m n : ℕ}

/-- The values of the iterated coproducts on the generators, in some of the legs. -/
theorem gMap_iteratedComul (T : Finset (Fin n)) (i : I) :
    gMap (UhB.counit k C t) T (iteratedComul k C t n (UhB.E k C t i)) =
        legSum T (UhB.K k C t i : UhB k C t) (UhB.E k C t i) 1 ∧
      gMap (UhB.counit k C t) T (iteratedComul k C t n (UhB.F k C t i)) =
        legSum T 1 (UhB.F k C t i) (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) ∧
      gMap (UhB.counit k C t) T (iteratedComul k C t n (UhB.H k C t i)) =
        legSum T 1 (UhB.H k C t i) 1 := by
  obtain ⟨hE, hF, hH, -, -⟩ := iteratedComul_values (k := k) (C := C) (t := t) n i
  refine ⟨?_, ?_, ?_⟩
  · rw [hE]
    exact gMap_sum _ T (UhB.counit_K k C t i) (UhB.counit_E k C t i) (map_one _)
  · rw [hF]
    exact gMap_sum _ T (map_one _) (UhB.counit_F k C t i) (UhB.counit_K_inv k C t i)
  · rw [hH]
    refine (congrArg _ (Finset.sum_congr rfl fun l _ => ?_)).trans
      (gMap_sum _ T (map_one _) (UhB.counit_H k C t i) (map_one _))
    congr 2 with j
    split_ifs <;> simp_all

/-- The iterated coproducts into some legs of a tensor power. -/
theorem place_gMap_iteratedComul (σ : Fin m ↪ Fin n) (hσ : StrictMono σ) (T : Finset (Fin m))
    (x : UhB k C t) :
    place σ (gMap (UhB.counit k C t) T (iteratedComul k C t m x)) =
      gMap (UhB.counit k C t) (T.map σ) (iteratedComul k C t n x) := by
  refine DFunLike.congr_fun (f := (place σ).comp ((gMap (UhB.counit k C t) T).comp
    (iteratedComul k C t m))) (g := (gMap (UhB.counit k C t) (T.map σ)).comp
      (iteratedComul k C t n)) ?_ x
  refine UhB.hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_ <;>
    simp only [AlgHom.comp_apply, gMap_iteratedComul, place_legSum σ hσ]

/-- The Drinfeld lattice is given by the defects at all sets of legs. -/
theorem strongLattice_eq_drinfeldLattice :
    strongLattice (UhB.counit k C t) (iteratedComul k C t) = drinfeldLattice k C t := by
  rw [← lattice_eq_drinfeldLattice]
  refine le_antisymm strongLattice_le_lattice fun x hx => (mem_strongLattice _ _).2 fun n S => ?_
  have hS : (Finset.univ : Finset (Fin S.card)).map (S.orderEmbOfFin rfl).toEmbedding = S := by
    ext j
    simp
  have e := place_qMap (UhB.counit k C t) (S.orderEmbOfFin rfl).toEmbedding
    (fun T => place_gMap_iteratedComul _ (S.orderEmbOfFin rfl).strictMono T x) Finset.univ
  rw [hS] at e
  have := map_mem_multiples (place (S.orderEmbOfFin rfl).toEmbedding).toLinearMap
    (mem_lattice.1 hx S.card)
  rw [AlgHom.toLinearMap_apply] at this
  exact e ▸ this

end Quantum

end Published2.Links.DrinfeldLattice
