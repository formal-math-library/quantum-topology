/-
The frames of words of root loops.
-/
import Canon.Lemmas.FurtherProofs.LaszloLoops.Words
import Canon.Lemmas.FurtherProofs.LaszloTheta.Fermions.Exponential

/-!
# Frames of words of root loops

A word of root loops moves the `r × N` matrices of power series to another space of Laurent series.
A linear map identifies the two, and is the identity on the vectors of high order. So it takes the
standard vectors to a frame, which changes by exponentials when a factor is added to the word.

## Main definitions

* `LaszloTheta.wordBound`, `LaszloTheta.wordMap`: the order and the linear map of a word.

## Main results

* `LaszloTheta.wordMap_apply_of_mem`: it is the identity on vectors of high order.
* `LaszloTheta.wordMap_cons_standardFrame`: the change when a factor is added.
* `LaszloTheta.rowsMul_inv_mem_iff`: the frame spans the image of the power series.
-/

noncomputable section

open Function
open LieAlgebra.AffineLaurent QuantumRep.SUn

namespace LaszloTheta

variable {N r : ℕ}

/-- The part of a tuple of series in the degrees from `m` on. -/
def tailMap {ι : Type*} (m : ℤ) : (ι → LaurentSeries ℂ) →ₗ[ℂ] (ι → LaurentSeries ℂ) where
  toFun v i := partOn (Set.Ici m) (v i)
  map_add' v w := by
    funext i
    ext k
    change ite _ _ _ = ite (m ≤ k) ((v i).coeff k) 0 + ite (m ≤ k) ((w i).coeff k) 0
    by_cases h : m ≤ k
    · rw [if_pos h, if_pos h]
      exact if_pos h
    · rw [if_neg h, if_neg h, add_zero]
      exact if_neg h
  map_smul' c v := by
    funext i
    ext k
    change ite _ _ _ = c • ite (m ≤ k) ((v i).coeff k) 0
    by_cases h : m ≤ k
    · rw [if_pos h]
      exact if_pos h
    · rw [if_neg h, smul_zero]
      exact if_neg h

theorem coeff_tailMap {ι : Type*} (m : ℤ) (v : ι → LaurentSeries ℂ) (i : ι) (k : ℤ) :
    (tailMap m v i).coeff k = if m ≤ k then (v i).coeff k else 0 :=
  rfl

theorem tailMap_mem {ι : Type*} (m : ℤ) (v : ι → LaurentSeries ℂ) :
    tailMap m v ∈ regularSeries ι m := fun i k hk => by
  rw [coeff_tailMap, if_neg (not_le.2 hk)]

theorem tailMap_of_mem {ι : Type*} {m : ℤ} {v : ι → LaurentSeries ℂ} (hv : v ∈ regularSeries ι m) :
    tailMap m v = v := by
  funext i
  ext k
  rw [coeff_tailMap]
  split_ifs with h
  · rfl
  · exact (hv i k (not_le.1 h)).symm

theorem tailMap_standardFrame {b : Type*} [DecidableEq b] {m : ℕ} {k : ℕ × b} (hk : k.1 < m) :
    tailMap (m : ℤ) (standardFrame k) = 0 := by
  funext i
  ext l
  rw [coeff_tailMap]
  split_ifs with h
  · rw [standardFrame, Pi.single_apply]
    split_ifs
    · exact HahnSeries.coeff_single_of_ne (by omega)
    · rfl
  · rfl

theorem rootMap_tailMap_rootMap {i j : Fin N} (hij : i ≠ j) (p : ℤ) (a : ℂ) (m : ℤ)
    (v : Fin r × Fin N → LaurentSeries ℂ) :
    rootMap r i j p a (tailMap m (rootMap r i j p a v)) = 0 := by
  funext k
  rw [rootMap_apply]
  split_ifs
  · rw [show tailMap m (rootMap r i j p a v) (k.1, j) = 0 by
      ext l
      rw [coeff_tailMap, rootMap_apply, if_neg hij.symm]
      exact ite_self _, mul_zero]
    rfl
  · rfl

/-- The power from which on the frame of a word is standard. -/
def wordBound : List (RootFactor N) → ℕ
  | [] => 0
  | f :: w => wordBound w + f.2.1.natAbs

/-- The loop of a factor. -/
def factorMap (r : ℕ) (f : RootFactor N) :
    (Fin r × Fin N → LaurentSeries ℂ) →ₗ[ℂ] (Fin r × Fin N → LaurentSeries ℂ) :=
  rootMap r f.1.1.1 f.1.1.2 f.2.1 f.2.2

/-- The linear map from the power series to the space of series of a word. -/
def wordMap (r : ℕ) : List (RootFactor N) →
    (Fin r × Fin N → LaurentSeries ℂ) →ₗ[ℂ] (Fin r × Fin N → LaurentSeries ℂ)
  | [] => LinearMap.id
  | f :: w => (LinearMap.id + factorMap r f) ∘ₗ wordMap r w ∘ₗ
      (LinearMap.id - factorMap r f ∘ₗ tailMap (wordBound (f :: w)))

/-- **The map of a word is the identity on the vectors of high order.** -/
theorem wordMap_apply_of_mem (w : List (RootFactor N)) {v : Fin r × Fin N → LaurentSeries ℂ}
    (hv : v ∈ regularSeries _ (wordBound w)) : wordMap r w v = v := by
  induction w generalizing v with
  | nil => rfl
  | cons f w ih =>
    have hf := isLoopMap_rootMap (r := r) f.1.2 f.2.1 f.2.2
    have hXv : factorMap r f v ∈ regularSeries _ (wordBound w) := fun i k hk =>
      hf.map_mem _ v hv i k (by rw [wordBound]; omega)
    have hv' : v ∈ regularSeries _ (wordBound w) := fun i k hk =>
      hv i k (by rw [wordBound]; omega)
    have hXX : factorMap r f (factorMap r f v) = 0 := rootMap_rootMap f.1.2 _ _ v
    rw [wordMap, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, tailMap_of_mem hv, LinearMap.id_apply, ih (sub_mem hv' hXv),
      LinearMap.add_apply, LinearMap.id_apply, map_sub, hXX, sub_zero, sub_add_cancel]

/-- The frame of a word. -/
theorem isStandardFrom_wordMap (w : List (RootFactor N)) :
    IsStandardFrom (wordBound w) fun k => wordMap r w (standardFrame k) := fun _ hk =>
  wordMap_apply_of_mem w (standardFrame_mem (by exact_mod_cast hk))

/-- **The frame of a word with one more factor.** -/
theorem wordMap_cons_standardFrame (f : RootFactor N) (w : List (RootFactor N)) :
    (fun k => wordMap r (f :: w) (standardFrame k)) = (window _ (wordBound (f :: w))).piecewise
      (fun k => factorMap r f (wordMap r w (standardFrame k)) + wordMap r w (standardFrame k))
      fun k => wordMap r w (standardFrame k) := by
  funext k
  by_cases hk : k.1 < wordBound (f :: w)
  · rw [Finset.piecewise_eq_of_mem _ _ _ (mem_window.2 hk), wordMap, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.comp_apply, tailMap_standardFrame hk,
      map_zero, sub_zero, LinearMap.id_apply, LinearMap.add_apply, LinearMap.id_apply, add_comm]
  · rw [Finset.piecewise_eq_of_notMem _ _ _ fun h => hk (mem_window.1 h)]
    refine (isStandardFrom_wordMap (f :: w) k (not_lt.1 hk)).trans
      (isStandardFrom_wordMap w k ?_).symm
    rw [wordBound] at hk
    omega

/-- The loop of a factor squares to zero, also after truncation. -/
theorem factorMap_tailMap_factorMap (f : RootFactor N) (m : ℤ)
    (v : Fin r × Fin N → LaurentSeries ℂ) :
    factorMap r f (tailMap m (factorMap r f v)) = 0 :=
  rootMap_tailMap_rootMap f.1.2 _ _ m v

/-- The map of a word is injective. -/
theorem wordMap_injective (w : List (RootFactor N)) : Injective (wordMap r w) := by
  induction w with
  | nil => exact injective_id
  | cons f w ih =>
    have key : ∀ y, y + factorMap r f y = 0 → y = 0 := fun y hy => by
      have h := congrArg (factorMap r f) hy
      rw [map_add, map_zero, show factorMap r f (factorMap r f y) = 0 from
        rootMap_rootMap f.1.2 _ _ y, add_zero] at h
      rwa [h, add_zero] at hy
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' : v - factorMap r f (tailMap (wordBound (f :: w)) v) = 0 :=
      ih ((key _ hv).trans (map_zero _).symm)
    have h2 := congrArg (fun v => factorMap r f (tailMap (wordBound (f :: w)) v)) hv'
    simp only [map_sub, factorMap_tailMap_factorMap, sub_zero, map_zero] at h2
    rwa [h2, sub_zero] at hv'

/-- The truncated loop of a factor preserves the power series. -/
theorem map_id_sub_factorMap (f : RootFactor N) {m : ℕ} (hm : f.2.1.natAbs ≤ m) :
    (regularSeries _ 0).map (LinearMap.id - factorMap r f ∘ₗ tailMap m) = regularSeries _ 0 := by
  have hmem : ∀ v, factorMap r f (tailMap m v) ∈ regularSeries _ 0 := fun v i k hk =>
    (isLoopMap_rootMap (r := r) f.1.2 f.2.1 f.2.2).map_mem m _ (tailMap_mem _ v) i k (by omega)
  refine le_antisymm ?_ fun v hv => ⟨v + factorMap r f (tailMap m v), add_mem hv (hmem v), ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact sub_mem hv (hmem v)
  · simp [factorMap_tailMap_factorMap]

/-- The unit matrix. -/
theorem rowsMul_one : rowsMul r (1 : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) = LinearMap.id := by
  refine LinearMap.ext fun v => funext fun k => ?_
  rw [rowsMul_apply, Finset.sum_eq_single k.2]
  · rw [Matrix.one_apply_eq, one_mul]
    rfl
  · intro j _ hj
    rw [Matrix.one_apply_ne hj.symm, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **The image of the power series under the map of a word.** -/
theorem map_wordMap (w : List (RootFactor N)) :
    (regularSeries _ 0).map (wordMap r w) = (regularSeries _ 0).map
      (rowsMul r (LaszloLoops.seriesMatrix (w.map LaszloLoops.monomialFactor)).1) := by
  induction w with
  | nil => exact congrArg (Submodule.map · (regularSeries _ 0)) rowsMul_one.symm
  | cons f w ih =>
    have hf : rowsMul r (1 + Matrix.single f.1.1.1 f.1.1.2 (HahnSeries.single f.2.1 f.2.2)) =
        LinearMap.id + factorMap r f := by
      rw [← rowsMul_one, factorMap, rootMap]
      refine LinearMap.ext fun v => funext fun k => ?_
      simp only [rowsMul_apply, LinearMap.add_apply, Pi.add_apply, Matrix.add_apply, add_mul,
        Finset.sum_add_distrib]
    rw [wordMap, Submodule.map_comp, Submodule.map_comp, map_id_sub_factorMap f
      (by rw [wordBound]; omega), ih, ← Submodule.map_comp, ← hf, ← rowsMul_mul]
    rfl

/-- **The frame of a word is a basis** of the image of the power series under the loop, modulo the
vectors of high order. -/
theorem rowsMul_inv_mem_iff (w : List (RootFactor N)) (x : Fin r × Fin N → LaurentSeries ℂ) :
    rowsMul r (LaszloLoops.seriesMatrix (w.map LaszloLoops.monomialFactor))⁻¹.1 x ∈
      regularSeries _ 0 ↔ ∃ t : Fin (wordBound w) × Fin r × Fin N → ℂ,
        x - ∑ k, t k • wordMap r w (standardFrame (k.1.1, k.2)) ∈
          regularSeries _ (wordBound w) := by
  set A := LaszloLoops.seriesMatrix (w.map LaszloLoops.monomialFactor)
  have hA : ∀ x, rowsMul r A.1 (rowsMul r (A⁻¹).1 x) = x := fun x => by
    rw [← LinearMap.comp_apply, ← rowsMul_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, rowsMul_one, LinearMap.id_apply]
  have hA' : ∀ x, rowsMul r (A⁻¹).1 (rowsMul r A.1 x) = x := fun x => by
    rw [← LinearMap.comp_apply, ← rowsMul_mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, rowsMul_one, LinearMap.id_apply]
  have hmap : rowsMul r (A⁻¹).1 x ∈ regularSeries _ 0 ↔
      x ∈ (regularSeries _ 0).map (wordMap r w) := by
    rw [map_wordMap]
    exact ⟨fun h => ⟨_, h, hA x⟩, by rintro ⟨v, hv, rfl⟩; rwa [hA']⟩
  rw [hmap]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨fun k => coordinate (k.1.1, k.2) v, ?_⟩
    have h := sub_sum_mem hv (wordBound w)
    rw [sum_window] at h
    have h' := wordMap_apply_of_mem w h
    rw [map_sub, map_sum] at h'
    simp only [map_smul] at h'
    rwa [h']
  · rintro ⟨t, ht⟩
    refine ⟨_, add_mem (fun i k hk => ht i k (by omega)) (Submodule.sum_mem _ (t := Finset.univ)
      fun k _ => Submodule.smul_mem _ (t k) (standardFrame_mem (k := (k.1.1, k.2)) (by simp))), ?_⟩
    rw [map_add, map_sum, wordMap_apply_of_mem w ht]
    simp only [map_smul, sub_add_cancel]

/-- The vectors of the frame of a word are independent modulo the vectors of high order. -/
theorem eq_zero_of_sum_wordMap_mem (w : List (RootFactor N))
    {t : Fin (wordBound w) × Fin r × Fin N → ℂ}
    (ht : ∑ k, t k • wordMap r w (standardFrame (k.1.1, k.2)) ∈ regularSeries _ (wordBound w)) :
    t = 0 := by
  have h : ∑ k, t k • standardFrame (k.1.1, k.2) ∈ regularSeries _ (wordBound w) := by
    have h' := wordMap_apply_of_mem w ht
    simp only [← map_smul, ← map_sum] at h' ht
    rwa [← wordMap_injective w h']
  funext k
  have hk : coordinate (k.1.1, k.2) (∑ k, t k • standardFrame (k.1.1, k.2)) = 0 :=
    h k.2 k.1.1 (by exact_mod_cast k.1.2)
  rw [map_sum, Finset.sum_eq_single k, map_smul, coordinate_standardFrame, if_pos rfl, smul_eq_mul,
    mul_one] at hk
  · exact hk
  · intro l _ hl
    rw [map_smul, coordinate_standardFrame, if_neg fun h : ((k.1 : ℕ), k.2) = ((l.1 : ℕ), l.2) =>
      hl (Prod.ext (Fin.ext (Prod.ext_iff.1 h).1.symm) (Prod.ext_iff.1 h).2.symm), smul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

end LaszloTheta

end
