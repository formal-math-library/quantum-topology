/-
The composite square of successive moves of the middle family of a twisted triangle.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SquareChain
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.TwistedEntries
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.WeightedNaturalityMiddle

/-!
# The bridge of moves of the middle family

The middle family of a twisted triangle reaches its last position by finitely many moves.  The
weights of the copies follow the labels of the products, so that each move keeps every copy: the
labelled complex and its copies stay the same.  With the maps of the moves bijective on hat
homology, the squares of the moves compose, and whatever relation the triangles of every move
carry, such as a shift of the labels and one degree on each label, the composite carries.

## Main results

* `KnotFloer.SurgeryFormula.MiddleMoveInputs.exists_of_middleMoveMap`: the entries of a move.
* `KnotFloer.SurgeryFormula.coefficientsBetween_middleCopyMap`: a move keeps the copies.
* `KnotFloer.SurgeryFormula.coefficientsBetween_labelledDifferential_congr`: and their complex.
* `KnotFloer.SurgeryFormula.exists_bridgeSquare`: the composite square.
-/

noncomputable section

open scoped Manifold ContDiff
open Function HeegaardFloer HeegaardFloer.CurveFamily Set FloerAnalysis FloerAnalysis.Weighted
  FloerAnalysis.FlavourLevels
open FloerAnalysis.Degeneration (Gen exponent)

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {N m : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] {d : ℕ} {α β : Fin d → Circle → S} {w : Fin 3 → S}
  {Jαβ : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {ι : Type*}

/-- **The entries of a move.**  An entry of the map of a move that is not zero comes from a
triangle of its multiplicity at one of the corners of the move. -/
theorem MiddleMoveInputs.exists_of_middleMoveMap {δ δ' : Fin d → Circle → S}
    {Jαδ Jδδ' Jδ'β Jαδ' Jδβ : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {K₁ K₂ K₃ K₄ : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {κ : Type*} [Fintype κ] [Fintype (Gen δ δ')] [Fintype (Gen δ β)]
    [DecidableEq (Gen δ β)] {θ : κ → Gen δ δ'} {θ' : ι → Gen δ β} {θ'' : ι → Gen δ' β}
    {ℓ : ι → ZMod m} {e : ι → Gen δ β → TwistedRing N m}
    (h : MiddleMoveInputs N m α δ δ' β w Jαδ Jδδ' Jδ'β Jαδ' Jδβ Jαβ K₁ K₂ K₃ K₄ Jr θ θ' θ'' ℓ e)
    {x : Gen α δ} {v : Gen α δ'} {n : ℤ}
    (hne : coefficientsAt (middleMoveMap N m α δ δ' w K₁ θ) x v n ≠ 0) :
    n < N ∧ ∃ i, ∃ t : Triangle α δ δ' K₁ x (θ i) v, IsTriangleMultiplicity (w 0) t.1.1 n := by
  have hn : n < N := by
    by_contra hn
    exact hne (by rw [coefficientsAt, twistedCoeff_apply, truncCoeff, if_neg fun h => hn h.2,
      LinearMap.zero_apply])
  refine ⟨hn, ?_⟩
  simp only [coefficientsAt, middleMoveMap, Matrix.of_apply, map_sum] at hne
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [TwistedInputs.twistedCoeff_triangleSum h.family₀ h.family₁ h.family₂ h.crosses₀₁ h.crosses₁₂
    h.crosses₀₂ h.triangles₁ (h.label_move i x v) hn,
    MinusTriangle.triangleLevelCount_eq_natCard h.family₀ h.family₁ h.family₂ h.crosses₀₁
      h.crosses₁₂ h.crosses₀₂ (h.triangles₁.off 0)] at hi
  exact ⟨i, exists_of_natCard_ne_zero hi⟩

variable [DecidableEq ι] [Fintype ι] [DecidableEq (Gen α β)]

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [Fintype ι] in
/-- **A move keeps the copies** when the weights follow the labels. -/
theorem coefficientsBetween_middleCopyMap (hN : 0 < N) (ℓ : ι → ZMod m)
    (a₀ : Gen α β × ι → ZMod m) :
    coefficientsBetween (middleCopyMap N m α β ℓ) a₀ (fun v => a₀ v - ℓ v.2) =
      mapCoeff (ZMod 2) id := by
  classical
  refine funext₃ fun p q n => ?_
  obtain ⟨v, t⟩ := p
  obtain ⟨v', t'⟩ := q
  simp only [coefficientsBetween, middleCopyMap, mapCoeff, id_eq, Prod.mk.injEq,
    Matrix.diagonal_apply]
  by_cases hv : v = v'
  · subst hv
    rw [if_pos rfl, twistedCoeff_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases ht : t = t'
    · subst ht
      rw [if_pos (by ring)]
      rcases lt_trichotomy n 0 with hn | rfl | hn
      · rw [truncCoeff_of_neg hn, if_neg fun h => hn.ne h.2]
      · rw [if_pos ⟨⟨rfl, rfl⟩, rfl⟩, ← map_one (AdjoinRoot.mk _), truncCoeff_mk _ le_rfl
          (by exact_mod_cast hN)]
        simp
      · rw [if_neg fun h => hn.ne' h.2]
        by_cases hn' : n < N
        · rw [← map_one (AdjoinRoot.mk _), truncCoeff_mk _ hn.le hn', Polynomial.coeff_one,
            if_neg (by omega)]
        · rw [truncCoeff, if_neg fun h => hn' h.2, LinearMap.zero_apply]
    · rw [if_neg fun e => ht (by linear_combination e), map_zero, if_neg fun h => ht h.1.2]
  · rw [if_neg hv, map_zero, if_neg fun h => hv h.1.1]

omit [Fintype ι] [DecidableEq (Gen α β)] in
/-- **The labelled complex keeps** when the weights change by a function of the index. -/
theorem coefficientsBetween_labelledDifferential_congr (a : Gen α β × ι → ZMod m)
    (r : ι → ZMod m) :
    coefficientsBetween (labelledDifferential N m α β w Jαβ (ι := ι)) (fun v => a v - r v.2)
        (fun v => a v - r v.2) =
      coefficientsBetween (labelledDifferential N m α β w Jαβ (ι := ι)) a a := by
  refine funext₃ fun p q n => ?_
  simp only [coefficientsBetween, labelledDifferential, Matrix.blockDiagonal_apply]
  split_ifs with h
  · rw [h]
    congr 1
    congr 1
    ring
  · simp

section Bridge

variable {p : ℕ} {δ : ℕ → Fin d → Circle → S}
  {Jαδ Jδδ' Jδβ : ℕ → ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K K₁ K₃ : ℕ → ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {Jr : ℕ → ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {κ : ℕ → Type*} [∀ i, Fintype (κ i)] [NeZero m] [∀ i, Fintype (Gen α (δ i))]
  [∀ i, Fintype (Gen (δ i) β)] [∀ i, DecidableEq (Gen (δ i) β)] [Fintype (Gen α β)]
  {θ : ∀ i, κ i → Gen (δ i) (δ (i + 1))} {θ' : ∀ i, ι → Gen (δ i) β} {ℓ : ℕ → ι → ZMod m}
  {e : ∀ i, ι → Gen (δ i) β → TwistedRing N m}

/-- **The bridge.**  Successive moves with maps bijective on hat homology give a square from the
second map at the first position to that at the last, read in the weights that follow the labels,
which keeps the copies and carries each relation that the triangles of all moves carry. -/
theorem exists_bridgeSquare (hN : 0 < N) (hp : 0 < p)
    (hfin : ∀ i < p, Finite (Gen (δ i) (δ (i + 1))))
    (h : ∀ i < p, ∀ [Fintype (Gen (δ i) (δ (i + 1)))], MiddleMoveInputs N m α (δ i) (δ (i + 1)) β w
      (Jαδ i) (Jδδ' i) (Jδβ (i + 1)) (Jαδ (i + 1)) (Jδβ i) Jαβ (K₁ i) (K (i + 1)) (K₃ i) (K i)
      (Jr i) (θ i) (θ' i) (θ' (i + 1)) (ℓ i) (e i))
    (hbij : ∀ i < p, IsHatBijective (coefficientsAt (middleDifferential N m α (δ i) w (Jαδ i)))
      (coefficientsAt (middleDifferential N m α (δ (i + 1)) w (Jαδ (i + 1))))
      (coefficientsAt (middleMoveMap N m α (δ i) (δ (i + 1)) w (K₁ i) (θ i))))
    {R : ∀ i, Gen α (δ 0) → Gen α (δ i) → ℤ → Prop} (hR₀ : ∀ x, R 0 x x 0)
    (hR : ∀ i < p, ∀ x z j y l, R i x z j →
      ∀ (k : κ i) (t : Triangle α (δ i) (δ (i + 1)) (K₁ i) z (θ i k) y),
        IsTriangleMultiplicity (w 0) t.1.1 l → l < N → R (i + 1) x y (j + l))
    (a : Gen α β × ι → ZMod m) :
    ∃ g' k' H', IsNaturalitySquare {j : ℤ | j < N}
        (coefficientsAt (middleDifferential N m α (δ 0) w (Jαδ 0)))
        (coefficientsBetween (labelledDifferential N m α β w Jαβ (ι := ι)) a a)
        (coefficientsInto (secondMap N m α (δ 0) β w (K 0) (θ' 0)) a)
        (coefficientsAt (middleDifferential N m α (δ p) w (Jαδ p)))
        (coefficientsBetween (labelledDifferential N m α β w Jαβ (ι := ι)) a a)
        (coefficientsInto (secondMap N m α (δ p) β w (K p) (θ' p))
          fun v => a v - ∑ i ∈ Finset.range p, ℓ i v.2)
        g' k' H' ∧
      IsHatBijective (coefficientsAt (middleDifferential N m α (δ 0) w (Jαδ 0)))
        (coefficientsAt (middleDifferential N m α (δ p) w (Jαδ p))) g' ∧
      IsHatBijective (coefficientsBetween (labelledDifferential N m α β w Jαβ (ι := ι)) a a)
        (coefficientsBetween (labelledDifferential N m α β w Jαβ (ι := ι)) a a) k' ∧
      (∀ x y j, g' x y j ≠ 0 → R p x y j) ∧ ∀ q q' j, k' q q' j ≠ 0 → q' = q ∧ j = 0 := by
  classical
  have h0 : (0 : ℤ) ∈ {j : ℤ | j < N} := show (0 : ℤ) < N by exact_mod_cast hN
  have hD : ∀ n ∈ {j : ℤ | j < N}, ∀ j, 0 ≤ j → j ≤ n → j ∈ {j : ℤ | j < N} :=
    fun n hn j _ hj => lt_of_le_of_lt hj hn
  let wt : ℕ → Gen α β × ι → ZMod m := fun i v => a v - ∑ j ∈ Finset.range i, ℓ j v.2
  have hwt : ∀ i, wt (i + 1) = fun v => wt i v - ℓ i v.2 := fun i => funext fun v => by
    simp only [wt, Finset.sum_range_succ, sub_sub]
  have hd : ∀ i, coefficientsBetween (labelledDifferential N m α β w Jαβ (ι := ι)) (wt i) (wt i) =
      coefficientsBetween (labelledDifferential N m α β w Jαβ (ι := ι)) a a := fun i =>
    coefficientsBetween_labelledDifferential_congr a fun k => ∑ j ∈ Finset.range i, ℓ j k
  have S : ∀ i < p, IsNaturalitySquare {j : ℤ | j < N}
      (coefficientsAt (middleDifferential N m α (δ i) w (Jαδ i)))
      (coefficientsBetween (labelledDifferential N m α β w Jαβ (ι := ι)) a a)
      (coefficientsInto (secondMap N m α (δ i) β w (K i) (θ' i)) (wt i))
      (coefficientsAt (middleDifferential N m α (δ (i + 1)) w (Jαδ (i + 1))))
      (coefficientsBetween (labelledDifferential N m α β w Jαβ (ι := ι)) a a)
      (coefficientsInto (secondMap N m α (δ (i + 1)) β w (K (i + 1)) (θ' (i + 1))) (wt (i + 1)))
      (coefficientsAt (middleMoveMap N m α (δ i) (δ (i + 1)) w (K₁ i) (θ i)))
      (mapCoeff (ZMod 2) id)
      (coefficientsInto (middleHomotopy N m α (δ i) (δ (i + 1)) β w (K i) (Jr i) (θ i)
        (θ' (i + 1)) (e i)) (wt (i + 1))) := fun i hi => by
    have := hfin i hi
    let := Fintype.ofFinite (Gen (δ i) (δ (i + 1)))
    have := (h i hi).isNaturalitySquare (wt i) (wt (i + 1))
    rw [hd, hd] at this
    rw [show coefficientsBetween (middleCopyMap N m α β (ℓ i)) (wt i) (wt (i + 1)) =
        mapCoeff (ZMod 2) id by rw [hwt]; exact coefficientsBetween_middleCopyMap hN _ _] at this
    exact this
  have hk : IsHatBijective (coefficientsBetween (labelledDifferential N m α β w Jαβ (ι := ι)) a a)
      (coefficientsBetween (labelledDifferential N m α β w Jαβ (ι := ι)) a a)
      (mapCoeff (ZMod 2) id) := by
    have e : ∀ v, levelMap (mapCoeff (ZMod 2) (id : (Gen α β × ι) × ZMod m → _))
        Flavour.hat.levels v = v := fun v => by
      refine (levelMap_mapCoeff_hat (Equiv.refl _) v).trans ?_
      ext q
      simp only [Finsupp.domLCongr_apply]
      rfl
    exact ⟨fun v _ hv => by rwa [e] at hv,
      fun v hv => ⟨v, hv, by rw [e, sub_self]; exact zero_mem _⟩⟩
  obtain ⟨g', k', H', S', hg', hk', hgR, hkR⟩ := IsNaturalitySquare.exists_chain_rel
    (G := fun i => Gen α (δ i)) (Q := fun _ => (Gen α β × ι) × ZMod m)
    (c := fun i => coefficientsAt (middleDifferential N m α (δ i) w (Jαδ i)))
    (d := fun _ => coefficientsBetween (labelledDifferential N m α β w Jαβ (ι := ι)) a a)
    (f := fun i => coefficientsInto (secondMap N m α (δ i) β w (K i) (θ' i)) (wt i))
    h0 hD hp S hbij (fun _ _ => hk) (R := R) (T := fun _ q q' j => q' = q ∧ j = 0) hR₀
    (fun q => ⟨rfl, rfl⟩)
    (fun i hi x z j y l hz hy => by
      have := hfin i hi
      let := Fintype.ofFinite (Gen (δ i) (δ (i + 1)))
      obtain ⟨hl, k, t, ht⟩ := (h i hi).exists_of_middleMoveMap hy
      exact hR i hi x z j y l hz k t ht hl)
    (fun i _ x z j y l hz hy => by
      obtain ⟨rfl, rfl⟩ := hz
      by_contra hne
      refine hy (if_neg fun e => hne ⟨e.1.symm, by omega⟩))
  refine ⟨g', k', H', ?_, hg', hk', hgR, hkR⟩
  simpa [wt] using S'

end Bridge

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
