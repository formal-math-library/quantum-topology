/-
Local maps given by coefficients, as cobordism maps are.
-/
import Canon.Lemmas.HeegaardFloer.Involutive.InfinityMap
import Canon.Lemmas.NegativeDefiniteFilling.TowerMap

/-!
# Local maps given by coefficients

The map of a cobordism sends `[x, i]` to the sum of `f x y n • [y, i - n]`.  If it is a graded chain
map, bijective on `HF^∞`, and commutes with the maps `ι` up to a homotopy of the same kind, then on
the minus complexes it is a local map, so the correction terms can only increase along it.

## Main results

* `HeegaardFloer.Involutive.LocalMap.isLocalMap_levelMap`: such a map is a local map.
-/

open scoped Polynomial
open Polynomial HeegaardFloer.PolynomialHomology
open KnotFloer (IsHomogeneous)
open FloerAnalysis FloerAnalysis.FlavourLevels FloerAnalysis.GradedTower

namespace HeegaardFloer.Involutive.LocalMap

section Shift

variable {R : Type*} [CommRing R] {G : Type*} {L L' : Set ℤ}

variable (R G) in
open Classical in
/-- The map that sends `[x, i]` to `[x, i + e]`, or to zero when that is no level of the target. -/
private noncomputable def levelShift (e : ℤ) (L L' : Set ℤ) : (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

open Classical in
/-- A coordinate of a shifted chain. -/
private theorem levelShift_apply (e : ℤ) (v : G × L →₀ R) (x : G) (k : L') :
    levelShift R G e L L' v (x, k) =
      if h : (k : ℤ) - e ∈ L then v (x, ⟨(k : ℤ) - e, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single p r =>
    obtain ⟨u, i⟩ := p
    simp only [levelShift, Finsupp.linearCombination_single]
    by_cases he : (i : ℤ) + e = k
    · have hk : (k : ℤ) - e ∈ L := by rw [← he, add_sub_cancel_right]; exact i.2
      have hi : (i : ℤ) + e ∈ L' := he ▸ k.2
      have e₁ : (⟨(i : ℤ) + e, hi⟩ : L') = k := Subtype.ext he
      have e₂ : (⟨(k : ℤ) - e, hk⟩ : L) = i := Subtype.ext (show (k : ℤ) - e = i by omega)
      rw [dif_pos hi, dif_pos hk, e₁, e₂, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp [Finsupp.single_apply]
    · have hL : (if h : (k : ℤ) - e ∈ L then Finsupp.single (u, i) r (x, ⟨(k : ℤ) - e, h⟩)
          else 0) = 0 := by
        split_ifs with h
        · refine Finsupp.single_eq_of_ne fun h' => he ?_
          have : (k : ℤ) - e = i := congrArg (fun p : G × L => (p.2 : ℤ)) h'
          omega
        · rfl
      rw [hL]
      split_ifs with h
      · rw [Finsupp.smul_single, Finsupp.single_eq_of_ne]
        exact fun h' => he (congrArg (fun p : G × L' => (p.2 : ℤ)) h').symm
      · simp

end Shift

variable {G G' : Type*} [Finite G']

/-- A map given by coefficients of one degree is homogeneous on every flavour. -/
theorem isHomogeneous_levelMap {L : Set ℤ} {f : G → G' → ℤ → ZMod 2} {M : G → ℤ} {M' : G' → ℤ}
    {t : ℤ} (hfin : IsSummable f L)
    (hdeg : ∀ x y n, f x y n ≠ 0 → M' y = M x + t + 2 * n) :
    IsHomogeneous (levelDegree (L := L) M) (levelDegree M') t (levelMap f L) := by
  rintro ⟨x, i⟩ ⟨y, k⟩ hq
  rw [Finsupp.mem_support_iff, levelMap_single_apply hfin, one_mul] at hq
  have := hdeg x y _ hq
  simp only [levelDegree]
  omega

/-- A map given by coefficients on the negative levels is the restriction of that on all levels. -/
theorem levelMap_levelShift {f : G → G' → ℤ → ZMod 2} (hneg : ∀ x y n, n < 0 → f x y n = 0)
    (hfin : ∀ L, IsSummable f L) (v : G × Flavour.minus.levels →₀ ZMod 2) :
    levelMap f Flavour.infinity.levels
        (levelShift (ZMod 2) G 0 Flavour.minus.levels Flavour.infinity.levels v) =
      levelShift (ZMod 2) G' 0 Flavour.minus.levels Flavour.infinity.levels
        (levelMap f Flavour.minus.levels v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    refine Finsupp.ext fun ⟨y, k⟩ => ?_
    have e : levelShift (ZMod 2) G 0 Flavour.minus.levels Flavour.infinity.levels
        (Finsupp.single (x, i) r) =
          Finsupp.single (x, (⟨(i : ℤ) + 0, trivial⟩ : Flavour.infinity.levels)) r := by
      simp only [levelShift, Finsupp.linearCombination_single]
      rw [dif_pos (show (i : ℤ) + 0 ∈ Flavour.infinity.levels from trivial), Finsupp.smul_single,
        smul_eq_mul, mul_one]
    rw [e, levelMap_single_apply (hfin _), levelShift_apply]
    split_ifs with h
    · rw [levelMap_single_apply (hfin _)]
      simp
    · have hi : (i : ℤ) < 0 := i.2
      have hk : ¬(k : ℤ) - 0 < 0 := h
      rw [hneg _ _ _ (by simp only; omega), mul_zero]

variable [Finite G] {c : G → G → ℤ → ZMod 2} {c' : G' → G' → ℤ → ZMod 2} {M : G → ℤ}
  {M' : G' → ℤ} {t : ℤ} {f k : G → G' → ℤ → ZMod 2}
  {ι : Module.End (ZMod 2) (G × Flavour.minus.levels →₀ ZMod 2)}
  {ι' : Module.End (ZMod 2) (G' × Flavour.minus.levels →₀ ZMod 2)}

/-- **A cobordism map bijective on `HF^∞` that commutes with `ι` up to homotopy is a local map.** -/
theorem isLocalMap_levelMap (H : IsGradedBy c M) (H' : IsGradedBy c' M')
    (hf : IsTowerMap c c' M M' t f) (hk : ∀ x y n, n < 0 → k x y n = 0)
    (hkdeg : ∀ x y n, k x y n ≠ 0 → M' y = M x + (t + 1) + 2 * n)
    (hK : ∀ v, levelMap f Flavour.minus.levels (ι v) + ι' (levelMap f Flavour.minus.levels v) =
      levelDifferential c' Flavour.minus.levels (levelMap k Flavour.minus.levels v) +
        levelMap k Flavour.minus.levels (levelDifferential c Flavour.minus.levels v))
    (hinj : ∀ x, levelDifferential c Flavour.infinity.levels x = 0 →
      levelMap f Flavour.infinity.levels x ∈
        LinearMap.range (levelDifferential c' Flavour.infinity.levels) →
      x ∈ LinearMap.range (levelDifferential c Flavour.infinity.levels))
    (hsurj : ∀ x', levelDifferential c' Flavour.infinity.levels x' = 0 → ∃ x,
      levelDifferential c Flavour.infinity.levels x = 0 ∧
        x' - levelMap f Flavour.infinity.levels x ∈
          LinearMap.range (levelDifferential c' Flavour.infinity.levels)) :
    IsLocalMap (lowerLevel (ZMod 2) G Flavour.minus.levels)
      (levelDifferential c Flavour.minus.levels) ι (levelDegree M)
      (lowerLevel (ZMod 2) G' Flavour.minus.levels)
      (levelDifferential c' Flavour.minus.levels) ι' (levelDegree M') t
      (levelMap f Flavour.minus.levels) (levelMap k Flavour.minus.levels) := by
  have hkfin : ∀ L, IsSummable k L := isSummable_of_finite fun x y =>
    Set.Subsingleton.finite fun n hn m hm => by
      have := hkdeg x y n hn
      have := hkdeg x y m hm
      omega
  have hFU : ∀ v, levelMap f Flavour.infinity.levels
      (lowerLevel (ZMod 2) G Flavour.infinity.levels v) =
        lowerLevel (ZMod 2) G' Flavour.infinity.levels (levelMap f Flavour.infinity.levels v) :=
    fun v => (lowerLevel_levelMap Flavour.infinity (hf.isSummable _) hf.eq_zero_of_neg v).symm
  have hFj := levelMap_levelShift hf.eq_zero_of_neg hf.isSummable
  have hd : ∀ v, levelShift (ZMod 2) G 0 Flavour.minus.levels Flavour.infinity.levels
      (levelDifferential c Flavour.minus.levels v) =
        levelDifferential c Flavour.infinity.levels
          (levelShift (ZMod 2) G 0 Flavour.minus.levels Flavour.infinity.levels v) := by
    intro v
    apply levelShift_differential H.finite H.eq_zero_of_neg
  have hd' : ∀ v, levelShift (ZMod 2) G' 0 Flavour.minus.levels Flavour.infinity.levels
      (levelDifferential c' Flavour.minus.levels v) =
        levelDifferential c' Flavour.infinity.levels
          (levelShift (ZMod 2) G' 0 Flavour.minus.levels Flavour.infinity.levels v) := by
    intro v
    apply levelShift_differential H'.finite H'.eq_zero_of_neg
  refine
    { map_U := fun v =>
        (lowerLevel_levelMap Flavour.minus (hf.isSummable _) hf.eq_zero_of_neg v).symm
      homotopy_U := fun v => (lowerLevel_levelMap Flavour.minus (hkfin _) hk v).symm
      map_δ := fun v => ?_
      homotopy := hK
      homogeneous := isHomogeneous_levelMap (hf.isSummable _) hf.degree_eq
      homogeneous_homotopy := isHomogeneous_levelMap (hkfin _) hkdeg
      injective := minus_injective H.finite H.eq_zero_of_neg H'.finite H'.eq_zero_of_neg hFU hFj
        hinj
      surjective := minus_surjective H.finite H.eq_zero_of_neg H'.finite H'.eq_zero_of_neg hFU hFj
        hsurj }
  refine levelShift_injective ?_
  change levelShift (ZMod 2) G' 0 Flavour.minus.levels Flavour.infinity.levels _ =
    levelShift (ZMod 2) G' 0 Flavour.minus.levels Flavour.infinity.levels _
  rw [hd', ← hFj, ← hFj, hd, hf.comm]

end HeegaardFloer.Involutive.LocalMap
