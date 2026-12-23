/-
The complex of the levels `i ≥ 0` of graded counts as a tower.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.DeltaTruncation

/-!
# The tower of plus levels

The plus complex of graded counts is a tower: raising the level is a right inverse of `U`, and the
kernel of `U` is the hat complex.  So a map given by counts that is bijective on hat homology is
bijective on the homology of these kernels, and a chain map with that property carries the class
of the sphere to one.

## Main results

* `KnotFloer.SurgeryFormula.levelTower`: the tower.
* `KnotFloer.SurgeryFormula.Tower.IsSphereClass.map_of_ker_bijective`: a bijective map carries
  the class.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels
  FurtherProofs.RationalSurgery.FloerAnalysis.GradedTower

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula

open Classical in
/-- The map that sends `[x, i]` to `[x, i + e]`, or to zero when that is no level of the target. -/
private def levelShift (R G : Type*) [CommRing R] (e : ℤ) (L L' : Set ℤ) :
    (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

open Classical in
/-- A coordinate of a shifted chain. -/
private theorem levelShift_apply {R G : Type*} [CommRing R] {L L' : Set ℤ} (e : ℤ)
    (v : G × L →₀ R) (x : G) (k : L') :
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

/-- `U` is the shift by minus one. -/
private theorem lowerLevel_eq {R G : Type*} [CommRing R] {L : Set ℤ} :
    lowerLevel R G L = levelShift R G (-1) L L := by
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [lowerLevel, levelShift, Finsupp.linearCombination_single]
  by_cases h : (p.2 : ℤ) - 1 ∈ L
  · rw [dif_pos h, dif_pos (show (p.2 : ℤ) + -1 ∈ L by rwa [← sub_eq_add_neg])]
    rfl
  · rw [dif_neg h, dif_neg (show (p.2 : ℤ) + -1 ∉ L by rwa [← sub_eq_add_neg])]

variable {G G' : Type*} [Finite G] {c : G → G → ℤ → ZMod 2} {M : G → ℤ}

omit [Finite G] in
/-- Raising the level is a right inverse of `U`. -/
theorem lowerLevel_levelShift_one (v : G × Flavour.plus.levels →₀ ZMod 2) :
    lowerLevel (ZMod 2) G Flavour.plus.levels
      (levelShift (ZMod 2) G 1 Flavour.plus.levels Flavour.plus.levels v) = v := by
  refine Finsupp.ext fun ⟨x, k⟩ => ?_
  have hk : (0 : ℤ) ≤ k := k.2
  rw [lowerLevel_eq, levelShift_apply,
    dif_pos (show (k : ℤ) - -1 ∈ Flavour.plus.levels from show (0 : ℤ) ≤ k - -1 by omega),
    levelShift_apply,
    dif_pos (show (k : ℤ) - -1 - 1 ∈ Flavour.plus.levels from show (0 : ℤ) ≤ k - -1 - 1 by omega)]
  congr 2
  exact Subtype.ext (show (k : ℤ) - -1 - 1 = k by omega)

omit [Finite G] in
/-- The levels below `1` are the level zero: an element killed by `U` comes from hat. -/
theorem exists_inclusion_of_lowerLevel_eq_zero {v : G × Flavour.plus.levels →₀ ZMod 2}
    (hv : lowerLevel (ZMod 2) G Flavour.plus.levels v = 0) :
    ∃ u, levelShift (ZMod 2) G 0 Flavour.hat.levels Flavour.plus.levels u = v := by
  refine ⟨levelShift (ZMod 2) G 0 Flavour.plus.levels Flavour.hat.levels v,
    Finsupp.ext fun ⟨x, k⟩ => ?_⟩
  rw [levelShift_apply]
  split_ifs with h
  · rw [levelShift_apply, dif_pos (show (k : ℤ) - 0 - 0 ∈ Flavour.plus.levels by
      rw [sub_zero, sub_zero]; exact k.2)]
    congr 2
    exact Subtype.ext (show (k : ℤ) - 0 - 0 = k by omega)
  · refine ((lowerLevel_pow_eq_zero 1 v).1 (by rw [pow_one]; exact hv) (x, k) fun hr => h ?_).symm
    have : (k : ℤ) < (1 : ℕ) := mem_range_levelPlace.1 hr
    have : (0 : ℤ) ≤ k := k.2
    show (k : ℤ) - 0 = 0
    omega

omit [Finite G] in
/-- The inclusion of hat is killed by `U`. -/
theorem lowerLevel_inclusion (u : G × Flavour.hat.levels →₀ ZMod 2) :
    lowerLevel (ZMod 2) G Flavour.plus.levels
      (levelShift (ZMod 2) G 0 Flavour.hat.levels Flavour.plus.levels u) = 0 := by
  refine Finsupp.ext fun ⟨x, k⟩ => ?_
  have hk : (0 : ℤ) ≤ k := k.2
  rw [lowerLevel_eq, levelShift_apply]
  split_ifs with h
  · rw [levelShift_apply, dif_neg]
    · rfl
    · exact fun e => absurd (show (k : ℤ) - -1 - 0 = 0 from e) (by omega)
  · rfl

/-- *The tower of the levels `i ≥ 0` of graded counts.* -/
def levelTower (H : IsGradedBy c M)
    (hsq : ∀ v, levelDifferential c Flavour.plus.levels
      (levelDifferential c Flavour.plus.levels v) = 0) : Tower (G × Flavour.plus.levels) where
  d := levelDifferential c Flavour.plus.levels
  U := lowerLevel (ZMod 2) G Flavour.plus.levels
  S := levelShift (ZMod 2) G 1 Flavour.plus.levels Flavour.plus.levels
  gr := levelDegree M
  d_sq := hsq
  U_d v := LinearMap.congr_fun (isPlusComplex_levels H hsq).commute v
  U_S := lowerLevel_levelShift_one
  exists_pow_eq_zero v := by
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ p ∈ v.support, (p.2 : ℤ) < N :=
      ⟨(v.support.sup fun p => (p.2 : ℤ).toNat) + 1, fun p hp => by
        have := Finset.le_sup (f := fun p => (p.2 : ℤ).toNat) hp
        omega⟩
    exact ⟨N, (lowerLevel_pow_eq_zero N v).2 fun p hp => by_contra fun h =>
      hp (mem_range_levelPlace.2 (hN p (mem_support_iff.2 h)))⟩
  d_hom := (isPlusComplex_levels H hsq).differential_homogeneous
  U_hom := (isPlusComplex_levels H hsq).U_homogeneous
  S_hom := by
    classical
    rintro ⟨x, i⟩ ⟨y, j⟩ hq
    rw [mem_support_iff, levelShift_apply] at hq
    split_ifs at hq with h
    · obtain ⟨rfl, h2⟩ := Prod.mk.inj (single_apply_ne_zero.1 hq).1
      have h3 : (j : ℤ) - 1 = i := congrArg Subtype.val h2
      simp only [levelDegree]
      omega
    · exact absurd rfl hq

variable [Finite G'] {f : G → G' → ℤ → ZMod 2}

namespace Tower

variable {B B' : Type*} {T : Tower B} {T' : Tower B'} {e : B →₀ ZMod 2}

/-- A map of degree zero that is bijective on the homology of the kernels of `U` carries the class
of the sphere to one. -/
theorem IsSphereClass.map_of_ker_bijective (he : T.IsSphereClass e) {k : (B →₀ ZMod 2) →ₗ[ZMod 2]
    (B' →₀ ZMod 2)}
    (hk : T.IsChainMap T' 0 k)
    (hinj : ∀ z, T.U z = 0 → T.d z = 0 → (∃ w, T'.U w = 0 ∧ T'.d w = k z) →
      ∃ u, T.U u = 0 ∧ T.d u = z)
    (hsurj : ∀ z, T'.U z = 0 → T'.d z = 0 →
      ∃ v, T.U v = 0 ∧ T.d v = 0 ∧ ∃ w, T'.U w = 0 ∧ k v + z = T'.d w) :
    T'.IsSphereClass (k e) where
  mem_deg := by simpa using apply_mem_supported hk.hom he.mem_deg
  U_eq := by rw [← hk.map_U, he.U_eq, map_zero]
  d_eq := by rw [← hk.map_d, he.d_eq, map_zero]
  not_boundary w hwU hwd := by
    obtain ⟨u, hu, hud⟩ := hinj e he.U_eq he.d_eq ⟨w, hwU, hwd⟩
    exact he.not_boundary u hu hud
  span z hzU hzd := by
    obtain ⟨v, hvU, hvd, w, hwU, hw⟩ := hsurj z hzU hzd
    obtain ⟨a, u, hu, rfl⟩ := he.span v hvU hvd
    refine ⟨a, k u + w, by rw [map_add, ← hk.map_U, hu, map_zero, hwU, add_zero], ?_⟩
    rw [map_add T'.d, ← hw, ← hk.map_d, map_add, map_smul]
    abel_nf
    simp [two_zsmul, ZModModule.add_self]

end Tower

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
