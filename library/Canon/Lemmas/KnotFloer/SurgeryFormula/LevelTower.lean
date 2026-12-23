/-
The complex of the levels `i ≥ 0` of graded counts as a tower.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Truncated
import Canon.Lemmas.KnotFloer.SurgeryFormula.DeltaTruncation
import Canon.Lemmas.KnotFloer.SurgeryFormula.SphereFlip

/-!
# The tower of plus levels

The plus complex of graded counts is a tower: raising the level is a right inverse of `U`, and the
kernel of `U` is the hat complex.  So a map given by counts that is bijective on hat homology is
bijective on the homology of these kernels, and a chain map with that property carries the class
of the sphere to one.

## Main results

* `KnotFloer.SurgeryFormula.levelTower`: the tower.
* `KnotFloer.SurgeryFormula.ker_bijective_of_isHatBijective`: the kernels of `U`.
* `KnotFloer.SurgeryFormula.Tower.IsSphereClass.map_of_ker_bijective`: a bijective map carries
  the class.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels FloerAnalysis.GradedTower

namespace KnotFloer.SurgeryFormula

open Classical in
/-- The map that sends `[x, i]` to `[x, i + e]`, or to zero when that is no level of the target. -/
private def levelShift (R : Type*) [CommRing R] (G : Type*) (e : ℤ) (L L' : Set ℤ) :
    (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

open Classical in
/-- A coordinate of a shifted chain. -/
private theorem levelShift_apply {R : Type*} [CommRing R] {G : Type*} {L L' : Set ℤ} (e : ℤ)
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
private theorem lowerLevel_eq {G : Type*} {L : Set ℤ} :
    lowerLevel (ZMod 2) G L = levelShift (ZMod 2) G (-1) L L := by
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [lowerLevel, levelShift, Finsupp.linearCombination_single]
  by_cases h : (p.2 : ℤ) - 1 ∈ L
  · rw [dif_pos h, dif_pos (show (p.2 : ℤ) + -1 ∈ L by rwa [← sub_eq_add_neg])]
    rfl
  · rw [dif_neg h, dif_neg (show (p.2 : ℤ) + -1 ∉ L by rwa [← sub_eq_add_neg])]

/-- A coordinate of a map given by coefficients on a generator. -/
private theorem levelMap_single_coord {G G' : Type*} [Finite G'] {f : G → G' → ℤ → ZMod 2}
    (hf : ∀ x y k, k < 0 → f x y k = 0) {L : Set ℤ} (hL : ∀ k ∈ L, (0 : ℤ) ≤ k)
    (x : G) (i : L) (r : ZMod 2) (y : G') (k : L) :
    levelMap f L (Finsupp.single (x, i) r) (y, k) = r * f x y ((i : ℤ) - k) := by
  have hs : (Function.support fun p : G' × L =>
      Finsupp.single p (f x p.1 ((i : ℤ) - p.2))).Finite := by
    refine Set.Finite.subset (((Set.finite_univ (α := G')).prod
      (Set.finite_Icc (0 : ℤ) (i : ℤ))).preimage
        (f := fun p : G' × L => (p.1, (p.2 : ℤ))) ?_) fun p hp => ?_
    · intro p _ q _ h
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      exact Prod.ext h₁ (Subtype.ext h₂)
    · have hi : (p.2 : ℤ) ≤ i := not_lt.1 fun h => Function.mem_support.1 hp (by
        show Finsupp.single p (f x p.1 ((i : ℤ) - p.2)) = 0
        rw [hf x p.1 ((i : ℤ) - p.2) (by omega), Finsupp.single_zero])
      exact ⟨Set.mem_univ _, hL _ p.2.2, hi⟩
  have key : levelMap f L (Finsupp.single (x, i) r) =
      r • finsum fun p : G' × L => Finsupp.single p (f x p.1 ((i : ℤ) - p.2)) :=
    Finsupp.linearCombination_single _ _ _
  have h₁ := (Finsupp.applyAddHom (y, k) : (G' × L →₀ ZMod 2) →+ ZMod 2).map_finsum hs
  have h₂ := finsum_eq_single
    (fun p : G' × L => Finsupp.single p (f x p.1 ((i : ℤ) - p.2)) (y, k)) (y, k)
    fun p hp => Finsupp.single_eq_of_ne hp.symm
  rw [key, Finsupp.smul_apply, smul_eq_mul]
  exact congrArg (r * ·) (h₁.trans (h₂.trans Finsupp.single_eq_same))

/-- A map given by coefficients commutes with the inclusion of hat. -/
private theorem levelMap_levelShift_zero {G G' : Type*} [Finite G'] {f : G → G' → ℤ → ZMod 2}
    (hf : ∀ x y k, k < 0 → f x y k = 0) (u : G × Flavour.hat.levels →₀ ZMod 2) :
    levelMap f Flavour.plus.levels
        (levelShift (ZMod 2) G 0 Flavour.hat.levels Flavour.plus.levels u) =
      levelShift (ZMod 2) G' 0 Flavour.hat.levels Flavour.plus.levels
        (levelMap f Flavour.hat.levels u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    have hi : (i : ℤ) = 0 := i.2
    have h : (i : ℤ) + 0 ∈ Flavour.plus.levels := show (0 : ℤ) ≤ (i : ℤ) + 0 by omega
    have e : levelShift (ZMod 2) G 0 Flavour.hat.levels Flavour.plus.levels
        (Finsupp.single (x, i) r) = Finsupp.single (x, ⟨(i : ℤ) + 0, h⟩) r := by
      simp only [levelShift, Finsupp.linearCombination_single]
      rw [dif_pos h, Finsupp.smul_single, smul_eq_mul, mul_one]
    refine Finsupp.ext fun ⟨y, k⟩ => ?_
    have hk0 : (0 : ℤ) ≤ k := k.2
    rw [e, levelMap_single_coord hf (L := Flavour.plus.levels) (fun _ h => h), levelShift_apply]
    split_ifs with hk
    · rw [levelMap_single_coord hf (L := Flavour.hat.levels)
        (fun k h => (show k = 0 from h).ge)]
      have hn : (i : ℤ) + 0 - k = i - ((k : ℤ) - 0) := by omega
      exact congrArg (fun n => r * f x y n) hn
    · have hne : (k : ℤ) ≠ 0 := fun h0 => hk (show (k : ℤ) - 0 = 0 by omega)
      exact (congrArg (r * ·) (hf x y ((i : ℤ) + 0 - k) (by omega))).trans (mul_zero r)

/-- The inclusion of hat is injective. -/
private theorem injective_levelShift_zero {G : Type*} : Function.Injective
    (levelShift (ZMod 2) G 0 Flavour.hat.levels Flavour.plus.levels) := by
  intro u v h
  refine Finsupp.ext fun ⟨x, k⟩ => ?_
  have hk : (k : ℤ) = 0 := k.2
  have hm : (k : ℤ) - 0 ∈ Flavour.hat.levels := show (k : ℤ) - 0 = 0 by omega
  have h₁ := DFunLike.congr_fun h (x, (⟨(k : ℤ), hk.ge⟩ : Flavour.plus.levels))
  rw [levelShift_apply, levelShift_apply, dif_pos hm, dif_pos hm] at h₁
  have e : (⟨(k : ℤ) - 0, hm⟩ : Flavour.hat.levels) = k := Subtype.ext (sub_zero _)
  exact (congrArg (fun q => u (x, q)) e).symm.trans (h₁.trans (congrArg (fun q => v (x, q)) e))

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

variable [Finite G'] {c' : G' → G' → ℤ → ZMod 2} {f : G → G' → ℤ → ZMod 2}

/-- **Bijective on hat, bijective on the kernels of `U`.** -/
theorem ker_bijective_of_isHatBijective (hc : ∀ x y k, k < 0 → c x y k = 0)
    (hc' : ∀ x y k, k < 0 → c' x y k = 0) (hf : ∀ x y k, k < 0 → f x y k = 0)
    (hb : IsHatBijective c c' f) :
    (∀ z, lowerLevel (ZMod 2) G Flavour.plus.levels z = 0 →
      levelDifferential c Flavour.plus.levels z = 0 →
      (∃ w, lowerLevel (ZMod 2) G' Flavour.plus.levels w = 0 ∧
        levelDifferential c' Flavour.plus.levels w = levelMap f Flavour.plus.levels z) →
      ∃ u, lowerLevel (ZMod 2) G Flavour.plus.levels u = 0 ∧
        levelDifferential c Flavour.plus.levels u = z) ∧
    ∀ z, lowerLevel (ZMod 2) G' Flavour.plus.levels z = 0 →
      levelDifferential c' Flavour.plus.levels z = 0 →
      ∃ v, lowerLevel (ZMod 2) G Flavour.plus.levels v = 0 ∧
        levelDifferential c Flavour.plus.levels v = 0 ∧
          ∃ w, lowerLevel (ZMod 2) G' Flavour.plus.levels w = 0 ∧
            levelMap f Flavour.plus.levels v + z = levelDifferential c' Flavour.plus.levels w := by
  simp only [show levelDifferential c Flavour.plus.levels = levelMap c Flavour.plus.levels from rfl,
    show levelDifferential c' Flavour.plus.levels = levelMap c' Flavour.plus.levels from rfl]
  refine ⟨fun z hzU hzd ⟨w, hwU, hw⟩ => ?_, fun z hzU hzd => ?_⟩
  · obtain ⟨z₀, rfl⟩ := exists_inclusion_of_lowerLevel_eq_zero hzU
    obtain ⟨w₀, rfl⟩ := exists_inclusion_of_lowerLevel_eq_zero hwU
    rw [levelMap_levelShift_zero hc] at hzd
    rw [levelMap_levelShift_zero hc', levelMap_levelShift_zero hf] at hw
    obtain ⟨u, hu⟩ := hb.1 z₀ (injective_levelShift_zero (hzd.trans (map_zero _).symm))
      ⟨w₀, injective_levelShift_zero hw⟩
    exact ⟨_, lowerLevel_inclusion u, by rw [levelMap_levelShift_zero hc, hu]⟩
  · obtain ⟨z₀, rfl⟩ := exists_inclusion_of_lowerLevel_eq_zero hzU
    rw [levelMap_levelShift_zero hc'] at hzd
    obtain ⟨v, hv, w, hw⟩ := hb.2 z₀ (injective_levelShift_zero (hzd.trans (map_zero _).symm))
    refine ⟨_, lowerLevel_inclusion v, by rw [levelMap_levelShift_zero hc, hv, map_zero], _,
      lowerLevel_inclusion w, ?_⟩
    rw [levelMap_levelShift_zero hf, levelMap_levelShift_zero hc', hw, map_sub,
      ZModModule.sub_eq_add]

namespace Tower

variable {B B' : Type*} {T : Tower B} {T' : Tower B'} {e : B →₀ ZMod 2}

/-- A map of degree zero that is bijective on the homology of the kernels of `U` carries the class
of the sphere to one. -/
theorem IsSphereClass.map_of_ker_bijective (he : T.IsSphereClass e) {k : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)}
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

end KnotFloer.SurgeryFormula

end
