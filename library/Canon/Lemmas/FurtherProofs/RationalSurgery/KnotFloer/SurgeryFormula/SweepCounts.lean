/-
The counts of a sweep below a level continued to all multiplicities.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.EquivariantCounts
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Flavours.Equivalence
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.HatCount
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SweepFlip

/-!
# Sweep counts in all multiplicities

The moves of the last family across the meridian give counts from the copy read at `z` into the
copy read at `w` and, on each label, a homotopy from these after the coefficients at `z` to the
second map, all known below a level `N` only.  Both copies have finitely many degrees, so for `N`
beyond their spread the part of degree zero of the first counts commutes with the differentials in
all multiplicities.  The second map is then continued by the composite and the boundary of the
part of the homotopy of its degree: this agrees with it below `N` wherever it has that degree, is
a chain map, and, once the counts carry the class of the copy at `z` to no boundary, is the flip
after the coefficients at `z` up to an equivariant homotopy.

## Main definitions

* `KnotFloer.SurgeryFormula.degreePartCounts`: the part of one degree of counts.
* `KnotFloer.SurgeryFormula.columnDegree`, `rowDegree`: the degrees of the two copies.

## Main results

* `KnotFloer.SurgeryFormula.convolve_degreePartCounts_comm`: the counts between the copies.
* `KnotFloer.SurgeryFormula.exists_continuation`: the continuation of the second map.
* `KnotFloer.SurgeryFormula.functional_eq_zero_of_boundary`: when the class of `z` is seen.
* `KnotFloer.SurgeryFormula.exists_flip_homotopy_of_continuation`: the flip.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels
  FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels
  FurtherProofs.RationalSurgery.FloerAnalysis.GradedTower FloerAnalysis.Surgery

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

section Shift

open Classical in
/-- The map that sends `[x, i]` to `[x, i + e]`, or to zero when that is no level of the target. -/
private def flavourShift (R G : Type*) [CommRing R] (e : ℤ) (L L' : Set ℤ) :
    (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

open Classical in
/-- A coordinate of a shifted chain. -/
private theorem flavourShift_apply {R G : Type*} [CommRing R] {L L' : Set ℤ} (e : ℤ)
    (v : G × L →₀ R) (x : G) (k : L') :
    flavourShift R G e L L' v (x, k) =
      if h : (k : ℤ) - e ∈ L then v (x, ⟨(k : ℤ) - e, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single p r =>
    obtain ⟨u, i⟩ := p
    simp only [flavourShift, Finsupp.linearCombination_single]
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
private theorem lowerLevel_eq_flavourShift {R G : Type*} [CommRing R] {L : Set ℤ} :
    lowerLevel R G L = flavourShift R G (-1) L L := by
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [lowerLevel, flavourShift, Finsupp.linearCombination_single]
  by_cases h : (p.2 : ℤ) - 1 ∈ L
  · rw [dif_pos h, dif_pos (show (p.2 : ℤ) + -1 ∈ L by rwa [← sub_eq_add_neg])]
    rfl
  · rw [dif_neg h, dif_neg (show (p.2 : ℤ) + -1 ∉ L by rwa [← sub_eq_add_neg])]

/-- The level of hat is one of `+`. -/
private theorem mem_plus_of_hat (i : Flavour.hat.levels) : (i : ℤ) ∈ Flavour.plus.levels :=
  show (0 : ℤ) ≤ (i : ℤ) from (show (i : ℤ) = 0 from i.2).ge

/-- The inclusion of hat in `+` on a generator. -/
private theorem flavourShift_single {V : Type*} (x : V) (i : Flavour.hat.levels) (r : ZMod 2) :
    flavourShift (ZMod 2) V 0 Flavour.hat.levels Flavour.plus.levels (Finsupp.single (x, i) r) =
      Finsupp.single (x, (⟨(i : ℤ), mem_plus_of_hat i⟩ : Flavour.plus.levels)) r := by
  have hi : (i : ℤ) + 0 ∈ Flavour.plus.levels := by
    rw [add_zero]
    exact mem_plus_of_hat i
  simp only [flavourShift, Finsupp.linearCombination_single]
  rw [dif_pos hi, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact congrArg (fun k : Flavour.plus.levels => Finsupp.single (x, k) r)
    (Subtype.ext (add_zero (i : ℤ)))

/-- The inclusion of hat in `+` commutes with maps given by coefficients. -/
private theorem levelMap_flavourShift {V W : Type*} [Finite W] {b : V → W → ℤ → ZMod 2}
    (hb : ∀ x y n, n < 0 → b x y n = 0) (v : V × Flavour.hat.levels →₀ ZMod 2) :
    levelMap b Flavour.plus.levels
        (flavourShift (ZMod 2) V 0 Flavour.hat.levels Flavour.plus.levels v) =
      flavourShift (ZMod 2) W 0 Flavour.hat.levels Flavour.plus.levels
        (levelMap b Flavour.hat.levels v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add u w hu hw => simp only [map_add, hu, hw]
  | single p r =>
    obtain ⟨x, i⟩ := p
    have hi : (i : ℤ) = 0 := i.2
    refine Finsupp.ext fun q => ?_
    obtain ⟨y, k⟩ := q
    have hk : (0 : ℤ) ≤ (k : ℤ) := k.2
    rw [flavourShift_single, levelMap_single_apply (isSummable_hat_plus hb).2, flavourShift_apply]
    by_cases h : (k : ℤ) - 0 ∈ Flavour.hat.levels
    · rw [dif_pos h, levelMap_single_apply (isSummable_hat_plus hb).1]
      exact congrArg (fun n : ℤ => r * b x y n)
        (show (i : ℤ) - (k : ℤ) = (i : ℤ) - ((k : ℤ) - 0) by omega)
    · rw [dif_neg h]
      have hk0 : (k : ℤ) ≠ 0 := fun h0 => h (show (k : ℤ) - 0 = 0 by omega)
      have h0 : b x y ((i : ℤ) - (k : ℤ)) = 0 := hb x y _ (by omega)
      exact (congrArg (fun t : ZMod 2 => r * t) h0).trans (mul_zero r)

/-- `U` vanishes on the image of hat. -/
private theorem lowerLevel_flavourShift {V : Type*} (v : V × Flavour.hat.levels →₀ ZMod 2) :
    lowerLevel (ZMod 2) V Flavour.plus.levels
      (flavourShift (ZMod 2) V 0 Flavour.hat.levels Flavour.plus.levels v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add u w hu hw => rw [map_add, map_add, hu, hw, add_zero]
  | single p r =>
    obtain ⟨x, i⟩ := p
    have hi : (i : ℤ) = 0 := i.2
    rw [flavourShift_single]
    simp only [lowerLevel, Finsupp.linearCombination_single]
    split_ifs with h
    · have h' : (0 : ℤ) ≤ (i : ℤ) - 1 := h
      omega
    · exact smul_zero _

/-- The inclusion of hat in `+` is injective. -/
private theorem injective_flavourShift {V : Type*} : Function.Injective
    (flavourShift (ZMod 2) V 0 Flavour.hat.levels Flavour.plus.levels) := by
  have key : ∀ (v : V × Flavour.hat.levels →₀ ZMod 2) (x : V) (k : Flavour.hat.levels),
      flavourShift (ZMod 2) V 0 Flavour.hat.levels Flavour.plus.levels v
        (x, (⟨(k : ℤ), mem_plus_of_hat k⟩ : Flavour.plus.levels)) = v (x, k) := fun v x k => by
    have hk0 : (k : ℤ) = 0 := k.2
    have h : ((⟨(k : ℤ), mem_plus_of_hat k⟩ : Flavour.plus.levels) : ℤ) - 0 ∈
        Flavour.hat.levels := show (k : ℤ) - 0 = 0 by omega
    rw [flavourShift_apply, dif_pos h]
    exact congrArg (fun j : Flavour.hat.levels => v (x, j)) (Subtype.ext (sub_zero (k : ℤ)))
  intro v w e
  refine Finsupp.ext fun q => ?_
  obtain ⟨x, k⟩ := q
  rw [← key v x k, ← key w x k, e]

/-- The kernel of `U` on `+` comes from hat. -/
private theorem exists_flavourShift_eq {V : Type*} {v : V × Flavour.plus.levels →₀ ZMod 2}
    (hv : lowerLevel (ZMod 2) V Flavour.plus.levels v = 0) :
    ∃ z, flavourShift (ZMod 2) V 0 Flavour.hat.levels Flavour.plus.levels z = v := by
  let f : V × Flavour.hat.levels → V × Flavour.plus.levels :=
    fun p => (p.1, ⟨(p.2 : ℤ), mem_plus_of_hat p.2⟩)
  have hf : Function.Injective f := fun p q e =>
    Prod.ext (congrArg Prod.fst e :)
      (Subtype.ext (congrArg (fun t : V × Flavour.plus.levels => (t.2 : ℤ)) e :))
  refine ⟨Finsupp.comapDomain f v hf.injOn, Finsupp.ext fun q => ?_⟩
  obtain ⟨x, k⟩ := q
  have hk : (0 : ℤ) ≤ (k : ℤ) := k.2
  rw [flavourShift_apply]
  by_cases h : (k : ℤ) - 0 ∈ Flavour.hat.levels
  · rw [dif_pos h, Finsupp.comapDomain_apply]
    exact congrArg (fun j : Flavour.plus.levels => v (x, j)) (Subtype.ext (sub_zero (k : ℤ)))
  · rw [dif_neg h]
    have hk0 : (k : ℤ) ≠ 0 := fun h0 => h (show (k : ℤ) - 0 = 0 by omega)
    have hk1 : (k : ℤ) - 1 ∈ Flavour.plus.levels := show (0 : ℤ) ≤ (k : ℤ) - 1 by omega
    have hk2 : ((⟨(k : ℤ) - 1, hk1⟩ : Flavour.plus.levels) : ℤ) - -1 ∈ Flavour.plus.levels :=
      show (0 : ℤ) ≤ (k : ℤ) - 1 - -1 by omega
    have e := DFunLike.congr_fun hv (x, (⟨(k : ℤ) - 1, hk1⟩ : Flavour.plus.levels))
    rw [lowerLevel_eq_flavourShift, flavourShift_apply, dif_pos hk2, Finsupp.zero_apply] at e
    exact e.symm.trans (congrArg (fun j : Flavour.plus.levels => v (x, j))
      (Subtype.ext (show (k : ℤ) - 1 - -1 = (k : ℤ) by omega)))

end Shift

section Part

variable {X Y Z : Type*}

/-- *The part of the degree `e`* of counts between graded sets, the multiplicity counting
twice. -/
def degreePartCounts (M : X → ℤ) (M' : Y → ℤ) (e : ℤ) (b : X → Y → ℤ → ZMod 2) (x : X) (y : Y)
    (n : ℤ) : ZMod 2 :=
  if M' y = M x + 2 * n + e then b x y n else 0

variable {M : X → ℤ} {M' : Y → ℤ} {M'' : Z → ℤ}

/-- A part has its degree. -/
theorem degree_of_degreePartCounts {e : ℤ} {b : X → Y → ℤ → ZMod 2} {x : X} {y : Y} {n : ℤ}
    (h : degreePartCounts M M' e b x y n ≠ 0) : M' y = M x + 2 * n + e := by
  by_contra he
  exact h (if_neg he)

/-- A part has no negative multiplicities. -/
theorem degreePartCounts_neg {e : ℤ} {b : X → Y → ℤ → ZMod 2}
    (hb : ∀ x y n, n < 0 → b x y n = 0) (x : X) (y : Y) (n : ℤ) (hn : n < 0) :
    degreePartCounts M M' e b x y n = 0 := by
  simp [degreePartCounts, hb x y n hn]

/-- **The part of a composite after counts of one degree.** -/
theorem convolve_degreePartCounts_right {a : X → Y → ℤ → ZMod 2} {b : Y → Z → ℤ → ZMod 2}
    {e₁ e₂ e : ℤ} (ha : ∀ x y n, a x y n ≠ 0 → M' y = M x + 2 * n + e₁) (he : e₁ + e₂ = e) (x : X)
    (z : Z) (n : ℤ) :
    convolve a (degreePartCounts M' M'' e₂ b) x z n =
      degreePartCounts M M'' e (convolve a b) x z n := by
  classical
  simp only [degreePartCounts, convolve]
  split_ifs with h
  · refine finsum_congr fun y => Finset.sum_congr rfl fun k _ => ?_
    rcases eq_or_ne (a x y k) 0 with h0 | h0
    · simp [h0]
    · have := ha x y k h0
      rw [if_pos (by omega)]
  · refine finsum_eq_zero_of_forall_eq_zero fun y => Finset.sum_eq_zero fun k _ => ?_
    rcases eq_or_ne (a x y k) 0 with h0 | h0
    · simp [h0]
    · have := ha x y k h0
      rw [if_neg (by omega), mul_zero]

/-- **The part of a composite before counts of one degree.** -/
theorem convolve_degreePartCounts_left {a : X → Y → ℤ → ZMod 2} {b : Y → Z → ℤ → ZMod 2}
    {e₁ e₂ e : ℤ} (hb : ∀ y z n, b y z n ≠ 0 → M'' z = M' y + 2 * n + e₂) (he : e₁ + e₂ = e)
    (x : X) (z : Z) (n : ℤ) :
    convolve (degreePartCounts M M' e₁ a) b x z n =
      degreePartCounts M M'' e (convolve a b) x z n := by
  classical
  simp only [degreePartCounts, convolve]
  split_ifs with h
  · refine finsum_congr fun y => Finset.sum_congr rfl fun k _ => ?_
    rcases eq_or_ne (b y z (n - k)) 0 with h0 | h0
    · simp [h0]
    · have := hb y z (n - k) h0
      rw [if_pos (by omega)]
  · refine finsum_eq_zero_of_forall_eq_zero fun y => Finset.sum_eq_zero fun k _ => ?_
    rcases eq_or_ne (b y z (n - k)) 0 with h0 | h0
    · simp [h0]
    · have := hb y z (n - k) h0
      rw [if_neg (by omega), zero_mul]

/-- Counts that commute give maps of the levels `i ≥ 0` that commute. -/
private theorem levelMap_comm {V W : Type*} [Finite V] [Finite W] {a : V → V → ℤ → ZMod 2}
    {b : V → W → ℤ → ZMod 2} {d : W → W → ℤ → ZMod 2} (ha : ∀ x y n, n < 0 → a x y n = 0)
    (hb : ∀ x y n, n < 0 → b x y n = 0) (hd : ∀ x y n, n < 0 → d x y n = 0)
    (h : ∀ x y n, convolve a b x y n = convolve b d x y n) (u : V × plusLevels →₀ ZMod 2) :
    levelMap b plusLevels (levelDifferential a plusLevels u) =
      levelDifferential d plusLevels (levelMap b plusLevels u) :=
  LinearMap.congr_fun (((levelMap_comp_hat_plus ha hb).2.trans
    (congrArg (fun b => levelMap b Flavour.plus.levels) (funext₃ h))).trans
      (levelMap_comp_hat_plus hb hd).2.symm) u

/-- Counts of one degree give a homogeneous map of the levels `i ≥ 0`. -/
private theorem isHomogeneous_levelMap_plus {V W : Type*} [Finite W] {gV : V → ℤ} {gW : W → ℤ}
    {b : V → W → ℤ → ZMod 2} {e : ℤ} (hb : ∀ x y n, n < 0 → b x y n = 0)
    (hdeg : ∀ x y n, b x y n ≠ 0 → gW y = gV x + 2 * n + e) :
    IsHomogeneous (levelDegree gV) (levelDegree gW) e (levelMap b plusLevels) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ hp
  rw [mem_support_iff, levelMap_single_apply (isSummable_of_bddBelow hb bddBelow_Ici),
    one_mul] at hp
  have := hdeg x y _ hp
  simp only [levelDegree]
  omega

end Part

variable {G G₀ : Type*} {C : KnotComplex G}

variable (C) in
/-- The degree of the copy read at `w`. -/
@[reducible] def columnDegree (e₀ : G₀ ≃ G) (y : G₀) : ℤ :=
  C.maslov (e₀ y)

variable (C) in
/-- The degree of the copy read at `z`. -/
@[reducible] def rowDegree (e₀ : G₀ ≃ G) (y : G₀) : ℤ :=
  C.maslov (e₀ y) - 2 * C.alexander (e₀ y)

variable {e₀ : G₀ ≃ G} {c₀ c₀' : G₀ → G₀ → ℤ → ZMod 2}
  (hneg₀ : ∀ x y j, j < 0 → c₀ x y j = 0)
  (hc₀ : ∀ x y (j : ℕ), c₀ x y j = (C.differential (single (e₀ x) 1) (e₀ y)).coeff (single 0 j))
  (hneg₀' : ∀ x y j, j < 0 → c₀' x y j = 0)
  (hc₀' : ∀ x y j, c₀' x y j = coeffCounts C.differential e₀
    (fun v => C.alexander v - C.alexander (e₀ x)) (e₀ x) y j)

include hneg₀ hc₀ in
/-- The differential of the copy read at `w` has degree `-1`. -/
theorem degree_columnCounts (x y : G₀) (n : ℤ) (hn : c₀ x y n ≠ 0) :
    columnDegree C e₀ y = columnDegree C e₀ x + 2 * n + -1 := by
  rcases lt_or_ge n 0 with h0 | h0
  · exact absurd (hneg₀ x y n h0) hn
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = j := ⟨_, (Int.toNat_of_nonneg h0).symm⟩
  rw [hc₀] at hn
  have := C.maslov_differential _ _ _ (MvPolynomial.mem_support_iff.2 hn)
  rw [single_eq_same] at this
  simp only [columnDegree]
  omega

include hc₀' in
/-- The differential of the copy read at `z` has degree `-1`. -/
theorem degree_rowCounts (x y : G₀) (n : ℤ) (hn : c₀' x y n ≠ 0) :
    rowDegree C e₀ y = rowDegree C e₀ x + 2 * n + -1 := by
  rw [hc₀', coeffCounts] at hn
  split_ifs at hn with h0
  · have := C.maslov_differential _ _ _ (MvPolynomial.mem_support_iff.2 hn)
    rw [single_eq_same, Int.toNat_of_nonneg h0] at this
    simp only [rowDegree]
    omega
  · exact absurd rfl hn

variable {N : ℕ} {kz : G₀ → G₀ → ℤ → ZMod 2}

include hneg₀ hc₀ hc₀' in
/-- **The counts between the copies in all multiplicities**: the part of degree zero of counts
that commute below `N` commutes in all, once `N` is beyond the spread of the degrees. -/
theorem convolve_degreePartCounts_comm
    (hkz : ∀ x y, ∀ n < (N : ℤ), convolve c₀' kz x y n = convolve kz c₀ x y n)
    (hN : ∀ x y, columnDegree C e₀ y - rowDegree C e₀ x + 1 < 2 * N) (x y : G₀) (n : ℤ) :
    convolve c₀' (degreePartCounts (rowDegree C e₀) (columnDegree C e₀) 0 kz) x y n =
      convolve (degreePartCounts (rowDegree C e₀) (columnDegree C e₀) 0 kz) c₀ x y n := by
  rw [convolve_degreePartCounts_right (degree_rowCounts hc₀') (add_zero (-1)),
    convolve_degreePartCounts_left (degree_columnCounts hneg₀ hc₀) (zero_add (-1))]
  simp only [degreePartCounts]
  split_ifs with h
  · have := hN x y
    exact hkz x y n (by omega)
  · rfl

variable {X : Type*} {f : (X →₀ FU) →ₗ[FU] (G →₀ FU)} {δ : (X →₀ FU) →ₗ[FU] (X →₀ FU)}
  {c : X → X → ℤ → ZMod 2} {gr : X → ℤ} {s : ℤ}
  (hcgr : IsGradedBy c gr)
  (hδ : ∀ x y (j : ℕ), c x y j = (δ (single x 1) y).coeff (single 0 j))
  (hlev : HasLevelLE f C.alexander s) (hfd : f ∘ₗ δ = C.differential ∘ₗ f)
  (hdeg : ∀ x v, ∀ μ ∈ (f (single x 1) v).support, C.maslov v - 2 * (μ 0 : ℤ) = gr x)

include hdeg in
/-- The coefficients at `z` of a class map have the degree `-2 s`. -/
theorem degree_shiftCounts (x : X) (y : G₀) (n : ℤ)
    (hn : coeffCounts f e₀ (fun v => C.alexander v - s) x y n ≠ 0) :
    rowDegree C e₀ y = gr x + 2 * n + -(2 * s) := by
  simp only [coeffCounts] at hn
  split_ifs at hn with h0
  · have := hdeg x _ _ (MvPolynomial.mem_support_iff.2 hn)
    rw [single_eq_same, Int.toNat_of_nonneg h0] at this
    simp only [rowDegree]
    omega
  · exact absurd rfl hn

variable [Finite X] [Finite G₀]

include hcgr hδ hlev hfd hneg₀' hc₀' in
/-- **The coefficients at `z`** commute with the differentials. -/
theorem convolve_shiftCounts_comm (x : X) (y : G₀) (n : ℤ) :
    convolve c (coeffCounts f e₀ fun v => C.alexander v - s) x y n =
      convolve (coeffCounts f e₀ fun v => C.alexander v - s) c₀' x y n := by
  have hneg := hcgr.eq_zero_of_neg
  set F := coeffCounts f e₀ fun v => C.alexander v - s
  have hF : ∀ x y n, n < 0 → F x y n = 0 := coeffCounts_shift_neg hlev e₀
  refine congrFun (congrFun (congrFun (eq_of_levelMap_plus_eq (fun x y n => convolve_of_neg _ _ x y)
    (fun x y n => convolve_of_neg _ _ x y) ?_) x) y) n
  refine ((levelMap_comp_hat_plus hneg hF).2.symm.trans ?_).trans
    (levelMap_comp_hat_plus hF hneg₀').2
  refine LinearMap.ext fun u =>
    (copyModel e₀ (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander)).injective ?_
  simp only [LinearMap.comp_apply]
  have hs := isGradedChainMap_projection_shift C s
  refine Eq.trans ?_ (copyModel_levelDifferential_row e₀ hneg₀' hc₀' _).symm
  refine (shift_regionMap_eq hlev e₀ _).symm.trans
    (Eq.trans ?_ (congrArg (bComplex' C).differential (shift_regionMap_eq hlev e₀ u)))
  exact (congrArg _ (LinearMap.congr_fun (regionMap_comp_levelDifferential
      (isUpperSet_aRegion s).ordConnected mem_aRegion_diagonal hlev hδ hneg hfd) u)).trans
    (LinearMap.congr_fun hs.1 (regionMap f C.alexander (aRegion s) u))

include hneg₀ hc₀ in
/-- The differential of the copy read at `w` squares to zero. -/
theorem convolve_columnCounts_sq : convolve c₀ c₀ = 0 := by
  refine eq_of_levelMap_plus_eq (fun x y n hn => convolve_of_neg _ _ x y hn) (fun _ _ _ _ => rfl) ?_
  rw [← (levelMap_comp_hat_plus hneg₀ hneg₀).2]
  refine LinearMap.ext fun v => ?_
  have hd := copyModel_levelDifferential (C := C) e₀ hneg₀ hc₀
  refine (copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander)).injective ?_
  have hsq := LinearMap.congr_fun (bComplex C).differential_sq
    (copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) v)
  rw [LinearMap.comp_apply, LinearMap.zero_apply] at hsq
  rw [show levelMap (0 : G₀ → G₀ → ℤ → ZMod 2) Flavour.plus.levels = 0 by
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring (Finsupp.ext fun q => ?_)
    simp [levelMap_single_apply (isSummable_hat_plus (fun _ _ _ _ => rfl :
      ∀ x y n, n < 0 → (0 : G₀ → G₀ → ℤ → ZMod 2) x y n = 0)).2], LinearMap.zero_apply]
  exact ((hd _).trans (congrArg _ (hd v))).trans (hsq.trans (map_zero _).symm)

variable {fh K : X → G₀ → ℤ → ZMod 2}

include hneg₀ hc₀ hneg₀' hc₀' hcgr hδ hlev hfd hdeg in
/-- **The continuation of the second map.**  From counts between the copies that commute below
`N` and a homotopy below `N` of their composite with the coefficients at `z` to the second map,
counts of the degree of the second map that agree with it below `N` where it has that degree,
commute with the differentials and are the composite up to a homotopy of counts. -/
theorem exists_continuation (hsq : ∀ x y n, convolve c c x y n = 0)
    (hnegz : ∀ x y n, n < 0 → kz x y n = 0) (hnegK : ∀ x y n, n < 0 → K x y n = 0)
    (hkz : ∀ x y, ∀ n < (N : ℤ), convolve c₀' kz x y n = convolve kz c₀ x y n)
    (hN : ∀ x y, columnDegree C e₀ y - rowDegree C e₀ x + 1 < 2 * N)
    (hnull : ∀ x y, ∀ n < (N : ℤ),
      convolve (coeffCounts f e₀ fun v => C.alexander v - s) kz x y n + fh x y n =
        convolve c K x y n + convolve K c₀ x y n) :
    ∃ F K₀ : X → G₀ → ℤ → ZMod 2, (∀ x y n, n < 0 → F x y n = 0) ∧
      (∀ x y n, n < 0 → K₀ x y n = 0) ∧
      (∀ x y n, F x y n ≠ 0 → columnDegree C e₀ y = gr x + 2 * n + -(2 * s)) ∧
      (∀ x y n, K₀ x y n ≠ 0 → columnDegree C e₀ y = gr x + 2 * n + (1 - 2 * s)) ∧
      (∀ x y, ∀ n < (N : ℤ),
        F x y n = degreePartCounts gr (columnDegree C e₀) (-(2 * s)) fh x y n) ∧
      (∀ x y n, convolve c F x y n = convolve F c₀ x y n) ∧
      ∀ x y n, convolve (coeffCounts f e₀ fun v => C.alexander v - s)
          (degreePartCounts (rowDegree C e₀) (columnDegree C e₀) 0 kz) x y n + F x y n =
        convolve c K₀ x y n + convolve K₀ c₀ x y n := by
  set fz := coeffCounts f e₀ fun v => C.alexander v - s
  set kz₀ := degreePartCounts (rowDegree C e₀) (columnDegree C e₀) 0 kz with hkz₀
  set K₀ := degreePartCounts gr (columnDegree C e₀) (1 - 2 * s) K with hK₀
  have nfz : ∀ x y n, n < 0 → fz x y n = 0 := coeffCounts_shift_neg hlev e₀
  have nkz : ∀ x y n, n < 0 → kz₀ x y n = 0 := degreePartCounts_neg hnegz
  have nK : ∀ x y n, n < 0 → K₀ x y n = 0 := degreePartCounts_neg hnegK
  have nc := hcgr.eq_zero_of_neg
  have hcdeg : ∀ x y n, c x y n ≠ 0 → gr y = gr x + 2 * n + -1 := fun x y n hn => by
    have := hcgr.degree_eq x y n hn
    omega
  have hfz : ∀ x y n, convolve fz kz₀ x y n =
      degreePartCounts gr (columnDegree C e₀) (-(2 * s)) (convolve fz kz) x y n :=
    convolve_degreePartCounts_right (degree_shiftCounts hdeg) (add_zero _)
  have hcK : ∀ x y n, convolve c K₀ x y n =
      degreePartCounts gr (columnDegree C e₀) (-(2 * s)) (convolve c K) x y n :=
    convolve_degreePartCounts_right hcdeg (by ring)
  have hKc : ∀ x y n, convolve K₀ c₀ x y n =
      degreePartCounts gr (columnDegree C e₀) (-(2 * s)) (convolve K c₀) x y n :=
    convolve_degreePartCounts_left (degree_columnCounts hneg₀ hc₀) (by ring)
  refine ⟨convolve fz kz₀ + (convolve c K₀ + convolve K₀ c₀), K₀,
    fun x y n hn => by simp [convolve_of_neg _ _ _ _ hn], nK, fun x y n h => ?_,
    fun x y n h => degree_of_degreePartCounts h, fun x y n hn => ?_, fun x y n => ?_,
    fun x y n => ?_⟩
  · simp only [Pi.add_apply, hfz, hcK, hKc, degreePartCounts] at h
    by_contra hd
    simp [if_neg hd] at h
  · simp only [Pi.add_apply, hfz, hcK, hKc, degreePartCounts]
    by_cases hd : columnDegree C e₀ y = gr x + 2 * n + -(2 * s)
    · simp only [if_pos hd, ← hnull x y n hn]
      rw [← add_assoc, ZModModule.add_self, zero_add]
    · simp only [if_neg hd, add_zero]
  · have hczK : convolve c (convolve c K₀) = 0 := by
      rw [← convolve_assoc nc nc nK, show convolve c c = 0 from funext₃ hsq]
      exact funext₃ fun x y n => by simp [convolve]
    have hKcc : convolve (convolve K₀ c₀) c₀ = 0 := by
      rw [convolve_assoc nK hneg₀ hneg₀, convolve_columnCounts_sq hneg₀ hc₀]
      exact funext₃ fun x y n => by simp [convolve]
    have hmid : convolve c (convolve fz kz₀) = convolve (convolve fz kz₀) c₀ := by
      rw [← convolve_assoc nc nfz nkz, funext₃ fun x y n =>
          convolve_shiftCounts_comm hneg₀' hc₀' hcgr hδ hlev hfd x y n,
        convolve_assoc nfz hneg₀' nkz, convolve_assoc nfz nkz hneg₀,
        funext₃ fun x y n => convolve_degreePartCounts_comm hneg₀ hc₀ hc₀' hkz hN x y n]
    simp only [convolve_add_left, convolve_add_right, hczK, hKcc, hmid, Pi.zero_apply, zero_add,
      add_zero]
    rw [convolve_assoc nc nK hneg₀]
  · rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply,
      ← add_assoc, ZModModule.add_self, zero_add]

/-- The part of degree zero of counts between the copies, on the levels `i ≥ 0`. -/
@[reducible] def copyMap (C : KnotComplex G) (e₀ : G₀ ≃ G) (kz : G₀ → G₀ → ℤ → ZMod 2) :
    (G₀ × plusLevels →₀ ZMod 2) →ₗ[ZMod 2] (G₀ × plusLevels →₀ ZMod 2) :=
  levelMap (degreePartCounts (rowDegree C e₀) (columnDegree C e₀) 0 kz) plusLevels

include hneg₀ hc₀ hneg₀' hc₀' hcgr hδ hlev hfd in
/-- **A class that goes to a boundary is seen by no label.**  If the counts between the copies
carry the class of the copy at `z` to a boundary, a functional of degree zero vanishing on the
boundaries of `B⁺` vanishes on the second map at every hat cycle of the label. -/
theorem functional_eq_zero_of_boundary (hnegz : ∀ x y n, n < 0 → kz x y n = 0)
    (hnegK : ∀ x y n, n < 0 → K x y n = 0) (hnegh : ∀ x y n, n < 0 → fh x y n = 0) (hN0 : 0 < N)
    (hkz : ∀ x y, ∀ n < (N : ℤ), convolve c₀' kz x y n = convolve kz c₀ x y n)
    (hnull : ∀ x y, ∀ n < (N : ℤ),
      convolve (coeffCounts f e₀ fun v => C.alexander v - s) kz x y n + fh x y n =
        convolve c K x y n + convolve K c₀ x y n)
    {φ : (bComplex C).Chain →ₗ[ZMod 2] ZMod 2}
    (hφd : ∀ v, φ ((bComplex C).differential v) = 0)
    (hφ : ∀ p, (bComplex C).grading p ≠ 0 → φ (single p 1) = 0)
    {cl' : (bComplex' C).Chain} (hcl' : (rowTower C).IsSphereClass cl')
    (hbd : ∃ v, levelDifferential c₀ plusLevels v = copyMap C e₀ kz
      ((copyModel e₀ (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander)).symm cl'))
    {u : X × Flavour.hat.levels →₀ ZMod 2} (hu : levelMap c Flavour.hat.levels u = 0) :
    φ (copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander)
      (flavourShift (ZMod 2) G₀ 0 Flavour.hat.levels Flavour.plus.levels
        (levelMap fh Flavour.hat.levels u))) = 0 := by
  classical
  set Φc := copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) with hΦc
  set Φr := copyModel e₀ (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander) with hΦr
  set fz := coeffCounts f e₀ fun v => C.alexander v - s
  set kz₀ := degreePartCounts (rowDegree C e₀) (columnDegree C e₀) 0 kz
  set incl := flavourShift (ZMod 2) G₀ 0 Flavour.hat.levels Flavour.plus.levels
  set ψ := φ ∘ₗ Φc.toLinearMap ∘ₗ incl with hψ
  have nc := hcgr.eq_zero_of_neg
  have nfz : ∀ x y n, n < 0 → fz x y n = 0 := coeffCounts_shift_neg hlev e₀
  have nkz : ∀ x y n, n < 0 → kz₀ x y n = 0 := degreePartCounts_neg hnegz
  have hψd : ∀ v, ψ (levelMap c₀ Flavour.hat.levels v) = 0 := fun v => by
    change φ (Φc (incl (levelMap c₀ Flavour.hat.levels v))) = 0
    rw [← levelMap_flavourShift hneg₀]
    exact (congrArg φ (copyModel_levelDifferential e₀ hneg₀ hc₀ (incl v))).trans (hφd _)
  have hcopy : ∀ v, levelMap kz Flavour.hat.levels (levelMap c₀' Flavour.hat.levels v) =
      levelMap c₀ Flavour.hat.levels (levelMap kz Flavour.hat.levels v) := fun v => by
    refine LinearMap.congr_fun (((levelMap_comp_hat_plus hneg₀' hnegz).1.trans ?_).trans
      (levelMap_comp_hat_plus hnegz hneg₀).1.symm) v
    exact levelMap_congr (D := {j : ℤ | j < (N : ℤ)})
      (sub_mem_of_hat (show (0 : ℤ) < N by omega)) fun x y n hn => hkz x y n hn
  -- the second map on the cycle
  have hfh : ψ (levelMap fh Flavour.hat.levels u) =
      ψ (levelMap kz Flavour.hat.levels (levelMap fz Flavour.hat.levels u)) := by
    have h := congrArg (fun g => ψ (g u)) (levelMap_congr (D := {j : ℤ | j < (N : ℤ)})
      (L := Flavour.hat.levels) (sub_mem_of_hat (show (0 : ℤ) < N by omega))
      (c := convolve fz kz + fh) (c' := convolve c K + convolve K c₀) fun x y n hn =>
        hnull x y n hn)
    have ns := fun {a : X → G₀ → ℤ → ZMod 2}
      (ha : ∀ x y n, n < 0 → a x y n = 0) => (isSummable_hat_plus ha).1
    have n1 : ∀ x y n, n < 0 → convolve fz kz x y n = 0 := fun x y n => convolve_of_neg _ _ x y
    have n2 : ∀ x y n, n < 0 → convolve c K x y n = 0 := fun x y n => convolve_of_neg _ _ x y
    have n3 : ∀ x y n, n < 0 → convolve K c₀ x y n = 0 := fun x y n => convolve_of_neg _ _ x y
    simp only [levelMap_add (ns n1) (ns hnegh), levelMap_add (ns n2) (ns n3),
      ← (levelMap_comp_hat_plus nfz hnegz).1, ← (levelMap_comp_hat_plus nc hnegK).1,
      ← (levelMap_comp_hat_plus hnegK hneg₀).1, LinearMap.add_apply, LinearMap.comp_apply, hu,
      map_zero, map_add, hψd, add_zero] at h
    exact (eq_neg_of_add_eq_zero_right h).trans (ZModModule.neg_eq_self _)
  -- the class at `z` of the coefficients
  obtain ⟨z₀, hz₀⟩ := exists_flavourShift_eq (v := Φr.symm cl') (Φr.injective
    ((copyModel_lowerLevel_row e₀ _).trans
      (((congrArg _ (Φr.apply_symm_apply cl')).trans hcl'.U_eq).trans (map_zero Φr).symm)))
  have hfzd : levelMap c₀' Flavour.hat.levels (levelMap fz Flavour.hat.levels u) = 0 := by
    have h := LinearMap.congr_fun (((levelMap_comp_hat_plus nc nfz).1.trans (congrArg
      (fun b => levelMap b Flavour.hat.levels) (funext₃ fun x y n =>
        convolve_shiftCounts_comm hneg₀' hc₀' hcgr hδ hlev hfd x y n))).trans
      (levelMap_comp_hat_plus nfz hneg₀').1.symm) u
    simp only [LinearMap.comp_apply, hu, map_zero] at h
    exact h.symm
  obtain ⟨a, w, hwU, hw⟩ := hcl'.span (Φr (incl (levelMap fz Flavour.hat.levels u)))
    ((copyModel_lowerLevel_row e₀ _).symm.trans
      ((congrArg Φr (lowerLevel_flavourShift _)).trans (map_zero _)))
    ((copyModel_levelDifferential_row e₀ hneg₀' hc₀' _).symm.trans ((congrArg Φr
      ((levelMap_flavourShift hneg₀' _).trans ((congrArg incl hfzd).trans (map_zero _)))).trans
        (map_zero _)))
  obtain ⟨w₀, hw₀⟩ := exists_flavourShift_eq (v := Φr.symm w) (Φr.injective
    ((copyModel_lowerLevel_row e₀ _).trans
      (((congrArg _ (Φr.apply_symm_apply w)).trans hwU).trans (map_zero Φr).symm)))
  have hfz : levelMap fz Flavour.hat.levels u = a • z₀ + levelMap c₀' Flavour.hat.levels w₀ := by
    refine injective_flavourShift (Φr.injective ?_)
    refine hw.trans (Eq.trans ?_ (congrArg Φr ((map_add incl _ _).trans (congrArg₂ (· + ·)
      (map_smul incl a z₀) (levelMap_flavourShift hneg₀' w₀).symm))).symm)
    refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) (map_add Φr _ _).symm
    · exact ((map_smul Φr a _).trans (congrArg (a • ·)
        ((congrArg Φr hz₀).trans (Φr.apply_symm_apply _)))).symm
    · exact ((copyModel_levelDifferential_row e₀ hneg₀' hc₀' _).trans
        (congrArg _ ((congrArg Φr hw₀).trans (Φr.apply_symm_apply w)))).symm
  -- only the part of degree zero meets the class and the functional
  have hz : ψ (levelMap kz Flavour.hat.levels z₀) = ψ (levelMap kz₀ Flavour.hat.levels z₀) := by
    have hψ0 : ∀ q : G₀ × Flavour.hat.levels, columnDegree C e₀ q.1 ≠ 0 → ψ (single q 1) = 0 := by
      rintro ⟨y, j⟩ hq
      have hj : (j : ℤ) = 0 := j.2
      have hj' : (j : ℤ) ∈ Flavour.plus.levels := show (0 : ℤ) ≤ j by omega
      have e : incl (single (y, j) 1) = single (y, ⟨j, hj'⟩) 1 := by
        refine Finsupp.ext fun ⟨v, k⟩ => ?_
        simp only [incl, flavourShift_apply, sub_zero]
        split_ifs with hk
        · simp only [single_apply, Prod.mk.injEq, Subtype.ext_iff]
        · refine (single_eq_of_ne fun e => hk ?_).symm
          have := congrArg Subtype.val (Prod.mk.inj e).2
          show (k : ℤ) = 0
          simp only at this
          omega
      change φ (Φc (incl (single (y, j) 1))) = 0
      refine (congrArg φ ((congrArg Φc e).trans
        (Finsupp.domLCongr_single (e := copyIndex e₀ _ _) _ _))).trans (hφ _ ?_)
      change infinityGrading C.maslov _ ≠ 0
      refine (grading_copyIndex e₀ _ _ _).trans_ne ?_
      simpa [hj] using hq
    have hdeg₀ : ∀ p ∈ z₀.support, rowDegree C e₀ p.1 = 0 := by
      intro p hp
      have hp' : (p.2 : ℤ) = 0 := p.2.2
      have hp'' : (p.2 : ℤ) ∈ Flavour.plus.levels := show (0 : ℤ) ≤ p.2 by omega
      have hm := hcl'.mem_deg (show copyIndex e₀ (fun v => -C.alexander v)
          (mem_bRegion'_iff C.alexander) (p.1, ⟨p.2, hp''⟩) ∈ cl'.support by
        refine mem_support_iff.2 fun h0 => mem_support_iff.1 hp ?_
        have h := DFunLike.congr_fun ((congrArg Φr hz₀).trans (Φr.apply_symm_apply cl'))
          (copyIndex e₀ (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander) (p.1, ⟨p.2, hp''⟩))
        refine Eq.trans ?_ (((copyModel_apply e₀ _ _ _ _).symm.trans h).trans h0)
        refine Eq.trans (Eq.symm ?_) (congrArg (incl z₀) (Equiv.symm_apply_apply _ _)).symm
        show flavourShift (ZMod 2) G₀ 0 Flavour.hat.levels Flavour.plus.levels z₀
          (p.1, (⟨(p.2 : ℤ), hp''⟩ : Flavour.plus.levels)) = z₀ p
        simp [flavourShift_apply, p.2.2])
      change infinityGrading C.maslov _ = 0 at hm
      rw [grading_copyIndex] at hm
      simp only [rowDegree]
      simp only [hp'] at hm
      omega
    have hext : ∀ v v' : G₀ × Flavour.hat.levels →₀ ZMod 2,
        (∀ q, columnDegree C e₀ q.1 = 0 → v q = v' q) → ψ v = ψ v' := fun v v' h => by
      refine sub_eq_zero.1 ((map_sub ψ v v').symm.trans ?_)
      rw [← (v - v').sum_single]
      simp only [Finsupp.sum, map_sum]
      refine Finset.sum_eq_zero fun q hq => ?_
      rw [← smul_single_one, map_smul, hψ0 q fun h0 => mem_support_iff.1 hq
        (by simp [h q h0]), smul_zero]
    rw [← z₀.sum_single]
    simp only [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun p hp => hext _ _ fun q hq => ?_
    obtain ⟨x, i⟩ := p
    obtain ⟨y, j⟩ := q
    have hi : (i : ℤ) = 0 := i.2
    have hj : (j : ℤ) = 0 := j.2
    have := hdeg₀ (x, i) hp
    rw [levelMap_single_apply (isSummable_hat_plus hnegz).1,
      levelMap_single_apply (isSummable_hat_plus nkz).1]
    simp only [kz₀, degreePartCounts]
    rw [if_pos (by simp only [hi, hj] at *; omega)]
  change ψ (levelMap fh Flavour.hat.levels u) = 0
  rw [hfh, hfz, map_add (levelMap kz Flavour.hat.levels), map_smul, hcopy, map_add ψ, map_smul,
    hψd, add_zero, hz]
  obtain ⟨v, hv⟩ := hbd
  change a • φ (Φc (incl (levelMap kz₀ Flavour.hat.levels z₀))) = 0
  rw [← levelMap_flavourShift nkz, hz₀]
  exact (congrArg (fun t => a • φ (Φc t)) hv.symm).trans ((congrArg (a • ·) ((congrArg φ
    (copyModel_levelDifferential e₀ hneg₀ hc₀ v)).trans (hφd _))).trans (smul_zero a))

include hneg₀ hc₀ hneg₀' hc₀' hcgr hδ hlev hfd hdeg in
/-- **The flip from a continuation.**  Once the counts between the copies carry the class of the
copy at `z` to no boundary, the part of degree `-2 s` of the second map below `N` continues to
counts that are, in the model of `B⁺`, the flip after the coefficients at `z` up to an equivariant
homotopy. -/
theorem exists_flip_homotopy_of_continuation {hC : HasFlipEquivalence C}
    (hsq : ∀ x y n, convolve c c x y n = 0)
    (hnegz : ∀ x y n, n < 0 → kz x y n = 0) (hnegK : ∀ x y n, n < 0 → K x y n = 0)
    (hkz : ∀ x y, ∀ n < (N : ℤ), convolve c₀' kz x y n = convolve kz c₀ x y n)
    (hN : ∀ x y, columnDegree C e₀ y - rowDegree C e₀ x + 1 < 2 * N)
    (hnull : ∀ x y, ∀ n < (N : ℤ),
      convolve (coeffCounts f e₀ fun v => C.alexander v - s) kz x y n + fh x y n =
        convolve c K x y n + convolve K c₀ x y n)
    {cl : (bComplex C).Chain} (hcl : (columnTower C).IsSphereClass cl)
    {cl' : (bComplex' C).Chain} (hcl' : (rowTower C).IsSphereClass cl')
    (hne : ∀ v, levelDifferential c₀ plusLevels v ≠ copyMap C e₀ kz
      ((copyModel e₀ (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander)).symm cl')) :
    ∃ F : X → G₀ → ℤ → ZMod 2, (∀ x y n, n < 0 → F x y n = 0) ∧
      (∀ x y n, F x y n ≠ 0 → C.maslov (e₀ y) = gr x + 2 * n - 2 * s) ∧
      (∀ x y, ∀ n < (N : ℤ),
        F x y n = degreePartCounts gr (columnDegree C e₀) (-(2 * s)) fh x y n) ∧
      ∃ H : (X × plusLevels →₀ ZMod 2) →ₗ[ZMod 2] (bComplex C).Chain,
        (∀ u, H (lowerLevel (ZMod 2) X plusLevels u) = (bComplex C).U (H u)) ∧
        IsHomogeneous (levelDegree gr) (bComplex C).grading (1 - 2 * s) H ∧
        ∀ u, (flipEquivalence C hC).1 (copyModel e₀ (fun v => -C.alexander v)
            (mem_bRegion'_iff C.alexander)
              (levelMap (coeffCounts f e₀ fun v => C.alexander v - s) plusLevels u)) +
            copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) (levelMap F plusLevels u) =
          H (levelDifferential c plusLevels u) + (bComplex C).differential (H u) := by
  set Φc := copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) with hΦc
  set fz := coeffCounts f e₀ fun v => C.alexander v - s
  set kz₀ := degreePartCounts (rowDegree C e₀) (columnDegree C e₀) 0 kz
  obtain ⟨F, K₀, nF, nK, hFdeg, hKdeg, hFfh, hFc, hF⟩ := exists_continuation hneg₀ hc₀ hneg₀' hc₀'
    hcgr hδ hlev hfd hdeg hsq hnegz hnegK hkz hN hnull
  refine ⟨F, nF, fun x y n h => by simp only [columnDegree] at hFdeg; linarith [hFdeg x y n h],
    hFfh, ?_⟩
  have nc := hcgr.eq_zero_of_neg
  have nfz : ∀ x y n, n < 0 → fz x y n = 0 := coeffCounts_shift_neg hlev e₀
  have nkz : ∀ x y n, n < 0 → kz₀ x y n = 0 := degreePartCounts_neg hnegz
  have hcol : IsGradedBy c₀ (columnDegree C e₀) := ⟨hneg₀, fun x y n h => by
    have := degree_columnCounts hneg₀ hc₀ x y n h
    omega⟩
  have hsq₀ : ∀ v, levelDifferential c₀ Flavour.plus.levels
      (levelDifferential c₀ Flavour.plus.levels v) = 0 := fun v => Φc.injective (by
    refine (copyModel_levelDifferential e₀ hneg₀ hc₀ _).trans ?_
    refine (congrArg _ (copyModel_levelDifferential e₀ hneg₀ hc₀ v)).trans ?_
    exact (LinearMap.congr_fun (bComplex C).differential_sq (Φc v)).trans (map_zero Φc).symm)
  obtain ⟨kw, nkw, hkw, hkwdeg⟩ := exists_levelMap_eq
    (LinearMap.id : (G₀ × plusLevels →₀ ZMod 2) →ₗ[ZMod 2] _) fun u => rfl
  have hcl'' : (levelTower hcol hsq₀).IsSphereClass (Φc.symm cl) := by
    refine hcl.map_of_ker_bijective (k := Φc.symm.toLinearMap) ⟨fun v => Φc.injective ?_,
      fun v => Φc.injective ?_, fun q p hp => ?_⟩ (fun z hzU hzd ⟨w, hwU, hw⟩ => ?_)
      fun z hzU hzd => ?_
    · exact (Φc.apply_symm_apply _).trans ((congrArg _ (Φc.apply_symm_apply v).symm).trans
        (copyModel_levelDifferential e₀ hneg₀ hc₀ _).symm)
    · exact (Φc.apply_symm_apply _).trans ((congrArg _ (Φc.apply_symm_apply v).symm).trans
        (copyModel_lowerLevel e₀ _).symm)
    · change p ∈ (Φc.symm (single q 1)).support at hp
      rw [hΦc, support_copyModel_symm] at hp
      obtain rfl := Finset.mem_singleton.1 (support_single_subset hp)
      show levelDegree (columnDegree C e₀) _ = infinityGrading C.maslov q.1 + 0
      conv_rhs =>
        rw [← (copyIndex e₀ (fun _ => 0) (mem_bRegion_iff C.alexander)).apply_symm_apply q,
          grading_copyIndex]
      simp only [levelDegree, columnDegree]
      omega
    · refine ⟨Φc w, (copyModel_lowerLevel e₀ w).symm.trans ((congrArg Φc hwU).trans (map_zero _)),
        (copyModel_levelDifferential e₀ hneg₀ hc₀ w).symm.trans ?_⟩
      exact (congrArg Φc hw).trans (Φc.apply_symm_apply z)
    · refine ⟨Φc z, (copyModel_lowerLevel e₀ z).symm.trans ((congrArg Φc hzU).trans (map_zero _)),
        (copyModel_levelDifferential e₀ hneg₀ hc₀ z).symm.trans
          ((congrArg Φc hzd).trans (map_zero _)), 0, map_zero _, ?_⟩
      rw [LinearEquiv.coe_coe, Φc.symm_apply_apply, ZModModule.add_self, map_zero]
  obtain ⟨H, hHU, hHh, hH⟩ := exists_flip_homotopy_of_counts e₀ (hC := hC) hneg₀ hc₀ hneg₀' hc₀' nc
    hlev hδ hfd (gr := gr) (k := -(2 * s))
    (fun x v μ hμ => by linarith [hdeg x v μ hμ]) nF (levelMap_comm nc nF hneg₀ hFc)
    (fun x y j h => by have := hFdeg x y j h; simp only [columnDegree] at this; omega)
    hcl hcl' hcol hsq₀ hcl'' nkw nkz (fun u => by rw [hkw]; rfl)
    (levelMap_comm hneg₀' nkz hneg₀ fun x y n =>
      convolve_degreePartCounts_comm hneg₀ hc₀ hc₀' hkz hN x y n)
    (fun x y j h => by
      have := hkwdeg (columnDegree C e₀) (columnDegree C e₀) 0 isHomogeneous_id x y j h
      simp only [columnDegree] at this ⊢
      omega)
    (fun x y j h => by
      have := degree_of_degreePartCounts h
      simp only [rowDegree, columnDegree] at this ⊢
      omega)
    (fun v => by rw [hkw]; exact hcl''.ne_boundary v) hne (K := levelMap K₀ plusLevels)
    (fun u => (lowerLevel_levelMap Flavour.plus (isSummable_hat_plus nK).2 nK u).symm)
    (isHomogeneous_levelMap_plus nK fun x y n h => (hKdeg x y n h).trans (by ring))
    fun u => by
      have n1 : ∀ x y n, n < 0 → convolve fz kz₀ x y n = 0 := fun x y n => convolve_of_neg _ _ x y
      have n2 : ∀ x y n, n < 0 → convolve c K₀ x y n = 0 := fun x y n => convolve_of_neg _ _ x y
      have n3 : ∀ x y n, n < 0 → convolve K₀ c₀ x y n = 0 := fun x y n => convolve_of_neg _ _ x y
      have ns := fun {a : X → G₀ → ℤ → ZMod 2}
        (ha : ∀ x y n, n < 0 → a x y n = 0) => (isSummable_hat_plus ha).2
      have h := LinearMap.congr_fun (congrArg (fun b => levelMap b Flavour.plus.levels)
        (show convolve fz kz₀ + F = convolve c K₀ + convolve K₀ c₀ from funext₃ hF)) u
      simp only [levelMap_add (ns n1) (ns nF), levelMap_add (ns n2) (ns n3),
        ← (levelMap_comp_hat_plus nfz nkz).2, ← (levelMap_comp_hat_plus nc nK).2,
        ← (levelMap_comp_hat_plus nK hneg₀).2] at h
      rw [hkw, LinearMap.id_apply]
      exact (add_comm _ _).trans h
  exact ⟨H, hHU, by rwa [neg_add_eq_sub] at hHh, hH⟩

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
