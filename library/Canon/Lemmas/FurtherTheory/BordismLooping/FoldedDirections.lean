import Canon.Lemmas.Bordism.Higher.Looped.Fold

/-!
# Folding new directions into the ambient space

In `ℝ^∞ × ℝ^(d+k)` the coordinates of the `k` new directions, scaled by weights, are moved in front
of the sequence in `ℝ^∞`, which leaves the `d` old ones. A weight `μ` interpolates between the
identity and the composite of this with holding points at height `0`. All three maps are induced on
`ℝ^r × ℝ^d` by families of injective linear maps.

## Main definitions

* `FurtherTheory.atHeightZero k`, `FurtherTheory.foldPoint c`, `FurtherTheory.mixPoint μ c`: the
  maps of points.
* `FurtherTheory.foldLinear`, `FurtherTheory.heightLinear`, `FurtherTheory.mixLinear`: their linear
  maps.
-/

open HigherBord
open scoped ContDiff

namespace FurtherTheory

variable {r d k l : ℕ}

/-- One of the `k` new directions, which come first. -/
abbrev newDir (d : ℕ) (a : Fin k) : Fin (d + k) := Fin.castLE (Nat.le_add_left k d) a

/-- A direction that is not new is an old one. -/
theorem exists_eq_addNat {i : Fin (d + k)} (h : ¬(i : ℕ) < k) : ∃ j : Fin d, i = j.addNat k :=
  ⟨i.subNat k (not_lt.1 h), (Fin.addNat_subNat (not_lt.1 h)).symm⟩

/-- An old direction is not new. -/
theorem addNat_not_lt (k : ℕ) (j : Fin d) : ¬(j.addNat k : ℕ) < k := by simp

/-- A point of the space around bordisms cut along `d` directions, held at height `0` in `k` new
directions, which come first. -/
def atHeightZero (k : ℕ) (x : TotalInf d l) : TotalInf (d + k) l :=
  (x.1, fun i => if h : k ≤ (i : ℕ) then x.2.1 (i.subNat k h) else 0, x.2.2)

/-- The old coordinates of a point held at height `0`. -/
theorem atHeightZero_addNat (x : TotalInf d l) (j : Fin d) :
    (atHeightZero k x).2.1 (j.addNat k) = x.2.1 j := by
  change (if h : k ≤ (j.addNat k : ℕ) then x.2.1 ((j.addNat k).subNat k h) else 0) = x.2.1 j
  rw [dif_pos (not_lt.1 (addNat_not_lt k j))]
  exact congrArg x.2.1 (Fin.ext (by simp))

/-- The new coordinates of a point held at height `0`. -/
theorem atHeightZero_of_lt (x : TotalInf d l) {i : Fin (d + k)} (h : (i : ℕ) < k) :
    (atHeightZero k x).2.1 i = 0 :=
  dif_neg (not_le.2 h)

/-- Holding at height `0` is injective. -/
theorem atHeightZero_injective : Function.Injective (atHeightZero (d := d) (l := l) k) := by
  intro x y h
  refine Prod.ext (congrArg (fun z => z.1) h) (Prod.ext (funext fun j => ?_)
    (congrArg (fun z => z.2.2) h))
  rw [← atHeightZero_addNat (k := k) x, h, atHeightZero_addNat]

/-- The new coordinates, scaled by `c`, are moved into the ambient space. -/
def foldPoint (c : Fin k → ExtSimplex l → ℝ) (x : TotalInf (d + k) l) : TotalInf d l :=
  (foldVec (fun a => c a x.2.2) (fun a => x.2.1 (newDir d a)) x.1,
    fun j => x.2.1 (j.addNat k), x.2.2)

/-- With the weight `μ` at the parameter, between the identity and folding followed by holding at
height `0`. -/
def mixPoint (μ : ExtSimplex l → ℝ) (c : Fin k → ExtSimplex l → ℝ) (x : TotalInf (d + k) l) :
    TotalInf (d + k) l :=
  (fun a => (1 - μ x.2.2) * x.1 a + μ x.2.2 * (foldPoint c x).1 a,
    fun i => if (i : ℕ) < k then (1 - μ x.2.2) * x.2.1 i else x.2.1 i, x.2.2)

/-- Folding with nonzero weights is injective. -/
theorem foldPoint_injective {c : Fin k → ExtSimplex l → ℝ} (hc : ∀ a s, c a s ≠ 0) :
    Function.Injective (foldPoint (d := d) c) := by
  intro x y h
  have hs : x.2.2 = y.2.2 := congrArg (fun z => z.2.2) h
  have hv : ∀ a, foldVec (fun b => c b x.2.2) (fun b => x.2.1 (newDir d b)) x.1 a =
      foldVec (fun b => c b y.2.2) (fun b => y.2.1 (newDir d b)) y.1 a :=
    congrFun (congrArg (fun z => z.1) h)
  refine Prod.ext (funext fun a => ?_) (Prod.ext (funext fun i => ?_) hs)
  · have := hv (a + k)
    simp only [foldVec, dif_neg (show ¬a + k < k by omega), Nat.add_sub_cancel] at this
    exact this
  · by_cases hi : (i : ℕ) < k
    · have := hv i
      simp only [foldVec, dif_pos hi, hs] at this
      exact mul_left_cancel₀ (hc _ _) this
    · obtain ⟨j, rfl⟩ := exists_eq_addNat hi
      exact congrFun (congrArg (fun z => z.2.1) h) j

/-- With the weight `0` nothing moves. -/
theorem mixPoint_of_eq_zero {μ : ExtSimplex l → ℝ} (c : Fin k → ExtSimplex l → ℝ)
    (x : TotalInf (d + k) l) (h : μ x.2.2 = 0) : mixPoint μ c x = x := by
  refine Prod.ext (funext fun a => ?_) (Prod.ext (funext fun i => ?_) rfl)
  · simp [mixPoint, h]
  · simp [mixPoint, h]

/-- With the weight `1` a point is folded and held at height `0`. -/
theorem mixPoint_of_eq_one {μ : ExtSimplex l → ℝ} (c : Fin k → ExtSimplex l → ℝ)
    (x : TotalInf (d + k) l) (h : μ x.2.2 = 1) :
    mixPoint μ c x = atHeightZero k (foldPoint c x) := by
  refine Prod.ext (funext fun a => ?_) (Prod.ext (funext fun i => ?_) rfl)
  · simp [mixPoint, atHeightZero, h]
  · by_cases hi : (i : ℕ) < k
    · rw [atHeightZero_of_lt _ hi]
      simp [mixPoint, h, hi]
    · obtain ⟨j, rfl⟩ := exists_eq_addNat hi
      rw [atHeightZero_addNat]
      exact if_neg hi

/-- Interpolating with nonzero weights is injective. -/
theorem mixPoint_injective (μ : ExtSimplex l → ℝ) {c : Fin k → ExtSimplex l → ℝ}
    (hc : ∀ a s, c a s ≠ 0) : Function.Injective (mixPoint (d := d) μ c) := by
  intro x y h
  have hs : x.2.2 = y.2.2 := congrArg (fun z => z.2.2) h
  by_cases h1 : μ x.2.2 = 1
  · rw [mixPoint_of_eq_one c x h1, mixPoint_of_eq_one c y (hs ▸ h1)] at h
    exact foldPoint_injective hc (atHeightZero_injective h)
  · have ht : x.2.1 = y.2.1 := funext fun i => by
      have := congrFun (congrArg (fun z => z.2.1) h) i
      by_cases hi : (i : ℕ) < k
      · simp only [mixPoint, if_pos hi, ← hs] at this
        exact mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm h1)) this
      · simpa [mixPoint, if_neg hi] using this
    refine Prod.ext (funext fun a => ?_) (Prod.ext ht hs)
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      have hv : foldVec (fun b => c b x.2.2) (fun b => x.2.1 (newDir d b)) x.1 a =
          foldVec (fun b => c b x.2.2) (fun b => x.2.1 (newDir d b)) y.1 a := by
        by_cases hak : a < k
        · simp [foldVec, hak]
        · rcases Nat.eq_zero_or_pos k with hk | hk
          · subst hk
            have := congrFun (congrArg (fun z => z.1) h) a
            simp only [mixPoint, foldPoint, foldVec, hs] at this
            simp only [foldVec]
            simpa [← add_mul] using this
          · simp only [foldVec, dif_neg hak]
            exact ih _ (by omega)
      have := congrFun (congrArg (fun z => z.1) h) a
      simp only [mixPoint, foldPoint] at this
      rw [← hs, ← ht, hv] at this
      exact mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm h1)) (by linarith)

/-- Folding as a family of linear maps, for weights `c` at the parameters. -/
noncomputable def foldLinear (r d : ℕ) (c : Fin k → (Fin (l + 1) → ℝ) → ℝ) (s : Fin (l + 1) → ℝ) :
    ((Fin r → ℝ) × (Fin (d + k) → ℝ)) →L[ℝ] (Fin (k + r) → ℝ) × (Fin d → ℝ) :=
  (ContinuousLinearMap.pi (Fin.addCases
    (fun a => c a s • (ContinuousLinearMap.proj (newDir d a)).comp
      (ContinuousLinearMap.snd ℝ _ _))
    (fun b => (ContinuousLinearMap.proj b).comp (ContinuousLinearMap.fst ℝ _ _)))).prod
    (ContinuousLinearMap.pi fun j =>
      (ContinuousLinearMap.proj (j.addNat k)).comp (ContinuousLinearMap.snd ℝ _ _))

/-- Holding at height `0` as a linear map. -/
noncomputable def heightLinear (r d k : ℕ) :
    ((Fin r → ℝ) × (Fin d → ℝ)) →L[ℝ] (Fin r → ℝ) × (Fin (d + k) → ℝ) :=
  (ContinuousLinearMap.fst ℝ _ _).prod (ContinuousLinearMap.pi fun i =>
    if h : k ≤ (i : ℕ) then
      (ContinuousLinearMap.proj (i.subNat k h)).comp (ContinuousLinearMap.snd ℝ _ _) else 0)

/-- Interpolation as a family of linear maps. -/
noncomputable def mixLinear (r d : ℕ) (μ : (Fin (l + 1) → ℝ) → ℝ)
    (c : Fin k → (Fin (l + 1) → ℝ) → ℝ) (s : Fin (l + 1) → ℝ) :
    ((Fin r → ℝ) × (Fin (d + k) → ℝ)) →L[ℝ] (Fin (k + r) → ℝ) × (Fin (d + k) → ℝ) :=
  (ContinuousLinearMap.pi fun a : Fin (k + r) =>
    (1 - μ s) • (if h : (a : ℕ) < r then
      (ContinuousLinearMap.proj (⟨a, h⟩ : Fin r)).comp (ContinuousLinearMap.fst ℝ _ _) else 0) +
    μ s • (ContinuousLinearMap.proj a).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (foldLinear r d c s))).prod
    (ContinuousLinearMap.pi fun i => (if (i : ℕ) < k then 1 - μ s else 1) •
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _))

/-- The coordinates of a folded vector, extended by zero. -/
theorem extendZero_foldLinear (c : Fin k → (Fin (l + 1) → ℝ) → ℝ) (s : Fin (l + 1) → ℝ)
    (z : (Fin r → ℝ) × (Fin (d + k) → ℝ)) :
    extendZero (k + r) (foldLinear r d c s z).1 =
      foldVec (fun a => c a s) (fun a => z.2 (newDir d a)) (extendZero r z.1) := by
  funext a
  simp only [extendZero, foldVec, foldLinear, ContinuousLinearMap.prod_apply]
  by_cases hk : a < k
  · rw [dif_pos (show a < k + r by omega), dif_pos hk, ContinuousLinearMap.pi_apply,
      show (⟨a, by omega⟩ : Fin (k + r)) = Fin.castAdd r ⟨a, hk⟩ from Fin.ext rfl,
      Fin.addCases_left]
    rfl
  · rw [dif_neg hk]
    by_cases hr : a < k + r
    · rw [dif_pos hr, dif_pos (show a - k < r by omega), ContinuousLinearMap.pi_apply,
        show (⟨a, hr⟩ : Fin (k + r)) = Fin.natAdd k ⟨a - k, by omega⟩ from
          Fin.ext (by simp; omega), Fin.addCases_right]
      rfl
    · rw [dif_neg hr, dif_neg (by omega)]

/-- Folding is induced by its linear maps. -/
theorem toInf_foldLinear (c : Fin k → (Fin (l + 1) → ℝ) → ℝ) (x : Total r (d + k) l) :
    Total.toInf (((foldLinear r d c x.2.2.1 (x.1, x.2.1)).1,
        (foldLinear r d c x.2.2.1 (x.1, x.2.1)).2, x.2.2) : Total (k + r) d l) =
      foldPoint (fun a s => c a s.1) x.toInf :=
  Prod.ext (extendZero_foldLinear c x.2.2.1 (x.1, x.2.1)) rfl

/-- Holding at height `0` is induced by its linear map. -/
theorem toInf_heightLinear (x : Total r d l) :
    Total.toInf (((heightLinear r d k (x.1, x.2.1)).1, (heightLinear r d k (x.1, x.2.1)).2, x.2.2) :
      Total r (d + k) l) = atHeightZero k x.toInf := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
  change (heightLinear r d k (x.1, x.2.1)).2 i = _
  simp only [heightLinear, atHeightZero, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

/-- Holding at height `0` keeps the old coordinates. -/
theorem heightLinear_addNat (z : (Fin r → ℝ) × (Fin d → ℝ)) (j : Fin d) :
    (heightLinear r d k z).2 (j.addNat k) = z.2 j :=
  (congrArg (fun y => y.2.1 (j.addNat k)) (toInf_heightLinear (l := 0)
    (z.1, z.2, ExtSimplex.vertex 0))).trans (atHeightZero_addNat _ j)

/-- Interpolation is induced by its linear maps. -/
theorem toInf_mixLinear (μ : (Fin (l + 1) → ℝ) → ℝ) (c : Fin k → (Fin (l + 1) → ℝ) → ℝ)
    (x : Total r (d + k) l) :
    Total.toInf (((mixLinear r d μ c x.2.2.1 (x.1, x.2.1)).1,
        (mixLinear r d μ c x.2.2.1 (x.1, x.2.1)).2, x.2.2) : Total (k + r) (d + k) l) =
      mixPoint (fun s => μ s.1) (fun a s => c a s.1) x.toInf := by
  refine Prod.ext (funext fun a => ?_) (Prod.ext (funext fun i => ?_) rfl)
  · change extendZero (k + r) (mixLinear r d μ c x.2.2.1 (x.1, x.2.1)).1 a =
      (1 - μ x.2.2.1) * extendZero r x.1 a + μ x.2.2.1 * foldVec (fun b => c b x.2.2.1)
        (fun b => x.2.1 (newDir d b)) (extendZero r x.1) a
    rw [← congrFun (extendZero_foldLinear c x.2.2.1 (x.1, x.2.1)) a]
    simp only [extendZero, mixLinear, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply]
    by_cases hk : a < k + r
    · rw [dif_pos hk, dif_pos hk]
      by_cases hr : a < r
      · simp [hr]
      · simp [hr]
    · rw [dif_neg hk, dif_neg hk, dif_neg (by omega)]
      ring
  · change (mixLinear r d μ c x.2.2.1 (x.1, x.2.1)).2 i = if (i : ℕ) < k then _ else _
    simp only [mixLinear, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply]
    split_ifs with hi <;> simp [Total.toInf]

/-- A linear map `L` that induces an injective map `F` of points is injective. -/
theorem injective_of_toInf {r' d' : ℕ}
    {L : ((Fin r → ℝ) × (Fin d → ℝ)) →L[ℝ] (Fin r' → ℝ) × (Fin d' → ℝ)}
    {F : TotalInf d 0 → TotalInf d' 0} (hF : Function.Injective F)
    (h : ∀ x : Total r d 0, Total.toInf (((L (x.1, x.2.1)).1, (L (x.1, x.2.1)).2, x.2.2) :
      Total r' d' 0) = F x.toInf) : Function.Injective L := by
  intro u v huv
  have e := (hF.comp Total.toInf_injective) (a₁ := (u.1, u.2, ExtSimplex.vertex 0))
    (a₂ := (v.1, v.2, ExtSimplex.vertex 0))
    ((h (u.1, u.2, ExtSimplex.vertex 0)).symm.trans (Eq.trans
      (congrArg (fun w : (Fin r' → ℝ) × (Fin d' → ℝ) =>
        Total.toInf ((w.1, w.2, ExtSimplex.vertex 0) : Total r' d' 0)) huv)
      (h (v.1, v.2, ExtSimplex.vertex 0))))
  exact Prod.ext (congrArg (fun z => z.1) e) (congrArg (fun z => z.2.1) e)

/-- The folding maps are injective where the weights do not vanish. -/
theorem foldLinear_injective {c : Fin k → (Fin (l + 1) → ℝ) → ℝ} {s : Fin (l + 1) → ℝ}
    (hc : ∀ a, c a s ≠ 0) : Function.Injective (foldLinear r d c s) :=
  injective_of_toInf (foldPoint_injective fun a _ => hc a)
    (toInf_foldLinear (l := 0) fun a _ => c a s)

/-- Holding at height `0` is injective on each factor. -/
theorem heightLinear_injective (r d k : ℕ) : Function.Injective (heightLinear r d k) :=
  injective_of_toInf atHeightZero_injective toInf_heightLinear

/-- The interpolations are injective where the weights do not vanish. -/
theorem mixLinear_injective (μ : (Fin (l + 1) → ℝ) → ℝ) {c : Fin k → (Fin (l + 1) → ℝ) → ℝ}
    {s : Fin (l + 1) → ℝ} (hc : ∀ a, c a s ≠ 0) : Function.Injective (mixLinear r d μ c s) :=
  injective_of_toInf (mixPoint_injective (fun _ => μ s) fun a _ => hc a)
    (toInf_mixLinear (l := 0) (fun _ => μ s) fun a _ => c a s)

/-- The family of folding maps is smooth. -/
theorem contDiff_foldLinear {c : Fin k → (Fin (l + 1) → ℝ) → ℝ}
    (hc : ∀ a, ContDiff ℝ ∞ (c a)) : ContDiff ℝ ∞ (foldLinear r d c) := by
  refine contDiff_clm_apply_iff.2 fun z => ContDiff.prodMk (contDiff_pi.2 fun a => ?_)
    contDiff_const
  induction a using Fin.addCases with
  | left a =>
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.pi_apply, Fin.addCases_left]
    exact (hc a).mul contDiff_const
  | right b =>
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.pi_apply, Fin.addCases_right]
    exact contDiff_const

/-- The family of interpolations is smooth. -/
theorem contDiff_mixLinear {μ : (Fin (l + 1) → ℝ) → ℝ} (hμ : ContDiff ℝ ∞ μ)
    {c : Fin k → (Fin (l + 1) → ℝ) → ℝ} (hc : ∀ a, ContDiff ℝ ∞ (c a)) :
    ContDiff ℝ ∞ (mixLinear r d μ c) := by
  refine contDiff_clm_apply_iff.2 fun z => ContDiff.prodMk (contDiff_pi.2 fun a => ?_)
    (contDiff_pi.2 fun i => ?_)
  · exact ((contDiff_const.sub hμ).mul contDiff_const).add (hμ.mul
      (contDiff_pi.1 ((contDiff_foldLinear hc).clm_apply contDiff_const).fst a))
  · simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.pi_apply]
    split_ifs
    · exact (contDiff_const.sub hμ).mul contDiff_const
    · exact contDiff_const

end FurtherTheory
