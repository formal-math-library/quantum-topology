/-
Total cycles of the levels of an augmented semi-simplicial space.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Descent.AugmentationMap
import Canon.Lemmas.FurtherNotions.WeightFiltration.Labels.AlternatingSum
import Canon.Lemmas.RelativeCohomology.Excision
import Mathlib.Algebra.Category.Grp.Injective

/-!
# Total cycles

Let `Y` be an augmented semi-simplicial space.  A total cycle consists of singular chains of the
levels `Y_1, Y_2, …` whose boundaries are the alternating sums of the faces of the next one.  A
rational cocycle of `Y_0` is a coboundary in the first levels if and only if it vanishes on the
images of the total cycles of these levels.
-/

open AlgebraicTopology CategoryTheory Finsupp Simplicial

noncomputable section

namespace FurtherNotions.WeightFiltration

universe u v v'

namespace DoubleComplex

variable {k : Type u} [CommRing k] (K : DoubleComplex.{u, v} k)

/-- The columns from the second one on. -/
@[reducible] def tail : DoubleComplex.{u, v} k where
  X p := K.X (p + 1)
  d p := K.d (p + 1)
  δ p := K.δ (p + 1)
  d_d p := K.d_d (p + 1)
  δ_δ p := K.δ_δ (p + 1)
  δ_d p := K.δ_d (p + 1)

/-- The columns from the second one on, as those of another double complex. -/
def tailShift : Shift K K.tail where
  f _ _ := LinearMap.id
  bijective _ _ := Function.bijective_id
  f_d _ _ _ := rfl
  f_δ _ _ _ := rfl

variable {K}

/-- Whether the augmentation is a coboundary in the first columns only depends on the columns. -/
theorem Shift.vanishesBelow_augment_iff {L : DoubleComplex.{u, v'} k} (S : Shift K L) {r : ℕ}
    (a : ∀ q, K.X 0 q) :
    L.VanishesBelow r (S.augment a) ↔ K.tail.VanishesBelow r (K.tailShift.augment a) := by
  let φ : Hom K.tail L := ⟨S.f, S.f_d, S.f_δ⟩
  have hφ : φ.total (K.tailShift.augment a) = S.augment a := by
    funext p q
    cases p with
    | zero => rfl
    | succ p => exact map_zero (S.f (p + 1) q)
  refine ⟨fun ⟨y, hy⟩ => ?_, fun h => hφ ▸ h.map φ⟩
  choose x hx using fun p q => (S.bijective p q).2 (y p q)
  obtain rfl : φ.total x = y := funext fun p => funext fun q => hx p q
  refine ⟨x, fun p hp => funext fun q => (S.bijective p q).1 ?_⟩
  have h := congrFun (hy p hp) q
  rw [← φ.total_totalD, ← hφ] at h
  exact h

end DoubleComplex

/-- A homomorphism to `ℚ` that vanishes on the kernel of `D` factors through `D`. -/
theorem exists_comp_eq_of_ker_le {M N : Type*} [AddCommGroup M] [AddCommGroup N] (D : M →ₗ[ℤ] N)
    {x : M →ₗ[ℤ] ℚ} (h : ∀ w, D w = 0 → x w = 0) : ∃ Φ : N →ₗ[ℤ] ℚ, ∀ w, Φ (D w) = x w := by
  obtain ⟨Φ, hΦ⟩ := (Module.Baer.of_divisible ℚ).extension_property
    ((LinearMap.ker D).liftQ D le_rfl)
    (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
    ((LinearMap.ker D).liftQ x h)
  exact ⟨Φ, fun w => LinearMap.congr_fun hΦ (Submodule.Quotient.mk w)⟩

/-- The value of a cochain on an alternating sum. -/
theorem linearCombination_alternatingSum {α β : Type} {n : ℕ} (f : Fin n → α → β) (y : β → ℚ)
    (c : α →₀ ℤ) : linearCombination ℤ y (alternatingSum f c) =
      linearCombination ℤ (fun x => ∑ j : Fin n, (-1 : ℤ) ^ (j : ℕ) • y (f j x)) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single x k =>
    simp only [alternatingSum_single, map_sum, map_smul, linearCombination_single, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

/-- The value of a combination of two cochains. -/
theorem linearCombination_smul_add {α : Type} (k : ℚ) (y z : α → ℚ) (c : α →₀ ℤ) :
    linearCombination ℤ (k • y + z) c = k * linearCombination ℤ y c + linearCombination ℤ z c := by
  have h (v : α → ℚ) := bilinearCombination_apply (R := ℤ) (S := ℚ) (v := v)
  rw [← h, ← h, ← h, map_add, map_smul]
  rfl

section

variable {Y : ℕ → Type} [∀ p, TopologicalSpace (Y p)]

/-- The alternating sum of the faces of singular simplices. -/
abbrev simplexSum (S : Type) [TopologicalSpace S] (q : ℕ) :
    singularChain S (q + 1) →ₗ[ℤ] singularChain S q :=
  alternatingSum fun j => (TopCat.toSSet.obj (TopCat.of S)).δ j

/-- The alternating sum of the faces of the points of a level, on singular chains. -/
abbrev faceSum (d : ∀ p, Fin (p + 1) → C(Y (p + 1), Y p)) (p q : ℕ) :
    singularChain (Y (p + 1)) q →ₗ[ℤ] singularChain (Y p) q :=
  alternatingSum fun j => singularSimplexMap q (d p j)

/-- The singular chains `w p q` of the levels `Y_(p + 1)` are a **total cycle**. -/
def IsTotalCycle (d : ∀ p, Fin (p + 1) → C(Y (p + 1), Y p))
    (w : ∀ p q, singularChain (Y (p + 1)) q) : Prop :=
  ∀ p q, simplexSum _ q (w p (q + 1)) = faceSum d (p + 1) q (w (p + 1) q)

/-- The value of a coboundary on a chain. -/
theorem linearCombination_singularCoboundary {S : Type} [TopologicalSpace S] {q : ℕ}
    (y : singularCochain S ℚ q) (c : singularChain S (q + 1)) :
    linearCombination ℤ (singularCoboundary ℚ S ℚ q y) c =
      linearCombination ℤ y (simplexSum S q c) :=
  linearCombination_singularCoboundary_eq_intBoundary q y c

variable {d : ∀ p, Fin (p + 1) → C(Y (p + 1), Y p)}
  (hd : ∀ (p : ℕ) (i j : Fin (p + 1)), i ≤ j → ∀ x,
    d p i (d (p + 1) j.succ x) = d p j (d (p + 1) i.castSucc x))

/-- The value of the horizontal differential on a chain. -/
theorem linearCombination_augmentedCochains_δ {p q : ℕ} (y : singularCochain (Y p) ℚ q)
    (c : singularChain (Y (p + 1)) q) :
    linearCombination ℤ ((augmentedCochains hd ℚ ℚ).δ p q y) c =
      linearCombination ℤ y (faceSum d p q c) := by
  rw [linearCombination_alternatingSum]
  refine congrArg (fun z => linearCombination ℤ z c) (funext fun σ => ?_)
  simp [singularCochainMap]

/-- A cocycle of `Y_0` that is a coboundary in the first levels vanishes on the images of their
total cycles. -/
theorem linearCombination_faceSum_eq_zero {i r : ℕ} {a : singularCochain (Y 0) ℚ i}
    (ha : (augmentedCochains hd ℚ ℚ).tail.VanishesBelow r
      ((augmentedCochains hd ℚ ℚ).tailShift.augment (Pi.single i a)))
    {w : ∀ p q, singularChain (Y (p + 1)) q} (hw : IsTotalCycle d w)
    (hr : ∀ p q, r ≤ p → p + q = i → w p q = 0) :
    linearCombination ℤ a (faceSum d 0 i (w 0 i)) = 0 := by
  obtain ⟨y, hy⟩ := ha
  have key : ∀ q p, p + q + 1 = i →
      linearCombination ℤ (y p q) (simplexSum _ q (w p (q + 1))) = 0 := by
    intro q
    induction q with
    | zero =>
      intro p hp
      rw [hw, ← linearCombination_augmentedCochains_δ hd]
      rcases le_or_gt r (p + 1) with h | h
      · rw [hr (p + 1) 0 h (by omega), map_zero]
      · have := congrFun (hy (p + 1) h) 0
        rw [DoubleComplex.totalD_succ_zero] at this
        rw [this]
        exact LinearMap.congr_fun (linearCombination_zero _ _ _) _
    | succ q ih =>
      intro p hp
      rw [hw, ← linearCombination_augmentedCochains_δ hd]
      rcases le_or_gt r (p + 1) with h | h
      · rw [hr (p + 1) (q + 1) h (by omega), map_zero]
      · have := congrFun (hy (p + 1) h) (q + 1)
        rw [DoubleComplex.totalD_succ_succ] at this
        have h2 := (linearCombination_smul_add _ _ _ (w (p + 1) (q + 1))).symm.trans
          ((congrArg (fun z => linearCombination ℤ z (w (p + 1) (q + 1))) this).trans
            (LinearMap.congr_fun (linearCombination_zero _ _ _) _))
        have h3 := (linearCombination_singularCoboundary (y (p + 1) q) (w (p + 1) (q + 1))).trans
          (ih (p + 1) (by omega))
        rw [LinearMap.zero_apply] at h2
        linear_combination h2 - (-1 : ℚ) ^ (p + 1) * h3
  rcases Nat.eq_zero_or_pos r with rfl | h
  · rw [hr 0 i (Nat.zero_le _) (zero_add _), map_zero, map_zero]
  have := congrFun (hy 0 h) i
  have h2 : linearCombination ℤ a (faceSum d 0 i (w 0 i)) = linearCombination ℤ
      ((augmentedCochains hd ℚ ℚ).tail.totalD y 0 i) (w 0 i) := by
    rw [this, ← linearCombination_augmentedCochains_δ hd]
    refine congrArg (fun z => linearCombination ℤ z (w 0 i)) (congrArg _ ?_)
    exact (Pi.single_eq_same i a).symm
  rw [h2]
  cases i with
  | zero =>
    rw [DoubleComplex.totalD_zero_zero]
    exact LinearMap.congr_fun (linearCombination_zero _ _ _) _
  | succ i =>
    rw [DoubleComplex.totalD_zero_succ]
    exact (linearCombination_singularCoboundary _ _).trans (key i 0 (by omega))

/-- A cocycle of `Y_0` that vanishes on the images of the total cycles of the first levels is a
coboundary there. -/
theorem vanishesBelow_of_forall_isTotalCycle {i r : ℕ} {a : singularCochain (Y 0) ℚ i}
    (ha : ∀ w, IsTotalCycle d w → (∀ p q, w p q ≠ 0 → p < r ∧ p + q = i) →
      linearCombination ℤ a (faceSum d 0 i (w 0 i)) = 0) :
    (augmentedCochains hd ℚ ℚ).tail.VanishesBelow r
      ((augmentedCochains hd ℚ ℚ).tailShift.augment (Pi.single i a)) := by
  classical
  -- the boundary of the total complex, and the projection to the first levels
  let F : Type := ∀ p q, singularChain (Y (p + 1)) q
  let D : F →ₗ[ℤ] F := LinearMap.pi fun p => LinearMap.pi fun q =>
    (-1 : ℤ) ^ p • simplexSum _ q ∘ₗ LinearMap.proj (q + 1) ∘ₗ LinearMap.proj p +
      faceSum d (p + 1) q ∘ₗ LinearMap.proj q ∘ₗ LinearMap.proj (p + 1)
  let J : F →ₗ[ℤ] F := LinearMap.pi fun p => LinearMap.pi fun q =>
    if p < r ∧ p + q = i then LinearMap.proj q ∘ₗ LinearMap.proj p else 0
  let x : F →ₗ[ℤ] ℚ :=
    linearCombination ℤ a ∘ₗ faceSum d 0 i ∘ₗ LinearMap.proj i ∘ₗ LinearMap.proj 0
  have hJ (w : F) (p q : ℕ) : J w p q = if p < r ∧ p + q = i then w p q else 0 := by
    change (if p < r ∧ p + q = i then LinearMap.proj q ∘ₗ LinearMap.proj p else 0 :
      F →ₗ[ℤ] singularChain (Y (p + 1)) q) w = _
    split_ifs <;> rfl
  obtain ⟨Φ, hΦ⟩ := exists_comp_eq_of_ker_le (D ∘ₗ J) (x := x ∘ₗ J) fun w hw => by
    have h := ha (fun p q => (∏ k ∈ Finset.range p, -(-1 : ℤ) ^ k) • J w p q) (fun p q => ?_)
      fun p q hpq => ?_
    · exact (by simpa using h : linearCombination ℤ a (faceSum d 0 i (J w 0 i)) = 0)
    · have h : (-1 : ℤ) ^ p • simplexSum _ q (J w p (q + 1)) +
          faceSum d (p + 1) q (J w (p + 1) q) = 0 := congrFun (congrFun hw p) q
      rw [map_smul, map_smul, eq_neg_of_add_eq_zero_right h, Finset.prod_range_succ, ← neg_smul,
        smul_smul, mul_assoc, neg_mul_neg, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
    · by_contra h
      exact hpq (by rw [hJ, if_neg h, smul_zero])
  -- the chains of one bidegree
  let E (p q : ℕ) : singularChain (Y (p + 1)) q →ₗ[ℤ] F :=
    LinearMap.single ℤ (fun p => ∀ q, singularChain (Y (p + 1)) q) p ∘ₗ
      LinearMap.single ℤ (fun q => singularChain (Y (p + 1)) q) q
  have hE₀ (p q p' : ℕ) (c) : E p q c p' =
    Pi.single (M := fun p => ∀ q, singularChain (Y (p + 1)) q) p (Pi.single q c) p' := rfl
  have hE (p q : ℕ) (c) : E p q c p q = c := by
    rw [hE₀, Pi.single_eq_same, Pi.single_eq_same]
  have hE' {p q p' q' : ℕ} (h : ¬(p' = p ∧ q' = q)) (c) : E p q c p' q' = 0 := by
    rw [hE₀]
    by_cases hp : p' = p
    · subst hp
      rw [Pi.single_eq_same, Pi.single_eq_of_ne fun hq => h ⟨rfl, hq⟩]
    · rw [Pi.single_eq_of_ne hp, Pi.zero_apply]
  have hv₀ (p : ℕ) (c) (p' q' : ℕ) : (-1 : ℤ) ^ p' • simplexSum _ q' (E p 0 c p' (q' + 1)) = 0 := by
    rw [hE' (by omega), map_zero, smul_zero]
  have hv (p q : ℕ) (c) (p' q' : ℕ) : (-1 : ℤ) ^ p' • simplexSum _ q' (E p (q + 1) c p' (q' + 1)) =
      (-1 : ℤ) ^ p • E p q (simplexSum _ q c) p' q' := by
    by_cases h : p' = p ∧ q' = q
    · obtain ⟨rfl, rfl⟩ := h
      rw [hE, hE]
    · rw [hE' (by omega), hE' h, map_zero, smul_zero, smul_zero]
  have hh₀ (q : ℕ) (c) (p' q' : ℕ) : faceSum d (p' + 1) q' (E 0 q c (p' + 1) q') = 0 := by
    rw [hE' (by omega), map_zero]
  have hh (p q : ℕ) (c) (p' q' : ℕ) : faceSum d (p' + 1) q' (E (p + 1) q c (p' + 1) q') =
      E p q (faceSum d (p + 1) q c) p' q' := by
    by_cases h : p' = p ∧ q' = q
    · obtain ⟨rfl, rfl⟩ := h
      rw [hE, hE]
    · rw [hE' (by omega), hE' h, map_zero]
  have hD (w : F) (p q : ℕ) : D w p q =
    (-1 : ℤ) ^ p • simplexSum _ q (w p (q + 1)) + faceSum d (p + 1) q (w (p + 1) q) := rfl
  let y : (augmentedCochains hd ℚ ℚ).tail.Total := fun p q σ => Φ (E p q (single σ 1))
  have hy (p q : ℕ) (c) : linearCombination ℤ (y p q) c = Φ (E p q c) := by
    induction c using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | single σ k =>
      rw [linearCombination_single, ← smul_single_one, map_smul, map_smul]
  have hDy (p q : ℕ) (c) : linearCombination ℤ ((augmentedCochains hd ℚ ℚ).tail.totalD y p q) c =
      Φ (D (E p q c)) := by
    rcases p with _ | p <;> rcases q with _ | q
    · rw [DoubleComplex.totalD_zero_zero, show D (E 0 0 c) = 0 from
        funext fun p => funext fun q => by
          rw [hD, hv₀, hh₀, add_zero]
          rfl, map_zero]
      exact LinearMap.congr_fun (linearCombination_zero _ _ _) _
    · rw [DoubleComplex.totalD_zero_succ, show D (E 0 (q + 1) c) = E 0 q (simplexSum _ q c) from
        funext fun p => funext fun q => by rw [hD, hv, hh₀, add_zero, pow_zero, one_smul], ← hy]
      exact linearCombination_singularCoboundary _ _
    · rw [DoubleComplex.totalD_succ_zero, show D (E (p + 1) 0 c) = E p 0 (faceSum d (p + 1) 0 c)
        from funext fun p => funext fun q => by rw [hD, hv₀, hh, zero_add], ← hy]
      exact linearCombination_augmentedCochains_δ hd _ _
    · rw [DoubleComplex.totalD_succ_succ, show D (E (p + 1) (q + 1) c) =
        (-1 : ℤ) ^ (p + 1) • E (p + 1) q (simplexSum _ q c) +
          E p (q + 1) (faceSum d (p + 1) (q + 1) c) from
        funext fun p => funext fun q => by
          rw [hD, hv, hh]
          rfl, map_add, map_smul, ← hy, ← hy, linearCombination_smul_add]
      refine congrArg₂ (· + ·) ?_ (linearCombination_augmentedCochains_δ hd _ _)
      refine (congrArg _ (linearCombination_singularCoboundary _ _)).trans ?_
      rw [zsmul_eq_mul]
      push_cast
      rfl
  refine ⟨fun p q => if p + q + 1 = i then y p q else 0, fun p hp => funext fun q => ?_⟩
  rw [DoubleComplex.totalD_ite]
  split_ifs with h
  · funext σ
    have h1 : J (E p q (single σ 1)) = E p q (single σ 1) := by
      funext p' q'
      rw [hJ]
      split_ifs with h'
      · rfl
      · exact (hE' (by rintro ⟨rfl, rfl⟩; exact h' ⟨hp, h⟩) _).symm
    have h2 : Φ (D (J (E p q (single σ 1)))) = x (J (E p q (single σ 1))) := hΦ _
    rw [h1, ← hDy, linearCombination_single, one_smul] at h2
    rw [h2]
    change linearCombination ℤ a (faceSum d 0 i (E p q (single σ 1) 0 i)) = _
    cases p with
    | zero =>
      obtain rfl : q = i := by omega
      rw [hE, ← linearCombination_augmentedCochains_δ hd, linearCombination_single, one_smul]
      exact congrFun (congrArg _ (Pi.single_eq_same q a).symm) σ
    | succ p =>
      rw [hE' (by omega), map_zero, map_zero]
      rfl
  · cases p with
    | zero =>
      change 0 = (augmentedCochains hd ℚ ℚ).δ 0 q (Pi.single i a q)
      rw [Pi.single_eq_of_ne (by omega), map_zero]
    | succ p => rfl

end

end FurtherNotions.WeightFiltration
