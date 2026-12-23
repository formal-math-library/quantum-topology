/-
Translations of algebras of sequences.
-/
import Canon.Lemmas.FurtherNotions.SequenceAlgebra
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Translations of algebras of sequences

On the algebras of sequences translations can act trivially, or along the unbounded map `wild`. In
both cases the coordinates of products of translated elements are smooth in the translations.
-/

open TopologicalSpace Set
open scoped ContDiff

noncomputable section

namespace FurtherNotions.SequenceAlgebra

variable {X : Type} [TopologicalSpace X] {k : ℕ}

theorem iterated_eq_zero (β : ℝ) : ∀ {k : ℕ} (a : Fin k → Ambient) (j : Fin k), a j = 0 →
    iterated β a = 0
  | 0, _, j, _ => j.elim0
  | k + 1, a, j, h => by
    rw [iterated]
    cases j using Fin.cases with
    | zero => rw [h, map_zero, LinearMap.zero_apply]
    | succ j => rw [iterated_eq_zero β (fun i => a i.succ) j h, map_zero]

/-- The differential of the algebras with `α = 0` is zero. -/
theorem d_eq_zero (β : ℝ) (U : Opens X) (p q : ℤ) : ((algebra X 0 β).obj U).d p q = 0 := by
  by_cases h : p + 1 = q
  · subst h
    refine ModuleCat.hom_ext (LinearMap.ext fun a => Subtype.ext ?_)
    refine (complex_d 0 p a).trans ?_
    change ((0 : ℝ), (0 : Seq), (0 : ℝ) • wild _) = 0
    rw [zero_smul]
    rfl
  · exact ((algebra X 0 β).obj U).shape _ _ h

/-- The zero map is bounded. -/
theorem isScalarlyBoundedMap_zero (p q : ℤ) : IsScalarlyBoundedMap (fun φ : coordinates p => φ.1)
    (fun φ : coordinates q => φ.1) univ fun _ => (0 : values q) := fun B _ _ =>
  isScalarlyBounded_iff.2 ⟨⟨0, by rintro _ ⟨a, -, rfl⟩; exact abs_zero.le⟩,
    fun i => ⟨0, by rintro _ ⟨a, -, rfl⟩; exact ⟨abs_zero.le, abs_zero.le⟩⟩⟩

/-- The products of the algebras with `β = 0` are bounded. -/
theorem isScalarlyBounded_mul (α : ℝ) {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W)
    (hd : Disjoint U V) {p q r : ℤ} (hr : p + q = r) (A : Set (values p)) (B : Set (values q))
    (hA : IsScalarlyBounded (fun φ : coordinates p => φ.1) A)
    (hB : IsScalarlyBounded (fun φ : coordinates q => φ.1) B) :
    IsScalarlyBounded (fun φ : coordinates r => φ.1)
      (image2 (fun a b => (algebra X α 0).mul hU hV hd hr a b) A B) := by
  obtain ⟨⟨C, hC⟩, h⟩ := isScalarlyBounded_iff.1 hA
  obtain ⟨⟨C', hC'⟩, h'⟩ := isScalarlyBounded_iff.1 hB
  refine isScalarlyBounded_iff.2 ⟨⟨C * C', ?_⟩, fun i => ?_⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact (abs_mul _ _).le.trans (mul_le_mul (hC a ha) (hC' b hb) (abs_nonneg _)
      ((abs_nonneg _).trans (hC a ha)))
  · obtain ⟨D, hD⟩ := h i
    obtain ⟨D', hD'⟩ := h' i
    refine ⟨C * D' + C' * D, ?_⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have key (s t : ℝ) (hs : |s| ≤ D) (ht : |t| ≤ D') :
        |a.1.1 * t + b.1.1 * s| ≤ C * D' + C' * D := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
      · exact mul_le_mul (hC a ha) ht (abs_nonneg _) ((abs_nonneg _).trans (hC a ha))
      · exact mul_le_mul (hC' b hb) hs (abs_nonneg _) ((abs_nonneg _).trans (hC' b hb))
    refine ⟨?_, key _ _ (hD a ha).2 (hD' b hb).2⟩
    change |a.1.1 * b.1.2.1 i + b.1.1 * a.1.2.1 i + (0 * total _ * total _) * step i| ≤ _
    rw [zero_mul, zero_mul, zero_mul, add_zero]
    exact key _ _ (hD a ha).1 (hD' b hb).1

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {s : Set Z} {U : Z → Fin k → Opens X}
  {W : Opens X}

/-- Products of elements that do not move are constant. -/
theorem exists_const (α β : ℝ)
    (hU : ∀ x ∈ s, (∀ j, U x j ≤ W) ∧ Pairwise fun i j => Disjoint (U x i) (U x j))
    {p : Fin k → ℤ} {r : ℤ} (hr : ∑ j, p j = r) (a : ∀ j, values (p j)) (φ : values r → ℝ)
    (h0 : φ 0 = 0) :
    ∃ g : Z → ℝ, (∀ x (hx : x ∈ s),
        g x = φ ((algebra X α β).prod (U x) (hU x hx).1 (hU x hx).2 hr a)) ∧
      ContDiffOn ℝ ∞ g (interior s) ∧ ∀ x (hx : x ∈ interior s) (j : Fin k) (v : Z),
        fderiv ℝ g x v = φ ((algebra X α β).prod (U x) (hU x (interior_subset hx)).1
          (hU x (interior_subset hx)).2 hr (Function.update a j 0)) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · exact ⟨0, fun x hx => hx.elim, contDiffOn_const, fun x hx => (interior_subset hx).elim⟩
  · refine ⟨fun _ => φ ((algebra X α β).prod (U y) (hU y hy).1 (hU y hy).2 hr a),
      fun x hx => congrArg φ (Subtype.ext ?_), contDiffOn_const, fun x hx j v => ?_⟩
    · exact (prod_val (U y) _ _ hr a).trans
        (prod_val (U x) (hU x hx).1 (hU x hx).2 hr a).symm
    · rw [fderiv_fun_const]
      refine h0.symm.trans (congrArg φ (Subtype.ext ?_))
      refine ((prod_val _ _ _ hr _).trans (iterated_eq_zero β _ j ?_)).symm
      exact congrArg Subtype.val (Function.update_self j (0 : values (p j)) a)

/-- The derivation given by `wild` on the sequences in degree zero. -/
def drift : Ambient →ₗ[ℝ] Ambient where
  toFun a := (0, wild a.2.1, 0)
  map_add' a b := by simp
  map_smul' c a := by simp

theorem drift_drift (a : Ambient) : drift (drift a) = 0 := by
  change ((0 : ℝ), wild (wild a.2.1), (0 : Seq)) = 0
  rw [wild_apply, total_wild, zero_smul]
  rfl

/-- The translate by `t`, along `drift`. -/
def slide (t : ℝ) : Ambient →ₗ[ℝ] Ambient := LinearMap.id + t • drift

theorem slide_apply (t : ℝ) (a : Ambient) : slide t a = a + t • drift a := rfl

theorem slide_fst (t : ℝ) (a : Ambient) : (slide t a).1 = a.1 := by simp [slide_apply, drift]

theorem drift_mem {p : ℤ} {a : Ambient} (ha : a ∈ values p) : drift a ∈ values p :=
  ⟨fun hp => ⟨rfl, by simp [drift, (ha.1 hp).2]⟩, fun _ => rfl⟩

theorem slide_mem {p : ℤ} (t : ℝ) {a : Ambient} (ha : a ∈ values p) : slide t a ∈ values p :=
  (values p).add_mem ha ((values p).smul_mem t (drift_mem ha))

theorem product_zero_apply (a b : Ambient) :
    product 0 a b = (a.1 * b.1, a.1 • b.2 + b.1 • a.2) := by
  rw [product_apply, zero_mul, zero_mul, zero_smul, add_zero]
  rfl

theorem drift_product (a b : Ambient) :
    drift (product 0 a b) = product 0 (drift a) b + product 0 a (drift b) := by
  simp only [product_zero_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [drift, add_comm]

theorem slide_product (t : ℝ) (a b : Ambient) :
    slide t (product 0 a b) = product 0 (slide t a) (slide t b) := by
  have h : product 0 (drift a) (drift b) = 0 := by simp [product_zero_apply, drift]
  simp only [slide_apply, drift_product, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, h]
  module

theorem iterated_fst {k : ℕ} (a : Fin k → Ambient) : (iterated 0 a).1 = ∏ j, (a j).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterated, product_zero_apply, ih, Fin.prod_univ_succ]

theorem iterated_snd {k : ℕ} (a : Fin k → Ambient) (ψ : Seq × Seq →ₗ[ℝ] ℝ) :
    ψ (iterated 0 a).2 = ∑ j, (∏ l, if l = j then 1 else (a l).1) * ψ (a j).2 := by
  induction k with
  | zero => exact map_zero ψ
  | succ k ih =>
    rw [iterated, product_zero_apply, map_add, map_smul, map_smul, ih, iterated_fst,
      Fin.sum_univ_succ, add_comm, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    simp [Fin.prod_univ_succ, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, mul_assoc]

/-- **Products of elements moved along `drift`** are smooth under the coordinates. -/
theorem exists_slide {s : Set (Fin k → EuclideanSpace ℝ (Fin 1))}
    {U : (Fin k → EuclideanSpace ℝ (Fin 1)) → Fin k → Opens X}
    (hU : ∀ x ∈ s, (∀ j, U x j ≤ W) ∧ Pairwise fun i j => Disjoint (U x i) (U x j))
    {p : Fin k → ℤ} {r : ℤ} (hr : ∑ j, p j = r) (a : ∀ j, values (p j)) (φ : values r → ℝ)
    (hφ : φ ∈ coordinates r) :
    ∃ g : (Fin k → EuclideanSpace ℝ (Fin 1)) → ℝ, (∀ x (hx : x ∈ s),
        g x = φ ((algebra X 0 0).prod (U x) (hU x hx).1 (hU x hx).2 hr
          fun j => (⟨slide (x j 0) (a j).1, slide_mem _ (a j).2⟩ : values (p j)))) ∧
      ContDiffOn ℝ ∞ g (interior s) ∧ ∀ x (hx : x ∈ interior s) (j : Fin k) (i : Fin 1),
        fderiv ℝ g x (Pi.single j (EuclideanSpace.single i 1)) =
          φ ((algebra X 0 0).prod (U x) (hU x (interior_subset hx)).1
            (hU x (interior_subset hx)).2 hr fun l => (⟨slide (x l 0) (Function.update a j
              (⟨drift (a j).1, drift_mem (a j).2⟩ : values (p j)) l).1, slide_mem _
                (Function.update a j _ l).2⟩ : values (p l))) := by
  have hval (x) (hx : x ∈ s) (b : ∀ j, values (p j)) :
      Subtype.val (show values r from (algebra X 0 0).prod (U x) (hU x hx).1 (hU x hx).2 hr
        fun j => (⟨slide (x j 0) (b j).1, slide_mem _ (b j).2⟩ : values (p j))) =
      iterated 0 fun j => slide (x j 0) (b j).1 :=
    prod_val _ _ _ hr _
  have hupd (j l : Fin k) : (Function.update a j (⟨drift (a j).1, drift_mem (a j).2⟩ :
      values (p j)) l).1 = if l = j then drift (a j).1 else (a l).1 := by
    split_ifs with h
    · subst h
      rw [Function.update_self]
    · rw [Function.update_of_ne h]
  obtain hφ | ⟨ψ, hψ⟩ : φ = (fun b => b.1.1) ∨ ∃ ψ : Seq × Seq →ₗ[ℝ] ℝ, φ = fun b => ψ b.1.2 := by
    obtain rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ := hφ
    · exact .inl rfl
    · exact .inr ⟨(LinearMap.proj i).comp (LinearMap.fst ℝ Seq Seq), rfl⟩
    · exact .inr ⟨(LinearMap.proj i).comp (LinearMap.snd ℝ Seq Seq), rfl⟩
  · refine ⟨fun _ => ∏ j, (a j).1.1, fun x hx => ?_, contDiffOn_const, fun x hx j i => ?_⟩
    · rw [hφ]
      refine Eq.trans ?_ (congrArg Prod.fst (hval x hx a)).symm
      simp only [iterated_fst, slide_fst]
    · rw [hφ, fderiv_fun_const]
      refine Eq.trans ?_ (congrArg Prod.fst (hval x (interior_subset hx) _)).symm
      rw [iterated_fst]
      refine (Finset.prod_eq_zero (Finset.mem_univ j) ?_).symm
      rw [slide_fst, hupd, if_pos rfl]
      rfl
  · let c (j : Fin k) : ℝ := ∏ l, if l = j then 1 else (a l).1.1
    let L : (Fin k → EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
      ∑ j, (c j * ψ (drift (a j).1).2) •
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.proj j)
    refine ⟨fun x => (∑ j, c j * ψ (a j).1.2) + L x, fun x hx => ?_,
      (contDiff_const.add L.contDiff).contDiffOn, fun x hx j i => ?_⟩
    · rw [hψ]
      refine Eq.trans ?_ (congrArg (fun z : Ambient => ψ z.2) (hval x hx a)).symm
      simp only [iterated_snd, slide_fst, L]
      simp only [slide_apply, c, Prod.snd_add, Prod.smul_snd, map_add, map_smul, mul_add,
        Finset.sum_add_distrib]
      simp [mul_comm, mul_assoc]
    · rw [hψ, fderiv_const_add, L.fderiv]
      refine Eq.trans ?_
        (congrArg (fun z : Ambient => ψ z.2) (hval x (interior_subset hx) _)).symm
      simp only [iterated_snd, slide_fst, hupd]
      have hL : L (Pi.single j (EuclideanSpace.single i 1)) = c j * ψ (drift (a j).1).2 := by
        simp only [L, sum_apply]
        rw [Finset.sum_eq_single j (fun m _ hm => by simp [hm]) (by simp)]
        simp [Subsingleton.elim i 0]
      rw [hL, Finset.sum_eq_single j (fun m _ hm => ?_) (by simp), if_pos rfl, slide_apply,
        drift_drift, smul_zero, add_zero]
      · refine congrArg (· * _) (Finset.prod_congr rfl fun l _ => ?_)
        split_ifs <;> rfl
      · rw [Finset.prod_eq_zero (Finset.mem_univ j), zero_mul]
        rw [if_neg hm.symm, if_pos rfl]
        rfl

end FurtherNotions.SequenceAlgebra
