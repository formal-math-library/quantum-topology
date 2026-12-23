import Canon.Lemmas.LatticeConjectures.LevinWen.General.Region

/-!
# Operators on the registers of a set of vertices

An operator acts on the registers in `W` alone when it keeps the others and its entries do not
depend on them. Such operators form an algebra, the string operators of a region belong to it,
and they commute with the maps that overwrite the registers outside `W`.

## Main definitions

* `LatticeConjectures.LevinWenNet.IsLocalOn`: the operator acts on `W` alone.
* `LatticeConjectures.LevinWenNet.overwrite`: the map that overwrites the registers outside `W`.

## Main results

* `LatticeConjectures.LevinWenNet.isLocalOn_net`, `isLocalOn_netPlaquette`.
* `LatticeConjectures.LevinWenNet.IsLocalOn.commute_overwrite`.
-/

-- the sums over bonds need a larger search for instances
set_option synthInstance.maxSize 1024

namespace LatticeConjectures.LevinWenNet

open FusionTheory CombinatorialMapB

section Abstract

variable {V S : Type*}

/-- The operator keeps the registers outside `W`, and its entries do not depend on them. -/
def IsLocalOn (W : Finset V) (A : Matrix (V → S) (V → S) ℂ) : Prop :=
  (∀ y' y, A y' y ≠ 0 → ∀ v ∉ W, y' v = y v) ∧
    ∀ y' y z' z, (∀ v ∈ W, z' v = y' v ∧ z v = y v) → (∀ v ∉ W, y' v = y v) →
      (∀ v ∉ W, z' v = z v) → A z' z = A y' y

variable {W : Finset V}

/-- An entry between families that differ outside `W` vanishes. -/
theorem IsLocalOn.apply_eq_zero {A : Matrix (V → S) (V → S) ℂ} (hA : IsLocalOn W A)
    {y' y : V → S} {v : V} (hv : v ∉ W) (h : y' v ≠ y v) : A y' y = 0 :=
  by_contra fun h0 => h (hA.1 y' y h0 v hv)

/-- The zero operator acts on `W` alone. -/
theorem isLocalOn_zero : IsLocalOn W (0 : Matrix (V → S) (V → S) ℂ) :=
  ⟨fun _ _ h => absurd rfl h, fun _ _ _ _ _ _ _ => rfl⟩

/-- A sum of two operators on `W` acts on `W` alone. -/
theorem IsLocalOn.add {A B : Matrix (V → S) (V → S) ℂ} (hA : IsLocalOn W A)
    (hB : IsLocalOn W B) : IsLocalOn W (A + B) := by
  refine ⟨fun y' y h v hv => ?_, fun y' y z' z h1 h2 h3 => ?_⟩
  · by_contra hne
    exact h (by rw [Matrix.add_apply, hA.apply_eq_zero hv hne, hB.apply_eq_zero hv hne, add_zero])
  · rw [Matrix.add_apply, Matrix.add_apply, hA.2 y' y z' z h1 h2 h3, hB.2 y' y z' z h1 h2 h3]

/-- A multiple of an operator on `W` acts on `W` alone. -/
theorem IsLocalOn.smul {A : Matrix (V → S) (V → S) ℂ} (hA : IsLocalOn W A) (c : ℂ) :
    IsLocalOn W (c • A) := by
  refine ⟨fun y' y h v hv => hA.1 y' y (fun h0 => h ?_) v hv, fun y' y z' z h1 h2 h3 => ?_⟩
  · rw [Matrix.smul_apply, h0, smul_zero]
  · rw [Matrix.smul_apply, Matrix.smul_apply, hA.2 y' y z' z h1 h2 h3]

/-- A sum of operators on `W` acts on `W` alone. -/
theorem isLocalOn_sum {ι : Type*} (s : Finset ι) {A : ι → Matrix (V → S) (V → S) ℂ}
    (hA : ∀ i ∈ s, IsLocalOn W (A i)) : IsLocalOn W (∑ i ∈ s, A i) :=
  Finset.sum_induction A (IsLocalOn W) (fun _ _ => IsLocalOn.add) isLocalOn_zero hA

/-- An operator on fewer registers acts on the larger set of registers alone. -/
theorem IsLocalOn.mono {A : Matrix (V → S) (V → S) ℂ} {I : Finset V} (hA : IsLocalOn I A)
    (hI : I ⊆ W) : IsLocalOn W A := by
  refine ⟨fun y' y h v hv => hA.1 y' y h v fun hv' => hv (hI hv'), fun y' y z' z h1 h2 h3 => ?_⟩
  by_cases hout : ∀ v ∉ I, y' v = y v
  · refine hA.2 y' y z' z (fun v hv => h1 v (hI hv)) hout fun v hv => ?_
    by_cases hvW : v ∈ W
    · rw [(h1 v hvW).1, (h1 v hvW).2, hout v hv]
    · exact h3 v hvW
  · push Not at hout
    obtain ⟨v, hv, hne⟩ := hout
    have hvW : v ∈ W := by_contra fun h => hne (h2 v h)
    rw [hA.apply_eq_zero hv hne,
      hA.apply_eq_zero hv (by rw [(h1 v hvW).1, (h1 v hvW).2]; exact hne)]

variable [DecidableEq V] [Fintype V]

/-- The diagonal operator of a function of the registers in `W` acts on `W` alone. -/
theorem isLocalOn_diagonal [DecidableEq S] {f : (V → S) → ℂ}
    (hf : ∀ y z : V → S, (∀ v ∈ W, z v = y v) → f z = f y) :
    IsLocalOn W (Matrix.diagonal f) := by
  refine ⟨fun y' y h v _ => ?_, fun y' y z' z h1 h2 h3 => ?_⟩
  · by_contra hne
    exact h (Matrix.diagonal_apply_ne _ fun e => hne (congrFun e v))
  · have hiff : z' = z ↔ y' = y := by
      constructor <;> intro e <;> funext v <;> by_cases hv : v ∈ W
      · rw [← (h1 v hv).1, ← (h1 v hv).2, e]
      · exact h2 v hv
      · rw [(h1 v hv).1, (h1 v hv).2, e]
      · exact h3 v hv
    by_cases he : y' = y
    · have he' := hiff.2 he
      subst he he'
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, hf _ _ fun v hv => (h1 v hv).1]
    · rw [Matrix.diagonal_apply_ne _ he, Matrix.diagonal_apply_ne _ fun e => he (hiff.1 e)]

variable [Fintype S] [DecidableEq S]

omit [DecidableEq S] in
/-- A product of two operators on `W` acts on `W` alone. -/
theorem IsLocalOn.mul {A B : Matrix (V → S) (V → S) ℂ} (hA : IsLocalOn W A)
    (hB : IsLocalOn W B) : IsLocalOn W (A * B) := by
  refine ⟨fun y' y h v hv => ?_, fun y' y z' z h1 h2 h3 => ?_⟩
  · obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rwa [Matrix.mul_apply] at h)
    obtain ⟨hxA, hxB⟩ := mul_ne_zero_iff.1 hx
    rw [hA.1 _ _ hxA v hv, hB.1 _ _ hxB v hv]
  · simp only [Matrix.mul_apply]
    refine Finset.sum_bij_ne_zero (fun x _ _ => fun v => if v ∈ W then x v else y v)
      (fun _ _ _ => Finset.mem_univ _) (fun x _ hx x' _ hx' e => ?_) (fun x _ hx => ?_)
      (fun x _ hx => ?_)
    · funext v
      by_cases hv : v ∈ W
      · simpa [hv] using congrFun e v
      · rw [hB.1 _ _ (right_ne_zero_of_mul hx) v hv, hB.1 _ _ (right_ne_zero_of_mul hx') v hv]
    · refine ⟨fun v => if v ∈ W then x v else z v, Finset.mem_univ _, ?_, ?_⟩
      · rw [hA.2 y' x z' _ (fun v hv => ⟨(h1 v hv).1, if_pos hv⟩)
            (hA.1 _ _ (left_ne_zero_of_mul hx)) (fun v hv => by rw [if_neg hv]; exact h3 v hv),
          hB.2 x y _ z (fun v hv => ⟨if_pos hv, (h1 v hv).2⟩)
            (hB.1 _ _ (right_ne_zero_of_mul hx)) (fun v hv => if_neg hv)]
        exact hx
      · funext v
        by_cases hv : v ∈ W
        · simp [hv]
        · simp [hv, hB.1 _ _ (right_ne_zero_of_mul hx) v hv]
    · have hxW : ∀ v ∉ W, x v = z v := hB.1 _ _ (right_ne_zero_of_mul hx)
      let i : V → S := fun v => if v ∈ W then x v else y v
      rw [hA.2 y' i z' x (fun v hv => ⟨(h1 v hv).1, (if_pos hv).symm⟩)
          (fun v hv => (h2 v hv).trans (if_neg hv).symm)
          (fun v hv => by rw [hxW v hv]; exact h3 v hv),
        hB.2 i y x z (fun v hv => ⟨(if_pos hv).symm, (h1 v hv).2⟩) (fun v hv => if_neg hv) hxW]

/-- The matrix that overwrites the registers outside `W` by those of `r`. -/
def overwrite (W : Finset V) (r : V → S) : Matrix (V → S) (V → S) ℂ :=
  Matrix.of fun y' y => if y' = fun v => if v ∈ W then y v else r v then 1 else 0

/-- An operator on `W` alone commutes with overwriting the registers outside. -/
theorem IsLocalOn.commute_overwrite {A : Matrix (V → S) (V → S) ℂ} (hA : IsLocalOn W A)
    (r : V → S) : Commute A (overwrite W r) := by
  refine Matrix.ext fun y'' y => ?_
  set p : (V → S) → V → S := fun x v => if v ∈ W then x v else r v with hp
  simp only [Matrix.mul_apply, overwrite, Matrix.of_apply, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  by_cases hy : ∀ v ∉ W, y'' v = r v
  · rw [Finset.sum_eq_single (fun v => if v ∈ W then y'' v else y v) (fun x _ hx => ?_) (by simp),
      if_pos (funext fun v => by by_cases hv : v ∈ W <;> simp [hv, hy v])]
    · exact hA.2 _ y y'' (p y) (fun v hv => ⟨by simp [hv], by simp [hp, hv]⟩)
        (fun v hv => by simp [hv]) (fun v hv => by simp [hp, hv, hy v hv])
    · split_ifs with he
      · by_contra h0
        refine hx (funext fun v => ?_)
        by_cases hv : v ∈ W
        · simp [he, hv]
        · simp [hv, hA.1 _ _ h0 v hv]
      · rfl
  · push Not at hy
    obtain ⟨v, hv, hne⟩ := hy
    rw [hA.apply_eq_zero hv (by simpa [hp, hv] using hne), Finset.sum_eq_zero fun x _ => if_neg ?_]
    exact fun e => hne (by simp [e, hv])

end Abstract

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  (T : FusionTheory M) (Γ : CombinatorialMapB D V E F) (dir : E → D)

/-- A string operator acts on the registers of its region alone. -/
theorem isLocalOn_net (W : Finset V) (gl : Finset D) (σ : D → M) (β : D → Bond T) :
    IsLocalOn W (net T Γ dir W gl σ β) := by
  refine ⟨fun y' y h v hv => ?_, fun y' y z' z h1 h2 h3 => ?_⟩
  · simp only [net, Matrix.of_apply] at h
    by_contra hne
    exact h (if_neg fun h' => hne (h' v hv))
  · simp only [net, Matrix.of_apply, if_pos h2, if_pos h3]
    refine Finset.sum_congr rfl fun g _ => if_congr Iff.rfl (Finset.prod_congr rfl fun r hr => ?_)
      rfl
    obtain ⟨e1, e2⟩ := h1 _ (Finset.mem_filter.1 hr).2.2
    rw [e1, e2]

/-- The operator of strings that do not leave a region acts on its registers alone. -/
theorem isLocalOn_loopNet (W : Finset V) (gl : Finset D) (σ : D → M) :
    IsLocalOn W (loopNet T Γ dir W gl σ) := by
  refine isLocalOn_sum _ fun β _ => ?_
  split_ifs
  exacts [isLocalOn_net T Γ dir W gl σ β, isLocalOn_zero]

/-- The plaquette operator of a region acts on its registers alone. -/
theorem isLocalOn_netPlaquette [DecidableEq F] (W : Finset V) (gl : Finset D) (p : F) :
    IsLocalOn W (netPlaquette T Γ dir W gl p) :=
  (isLocalOn_sum _ fun _ _ => (isLocalOn_loopNet T Γ dir W gl _).smul _).smul _

end LatticeConjectures.LevinWenNet
