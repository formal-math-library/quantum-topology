/-
Cones of intervals with the same order up to reversal.
-/
import Canon.Lemmas.Geometry.OrthoschemeCone.SublatticeProduct
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Transport of orthoscheme cones

A bijection of two intervals that keeps the order and the differences of ranks carries one cone
isometrically onto the other. So does one that reverses both: interior weights move along it and
the weight at the new top is minus the total, which negates and reverses the coordinates.

## Main results

* `Geometry.OrthoschemeCone.nonempty_isometryEquiv_of_le_iff`: order-preserving bijections.
* `Geometry.OrthoschemeCone.nonempty_isometryEquiv_of_le_iff_ge`: order-reversing bijections.
* `Metric.HasGeodesics.of_isometryEquiv`, `Metric.IsCATZeroSet.univ_of_isometryEquiv`.
-/

open Set Function

namespace Metric

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

theorem HasGeodesics.of_isometryEquiv (h : HasGeodesics X) (e : X ≃ᵢ Y) : HasGeodesics Y :=
  fun x y => by
    obtain ⟨γ, h₀, h₁, hd⟩ := h (e.symm x) (e.symm y)
    refine ⟨fun t => e (γ t), ?_, ?_, fun u hu w hw => ?_⟩
    · simp [h₀]
    · simp [h₁]
    · rw [e.dist_eq, hd u hu w hw, e.symm.dist_eq]

theorem IsCATZeroSet.univ_of_isometryEquiv (h : IsCATZeroSet (univ : Set X)) (e : X ≃ᵢ Y) :
    IsCATZeroSet (univ : Set Y) where
  exists_midpoint y _ z _ := by
    obtain ⟨m, -, h₁, h₂⟩ := h.exists_midpoint (e.symm y) trivial (e.symm z) trivial
    refine ⟨e m, trivial, ?_, ?_⟩
    · rw [← e.symm.dist_eq y (e m), e.symm_apply_apply, h₁, e.symm.dist_eq]
    · rw [← e.symm.dist_eq (e m) z, e.symm_apply_apply, h₂, e.symm.dist_eq]
  sq_dist_le x _ y _ z _ m _ hm := by
    obtain ⟨h₁, h₂⟩ := hm
    have := h.sq_dist_le (e.symm x) trivial (e.symm y) trivial (e.symm z) trivial (e.symm m)
      trivial ⟨by simpa only [e.symm.dist_eq], by simpa only [e.symm.dist_eq]⟩
    simpa only [e.symm.dist_eq] using this

end Metric

namespace Geometry.OrthoschemeCone

variable {P P' : Type*} [PartialOrder P] [Fintype P] [PartialOrder P'] [Fintype P'] {N N' : ℕ}
  {r : P → ℕ} {a b : P} {r' : P' → ℕ} {a' b' : P'}

/-- A map keeping chambers and the lengths of their segments does not increase distances. -/
theorem dist_map_le (F : OrthoschemeCone N r a b → OrthoschemeCone N' r' a' b')
    (hj : ∀ p q, Joined p q → Joined (F p) (F q))
    (hv : ∀ p q, ‖vec (F p) - vec (F q)‖ = ‖vec p - vec q‖) (p q : OrthoschemeCone N r a b) :
    dist (F p) (F q) ≤ dist p q := by
  refine le_dist_of_forall_broken fun L h => dist_le_of_broken ?_
  induction h with
  | refl => exact .refl
  | @step q q' L _ h ih => simpa only [hv] using ih.step (hj _ _ h)

/-- Mutually inverse maps keeping chambers and the lengths of their segments are isometries. -/
theorem nonempty_isometryEquiv_of_inverse
    (F : OrthoschemeCone N r a b → OrthoschemeCone N' r' a' b')
    (G : OrthoschemeCone N' r' a' b' → OrthoschemeCone N r a b)
    (hFG : LeftInverse G F) (hGF : LeftInverse F G)
    (hjF : ∀ p q, Joined p q → Joined (F p) (F q))
    (hvF : ∀ p q, ‖vec (F p) - vec (F q)‖ = ‖vec p - vec q‖)
    (hjG : ∀ p q, Joined p q → Joined (G p) (G q))
    (hvG : ∀ p q, ‖vec (G p) - vec (G q)‖ = ‖vec p - vec q‖) :
    Nonempty (OrthoschemeCone N r a b ≃ᵢ OrthoschemeCone N' r' a' b') :=
  ⟨{ toFun := F
     invFun := G
     left_inv := hFG
     right_inv := hGF
     isometry_toFun := Isometry.of_dist_eq fun p q =>
      le_antisymm (dist_map_le F hjF hvF p q) (by
        simpa only [hFG _] using dist_map_le G hjG hvG (F p) (F q)) }⟩

/-- A sum of a function supported on an interval. -/
theorem sum_eq_sum_Icc [Fintype (Icc a b)] {F : P → ℝ} (hF : ∀ z, F z ≠ 0 → z ∈ Icc a b) :
    ∑ z, F z = ∑ x : Icc a b, F x := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ Icc a b)) (fun z => by simp)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_).symm
  by_contra h
  exact hz (Finset.mem_filter.2 ⟨Finset.mem_univ _, hF z h⟩)

omit [Fintype P] in
theorem Icc_of_weight_ne_zero {p : OrthoschemeCone N r a b} {z : P} (hz : p.weight z ≠ 0) :
    z ∈ Icc a b :=
  ⟨(p.mem z hz).1.le, (p.mem z hz).2⟩

/-- The squared distance of coordinates as a sum over the interval. -/
theorem sq_norm_vec_sub_eq_sum_Icc [Fintype (Icc a b)] (hN : ∀ z, r z ≤ N)
    (p q : OrthoschemeCone N r a b) : ‖vec p - vec q‖ ^ 2 = ∑ x : Icc a b, ∑ y : Icc a b,
      (p.weight x - q.weight x) * (p.weight y - q.weight y) *
        ((min (r x) (r y) - r a : ℕ) : ℝ) := by
  have hΔ : ∀ z, p.weight z - q.weight z ≠ 0 → z ∈ Icc a b := fun z hz => by
    by_cases h : p.weight z = 0
    · exact Icc_of_weight_ne_zero fun h' => hz (by rw [h, h', sub_zero])
    · exact Icc_of_weight_ne_zero h
  rw [sq_norm_vec_sub_eq_sum hN, sum_eq_sum_Icc (a := a) (b := b)]
  · exact Finset.sum_congr rfl fun x _ =>
      sum_eq_sum_Icc (a := a) (b := b) fun y hy => hΔ y fun h => hy (by rw [h, mul_zero, zero_mul])
  · exact fun z hz => hΔ z fun h => hz (Finset.sum_eq_zero fun y _ => by rw [h, zero_mul, zero_mul])

/-- Subtracting the total at `B` from a vector reverses a symmetric form of this shape. -/
theorem sum_sub_ite_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {E ρ : ι → ℝ} {m : ι → ι → ℝ}
    {B : ι}
    (hm : ∀ x y, m x y = m y x) (hB : ∀ y, m B y = ρ y) :
    ∑ x, ∑ y, (E x - if x = B then ∑ z, E z else 0) * (E y - if y = B then ∑ z, E z else 0) *
        m x y = ∑ x, ∑ y, E x * E y * (ρ B - ρ x - ρ y + m x y) := by
  set S := ∑ z, E z with hS
  set d : ι → ℝ := fun x => if x = B then S else 0
  have hd : ∀ A : ι → ℝ, ∑ x, (E x - d x) * A x = (∑ x, E x * A x) - S * A B := fun A => by
    simp only [sub_mul, Finset.sum_sub_distrib, d, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  calc ∑ x, ∑ y, (E x - d x) * (E y - d y) * m x y
      = ∑ x, (E x - d x) * ((∑ y, E y * m x y) - S * ρ x) := Finset.sum_congr rfl fun x _ => by
        rw [← hB x, hm B x, ← hd (m x), Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
    _ = (∑ x, E x * ∑ y, E y * m x y) - 2 * S * (∑ x, E x * ρ x) + S * S * ρ B := by
        rw [hd, Finset.sum_congr rfl fun y _ => show E y * m B y = E y * ρ y by rw [hB],
          Finset.sum_congr rfl fun x _ => show E x * ((∑ y, E y * m x y) - S * ρ x) =
            (E x * ∑ y, E y * m x y) - S * (E x * ρ x) by ring,
          Finset.sum_sub_distrib, ← Finset.mul_sum]
        ring
    _ = ∑ x, ∑ y, E x * E y * (ρ B - ρ x - ρ y + m x y) := by
        have e : ∀ x, ∑ y, E x * E y * (ρ B - ρ x - ρ y + m x y) =
            E x * (ρ B * S) - S * (E x * ρ x) - E x * (∑ y, E y * ρ y) +
              E x * ∑ y, E y * m x y := fun x => by
          simp only [hS, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun y _ => by ring
        simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum]
        ring

variable (f : Icc a b ≃ Icc a' b')

section Keep

variable (hf : ∀ x y, f x ≤ f y ↔ x ≤ y) (hab : a ≤ b)
include hf hab

omit [Fintype P] [Fintype P'] in
theorem map_left_of_le_iff : (f ⟨a, le_rfl, hab⟩ : P') = a' := by
  have h := (f ⟨a, le_rfl, hab⟩).2
  refine le_antisymm ?_ h.1
  have e := (hf ⟨a, le_rfl, hab⟩ (f.symm ⟨a', le_rfl, h.1.trans h.2⟩)).2 (f.symm _).2.1
  rwa [f.apply_symm_apply] at e

omit [Fintype P] [Fintype P'] in
theorem map_right_of_le_iff : (f ⟨b, hab, le_rfl⟩ : P') = b' := by
  have h := (f ⟨b, hab, le_rfl⟩).2
  refine le_antisymm h.2 ?_
  have e := (hf (f.symm ⟨b', h.1.trans h.2, le_rfl⟩) ⟨b, hab, le_rfl⟩).2 (f.symm _).2.2
  rwa [f.apply_symm_apply] at e

open Classical in
/-- The point with the weights moved back along the bijection. -/
noncomputable def pullKeep (p : OrthoschemeCone N' r' a' b') : OrthoschemeCone N r a b where
  weight x := if h : x ∈ Icc a b then p.weight (f ⟨x, h⟩) else 0
  mem x hx := by
    by_cases h : x ∈ Icc a b
    · rw [dif_pos h] at hx
      refine ⟨lt_of_le_of_ne h.1 fun e => ?_, h.2⟩
      subst e
      exact (p.mem _ hx).1.ne (map_left_of_le_iff f hf hab).symm
    · exact absurd (dif_neg h) hx
  chain x hx y hy hne := by
    rw [mem_support] at hx hy
    by_cases h : x ∈ Icc a b
    · by_cases h' : y ∈ Icc a b
      · rw [dif_pos h] at hx
        rw [dif_pos h'] at hy
        exact (p.chain.total hx hy).imp (hf ⟨x, h⟩ ⟨y, h'⟩).1 (hf ⟨y, h'⟩ ⟨x, h⟩).1
      · exact absurd (dif_neg h') hy
    · exact absurd (dif_neg h) hx
  nonneg x hx := by
    by_cases h : x ∈ Icc a b
    · rw [dif_pos h]
      refine p.nonneg _ fun e => hx ?_
      exact congrArg Subtype.val (f.injective
        (Subtype.ext (e.trans (map_right_of_le_iff f hf hab).symm)) : (⟨x, h⟩ : Icc a b) = _)
    · rw [dif_neg h]

omit [Fintype P] [Fintype P'] in
theorem weight_pullKeep (p : OrthoschemeCone N' r' a' b') (x : Icc a b) :
    (pullKeep (N := N) (r := r) f hf hab p).weight x = p.weight (f x) :=
  dif_pos x.2

omit [Fintype P] [Fintype P'] in
theorem joined_pullKeep {p q : OrthoschemeCone N' r' a' b'} (h : Joined p q) :
    Joined (pullKeep (N := N) (r := r) f hf hab p) (pullKeep (N := N) (r := r) f hf hab q) := by
  have hsub : ∀ o : OrthoschemeCone N' r' a' b',
      ∀ z ∈ support (pullKeep (N := N) (r := r) f hf hab o).weight,
        ∃ x : Icc a b, x.1 = z ∧ o.weight (f x) ≠ 0 := fun o z hz =>
    ⟨⟨z, Icc_of_weight_ne_zero hz⟩, rfl, by rwa [← weight_pullKeep f hf hab o]⟩
  intro z hz y hy _
  obtain ⟨x, rfl, hx⟩ : ∃ x : Icc a b, x.1 = z ∧ (f x).1 ∈ support p.weight ∪ support q.weight :=
    hz.elim (fun h => (hsub p z h).imp fun _ h => ⟨h.1, .inl h.2⟩)
      fun h => (hsub q z h).imp fun _ h => ⟨h.1, .inr h.2⟩
  obtain ⟨x', rfl, hx'⟩ : ∃ x : Icc a b, x.1 = y ∧ (f x).1 ∈ support p.weight ∪ support q.weight :=
    hy.elim (fun h => (hsub p y h).imp fun _ h => ⟨h.1, .inl h.2⟩)
      fun h => (hsub q y h).imp fun _ h => ⟨h.1, .inr h.2⟩
  exact (IsChain.total h hx hx').imp (hf x x').1 (hf x' x).1

theorem norm_vec_pullKeep (hN : ∀ z, r z ≤ N) (hN' : ∀ z, r' z ≤ N')
    (hrank : ∀ x : Icc a b, r' (f x) + r a = r x + r' a') (p q : OrthoschemeCone N' r' a' b') :
    ‖vec (pullKeep (N := N) (r := r) f hf hab p) -
        vec (pullKeep (N := N) (r := r) f hf hab q)‖ =
      ‖vec p - vec q‖ := by
  classical
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [sq_norm_vec_sub_eq_sum_Icc hN, sq_norm_vec_sub_eq_sum_Icc hN', ← f.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← f.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  have := hrank x
  have := hrank y
  rw [weight_pullKeep, weight_pullKeep, weight_pullKeep, weight_pullKeep,
    show min (r' (f x)) (r' (f y)) - r' a' = min (r x) (r y) - r a by omega]

omit [Fintype P] [Fintype P'] in
theorem pullKeep_pullKeep (hf' : ∀ x y, f.symm x ≤ f.symm y ↔ x ≤ y) (hab' : a' ≤ b')
    (p : OrthoschemeCone N r a b) :
    pullKeep (N := N) (r := r) f hf hab (pullKeep (N := N') (r := r') f.symm hf' hab' p) = p := by
  ext x
  by_cases h : x ∈ Icc a b
  · rw [show (x : P) = (⟨x, h⟩ : Icc a b) from rfl, weight_pullKeep, weight_pullKeep,
      f.symm_apply_apply]
  · rw [not_not.1 fun h' => h (Icc_of_weight_ne_zero h'),
      not_not.1 fun h' => h (Icc_of_weight_ne_zero (p := p) h')]

end Keep

/-- **An order isomorphism of intervals keeping rank differences is an isometry of cones.** -/
theorem nonempty_isometryEquiv_of_le_iff (hN : ∀ z, r z ≤ N) (hN' : ∀ z, r' z ≤ N') (hab : a ≤ b)
    (f : Icc a b ≃ Icc a' b') (hf : ∀ x y, f x ≤ f y ↔ x ≤ y)
    (hrank : ∀ x : Icc a b, r' (f x) + r a = r x + r' a') :
    Nonempty (OrthoschemeCone N r a b ≃ᵢ OrthoschemeCone N' r' a' b') := by
  have hf' : ∀ x y, f.symm x ≤ f.symm y ↔ x ≤ y := fun x y => by
    rw [← hf, f.apply_symm_apply, f.apply_symm_apply]
  have hab' : a' ≤ b' := (f ⟨a, le_rfl, hab⟩).2.1.trans (f ⟨a, le_rfl, hab⟩).2.2
  refine nonempty_isometryEquiv_of_inverse (pullKeep f.symm hf' hab') (pullKeep f hf hab)
    (fun p => pullKeep_pullKeep f hf hab hf' hab' p)
    (fun p => pullKeep_pullKeep f.symm hf' hab' hf hab p)
    (fun _ _ => joined_pullKeep _ _ _) (norm_vec_pullKeep f.symm hf' hab' hN' hN fun y => ?_)
    (fun _ _ => joined_pullKeep _ _ _) (norm_vec_pullKeep f hf hab hN hN' hrank)
  have := hrank (f.symm y)
  rw [f.apply_symm_apply] at this
  omega

section Reverse

variable (hf : ∀ x y, f x ≤ f y ↔ y ≤ x) (hab : a ≤ b)
include hf hab

omit [Fintype P] [Fintype P'] in
theorem map_left_of_le_iff_ge : (f ⟨a, le_rfl, hab⟩ : P') = b' := by
  have h := (f ⟨a, le_rfl, hab⟩).2
  refine le_antisymm h.2 ?_
  have e := (hf (f.symm ⟨b', h.1.trans h.2, le_rfl⟩) ⟨a, le_rfl, hab⟩).2 (f.symm _).2.1
  rwa [f.apply_symm_apply] at e

omit [Fintype P] [Fintype P'] in
theorem map_right_of_le_iff_ge : (f ⟨b, hab, le_rfl⟩ : P') = a' := by
  have h := (f ⟨b, hab, le_rfl⟩).2
  refine le_antisymm ?_ h.1
  have e := (hf ⟨b, hab, le_rfl⟩ (f.symm ⟨a', le_rfl, h.1.trans h.2⟩)).2 (f.symm _).2.2
  rwa [f.apply_symm_apply] at e

open Classical in
/-- The reversed point: interior weights moved back, minus the total at the top. -/
noncomputable def pullReverse (hlt : a < b) (p : OrthoschemeCone N' r' a' b') :
    OrthoschemeCone N r a b where
  weight x := if x = b then -∑ z, p.weight z else
    if h : x ∈ Icc a b ∧ x ≠ a then p.weight (f ⟨x, h.1⟩) else 0
  mem x hx := by
    by_cases e : x = b
    · rw [e]
      exact ⟨hlt, le_rfl⟩
    rw [if_neg e] at hx
    by_cases h : x ∈ Icc a b ∧ x ≠ a
    · exact ⟨lt_of_le_of_ne h.1.1 h.2.symm, h.1.2⟩
    · exact absurd (dif_neg h) hx
  chain x hx y hy hne := by
    rw [mem_support] at hx hy
    have hle : ∀ z, ((if z = b then -∑ z, p.weight z else
        if h : z ∈ Icc a b ∧ z ≠ a then p.weight (f ⟨z, h.1⟩) else 0) ≠ 0) → z ≤ b := fun z hz => by
      by_cases e : z = b
      · exact e.le
      rw [if_neg e] at hz
      by_cases h : z ∈ Icc a b ∧ z ≠ a
      · exact h.1.2
      · exact absurd (dif_neg h) hz
    by_cases e : x = b
    · exact .inr (e ▸ hle y hy)
    by_cases e' : y = b
    · exact .inl (e' ▸ hle x hx)
    rw [if_neg e] at hx
    rw [if_neg e'] at hy
    by_cases h : x ∈ Icc a b ∧ x ≠ a
    · by_cases h' : y ∈ Icc a b ∧ y ≠ a
      · rw [dif_pos h] at hx
        rw [dif_pos h'] at hy
        exact (p.chain.total hy hx).imp (hf ⟨y, h'.1⟩ ⟨x, h.1⟩).1 (hf ⟨x, h.1⟩ ⟨y, h'.1⟩).1
      · exact absurd (dif_neg h') hy
    · exact absurd (dif_neg h) hx
  nonneg x hx := by
    rw [if_neg hx]
    by_cases h : x ∈ Icc a b ∧ x ≠ a
    · rw [dif_pos h]
      refine p.nonneg _ fun e => h.2 ?_
      exact congrArg Subtype.val (f.injective
        (Subtype.ext (e.trans (map_left_of_le_iff_ge f hf hab).symm)) : (⟨x, h.1⟩ : Icc a b) = _)
    · rw [dif_neg h]

omit [Fintype P] in
theorem weight_pullReverse (hlt : a < b) (p : OrthoschemeCone N' r' a' b') (x : Icc a b)
    (ha : x.1 ≠ a) (hb : x.1 ≠ b) :
    (pullReverse (N := N) (r := r) f hf hab hlt p).weight x = p.weight (f x) :=
  (if_neg hb).trans (dif_pos ⟨x.2, ha⟩)

omit [Fintype P] in
theorem weight_pullReverse_top (hlt : a < b) (p : OrthoschemeCone N' r' a' b') :
    (pullReverse (N := N) (r := r) f hf hab hlt p).weight b = -∑ z, p.weight z :=
  if_pos rfl

omit [Fintype P] in
theorem joined_pullReverse (hlt : a < b) {p q : OrthoschemeCone N' r' a' b'} (h : Joined p q) :
    Joined (pullReverse (N := N) (r := r) f hf hab hlt p)
      (pullReverse (N := N) (r := r) f hf hab hlt q) := by
  intro z hz y hy hne
  have hle : ∀ z ∈ support (pullReverse (N := N) (r := r) f hf hab hlt p).weight ∪
      support (pullReverse (N := N) (r := r) f hf hab hlt q).weight, a < z ∧ z ≤ b := fun z hz =>
    hz.elim (fun hz => OrthoschemeCone.mem _ z hz) fun hz => OrthoschemeCone.mem _ z hz
  by_cases e : z = b
  · exact .inr (e ▸ (hle y hy).2)
  by_cases e' : y = b
  · exact .inl (e' ▸ (hle z hz).2)
  have key : ∀ (x : P) (hx : x ∈ Icc a b), x ≠ a → x ≠ b →
      x ∈ support (pullReverse (N := N) (r := r) f hf hab hlt p).weight ∪
        support (pullReverse (N := N) (r := r) f hf hab hlt q).weight →
      (f ⟨x, hx⟩).1 ∈ support p.weight ∪ support q.weight := fun x hx ha hb h => by
    simpa only [mem_union, mem_support, weight_pullReverse f hf hab hlt _ ⟨x, hx⟩ ha hb] using h
  have hzI : z ∈ Icc a b := ⟨(hle z hz).1.le, (hle z hz).2⟩
  have hyI : y ∈ Icc a b := ⟨(hle y hy).1.le, (hle y hy).2⟩
  exact (IsChain.total h (key y hyI (hle y hy).1.ne' e' hy) (key z hzI (hle z hz).1.ne' e hz)).imp
    (hf ⟨y, hyI⟩ ⟨z, hzI⟩).1 (hf ⟨z, hzI⟩ ⟨y, hyI⟩).1

theorem norm_vec_pullReverse (hr : Monotone r) (hlt : a < b) (hN : ∀ z, r z ≤ N)
    (hN' : ∀ z, r' z ≤ N') (hrank : ∀ x : Icc a b, r' (f x) + r x = r' a' + r b)
    (p q : OrthoschemeCone N' r' a' b') :
    ‖vec (pullReverse (N := N) (r := r) f hf hab hlt p) -
        vec (pullReverse (N := N) (r := r) f hf hab hlt q)‖ =
      ‖vec p - vec q‖ := by
  classical
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [sq_norm_vec_sub_eq_sum_Icc hN, sq_norm_vec_sub_eq_sum_Icc hN']
  set E : Icc a b → ℝ := fun x => p.weight (f x) - q.weight (f x)
  set B : Icc a b := ⟨b, hab, le_rfl⟩ with hB
  set S := ∑ x, E x
  set m : Icc a b → Icc a b → ℝ := fun x y => ((min (r x) (r y) - r a : ℕ) : ℝ)
  set ρ : Icc a b → ℝ := fun x => (r x : ℝ) - r a
  have hS : (∑ z, p.weight z) - ∑ z, q.weight z = S := by
    rw [sum_eq_sum_Icc fun _ => Icc_of_weight_ne_zero,
      sum_eq_sum_Icc fun _ => Icc_of_weight_ne_zero, ← Finset.sum_sub_distrib, ← f.sum_comp]
  set D : Icc a b → ℝ := fun x => E x - if x = B then S else 0
  have hD : ∀ x y : Icc a b, ((pullReverse (N := N) (r := r) f hf hab hlt p).weight x -
      (pullReverse (N := N) (r := r) f hf hab hlt q).weight x) * m x y = D x * m x y := fun x y =>
    by
    by_cases ha : x.1 = a
    · have : m x y = 0 := by
        simp only [m, ha]
        exact Nat.cast_eq_zero.2 (by omega)
      rw [this, mul_zero, mul_zero]
    by_cases hb : x.1 = b
    · have hxB : x = B := Subtype.ext hb
      have h0 : E x = 0 := by
        have e : (f x : P') = a' := by rw [hxB, hB, map_right_of_le_iff_ge f hf hab]
        have : ∀ o : OrthoschemeCone N' r' a' b', o.weight (f x) = 0 := fun o =>
          not_not.1 fun h => (o.mem _ h).1.ne e.symm
        simp only [E, this, sub_zero]
      simp only [D, if_pos hxB, h0, ← hS]
      rw [hb, weight_pullReverse_top, weight_pullReverse_top]
      ring
    · simp only [D, if_neg fun h : x = B => hb (congrArg Subtype.val h), sub_zero, E,
        weight_pullReverse f hf hab hlt _ x ha hb]
  have hm : ∀ x y, m x y = m y x := fun x y => by simp only [m, min_comm]
  have hmB : ∀ y, m B y = ρ y := fun y => by
    have h₁ := hr y.2.1
    simp only [m, ρ, B, min_eq_right (hr y.2.2), Nat.cast_sub h₁]
  have hm' : ∀ x y, ((min (r' (f x)) (r' (f y)) - r' a' : ℕ) : ℝ) =
      ρ B - ρ x - ρ y + m x y := fun x y => by
    have h₁ := hr x.2.1
    have h₂ := hr y.2.1
    have h₃ := hr x.2.2
    have h₄ := hr y.2.2
    have := hrank x
    have := hrank y
    simp only [ρ, m, B]
    rcases le_total (r x.1) (r y.1) with h | h
    · rw [min_eq_left h, Nat.cast_sub h₁, min_eq_right (by omega : r' (f y) ≤ r' (f x)),
        show r' (f y).1 - r' a' = r b - r y.1 by omega, Nat.cast_sub h₄]
      ring
    · rw [min_eq_right h, Nat.cast_sub h₂, min_eq_left (by omega : r' (f x) ≤ r' (f y)),
        show r' (f x).1 - r' a' = r b - r x.1 by omega, Nat.cast_sub h₃]
      ring
  calc _ = ∑ x, ∑ y, D x * D y * m x y := Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => by
          rw [mul_assoc, mul_assoc]
          have h₁ := hD x y
          have h₂ := hD y x
          rw [hm y x] at h₂
          linear_combination ((pullReverse (N := N) (r := r) f hf hab hlt p).weight y -
            (pullReverse (N := N) (r := r) f hf hab hlt q).weight y) * h₁ + D x * h₂
    _ = ∑ x, ∑ y, E x * E y * (ρ B - ρ x - ρ y + m x y) := by
        simp only [D, S]
        exact sum_sub_ite_mul_eq hm hmB
    _ = ∑ x, ∑ y, (p.weight (f x) - q.weight (f x)) * (p.weight (f y) - q.weight (f y)) *
          ((min (r' (f x)) (r' (f y)) - r' a' : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hm' x y]
    _ = _ := by
      rw [← f.sum_comp (fun x' : Icc a' b' => ∑ y : Icc a' b', (p.weight x' - q.weight x') *
        (p.weight y - q.weight y) * ((min (r' x') (r' y) - r' a' : ℕ) : ℝ))]
      exact Finset.sum_congr rfl fun x _ => f.sum_comp (fun y : Icc a' b' =>
        (p.weight (f x) - q.weight (f x)) * (p.weight y - q.weight y) *
          ((min (r' (f x)) (r' y) - r' a' : ℕ) : ℝ))

theorem pullReverse_pullReverse (hlt : a < b) (hlt' : a' < b')
    (hf' : ∀ x y, f.symm x ≤ f.symm y ↔ y ≤ x) (p : OrthoschemeCone N r a b) :
    pullReverse (N := N) (r := r) f hf hab hlt
      (pullReverse (N := N') (r := r') f.symm hf' hlt'.le hlt' p) = p := by
  classical
  set q := pullReverse (N := N') (r := r') f.symm hf' hlt'.le hlt' p
  set A : Icc a b := ⟨a, le_rfl, hab⟩
  set B : Icc a b := ⟨b, hab, le_rfl⟩
  have hAB : A ≠ B := fun e => hlt.ne (congrArg Subtype.val e)
  have hfA : (f A : P') = b' := map_left_of_le_iff_ge f hf hab
  have hfB : (f B : P') = a' := map_right_of_le_iff_ge f hf hab
  have hint : ∀ x, x ≠ A → x ≠ B → q.weight (f x) = p.weight x := fun x ha hb => by
    rw [weight_pullReverse f.symm hf' hlt'.le hlt' p (f x), f.symm_apply_apply]
    · exact fun e => hb (f.injective (Subtype.ext (e.trans hfB.symm)))
    · exact fun e => ha (f.injective (Subtype.ext (e.trans hfA.symm)))
  have hsum : ∑ z, q.weight z = -p.weight b := by
    have e : ∀ x : Icc a b, q.weight (f x) = p.weight x -
        (if x = A then ∑ z, p.weight z else 0) - (if x = B then p.weight b else 0) := fun x => by
      rcases eq_or_ne x A with rfl | ha
      · rw [hfA, weight_pullReverse_top, if_pos rfl, if_neg hAB,
          not_not.1 fun h => (p.mem a h).1.false]
        ring
      rcases eq_or_ne x B with rfl | hb
      · rw [hfB, not_not.1 fun h => (q.mem a' h).1.false, if_neg ha, if_pos rfl]
        ring
      · rw [hint x ha hb, if_neg ha, if_neg hb, sub_zero, sub_zero]
    rw [sum_eq_sum_Icc fun _ => Icc_of_weight_ne_zero, ← f.sum_comp]
    simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← sum_eq_sum_Icc fun _ => Icc_of_weight_ne_zero]
    ring
  ext x
  rcases eq_or_ne x b with rfl | hb
  · rw [weight_pullReverse_top, hsum, neg_neg]
  · by_cases h : x ∈ Icc a b ∧ x ≠ a
    · rw [show x = (⟨x, h.1⟩ : Icc a b).1 from rfl,
        weight_pullReverse f hf hab hlt q ⟨x, h.1⟩ h.2 hb,
        hint ⟨x, h.1⟩ (fun e => h.2 (congrArg Subtype.val e))
          fun e => hb (congrArg Subtype.val e)]
    · have h0 : ∀ o : OrthoschemeCone N r a b, o.weight x = 0 := fun o => not_not.1 fun h' =>
        h ⟨Icc_of_weight_ne_zero h', (o.mem x h').1.ne'⟩
      rw [h0, h0]

end Reverse

/-- **An order anti-isomorphism of intervals reversing rank differences is an isometry of
cones.** -/
theorem nonempty_isometryEquiv_of_le_iff_ge (hr : Monotone r) (hr' : Monotone r')
    (hN : ∀ z, r z ≤ N) (hN' : ∀ z, r' z ≤ N') (hlt : a < b)
    (f : Icc a b ≃ Icc a' b') (hf : ∀ x y, f x ≤ f y ↔ y ≤ x)
    (hrank : ∀ x : Icc a b, r' (f x) + r x = r' a' + r b) :
    Nonempty (OrthoschemeCone N r a b ≃ᵢ OrthoschemeCone N' r' a' b') := by
  have hf' : ∀ x y, f.symm x ≤ f.symm y ↔ y ≤ x := fun x y => by
    rw [← hf, f.apply_symm_apply, f.apply_symm_apply]
  have ha := map_left_of_le_iff_ge f hf hlt.le
  have hb := map_right_of_le_iff_ge f hf hlt.le
  have hlt' : a' < b' := by
    refine ha.symm.trans_gt ?_
    refine hb.symm.trans_lt ?_
    exact lt_of_le_of_ne ((hf ⟨b, hlt.le, le_rfl⟩ ⟨a, le_rfl, hlt.le⟩).2 hlt.le) fun e =>
      hlt.ne' (congrArg Subtype.val (f.injective (Subtype.ext e)))
  have hra := hrank ⟨a, le_rfl, hlt.le⟩
  rw [ha] at hra
  refine nonempty_isometryEquiv_of_inverse (pullReverse f.symm hf' hlt'.le hlt')
    (pullReverse f hf hlt.le hlt)
    (fun p => pullReverse_pullReverse f hf hlt.le hlt hlt' hf' p)
    (fun p => pullReverse_pullReverse f.symm hf' hlt'.le hlt' hlt hf p)
    (fun _ _ => joined_pullReverse _ _ _ _)
    (norm_vec_pullReverse f.symm hf' hlt'.le hr' hlt' hN' hN fun y => ?_)
    (fun _ _ => joined_pullReverse _ _ _ _)
    (norm_vec_pullReverse f hf hlt.le hr hlt hN hN' hrank)
  have := hrank (f.symm y)
  rw [f.apply_symm_apply] at this
  simp only at hra
  omega

end Geometry.OrthoschemeCone
