/-
Motions of the domains of discs near a row.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.RowGluing

/-!
# Motions of discs near a row

A disc near a row of discs has two vector fields on its domain for each puncture of the discs of the
row: they move the place of the puncture and dilate about it, and they are cut off in the coordinate
of the disc of the row.  At the punctures where discs hang these fields move all that hangs there.

## Main definitions

* `KnotContact.rowPairs`: the order of these fields.
* `KnotContact.FramedTarget.rowProblem`: the linearised equation with these fields as unknowns.
* `KnotContact.IsPlacedRow`: the punctures are near those of the discs of the row.

## Main results

* `KnotContact.IsNearRow.eventually_isPlacedRow`
* `KnotContact.IsNearRow.eventually_rowMotion_eq`: what the equations of the discs of the row read
  of the motions.

Role: lemma.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact

open Compactness Gluing

variable {ν : Type*} {m K : ℕ} {L : Set Phase} {R : ℝ} {V : Cylinders ν}
  {W : Fin (m + 1) → RowDisc ν} {T : Target} {s : Fin K → Σ i, Fin (W i).arity} {F : FramedTarget}
  {x : ℕ → Fin K → ℝ} {u : ℕ → ℂ → Phase} {μ y t : ℕ → Fin (m + 1) → ℝ} {w : ℕ → Fin m → ℝ}
  {b : ℕ → ∀ i, Fin (W i).arity → ℝ} {α : ν → ℝ} {ρ : ℝ}

section Places

variable (hu : IsNearRow T L R V W s F x u μ y t w b)

include hu

/-- The next disc is seen at the last puncture. -/
theorem IsNearRow.tendsto_castSucc {j : Fin m} {a : Fin (W j.castSucc).arity}
    (ha : (a : ℕ) + 1 = (W j.castSucc).arity) {z : ℕ → ℂ} {ζ : ℂ}
    (hz : Tendsto (fun n => (z n - y n j.succ) / t n j.succ) atTop (𝓝 ζ)) :
    Tendsto (fun n => (z n - y n j.castSucc) / t n j.castSucc) atTop
      (𝓝 ((W j.castSucc).disc.point a)) := by
  have h1 := (Complex.continuous_ofReal.tendsto _).comp
    ((hu.tendsto_radius j).1.mul (hu.tendsto_radius j).2)
  have h2 := ((Complex.continuous_ofReal.tendsto _).comp (hu.tendsto_point j.castSucc a)).add
    (h1.mul hz)
  rw [mul_zero, Complex.ofReal_zero, zero_mul, add_zero] at h2
  refine h2.congr fun n => ?_
  have h3 := Complex.ofReal_ne_zero.2 (hu.scale_pos n j.succ).ne'
  have h4 := Complex.ofReal_ne_zero.2 (hu.scale_pos n j.castSucc).ne'
  have h5 := Complex.ofReal_ne_zero.2 (hu.radius_pos n j).ne'
  simp only [Function.comp_apply, hu.eq_centre n j a ha]
  push_cast
  field_simp
  ring

variable (hpos : ∀ i : Fin m, 0 < (W i.castSucc).arity)

include hpos

/-- All later discs are seen at the last puncture. -/
theorem IsNearRow.tendsto_of_lt {i : Fin (m + 1)} {j : Fin m} (hij : j.castSucc < i)
    {a : Fin (W j.castSucc).arity} (ha : (a : ℕ) + 1 = (W j.castSucc).arity) {z : ℕ → ℂ} {ζ : ℂ}
    (hz : Tendsto (fun n => (z n - y n i) / t n i) atTop (𝓝 ζ)) :
    Tendsto (fun n => (z n - y n j.castSucc) / t n j.castSucc) atTop
      (𝓝 ((W j.castSucc).disc.point a)) := by
  induction i using Fin.induction generalizing ζ with
  | zero => exact (Fin.not_lt_zero _ hij).elim
  | succ i ih =>
    obtain rfl | h1 := eq_or_ne j i
    · exact hu.tendsto_castSucc ha hz
    · exact ih ((Fin.castSucc_lt_succ_iff.1 hij).lt_of_ne h1)
        (hu.tendsto_castSucc (a := ⟨_, Nat.sub_one_lt (hpos i).ne'⟩)
          (Nat.sub_add_cancel (hpos i)) hz)

/-- Later discs are smaller. -/
theorem IsNearRow.tendsto_scale_div {i j : Fin (m + 1)} (hij : i < j) :
    Tendsto (fun n => t n j / t n i) atTop (𝓝 0) := by
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (hij.trans_le (Fin.le_last j)).ne
  have h1 (c : ℝ) := hu.tendsto_of_lt hpos hij (a := ⟨_, Nat.sub_one_lt (hpos i).ne'⟩)
    (Nat.sub_add_cancel (hpos i)) (z := fun n => y n j + t n j * c) (ζ := c)
    (tendsto_const_nhds.congr fun n => by
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _
        (Complex.ofReal_ne_zero.2 (hu.scale_pos n j).ne')])
  have h2 := Complex.continuous_re.continuousAt.tendsto.comp ((h1 1).sub (h1 0))
  rw [sub_self, Complex.zero_re] at h2
  refine h2.congr fun n => ?_
  rw [Function.comp_apply, ← sub_div, ← Complex.ofReal_re (t n j / t n i.castSucc)]
  push_cast
  congr 1
  ring

/-- Other points of a disc are far away from the later discs. -/
theorem IsNearRow.tendsto_norm_atTop {i : Fin m} {j : Fin (m + 1)} (hij : i.castSucc < j)
    {z : ℕ → ℂ} {ζ : ℂ}
    (hz : Tendsto (fun n => (z n - y n i.castSucc) / t n i.castSucc) atTop (𝓝 ζ))
    (hζ : ∀ a : Fin (W i.castSucc).arity, (a : ℕ) + 1 = (W i.castSucc).arity →
      ζ ≠ (W i.castSucc).disc.point a) :
    Tendsto (fun n => ‖(z n - y n j) / t n j‖) atTop atTop := by
  have h1 := hu.tendsto_of_lt hpos hij (a := ⟨_, Nat.sub_one_lt (hpos i).ne'⟩)
    (Nat.sub_add_cancel (hpos i)) (z := fun n => y n j) (ζ := 0) (by simp)
  have h2 : Tendsto (fun n => t n j / t n i.castSucc) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hu.tendsto_scale_div hpos hij,
      .of_forall fun n => div_pos (hu.scale_pos n _) (hu.scale_pos n _)⟩
  refine ((hz.sub h1).norm.pos_mul_atTop (norm_pos_iff.2 (sub_ne_zero.2
    (hζ _ (Nat.sub_add_cancel (hpos i))))) h2.inv_tendsto_nhdsGT_zero).congr fun n => ?_
  have h3 := hu.scale_pos n j
  have h4 := hu.scale_pos n i.castSucc
  rw [Pi.inv_apply, inv_div, ← Complex.norm_of_nonneg (div_pos h4 h3).le, ← norm_mul]
  congr 1
  have h5 := Complex.ofReal_ne_zero.2 h3.ne'
  have h6 := Complex.ofReal_ne_zero.2 h4.ne'
  push_cast
  field_simp
  ring

end Places

/-- The punctures `x` of a disc near a row are near those of its discs, in the coordinates
`(z - y i) / t i`: the puncture `l` is the only one near the puncture `s l` of a disc of the row. -/
structure IsPlacedRow (W : Fin (m + 1) → RowDisc ν) (s : Fin K → Σ i, Fin (W i).arity) (ρ : ℝ)
    (y t : Fin (m + 1) → ℝ) (b : ∀ i, Fin (W i).arity → ℝ) (x : Fin K → ℝ) : Prop where
  pos : ∀ i, 0 < t i
  eq_puncture : ∀ l, b (s l).1 (s l).2 = x l
  near_or_far : ∀ l i a, |(x l - y i) / t i - (W i).disc.point a| < ρ ∨
    2 * ρ < |(x l - y i) / t i - (W i).disc.point a|
  near : ∀ l, |(x l - y (s l).1) / t (s l).1 - (W (s l).1).disc.point (s l).2| < ρ
  far : ∀ l l', l' ≠ l →
    2 * ρ < |(x l' - y (s l).1) / t (s l).1 - (W (s l).1).disc.point (s l).2|

/-- The punctures of discs that converge to a row are near those of its discs. -/
theorem IsNearRow.eventually_isPlacedRow (hu : IsNearRow T L R V W s F x u μ y t w b)
    (hpos : ∀ i : Fin m, 0 < (W i.castSucc).arity) (hs : Function.Injective s)
    (hs' : range s = {x | x.1 = Fin.last m ∨ (x.2 : ℕ) + 1 < (W x.1).arity}) (hρ : 0 < ρ)
    (hρW : ∀ i a a', a ≠ a' → 4 * ρ < |(W i).disc.point a - (W i).disc.point a'|) :
    ∀ᶠ n in atTop, IsPlacedRow W s ρ (y n) (t n) (b n) (x n) := by
  have habs (n l i a) : |(x n l - y n i) / t n i - (W i).disc.point a| =
      ‖((x n l : ℂ) - y n i) / t n i - (W i).disc.point a‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    rfl
  have hne {i} {a a' : Fin (W i).arity} (h : a ≠ a') :
      ((W i).disc.point a : ℂ) ≠ (W i).disc.point a' := fun h1 => by
    have h2 := hρW i a a' h
    rw [Complex.ofReal_injective h1, sub_self, abs_zero] at h2
    linarith
  have hself (l) : Tendsto (fun n => ((x n l : ℂ) - y n (s l).1) / t n (s l).1) atTop
      (𝓝 ((W (s l).1).disc.point (s l).2)) :=
    ((Complex.continuous_ofReal.tendsto _).comp
      (hu.tendsto_point (s l).1 (s l).2)).congr fun n => by
      rw [Function.comp_apply, hu.eq_puncture]
      push_cast
      rfl
  -- every puncture is near one of a level or far away
  have key (l i) : (∃ a, Tendsto (fun n => ((x n l : ℂ) - y n i) / t n i) atTop
      (𝓝 ((W i).disc.point a)) ∧ ∀ l', s l' = ⟨i, a⟩ → l' = l) ∨
      Tendsto (fun n => ‖((x n l : ℂ) - y n i) / t n i‖) atTop atTop := by
    have hl : s l ∈ range s := ⟨l, rfl⟩
    rw [hs'] at hl
    rcases lt_trichotomy (s l).1 i with h1 | h1 | h1
    · obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.2 (h1.trans_le (Fin.le_last i)).ne
      have h2 := hself l
      have h3 := hl.resolve_left (h1.trans_le (Fin.le_last i)).ne
      generalize s l = z at h1 h2 h3 hj
      obtain ⟨k, a⟩ := z
      obtain rfl : j.castSucc = k := hj
      exact .inr (hu.tendsto_norm_atTop hpos h1 h2 fun a' ha' => hne fun h4 => by
        rw [h4] at h3
        exact h3.ne ha')
    · refine .inl ⟨h1 ▸ (s l).2, ?_, fun l' hl' => hs ?_⟩
      · subst h1
        exact hself l
      · subst h1
        exact hl'
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (h1.trans_le (Fin.le_last _)).ne
      refine .inl ⟨⟨_, Nat.sub_one_lt (hpos j).ne'⟩,
        hu.tendsto_of_lt hpos h1 (Nat.sub_add_cancel (hpos j)) (hself l), fun l' hl' => ?_⟩
      have h2 : s l' ∈ range s := ⟨l', rfl⟩
      rw [hs', hl'] at h2
      exact (h2.resolve_left (h1.trans_le (Fin.le_last _)).ne).ne
        (Nat.sub_add_cancel (hpos j)) |>.elim
  have hnear {z : ℕ → ℂ} {ζ : ℂ} (h1 : Tendsto z atTop (𝓝 ζ)) : ∀ᶠ n in atTop, ‖z n - ζ‖ < ρ := by
    have h2 := (h1.sub_const ζ).norm
    rw [sub_self, norm_zero] at h2
    exact h2.eventually_lt_const hρ
  have hfar {z : ℕ → ℂ} {i} {a a' : Fin (W i).arity}
      (h1 : Tendsto z atTop (𝓝 ((W i).disc.point a))) (h : a ≠ a') :
      ∀ᶠ n in atTop, 2 * ρ < ‖z n - (W i).disc.point a'‖ := by
    refine (h1.sub_const _).norm.eventually_const_lt ?_
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith [hρW i a a' h]
  have hfar' {z : ℕ → ℂ} (ζ : ℂ) (h1 : Tendsto (fun n => ‖z n‖) atTop atTop) :
      ∀ᶠ n in atTop, 2 * ρ < ‖z n - ζ‖ := by
    filter_upwards [h1.eventually_gt_atTop (2 * ρ + ‖ζ‖)] with n hn
    linarith [norm_sub_norm_le (z n) ζ]
  have h1 (l i a) : ∀ᶠ n in atTop, |(x n l - y n i) / t n i - (W i).disc.point a| < ρ ∨
      2 * ρ < |(x n l - y n i) / t n i - (W i).disc.point a| := by
    simp only [habs]
    obtain ⟨a', h2, -⟩ | h2 := key l i
    · by_cases h3 : a' = a
      · exact (hnear (h3 ▸ h2)).mono fun n => .inl
      · exact (hfar h2 h3).mono fun n => .inr
    · exact (hfar' _ h2).mono fun n => .inr
  have h2 (l l') (hl : l' ≠ l) : ∀ᶠ n in atTop, 2 * ρ <
      |(x n l' - y n (s l).1) / t n (s l).1 - (W (s l).1).disc.point (s l).2| := by
    simp only [habs]
    obtain ⟨a', h2, h3⟩ | h2 := key l' (s l).1
    · exact hfar h2 fun h4 => hl (h3 l (by rw [h4])).symm
    · exact hfar' _ h2
  filter_upwards [eventually_all.2 fun l => eventually_all.2 fun i => eventually_all.2 (h1 l i),
    eventually_all.2 fun l => hnear (hself l), eventually_all.2 fun l => eventually_all.2 fun l' =>
      eventually_imp_distrib_left.2 (h2 l l')] with n h3 h4 h5
  exact ⟨hu.scale_pos n, hu.eq_puncture n, h3, fun l => (habs n l _ _).trans_lt (h4 l), h5⟩

/-- At points off the punctures of a disc of the row, in its coordinate, only the motions at the
last punctures of earlier discs do not vanish. -/
theorem IsNearRow.eventually_rowMotion_eq (hu : IsNearRow T L R V W s F x u μ y t w b)
    (hpos : ∀ i : Fin m, 0 < (W i.castSucc).arity) (hρ : 0 < ρ)
    (hρW : ∀ i a a', a ≠ a' → 4 * ρ < |(W i).disc.point a - (W i).disc.point a'|)
    {X : Fin (m + 1) → Finset ℂ} (hX : ∀ i, ∀ z ∈ X i, ∀ a, 2 * ρ < ‖z - (W i).disc.point a‖)
    (F : FramedTarget) (α : ν → ℝ) :
    ∀ᶠ n in atTop, ∀ (x : Fin K → ℝ) (u : ℂ → Phase) (ε : Fin 2) (i), ∀ ζ ∈ X i,
      let z := y n i + t n i * ζ
      let Θ a := F.rowMotion W α ρ (y n) (t n) (b n) x u a ε z
      (∀ a : Σ i, Fin (W i).arity, (a.1 < i → (a.2 : ℕ) + 1 < (W a.1).arity) → Θ a = 0) ∧
        ∀ (j : Fin m) (a : Fin (W j.castSucc).arity), j.castSucc < i →
          (a : ℕ) + 1 = (W j.castSucc).arity → Θ ⟨j.castSucc, a⟩ = F.motionField x u (fun z =>
            if ε = 0 then (α ((W j.castSucc).ends a))⁻¹ • (z - y n j.succ) else 1) z := by
  have hne {i} {a a' : Fin (W i).arity} (h : a ≠ a') :
      ((W i).disc.point a : ℂ) ≠ (W i).disc.point a' := fun h1 => by
    have h2 := hρW i a a' h
    rw [Complex.ofReal_injective h1, sub_self, abs_zero] at h2
    linarith
  have hself (i) (ζ : ℂ) : Tendsto (fun n => ((y n i + t n i * ζ : ℂ) - y n i) / t n i) atTop
      (𝓝 ζ) := tendsto_const_nhds.congr fun n => by
    rw [add_sub_cancel_left,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (hu.scale_pos n i).ne')]
  have h1 (i) (ζ) (hζ : ζ ∈ X i) (a : Σ i, Fin (W i).arity)
      (ha : a.1 < i → (a.2 : ℕ) + 1 < (W a.1).arity) : ∀ᶠ n in atTop,
        2 * ρ < ‖((y n i + t n i * ζ : ℂ) - y n a.1) / t n a.1 - (W a.1).disc.point a.2‖ := by
    obtain ⟨k, a⟩ := a
    rcases lt_trichotomy k i with h1 | h1 | h1
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (h1.trans_le (Fin.le_last i)).ne
      have h2 := hu.tendsto_of_lt hpos h1 (a := ⟨_, Nat.sub_one_lt (hpos j).ne'⟩)
        (Nat.sub_add_cancel (hpos j)) (hself i ζ)
      refine (h2.sub_const _).norm.eventually_const_lt ?_
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have h3 := hρW j.castSucc ⟨_, Nat.sub_one_lt (hpos j).ne'⟩ a fun h3 => (ha h1).ne
        (h3 ▸ Nat.sub_add_cancel (hpos j))
      linarith
    · subst h1
      exact ((hself k ζ).sub_const _).norm.eventually_const_lt (hX k ζ hζ a)
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (h1.trans_le (Fin.le_last _)).ne
      have h2 := hu.tendsto_norm_atTop hpos h1 (hself j.castSucc ζ) fun a' _ h3 => by
        have h4 := hX _ ζ hζ a'
        rw [h3, sub_self, norm_zero] at h4
        linarith
      filter_upwards [h2.eventually_gt_atTop (2 * ρ + ‖((W k).disc.point a : ℂ)‖)] with n hn
      linarith [norm_sub_norm_le (((y n j.castSucc + t n j.castSucc * ζ : ℂ) - y n k) / t n k)
        ((W k).disc.point a)]
  have h2 (i) (ζ : ℂ) (j : Fin m) (a : Fin (W j.castSucc).arity) (hj : j.castSucc < i)
      (ha : (a : ℕ) + 1 = (W j.castSucc).arity) : ∀ᶠ n in atTop,
        ‖((y n i + t n i * ζ : ℂ) - y n j.castSucc) / t n j.castSucc -
          (W j.castSucc).disc.point a‖ < ρ := by
    have h3 := ((hu.tendsto_of_lt hpos hj ha (hself i ζ)).sub_const
      ((W j.castSucc).disc.point a : ℂ)).norm
    rw [sub_self, norm_zero] at h3
    exact h3.eventually_lt_const hρ
  filter_upwards [eventually_all.2 fun i => (eventually_all_finset _).2 fun ζ hζ =>
      eventually_all.2 fun a => eventually_imp_distrib_left.2 (h1 i ζ hζ a),
    eventually_all.2 fun i => (eventually_all_finset (X i)).2 fun ζ _ => eventually_all.2 fun j =>
      eventually_all.2 fun a => eventually_imp_distrib_left.2 fun hj =>
        eventually_imp_distrib_left.2 (h2 i ζ j a hj)] with n h3 h4 x u ε i ζ hζ
  refine ⟨fun a ha => ?_, fun j a hj ha => ?_⟩
  · change F.cutMotion x u _ _ _ _ _ _ _ _ = 0
    rw [FramedTarget.cutMotion, FramedTarget.motionField, FramedTarget.field,
      bump_eq_zero hρ (h3 i ζ hζ a ha).le, zero_smul, map_zero, map_zero, ite_self]
  · change F.cutMotion x u _ _ _ _ _ _ _ _ = _
    rw [FramedTarget.cutMotion, FramedTarget.motionField, FramedTarget.field,
      bump_eq_one hρ (h4 i ζ hζ j a hj ha).le, one_smul, hu.eq_centre n j a ha]
    rfl

section Pairs

variable {k : Fin (m + 1) → ℕ}

/-- The order of the pairs of unknowns: first those of the first disc, and so on. -/
def rowPairs (k : Fin (m + 1) → ℕ) : (Σ i, Fin (k i)) × Fin 2 ≃ Fin (∑ i, k i * 2) :=
  (Equiv.sigmaProdDistrib _ _).trans
    ((Equiv.sigmaCongrRight fun _ => finProdFinEquiv).trans finSigmaFinEquiv)

/-- The unknowns of a pair follow each other. -/
theorem rowPairs_pair (a : Σ i, Fin (k i)) :
    Even (rowPairs k (a, 0) : ℕ) ∧ (rowPairs k (a, 1) : ℕ) = rowPairs k (a, 0) + 1 := by
  have h (ε : Fin 2) : (rowPairs k (a, ε) : ℕ) =
      ∑ i : Fin a.1, k (Fin.castLE a.1.2.le i) * 2 + (ε + 2 * a.2) := finSigmaFinEquiv_apply _
  rw [h, h, ← Finset.sum_mul, Fin.val_zero, Fin.val_one, zero_add, add_comm 1, ← add_assoc]
  exact ⟨by simp [Nat.even_add], rfl⟩

/-- The discs of a row have the punctures of a disc near it, and those where discs hang. -/
def rowPunctures {s : Fin K → Σ i, Fin (k i)} (hs : Function.Injective s)
    (hs' : range s = {x | x.1 = Fin.last m ∨ (x.2 : ℕ) + 1 < k x.1})
    (hpos : ∀ i : Fin m, 0 < k i.castSucc) : Fin K ⊕ Fin m ≃ Σ i, Fin (k i) :=
  Equiv.ofBijective
    (Sum.elim s fun i => ⟨i.castSucc, ⟨_, Nat.sub_one_lt (hpos i).ne'⟩⟩) <| by
    have h1 (i : Fin m) : (⟨i.castSucc, ⟨_, Nat.sub_one_lt (hpos i).ne'⟩⟩ : Σ i, Fin (k i)) ∉
        range s := by
      rw [hs']
      rintro (h1 | h1)
      · exact i.castSucc_lt_last.ne h1
      · exact h1.ne (Nat.sub_add_cancel (hpos i))
    refine ⟨?_, fun a => ?_⟩
    · rintro (l | i) (l' | i') h
      · exact congrArg _ (hs h)
      · exact (h1 i' ⟨l, h⟩).elim
      · exact (h1 i ⟨l', h.symm⟩).elim
      · exact congrArg _ (Fin.castSucc_injective _ (congrArg Sigma.fst h))
    · by_cases ha : a ∈ range s
      · obtain ⟨l, rfl⟩ := ha
        exact ⟨.inl l, rfl⟩
      · obtain ⟨i, a⟩ := a
        rw [hs'] at ha
        obtain ⟨h2, h3⟩ := not_or.1 ha
        obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 h2
        refine ⟨.inr i, congrArg _ (Fin.ext ?_)⟩
        have h4 : ¬ (a : ℕ) + 1 < k i.castSucc := h3
        have := a.2
        change k i.castSucc - 1 = a
        lia

/-- The linearised equation of a disc with two unknowns `Θ a 0` and `Θ a 1` for each puncture `a`
of the discs of a row. -/
def FramedTarget.rowProblem (F : FramedTarget) (x : Fin K → ℝ) (u : ℂ → Phase) (r : Vec)
    (Θ : (Σ i, Fin (k i)) → Fin 2 → ℂ → Vec) : DiscProblem :=
  { F.problem x u r with
    unknowns := ∑ i, k i * 2
    image := fun a => dbarOperator x (F.potential u)
      (Θ ((rowPairs k).symm a).1 ((rowPairs k).symm a).2) }

theorem FramedTarget.image_rowPairs (F : FramedTarget) (x : Fin K → ℝ) (u : ℂ → Phase) (r : Vec)
    (Θ : (Σ i, Fin (k i)) → Fin 2 → ℂ → Vec) (a) (ε : Fin 2) :
    (F.rowProblem x u r Θ).image (rowPairs k (a, ε)) = dbarOperator x (F.potential u) (Θ a ε) := by
  have h := (rowPairs k).symm_apply_apply (a, ε)
  exact congrArg (fun b : (Σ i, Fin (k i)) × Fin 2 => dbarOperator x (F.potential u) (Θ b.1 b.2)) h

end Pairs

section Motions

variable {L : Set Phase} {F : FramedTarget} {x : Fin K → ℝ} {u top : ℂ → Phase}
  {ends : Fin K → ℂ → Phase} {r : Vec} {y t : Fin (m + 1) → ℝ} {b : ∀ i, Fin (W i).arity → ℝ}

/-- The right-hand sides of the motions vanish near the punctures and far out. -/
theorem IsPlacedRow.dbarOperator_rowMotion (h : IsPlacedRow W s ρ y t b x)
    (hu : IsDisc L F.acs x u top ends) (hF : F.IsComplex) (hρ : 0 < ρ) (a) (ε : Fin 2) :
    let f := dbarOperator x (F.potential u) (F.rowMotion W α ρ y t b x u a ε)
    f ∈ discTargets x ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z : ℂ, (1 ≤ δ * ‖z‖ ∨ ∃ l, ‖z - x l‖ ≤ δ) →
      f z = 0 :=
  hu.dbarOperator_cutMotion hF (h.pos a.1) hρ (fun l => h.near_or_far l a.1 a.2) _

/-- The linearised equation with these motions as unknowns has an index. -/
theorem IsPlacedRow.exists_hasIndex (h : IsPlacedRow W s ρ y t b x)
    (hu : IsDisc L F.acs x u top ends) (hF : F.IsComplex) (hρ : 0 < ρ) {N : ℤ}
    (hP : (F.problem x u r).HasIndex N) :
    ∃ N', (F.rowProblem x u r (F.rowMotion W α ρ y t b x u)).HasIndex N' := by
  obtain ⟨hrad, -, Φ, T, d, hΦ, hT, -⟩ := hP
  exact ⟨_, hrad, fun a => (h.dbarOperator_rowMotion hu hF hρ _ _).1, Φ, T, d, { hΦ with }, hT, rfl⟩

/-- With these unknowns the linearised equation has the same ends. -/
theorem IsPlacedRow.hasEnds (h : IsPlacedRow W s ρ y t b x)
    (hu : IsDisc L F.acs x u top ends) (hF : F.IsComplex) (hρ : 0 < ρ) {C₀ : EndOperator}
    {C : Fin K → EndOperator} (hP : (F.problem x u r).HasEnds C₀ C) :
    (F.rowProblem x u r (F.rowMotion W α ρ y t b x u)).HasEnds C₀ C := by
  obtain ⟨δ, hδ, h0⟩ := ((eventually_all.2 fun a => eventually_all.2 fun ε =>
    (h.dbarOperator_rowMotion (α := α) hu hF hρ a ε).2).and self_mem_nhdsWithin).exists
  exact ⟨hP.contDiffOn_frame, hP.totallyReal, hP.top, hP.hasEnd, δ, h0, fun a z hz => hδ _ _ z hz⟩

variable (h : IsPlacedRow W s ρ y t b x) (hu : IsDisc L F.acs x u top ends) (hF : F.IsComplex)
  (hρ : 0 < ρ) (hL : F.SpansVelocities L) (hL' : IsLagrangianCone L)
  (hκ : ∀ l, α ((W (s l).1).ends (s l).2) ≠ 0 ∧ IsExpDecaying (-1) fun w =>
    F.field x u (fun z => fderivWithin ℝ u upperHalf z (z - x l)) (x l + Complex.exp w) -
      α ((W (s l).1).ends (s l).2) • F.radialField x u (x l + Complex.exp w))

include h hu hF hρ hL hL' hκ

/-- Up to admitted sections the motions at the punctures are the variations there. -/
theorem IsPlacedRow.rowMotion_sub_mem (l : Fin K) (ε : Fin 2) :
    F.rowMotion W α ρ y t b x u (s l) ε - F.endVariation x u (finProdFinEquiv (l, ε)) ∈
      (F.problem x u r).sections := by
  have h1 := (hu.cutMotion_sub_mem (ε := ε) (r := r) (y := 0) hF hκ
    (fun _ h0 => hL.fderivWithin_mem hu h0) (fun s h0 => hL.radial_mem hL' (hu.boundary s h0))
    (h.pos (s l).1) hρ fun l' => h.near_or_far l' (s l).1 (s l).2).2 l (h.near l) (h.far l)
  rwa [← h.eq_puncture l] at h1

/-- Up to admitted sections the motions are combinations of the variations at the punctures. -/
theorem IsPlacedRow.exists_rowMotion_sub_mem (a) (ε : Fin 2) : ∃ c : Fin (K * 2) → ℝ,
    F.rowMotion W α ρ y t b x u a ε - ∑ l, c l • F.endVariation x u l ∈
      (F.problem x u r).sections :=
  (hu.cutMotion_sub_mem hF hκ (fun _ h0 => hL.fderivWithin_mem hu h0)
    (fun s h0 => hL.radial_mem hL' (hu.boundary s h0)) (h.pos a.1) hρ
      fun l => h.near_or_far l a.1 a.2).1 _

end Motions

end KnotContact

end
