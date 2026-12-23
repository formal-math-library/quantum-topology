/-
Functions with bounded differences near a singular set.
-/
import Canon.Lemmas.InstantonFloer.OrthogonalPart

/-!
# Rough and small functions

Near the branch points of a double cover the lift of a smooth field of endomorphisms is bounded, but
its entries may depend on the direction of the root.  Let `ρ` be the length of the root.

* `IsRough l ρ f`: the function `f` is bounded, and its differences are bounded by the distance
  divided by `ρ`.
* `IsSmall l ρ f`: the function `f` is bounded by `ρ` and Lipschitz.
* `IsBlockwise l ρ M`: the entries of the field `M` of matrices are rough, and those between the
  first two and the last two indices are small.

These classes are closed under sums and products, so that they pass on to the self-dual part.
-/

open Filter Asymptotics Topology

namespace SingularInstanton

variable {X : Type*} [NormedAddCommGroup X] {l : Filter X} {ρ f g : X → ℝ}

/-- The function `f` is bounded along the filter `l`, and its differences, times the size `ρ`, are
bounded by the distance: like a function that depends on the direction of a vector of length `ρ`. -/
structure IsRough (l : Filter X) (ρ f : X → ℝ) : Prop where
  isBigO : f =O[l] fun _ => (1 : ℝ)
  isBigO_sub : (fun p : X × X => ρ p.1 * (f p.1 - f p.2)) =O[l ×ˢ l] fun p => ‖p.1 - p.2‖

/-- The function `f` is bounded by the size `ρ` along the filter `l`, and it is Lipschitz there. -/
structure IsSmall (l : Filter X) (ρ f : X → ℝ) : Prop where
  isBigO : f =O[l] ρ
  isBigO_sub : (fun p : X × X => f p.1 - f p.2) =O[l ×ˢ l] fun p => ‖p.1 - p.2‖

/-- A function that is bounded and Lipschitz. -/
theorem IsRough.of_sub (hρ : ρ =O[l] fun _ => (1 : ℝ)) (hf : f =O[l] fun _ => (1 : ℝ))
    (h : (fun p : X × X => f p.1 - f p.2) =O[l ×ˢ l] fun p => ‖p.1 - p.2‖) : IsRough l ρ f :=
  ⟨hf, by simpa using (hρ.comp_tendsto tendsto_fst).mul h⟩

/-- Small functions are rough. -/
theorem IsSmall.isRough (h : IsSmall l ρ f) (hρ : ρ =O[l] fun _ => (1 : ℝ)) : IsRough l ρ f :=
  .of_sub hρ (h.isBigO.trans hρ) h.isBigO_sub

/-- The differences of a rough function, times the size at the second point. -/
theorem IsRough.isBigO_sub' (h : IsRough l ρ f) :
    (fun p : X × X => ρ p.2 * (f p.1 - f p.2)) =O[l ×ˢ l] fun p => ‖p.1 - p.2‖ := by
  have h1 := h.isBigO_sub.comp_tendsto tendsto_prod_swap
  refine h1.neg_left.congr (fun p => ?_) fun p => norm_sub_rev _ _
  simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
  ring

theorem IsRough.add (hf : IsRough l ρ f) (hg : IsRough l ρ g) : IsRough l ρ fun x => f x + g x :=
  ⟨hf.isBigO.add hg.isBigO, (hf.isBigO_sub.add hg.isBigO_sub).congr_left fun p => by ring⟩

theorem IsRough.neg (hf : IsRough l ρ f) : IsRough l ρ fun x => -f x :=
  ⟨hf.isBigO.neg_left, hf.isBigO_sub.neg_left.congr_left fun p => by ring⟩

theorem IsRough.sub (hf : IsRough l ρ f) (hg : IsRough l ρ g) : IsRough l ρ fun x => f x - g x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem IsRough.mul (hf : IsRough l ρ f) (hg : IsRough l ρ g) : IsRough l ρ fun x => f x * g x := by
  refine ⟨by simpa using hf.isBigO.mul hg.isBigO, ?_⟩
  have h1 := hf.isBigO_sub.mul (hg.isBigO.comp_tendsto (tendsto_fst (g := l)))
  have h2 := (hf.isBigO.comp_tendsto (tendsto_snd (f := l))).mul hg.isBigO_sub
  simp only [Function.comp_def, mul_one, one_mul] at h1 h2
  exact (h1.add h2).congr_left fun p => by ring

/-- The inverse of a rough function that stays away from zero. -/
theorem IsRough.inv (hf : IsRough l ρ f) {c : ℝ} (hc : 0 < c) (h : ∀ᶠ x in l, c ≤ |f x|) :
    IsRough l ρ fun x => (f x)⁻¹ := by
  have h1 : (fun x => (f x)⁻¹) =O[l] fun _ => (1 : ℝ) := by
    refine .of_bound c⁻¹ (h.mono fun x hx => ?_)
    rw [norm_inv, norm_one, mul_one]
    exact inv_anti₀ hc hx
  refine ⟨h1, ?_⟩
  have h2 := (hf.isBigO_sub.mul (h1.comp_tendsto (tendsto_fst (g := l)))).mul
    (h1.comp_tendsto (tendsto_snd (f := l)))
  simp only [Function.comp_def, mul_one] at h2
  refine h2.neg_left.congr' ?_ (.refl _ _)
  filter_upwards [(h.mono fun x hx => abs_pos.1 (hc.trans_le hx)).prod_mk
    (h.mono fun x hx => abs_pos.1 (hc.trans_le hx))] with p hp
  have := hp.1
  have := hp.2
  field_simp
  ring

theorem IsSmall.add (hf : IsSmall l ρ f) (hg : IsSmall l ρ g) : IsSmall l ρ fun x => f x + g x :=
  ⟨hf.isBigO.add hg.isBigO, (hf.isBigO_sub.add hg.isBigO_sub).congr_left fun p => by ring⟩

theorem IsSmall.neg (hf : IsSmall l ρ f) : IsSmall l ρ fun x => -f x :=
  ⟨hf.isBigO.neg_left, hf.isBigO_sub.neg_left.congr_left fun p => by ring⟩

theorem IsSmall.sub (hf : IsSmall l ρ f) (hg : IsSmall l ρ g) : IsSmall l ρ fun x => f x - g x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- The product of a rough and a small function is small. -/
theorem IsRough.mul_isSmall (hf : IsRough l ρ f) (hg : IsSmall l ρ g) :
    IsSmall l ρ fun x => f x * g x := by
  refine ⟨by simpa using hf.isBigO.mul hg.isBigO, ?_⟩
  have h1 := (hf.isBigO.comp_tendsto (tendsto_fst (g := l))).mul hg.isBigO_sub
  have h2 : (fun p : X × X => (f p.1 - f p.2) * g p.2) =O[l ×ˢ l] fun p => ‖p.1 - p.2‖ := by
    refine IsBigO.trans ?_ hf.isBigO_sub'
    exact ((isBigO_refl (fun p : X × X => f p.1 - f p.2) (l ×ˢ l)).mul
      (hg.isBigO.comp_tendsto (tendsto_snd (f := l)))).congr_right fun p => mul_comm _ _
  simp only [Function.comp_def, one_mul] at h1
  exact (h1.add h2).congr_left fun p => by ring

theorem IsSmall.mul_isRough (hf : IsSmall l ρ f) (hg : IsRough l ρ g) :
    IsSmall l ρ fun x => f x * g x := by
  simpa only [mul_comm] using hg.mul_isSmall hf

theorem IsSmall.congr (hf : IsSmall l ρ f) (h : f =ᶠ[l] g) : IsSmall l ρ g :=
  ⟨hf.isBigO.congr' h (.refl _ _), hf.isBigO_sub.congr' ((h.prod_mk h).mono fun p hp => by
    simp only [hp.1, hp.2]) (.refl _ _)⟩

theorem IsRough.congr (hf : IsRough l ρ f) (h : f =ᶠ[l] g) : IsRough l ρ g :=
  ⟨hf.isBigO.congr' h (.refl _ _), hf.isBigO_sub.congr' ((h.prod_mk h).mono fun p hp => by
    simp only [hp.1, hp.2]) (.refl _ _)⟩

theorem isRough_const (hρ : ρ =O[l] fun _ => (1 : ℝ)) (c : ℝ) : IsRough l ρ fun _ => c :=
  .of_sub hρ (isBigO_const_const _ one_ne_zero _) (by simpa using isBigO_zero _ _)

theorem IsRough.sum {ι : Type*} (s : Finset ι) {F : ι → X → ℝ} (hρ : ρ =O[l] fun _ => (1 : ℝ))
    (h : ∀ i ∈ s, IsRough l ρ (F i)) : IsRough l ρ fun x => ∑ i ∈ s, F i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using isRough_const hρ 0
  | cons i s hi ih =>
    simp only [Finset.sum_cons]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem IsSmall.sum {ι : Type*} (s : Finset ι) {F : ι → X → ℝ}
    (h : ∀ i ∈ s, IsSmall l ρ (F i)) : IsSmall l ρ fun x => ∑ i ∈ s, F i x := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simpa using isBigO_zero _ _, by simpa using isBigO_zero _ _⟩
  | cons i s hi ih =>
    simp only [Finset.sum_cons]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

/-- The quotient of a small function by the size. -/
theorem IsSmall.div (hf : IsSmall l ρ f) (h0 : ∀ᶠ x in l, ρ x ≠ 0)
    (hρ : (fun p : X × X => ρ p.1 - ρ p.2) =O[l ×ˢ l] fun p => ‖p.1 - p.2‖) :
    IsRough l ρ fun x => f x / ρ x := by
  have h1 : (fun x => f x / ρ x) =O[l] fun _ => (1 : ℝ) := by
    refine (hf.isBigO.mul (isBigO_refl (fun x => (ρ x)⁻¹) l)).congr' (.of_eq ?_) ?_
    · exact funext fun x => (div_eq_mul_inv _ _).symm
    · exact h0.mono fun x hx => mul_inv_cancel₀ hx
  refine ⟨h1, ?_⟩
  have h2 := (h1.comp_tendsto (tendsto_snd (f := l))).mul hρ
  simp only [Function.comp_def, one_mul] at h2
  refine (hf.isBigO_sub.sub h2).congr' ?_ (.refl _ _)
  filter_upwards [h0.prod_mk h0] with p hp
  have := hp.1
  have := hp.2
  field_simp
  ring

/-- Functions which change their sign under an involution that moves the points by the size. -/
theorem IsSmall.of_odd (h : (fun p : X × X => f p.1 - f p.2) =O[l ×ˢ l] fun p => ‖p.1 - p.2‖)
    {τ : X → X} (hτ : Tendsto τ l l) (h1 : ∀ᶠ q in l, f (τ q) = -f q)
    (h2 : (fun q => ‖q - τ q‖) =O[l] ρ) : IsSmall l ρ f := by
  refine ⟨?_, h⟩
  have h3 := (h.comp_tendsto (tendsto_id.prodMk hτ)).trans h2
  refine (h3.const_mul_left (1 / 2)).congr' (h1.mono fun q hq => ?_) (.refl _ _)
  simp [hq]
  ring

/-! ### Matrices -/

/-- The entries of the field `M` of matrices are rough, and those that mix the first two indices
with the last two are small. -/
def IsBlockwise (l : Filter X) (ρ : X → ℝ) (M : X → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ i j, IsRough l ρ (fun x => M x i j) ∧ (i.val / 2 ≠ j.val / 2 → IsSmall l ρ fun x => M x i j)

namespace IsBlockwise

variable {M N : X → Matrix (Fin 4) (Fin 4) ℝ}

theorem mul (hM : IsBlockwise l ρ M) (hN : IsBlockwise l ρ N) (hρ : ρ =O[l] fun _ => (1 : ℝ)) :
    IsBlockwise l ρ fun x => M x * N x := by
  intro i j
  simp only [Matrix.mul_apply]
  refine ⟨.sum _ hρ fun k _ => (hM i k).1.mul (hN k j).1, fun h => .sum _ fun k _ => ?_⟩
  by_cases hk : i.val / 2 = k.val / 2
  · exact (hM i k).1.mul_isSmall ((hN k j).2 (hk ▸ h))
  · exact ((hM i k).2 hk).mul_isRough (hN k j).1

theorem transpose (hM : IsBlockwise l ρ M) : IsBlockwise l ρ fun x => (M x).transpose :=
  fun i j => ⟨(hM j i).1, fun h => (hM j i).2 h.symm⟩

theorem add (hM : IsBlockwise l ρ M) (hN : IsBlockwise l ρ N) :
    IsBlockwise l ρ fun x => M x + N x :=
  fun i j => ⟨(hM i j).1.add (hN i j).1, fun h => ((hM i j).2 h).add ((hN i j).2 h)⟩

theorem sub (hM : IsBlockwise l ρ M) (hN : IsBlockwise l ρ N) :
    IsBlockwise l ρ fun x => M x - N x :=
  fun i j => ⟨(hM i j).1.sub (hN i j).1, fun h => ((hM i j).2 h).sub ((hN i j).2 h)⟩

theorem smul (hM : IsBlockwise l ρ M) (hf : IsRough l ρ f) : IsBlockwise l ρ fun x => f x • M x :=
  fun i j => ⟨hf.mul (hM i j).1, fun h => hf.mul_isSmall ((hM i j).2 h)⟩

/-- The dual of a blockwise field. -/
theorem dualMatrix (hM : IsBlockwise l ρ M) (hρ : ρ =O[l] fun _ => (1 : ℝ)) :
    IsBlockwise l ρ fun x => dualMatrix (M x) := by
  have h (i j k m : Fin 4) (h : i.val / 2 ≠ j.val / 2 → k.val / 2 ≠ m.val / 2)
      (e : ∀ A, SingularInstanton.dualMatrix A i j = A k m) :
      IsRough l ρ (fun x => SingularInstanton.dualMatrix (M x) i j) ∧ (i.val / 2 ≠ j.val / 2 →
        IsSmall l ρ fun x => SingularInstanton.dualMatrix (M x) i j) := by
    simp only [e]
    exact ⟨(hM k m).1, fun h' => (hM k m).2 (h h')⟩
  intro i j
  fin_cases i <;> fin_cases j
  exacts [⟨isRough_const hρ 0, fun h => absurd rfl h⟩, h _ _ 2 3 (by decide) fun _ => rfl,
    h _ _ 3 1 (by decide) fun _ => rfl, h _ _ 1 2 (by decide) fun _ => rfl,
    h _ _ 3 2 (by decide) fun _ => rfl, ⟨isRough_const hρ 0, fun h => absurd rfl h⟩,
    h _ _ 0 3 (by decide) fun _ => rfl, h _ _ 2 0 (by decide) fun _ => rfl,
    h _ _ 1 3 (by decide) fun _ => rfl, h _ _ 3 0 (by decide) fun _ => rfl,
    ⟨isRough_const hρ 0, fun h => absurd rfl h⟩, h _ _ 0 1 (by decide) fun _ => rfl,
    h _ _ 2 1 (by decide) fun _ => rfl, h _ _ 0 2 (by decide) fun _ => rfl,
    h _ _ 1 0 (by decide) fun _ => rfl, ⟨isRough_const hρ 0, fun h => absurd rfl h⟩]

end IsBlockwise

variable [NormedSpace ℝ X] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : X}

/-- Smooth functions are Lipschitz. -/
theorem _root_.ContDiffAt.isBigO_sub {f : X → V} (hf : ContDiffAt ℝ 1 f x) (hl : l ≤ 𝓝 x) :
    (fun p : X × X => f p.1 - f p.2) =O[l ×ˢ l] fun p => ‖p.1 - p.2‖ :=
  ((hf.hasStrictFDerivAt one_ne_zero).isBigO_sub.mono
    ((prod_mono hl hl).trans_eq nhds_prod_eq.symm)).norm_right

/-- Smooth functions are rough. -/
theorem isRough_of_contDiffAt (hρ : ρ =O[l] fun _ => (1 : ℝ)) (hf : ContDiffAt ℝ 1 f x)
    (hl : l ≤ 𝓝 x) : IsRough l ρ f :=
  .of_sub hρ ((hf.continuousAt.tendsto.mono_left hl).isBigO_one ℝ) (hf.isBigO_sub hl)

end SingularInstanton
