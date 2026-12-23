/-
Every configuration is link-homotopic to a monotone one.
-/
import Canon.Lemmas.LinkHomotopy.Extension
import Canon.Lemmas.LinkHomotopy.Monoid
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Monotone configurations

A configuration is monotone when the height of every strand equals its parameter.  A monotone
configuration stacked with its reflection is link-homotopic to the straight one.  By induction on
the number of strands and the extension lemma, every configuration over points of the open disc is
link-homotopic to a monotone one; so all are invertible up to link homotopy.

## Main definitions and results

* `LinkHomotopy.Config.IsMonotone`, `LinkHomotopy.Config.ofPlanar`,
  `LinkHomotopy.Config.restrict`.
* `LinkHomotopy.Config.exists_isMonotone_homotopic`: every configuration is link-homotopic to a
  monotone one.
* `LinkHomotopy.Config.stack_reflect_homotopic_straight`: the reflection is an inverse.
-/

open Set Function
open scoped unitInterval

noncomputable section

namespace LinkHomotopy

namespace Config

variable {n m : ℕ} {p : Fin n → ℂ}

/-- The height of every strand equals its parameter. -/
def IsMonotone (c : Config p) : Prop :=
  ∀ i t, (c.path i t).2 = t

/-- The monotone configuration with given horizontal parts. -/
def ofPlanar (x : Fin n → C(I, ℂ)) (h0 : ∀ i, x i 0 = p i) (h1 : ∀ i, x i 1 = p i)
    (hm : ∀ i t, x i t ∈ Metric.closedBall (0 : ℂ) 1) (hne : ∀ i j, i ≠ j → ∀ t, x i t ≠ x j t) :
    Config p where
  path i :=
    { toFun := fun t => (x i t, (t : ℝ))
      continuous_toFun := by fun_prop
      source' := by simp [h0]
      target' := by simp [h1] }
  mem i t := ⟨hm i t, t.2⟩
  height_mem _ _ h0 h1 := coe_mem_Ioo h0 h1
  path_ne i j hij s t e := by
    obtain rfl : s = t := Subtype.ext (congrArg Prod.snd e :)
    exact hne i j hij s (congrArg Prod.fst e)

/-- Different strands of a monotone configuration lie over different points at equal times. -/
theorem IsMonotone.fst_ne {c : Config p} (hc : c.IsMonotone) {i j : Fin n} (hij : i ≠ j) (t : I) :
    (c.path i t).1 ≠ (c.path j t).1 := fun e =>
  c.path_ne i j hij t t (Prod.ext e (by rw [hc, hc]))

/-- The reflection of a monotone configuration is monotone. -/
theorem IsMonotone.reflect {c : Config p} (hc : c.IsMonotone) : c.reflect.IsMonotone := fun i t =>
  show 1 - (c.path i (unitInterval.symm t)).2 = t by rw [hc, unitInterval.coe_symm_eq]; ring

/-- A stack of monotone configurations is monotone. -/
theorem IsMonotone.stack {c d : Config p} (hc : c.IsMonotone) (hd : d.IsMonotone) :
    (c.stack d).IsMonotone := by
  intro i t
  rcases le_or_gt (t : ℝ) (1 / 2) with h | h
  · rw [stack_path_of_le c d i h (s := ⟨2 * t, by linarith [t.2.1], by linarith⟩) rfl]
    simp [lower, hc i]
  · rw [stack_path_of_lt c d i h (s := ⟨2 * t - 1, by linarith, by linarith [t.2.2]⟩) rfl]
    simp [upper, hd i]
    ring

/-- The tent map of the interval, from `0` up to `1` and back. -/
def tent (t : I) : I :=
  ⟨min (2 * t) (2 - 2 * t), le_min (by linarith [t.2.1]) (by linarith [t.2.2]), by
    rcases le_total (t : ℝ) (1 / 2) with h | h
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)⟩

/-- A monotone configuration stacked with its reflection is link-homotopic to the straight one:
retrace the strands less and less far. -/
theorem IsMonotone.stack_reflect {c : Config p} (hc : c.IsMonotone)
    (hp : ∀ i, p i ∈ Metric.closedBall (0 : ℂ) 1) (hinj : Injective p) :
    (c.stack c.reflect).Homotopic (straight p hp hinj) := by
  let C : I → Config p := fun u =>
    ofPlanar (fun i => ⟨fun t => (c.path i (unitInterval.symm u * tent t)).1, by
        unfold tent; fun_prop⟩)
      (fun i => by simp [tent]) (fun i => by simp [tent])
      (fun i t => (c.mem i _).1) (fun i j hij t => hc.fst_ne hij _)
  have h0 : C 0 = c.stack c.reflect := by
    ext1 i t
    show ((c.path i (unitInterval.symm 0 * tent t)).1, (t : ℝ)) = _
    rw [unitInterval.symm_zero, one_mul]
    refine Prod.ext ?_ (IsMonotone.stack hc hc.reflect i t).symm
    rcases le_or_gt (t : ℝ) (1 / 2) with h | h
    · rw [stack_path_of_le c _ i h (s := tent t) (min_eq_left (by linarith))]
      rfl
    · rw [stack_path_of_lt c _ i h (s := ⟨2 * t - 1, by linarith, by linarith [t.2.2]⟩) rfl]
      show (c.path i (tent t)).1 = (c.path i (unitInterval.symm _)).1
      congr 2
      apply Subtype.ext
      show min (2 * (t : ℝ)) (2 - 2 * t) = 1 - (2 * t - 1)
      rw [min_eq_right (by linarith)]
      ring
  have h1 : C 1 = straight p hp hinj := by
    ext1 i t
    show ((c.path i (unitInterval.symm 1 * tent t)).1, (t : ℝ)) = (p i, (t : ℝ))
    simp
  rw [← h0, ← h1]
  refine homotopic_of_family C fun i => ?_
  show Continuous fun z : I × I =>
    ((c.path i (unitInterval.symm z.1 * tent z.2)).1, (z.2 : ℝ))
  unfold tent
  fun_prop

/-! ### Deleting strands -/

/-- The configuration of the strands picked out by an injection. -/
def restrict (c : Config p) (f : Fin m → Fin n) (hf : Injective f) :
    Config (fun i => p (f i)) where
  path i := c.path (f i)
  mem _ := c.mem _
  height_mem _ := c.height_mem _
  path_ne _ _ hij := c.path_ne _ _ (hf.ne hij)

/-- Deleting strands respects link homotopy. -/
theorem Homotopic.restrict {c c' : Config p} (h : c.Homotopic c') (f : Fin m → Fin n)
    (hf : Injective f) : (c.restrict f hf).Homotopic (c'.restrict f hf) := by
  obtain ⟨C, hC, rfl, rfl⟩ := h.exists_family
  exact homotopic_of_family (fun t => (C t).restrict f hf) fun i => hC (f i)

/-! ### A strand beside a monotone configuration -/

/-- A direction from `a` whose line misses finitely many other points. -/
theorem exists_direction {ι : Type*} [Finite ι] (a : ℂ) (x : ι → ℂ) :
    ∃ v : ℂ, v ≠ 0 ∧ ∀ i, x i ≠ a → ∀ s : ℝ, a + s • v ≠ x i := by
  obtain ⟨r, -, hr⟩ := (infinite_univ (α := ℝ)).exists_notMem_finset
    (Set.Finite.toFinset (Set.finite_range fun i => (x i - a).im / (x i - a).re))
  rw [Set.Finite.mem_toFinset] at hr
  refine ⟨1 + r * Complex.I, fun e => by simpa using congrArg Complex.re e, fun i hi s e => ?_⟩
  have hre : (x i - a).re = s := by simp [← e]
  have him : (x i - a).im = s * r := by simp [← e]
  have hs : s ≠ 0 := fun h => hi (by simp [← e, h])
  exact hr ⟨i, by simp only [hre, him]; field_simp⟩

/-- A monotone configuration of all strands but the `k`-th is link-homotopic to the sublink of a
monotone configuration of all strands. -/
theorem exists_isMonotone_restrict {p : Fin (n + 1) → ℂ} (hp : ∀ i, p i ∈ Metric.ball (0 : ℂ) 1)
    (hinj : Injective p) (k : Fin (n + 1)) {β : Config fun j => p (k.succAbove j)}
    (hβ : β.IsMonotone) :
    ∃ c : Config p, c.IsMonotone ∧
      (c.restrict k.succAbove Fin.succAbove_right_injective).Homotopic β := by
  -- pull the strands off the wall of the cylinder
  let g : I → I → ℝ := fun u t => 1 - u * (t * (1 - t))
  have hg : ∀ u t : I, 0 < g u t ∧ g u t ≤ 1 := fun u t => by
    have h1 : 0 ≤ (t : ℝ) * (1 - t) := mul_nonneg t.2.1 (by linarith [t.2.2])
    have h2 : (t : ℝ) * (1 - t) < 1 := by nlinarith [sq_nonneg ((t : ℝ) - 1 / 2)]
    constructor <;> simp only [g] <;> nlinarith [u.2.1, u.2.2]
  let y : I → Fin n → C(I, ℂ) := fun u j =>
    ⟨fun t => g u t • (β.path j t).1, by fun_prop⟩
  have hy0 : ∀ u j, y u j 0 = p (k.succAbove j) := fun u j => by simp [y, g]
  have hy1 : ∀ u j, y u j 1 = p (k.succAbove j) := fun u j => by simp [y, g]
  have hym : ∀ u j t, y u j t ∈ Metric.closedBall (0 : ℂ) 1 := fun u j t => by
    have := mem_closedBall_zero_iff.1 (β.mem j t).1
    rw [mem_closedBall_zero_iff]
    show ‖g u t • (β.path j t).1‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hg u t).1]
    nlinarith [(hg u t).2, (hg u t).1]
  have hyne : ∀ u i j, i ≠ j → ∀ t, y u i t ≠ y u j t := fun u i j hij t e =>
    hβ.fst_ne hij t (smul_right_injective ℂ (hg u t).1.ne' e)
  have hyin : ∀ j t, y 1 j t ∈ Metric.ball (0 : ℂ) 1 := fun j t => by
    rcases eq_or_ne t 0 with rfl | h0
    · rw [hy0]; exact hp _
    rcases eq_or_ne t 1 with rfl | h1
    · rw [hy1]; exact hp _
    obtain ⟨a, b⟩ := coe_mem_Ioo h0 h1
    have := mem_closedBall_zero_iff.1 (β.mem j t).1
    have hlt : g 1 t < 1 := by simp only [g, Icc.coe_one, one_mul]; nlinarith
    rw [mem_ball_zero_iff]
    show ‖g 1 t • (β.path j t).1‖ < 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hg 1 t).1]
    nlinarith [(hg 1 t).1]
  obtain ⟨R, hR, hRsub⟩ := exists_pos_lt_subset_ball zero_lt_one
    (((Set.finite_singleton (p k)).isCompact.union
      (isCompact_iUnion fun j => isCompact_range (y 1 j).continuous)).isClosed)
    (union_subset (singleton_subset_iff.2 (hp k))
      (iUnion_subset fun j => by rintro _ ⟨t, rfl⟩; exact hyin j t))
  -- a resting place outside all of them, reached along a segment missing the other end points
  obtain ⟨v, hv, hline⟩ := exists_direction (p k) fun j => p (k.succAbove j)
  obtain ⟨s, hs, hnorm⟩ : ∃ s ∈ Icc (0 : ℝ) (2 / ‖v‖), ‖p k + s • v‖ = (R + 1) / 2 := by
    refine intermediate_value_Icc (by positivity) (by fun_prop) ⟨?_, ?_⟩
    · have := mem_ball_zero_iff.1 (hRsub (Or.inl rfl))
      simp only [zero_smul, add_zero]
      linarith [hR.2]
    · have h2 : ‖(2 / ‖v‖) • v‖ = 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        field_simp
      have := norm_sub_le (p k + (2 / ‖v‖) • v) (p k)
      rw [add_sub_cancel_left, h2] at this
      linarith [mem_ball_zero_iff.1 (hp k), hR.2]
  let seg : Set ℂ := (fun l : ℝ => p k + (l * s) • v) '' Icc 0 1
  have hU : IsOpen {t : I | ∀ j, y 1 j t ∉ seg} := by
    rw [show {t : I | ∀ j, y 1 j t ∉ seg} = ⋂ j, (y 1 j) ⁻¹' segᶜ by ext; simp]
    exact isOpen_iInter_of_finite fun j =>
      (isCompact_Icc.image (by fun_prop)).isClosed.isOpen_compl.preimage (y 1 j).continuous
  have hends : ∀ t : I, t = 0 ∨ t = 1 → t ∈ {t : I | ∀ j, y 1 j t ∉ seg} := by
    rintro t ht j ⟨l, -, hl⟩
    refine hline j (fun e => ?_) (l * s) (by rcases ht with rfl | rfl <;> simpa [hy0, hy1] using hl)
    exact Fin.succAbove_ne k j (hinj e)
  obtain ⟨ε₀, hε₀, hb0⟩ := Metric.isOpen_iff.1 hU 0 (hends 0 (Or.inl rfl))
  obtain ⟨ε₁, hε₁, hb1⟩ := Metric.isOpen_iff.1 hU 1 (hends 1 (Or.inr rfl))
  set ε := min ε₀ ε₁ with hεdef
  have hε : 0 < ε := lt_min hε₀ hε₁
  let l : I → ℝ := fun t => min 1 (min (t : ℝ) (1 - t) / ε)
  have hl : ∀ t, l t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_min zero_le_one (div_nonneg (le_min t.2.1 (by linarith [t.2.2])) hε.le), min_le_left _ _⟩
  let z : C(I, ℂ) := ⟨fun t => p k + (l t * s) • v, by fun_prop⟩
  have hznorm : ∀ t, ‖z t‖ < 1 := fun t => by
    have h1 : p k + s • v ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.2 (by linarith [hR.2])
    have := (convex_ball (0 : ℂ) 1).add_smul_mem (hp k) h1 (hl t)
    rwa [mem_ball_zero_iff, smul_smul] at this
  have hzne : ∀ j t, y 1 j t ≠ z t := by
    intro j t e
    rcases lt_or_ge (min (t : ℝ) (1 - t)) ε with h | h
    · refine (?_ : ∀ j, y 1 j t ∉ seg) j ⟨l t, hl t, e.symm⟩
      rcases min_lt_iff.1 h with h | h
      · exact hb0 (show dist t 0 < ε₀ by
          rw [Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, sub_zero, abs_of_nonneg t.2.1]
          exact h.trans_le (min_le_left _ _))
      · exact hb1 (show dist t 1 < ε₁ by
          rw [Subtype.dist_eq, Real.dist_eq, Icc.coe_one, abs_sub_comm,
            abs_of_nonneg (by linarith [t.2.2])]
          exact h.trans_le (min_le_right _ _))
    · have h1 : l t = 1 := min_eq_left ((one_le_div hε).2 h)
      have h2 := mem_ball_zero_iff.1 (hRsub (Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩)))
      rw [e] at h2
      simp only [z, ContinuousMap.coe_mk, h1, one_mul, hnorm] at h2
      linarith [hR.2]
  let x : Fin (n + 1) → C(I, ℂ) := k.insertNth z (y 1)
  have hxk : x k = z := Fin.insertNth_apply_same ..
  have hxj : ∀ j, x (k.succAbove j) = y 1 j := fun j => Fin.insertNth_apply_succAbove ..
  refine ⟨ofPlanar x ?_ ?_ ?_ ?_, fun _ _ => rfl, ?_⟩
  · refine Fin.forall_iff_succAbove k |>.2 ⟨?_, fun j => by rw [hxj, hy0]⟩
    simp [hxk, z, l]
  · refine Fin.forall_iff_succAbove k |>.2 ⟨?_, fun j => by rw [hxj, hy1]⟩
    simp [hxk, z, l]
  · refine Fin.forall_iff_succAbove k |>.2 ⟨fun t => ?_, fun j t => by rw [hxj]; exact hym 1 j t⟩
    rw [hxk]
    exact mem_closedBall_zero_iff.2 (hznorm t).le
  · refine Fin.forall_iff_succAbove k |>.2
      ⟨Fin.forall_iff_succAbove k |>.2 ⟨fun h => absurd rfl h, fun j _ t => ?_⟩,
        fun i => Fin.forall_iff_succAbove k |>.2 ⟨fun _ t => ?_, fun j hij t => ?_⟩⟩
    · rw [hxk, hxj]; exact (hzne j t).symm
    · rw [hxk, hxj]; exact hzne i t
    · rw [hxj, hxj]; exact hyne 1 i j (fun e => hij (congrArg _ e)) t
  let C : I → Config fun j => p (k.succAbove j) := fun u =>
    ofPlanar (y (unitInterval.symm u)) (hy0 _) (hy1 _) (hym _) (hyne _)
  convert homotopic_of_family C fun i => ?_ using 1
  · ext1 j t
    show (x (k.succAbove j) t, (t : ℝ)) = (y (unitInterval.symm 0) j t, (t : ℝ))
    rw [hxj, unitInterval.symm_zero]
  · ext1 j t
    show β.path j t = (y (unitInterval.symm 1) j t, (t : ℝ))
    refine Prod.ext ?_ (hβ j t)
    simp [y, g]
  · show Continuous fun w : I × I =>
      (g (unitInterval.symm w.1) w.2 • (β.path i w.2).1, (w.2 : ℝ))
    fun_prop

/-! ### Every configuration is link-homotopic to a monotone one -/

/-- Every configuration over points of the open disc is link-homotopic to a monotone one. -/
theorem exists_isMonotone_homotopic :
    ∀ {n : ℕ} {p : Fin n → ℂ}, (∀ i, p i ∈ Metric.ball (0 : ℂ) 1) → Injective p →
      ∀ c : Config p, ∃ b : Config p, b.IsMonotone ∧ c.Homotopic b
  | 0, _, _, _, c => ⟨c, fun i => i.elim0, Homotopic.refl c⟩
  | n + 1, p, hp, hinj, c => by
    let k := Fin.last n
    have hf : Injective k.succAbove := Fin.succAbove_right_injective
    have hinj' : Injective fun j => p (k.succAbove j) := hinj.comp hf
    have hpc : ∀ i, p i ∈ Metric.closedBall (0 : ℂ) 1 := fun i =>
      Metric.ball_subset_closedBall (hp i)
    obtain ⟨β, hβ, hcβ⟩ := exists_isMonotone_homotopic (fun j => hp (k.succAbove j)) hinj'
      (c.restrict k.succAbove hf)
    obtain ⟨b, hb, hbβ⟩ := exists_isMonotone_restrict hp hinj k hβ
    -- the sublink of `N` is link-homotopic to the straight one
    set N := c.stack b.reflect with hN
    have hNres : (N.restrict k.succAbove hf).Homotopic
        (straight (fun j => p (k.succAbove j)) (fun j => hpc _) hinj') := by
      have e1 : N.restrict k.succAbove hf =
          (c.restrict k.succAbove hf).stack (b.restrict k.succAbove hf).reflect := rfl
      rw [e1]
      exact ((hcβ.trans hbβ.symm).stack (Homotopic.refl _)).trans
        ((show (b.restrict k.succAbove hf).IsMonotone from fun i t => hb _ t).stack_reflect _ hinj')
    obtain ⟨C, hC, hC0, hC1⟩ := hNres.exists_family
    let H : Fin (n + 1) → C(I × I, ℂ × ℝ) :=
      k.insertNth (ContinuousMap.const _ 0) fun j => ⟨fun z => (C z.1).path j z.2, hC j⟩
    have hHj : ∀ j t s, H (k.succAbove j) (t, s) = (C t).path j s := fun j t s => by simp [H]
    have hH : OtherHomotopy N k H := by
      constructor
      · intro j hj s
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
        rw [hHj, hC0]
        rfl
      · intro j hj t
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
        rw [hHj, Path.source]
      · intro j hj t
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
        rw [hHj, Path.target]
      · intro j hj z
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
        rw [show z = (z.1, z.2) from rfl, hHj]
        exact (C _).mem j _
      · intro j hj t s h0 h1
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
        rw [hHj]
        exact (C t).height_mem j s h0 h1
      · intro i j hi hj hij t s s'
        obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hi
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
        rw [hHj, hHj]
        exact (C t).path_ne i j (fun e => hij (congrArg _ e)) s s'
    obtain ⟨N', hNN', hN'⟩ := hH.exists_extension hp fun j hj s => by
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
      rw [hHj, hC1]
      rfl
    -- the last strand of `N'` avoids the vertical lines, so its height may be straightened
    have havoid : ∀ j, j ≠ k → ∀ t, (N'.path k t).1 ≠ p j := fun j hj t e =>
      N'.path_ne k j (Ne.symm hj) t ⟨(N'.path k t).2, (N'.mem k t).2⟩
        (by rw [hN' j hj]; exact Prod.ext e rfl)
    let x : Fin (n + 1) → C(I, ℂ) := fun j =>
      if j = k then ⟨fun t => (N'.path k t).1, by fun_prop⟩ else ContinuousMap.const _ (p j)
    have hx : ∀ j t, (N'.path j t).1 = x j t := fun j t => by
      rcases eq_or_ne j k with rfl | hj
      · simp [x]
      · simp [x, hj, hN' j hj]
    let M : Config p := ofPlanar x (fun j => by rw [← hx, Path.source])
      (fun j => by rw [← hx, Path.target]) (fun j t => by rw [← hx]; exact (N'.mem j t).1)
      fun i j hij t => by
        rcases eq_or_ne i k with hi | hi
        · rw [hi] at hij ⊢
          rw [← hx k, ← hx j, hN' j hij.symm]
          exact havoid j hij.symm t
        rcases eq_or_ne j k with hj | hj
        · rw [hj] at hij ⊢
          rw [← hx k, ← hx i, hN' i hij]
          exact (havoid i hij t).symm
        · simpa [x, hi, hj] using hinj.ne hij
    have hN'M : N'.Homotopic M := by
      refine homotopic_update (i := k) (Path.HomotopicIn.of_segment fun t w hw => ?_) fun j hj => ?_
      · obtain ⟨a, a', ha, ha', haa, rfl⟩ := hw
        have e1 : (a • N'.path k t + a' • M.path k t).1 = (N'.path k t).1 := by
          show a • (N'.path k t).1 + a' • x k t = _
          rw [← hx, ← add_smul, haa, one_smul]
        refine ⟨⟨e1 ▸ (N'.mem k t).1, ?_⟩, ?_⟩
        · exact convex_Icc (0 : ℝ) 1 (N'.mem k t).2 (M.mem k t).2 ha ha' haa
        · rintro h
          obtain ⟨j, hj, t', e⟩ := mem_others.1 h
          rw [hN' j hj] at e
          exact havoid j hj t (e1.symm.trans (congrArg Prod.fst e).symm)
      · refine Path.ext (funext fun t => Prod.ext (hx j t).symm ?_)
        rw [hN' j hj]
        rfl
    refine ⟨M.stack b, IsMonotone.stack (c := M) (fun _ _ => rfl) hb, ?_⟩
    have hbb : (b.reflect.stack b).Homotopic (straight p hpc hinj) := by
      simpa [reflect_reflect] using hb.reflect.stack_reflect hpc hinj
    exact (stack_straight c hpc hinj).symm.trans <|
      ((Homotopic.refl c).stack hbb.symm).trans <|
      (stack_assoc c b.reflect b).symm.trans <|
      (hNN'.trans hN'M).stack (Homotopic.refl b)

/-- The reflection of a configuration over points of the open disc is an inverse up to link
homotopy. -/
theorem stack_reflect_homotopic_straight (hp : ∀ i, p i ∈ Metric.ball (0 : ℂ) 1)
    (hinj : Injective p) (c : Config p) :
    (c.stack c.reflect).Homotopic
      (straight p (fun i => Metric.ball_subset_closedBall (hp i)) hinj) := by
  obtain ⟨b, hb, h⟩ := exists_isMonotone_homotopic hp hinj c
  exact (h.stack h.reflect).trans (hb.stack_reflect _ hinj)

end Config

end LinkHomotopy
