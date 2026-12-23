/-
A family of bands of the plane between two given bands, with given ends.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Turning
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The middle of a family of bands

Two bands `e 0`, `e 1` of the plane are given along injective cores over `[a, b]`, together with a
family `c` of cores between them and, near `a` and near `b`, a family `G` of bands on these cores
which is immersed along them.  If no core of the family returns to its ends, there is a family of
bands on the cores `c` which extends `G`, runs from `e 0` to `e 1` and has a cross field without
zeros: the logarithm of the velocity on the edge of the square of parameters is interpolated, and
the cross field is the product of its exponential with a ratio in one half plane.

## Main results

* `FurtherTheory.ColouredRelUnique.exists_middle`.
-/

open Set Filter ContinuousLog
open scoped Topology ContDiff

noncomputable section

namespace FurtherTheory.ColouredRelUnique

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative along the fibres of a smooth map of a product is smooth. -/
theorem contDiffOn_derivWithin_fiber {f : E × ℝ → ℂ} {S : Set E} {J : Set ℝ}
    (hS : UniqueDiffOn ℝ S) (hJ : UniqueDiffOn ℝ J) (hf : ContDiffOn ℝ ∞ f (S ×ˢ J)) :
    ContDiffOn ℝ ∞ (fun p : E × ℝ => derivWithin (fun r => f (p.1, r)) J p.2) (S ×ˢ J) ∧
      ∀ x ∈ S, ∀ r ∈ J, HasDerivWithinAt (fun r => f (x, r))
        (derivWithin (fun r => f (x, r)) J r) J r := by
  have hder : ∀ p ∈ S ×ˢ J, HasDerivWithinAt (fun r => f (p.1, r))
      (fderivWithin ℝ f (S ×ˢ J) p (0, 1)) J p.2 := by
    rintro ⟨x, r⟩ hp
    have h1 : HasDerivWithinAt (fun r : ℝ => (x, r)) ((0 : E), (1 : ℝ)) J r :=
      (hasDerivWithinAt_const r J x).prodMk (hasDerivWithinAt_id r J)
    exact ((hf.differentiableOn (by simp)) (x, r) hp).hasFDerivWithinAt.comp_hasDerivWithinAt r h1
      fun r' hr' => ⟨hp.1, hr'⟩
  have heq : ∀ p ∈ S ×ˢ J, derivWithin (fun r => f (p.1, r)) J p.2 =
      fderivWithin ℝ f (S ×ˢ J) p (0, 1) := fun p hp => (hder p hp).derivWithin (hJ p.2 hp.2)
  refine ⟨ContDiffOn.congr ?_ heq, fun x hx r hr => ?_⟩
  · exact (hf.fderivWithin (hS.prod hJ) le_rfl).clm_apply contDiffOn_const
  · rw [heq (x, r) ⟨hx, hr⟩]
    exact hder (x, r) ⟨hx, hr⟩

/-- A continuous logarithm of a smooth map is smooth. -/
theorem contDiffOn_of_exp_eq {f ℓ : E → ℂ} {S : Set E} (hf : ContDiffOn ℝ ∞ f S)
    (hℓ : ContinuousOn ℓ S) (h : ∀ x ∈ S, f x = Complex.exp (ℓ x)) : ContDiffOn ℝ ∞ ℓ S := by
  intro x hx
  have hx0 : f x ≠ 0 := h x hx ▸ Complex.exp_ne_zero _
  have h1 : f x / f x ∈ Complex.slitPlane := by
    rw [div_self hx0]
    exact Complex.one_mem_slitPlane
  have hg : ContDiffWithinAt ℝ ∞ (fun y => Complex.log (f y / f x) + ℓ x) S x :=
    ((((Complex.contDiffAt_log h1).restrict_scalars ℝ).comp_contDiffWithinAt (x := x)
      ((hf x hx).div_const (f x)))).add contDiffWithinAt_const
  refine hg.congr_of_eventuallyEq ?_ (by simp [div_self hx0])
  have hsmall : ∀ᶠ y in 𝓝[S] x, |(ℓ y - ℓ x).im| < Real.pi := by
    have hc : ContinuousWithinAt (fun y => |(ℓ y - ℓ x).im|) S x :=
      continuous_abs.continuousAt.comp_continuousWithinAt
        (Complex.continuous_im.continuousAt.comp_continuousWithinAt ((hℓ x hx).sub_const _))
    exact hc.eventually (gt_mem_nhds (by simp [Real.pi_pos]))
  filter_upwards [hsmall, self_mem_nhdsWithin] with y hy hyS
  rw [h y hyS, h x hx, ← Complex.exp_sub, Complex.log_exp (abs_lt.1 hy).1 (abs_lt.1 hy).2.le]
  ring

/-- A map cut off by a function which is one where the map is unknown is smooth. -/
theorem contDiffOn_cutoff {f : E → ℂ} {χ : E → ℝ} {S A : Set E} (hχ : ContDiffOn ℝ ∞ χ S)
    (hf : ContDiffOn ℝ ∞ f (S ∩ A))
    (hcov : ∀ x ∈ S, A ∈ 𝓝[S] x ∨ ∀ᶠ y in 𝓝[S] x, χ y = 1) :
    ContDiffOn ℝ ∞ (fun x => (1 - χ x) • f x) S := by
  intro x hx
  rcases hcov x hx with h | h
  · refine ((contDiffWithinAt_const.sub (hχ x hx)).mono inter_subset_left).smul
      (hf x ⟨hx, mem_of_mem_nhdsWithin hx h⟩) |>.mono_of_mem_nhdsWithin ?_
    exact inter_mem self_mem_nhdsWithin h
  · refine (contDiffWithinAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      (h.mono fun y hy => by simp [hy]) ?_
    simp [h.self_of_nhdsWithin hx]

/-- A quotient of smooth complex functions is smooth where the denominator does not vanish. -/
theorem contDiffOn_div {f g : E → ℂ} {S : Set E} (hf : ContDiffOn ℝ ∞ f S)
    (hg : ContDiffOn ℝ ∞ g S) (h : ∀ y ∈ S, g y ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => f x / g x) S :=
  (hf.mul (hg.inv h)).congr fun _ _ => div_eq_mul_inv _ _

/-- A nowhere vanishing continuous real function keeps its sign on a preconnected set. -/
theorem mul_pos_of_preconnected {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {f : X → ℝ} (hf : ContinuousOn f S) (h0 : ∀ x ∈ S, f x ≠ 0) {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) : 0 < f x * f y := by
  refine lt_of_not_ge fun h => ?_
  rcases mul_nonpos_iff.1 h with ⟨hfx, hfy⟩ | ⟨hfx, hfy⟩
  · obtain ⟨z, hz, hz'⟩ := hS.intermediate_value hy hx hf ⟨hfy, hfx⟩
    exact h0 z hz hz'
  · obtain ⟨z, hz, hz'⟩ := hS.intermediate_value hx hy hf ⟨hfx, hfy⟩
    exact h0 z hz hz'

/-- The three sides of a rectangle are preconnected. -/
theorem isPreconnected_three_sides {a b : ℝ} {d : ℝ} (hd : d ∈ Icc a b) :
    IsPreconnected (({0} : Set ℝ) ×ˢ Icc a b ∪ Icc 0 1 ×ˢ {d} ∪ ({1} : Set ℝ) ×ˢ Icc a b) :=
  IsPreconnected.union ((1, d) : ℝ × ℝ) (.inr ⟨right_mem_Icc.2 zero_le_one, rfl⟩) ⟨rfl, hd⟩
    (IsPreconnected.union ((0, d) : ℝ × ℝ) ⟨rfl, hd⟩ ⟨left_mem_Icc.2 zero_le_one, rfl⟩
      (isPreconnected_singleton.prod isPreconnected_Icc)
      (isPreconnected_Icc.prod isPreconnected_singleton))
    (isPreconnected_singleton.prod isPreconnected_Icc)

/-- **The middle of a family of bands.** -/
theorem exists_middle {a a₃ b₃ b : ℝ} (ha : a < a₃) (hab : a₃ < b₃) (hb : b₃ < b)
    {c : ℝ × ℝ → ℂ} {G : ℝ × ℝ × ℝ → ℂ} {e : ℝ → ℝ × ℝ → ℂ}
    (hc : ContDiffOn ℝ ∞ c (Icc 0 1 ×ˢ Icc a b))
    (hG : ContDiffOn ℝ ∞ G (Icc 0 1 ×ˢ ((Icc a a₃ ∪ Icc b₃ b) ×ˢ Icc (-1) 1)))
    (he : ∀ j ∈ ({0, 1} : Set ℝ), ContDiffOn ℝ ∞ (e j) (Icc a b ×ˢ Icc (-1) 1))
    (hce : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc a b, e j (s, 0) = c (j, s))
    (hcG : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc a a₃ ∪ Icc b₃ b, G (u, s, 0) = c (u, s))
    (hGe : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc a a₃ ∪ Icc b₃ b, ∀ t ∈ Icc (-1 : ℝ) 1,
      G (j, s, t) = e j (s, t))
    (hi : ∀ j ∈ ({0, 1} : Set ℝ), InjOn (fun r => c (j, r)) (Icc a b))
    (hl : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioc a b, c (u, s) ≠ c (u, a))
    (hr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ico a b, c (u, s) ≠ c (u, b))
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc a a₃ ∪ Icc b₃ b,
      (derivWithin (fun t => G (u, s, t)) (Icc (-1) 1) 0 /
        derivWithin (fun r => c (u, r)) (Icc a b) s).im ≠ 0)
    (himme : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc a b,
      (derivWithin (fun t => e j (s, t)) (Icc (-1) 1) 0 /
        derivWithin (fun r => c (j, r)) (Icc a b) s).im ≠ 0) :
    ∃ H : ℝ × ℝ × ℝ → ℂ,
      ContDiffOn ℝ ∞ H (Icc 0 1 ×ˢ (Icc a b ×ˢ Icc (-1) 1)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc a ((a + a₃) / 2) ∪ Icc ((b + b₃) / 2) b,
        ∀ t ∈ Icc (-1 : ℝ) 1,
        H (u, s, t) = G (u, s, t)) ∧
      (∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc a b, ∀ t ∈ Icc (-1 : ℝ) 1, H (j, s, t) = e j (s, t)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc a b, H (u, s, 0) = c (u, s)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc a b,
        derivWithin (fun t => H (u, s, t)) (Icc (-1) 1) 0 ≠ 0 := by
  let I : Set ℝ := Icc 0 1
  let T : Set ℝ := Icc (-1) 1
  let Z : Set ℝ := Icc a a₃ ∪ Icc b₃ b
  have hab' : a < b := ha.trans (hab.trans hb)
  have hZ : Z ⊆ Icc a b := union_subset (Icc_subset_Icc_right (hab.trans hb).le)
    (Icc_subset_Icc_left (ha.trans hab).le)
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc zero_lt_one
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_Icc (by norm_num)
  have hJ : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab'
  have hZu : UniqueDiffOn ℝ Z := fun x hx => hx.elim
    (fun h => (uniqueDiffOn_Icc ha x h).mono subset_union_left)
    (fun h => (uniqueDiffOn_Icc hb x h).mono subset_union_right)
  have hj : ∀ j ∈ ({0, 1} : Set ℝ), j ∈ I := by rintro j (rfl | rfl) <;> simp [I]
  have h0T : (0 : ℝ) ∈ T := ⟨by norm_num, by norm_num⟩
  -- velocities and cross fields
  let v : ℝ × ℝ → ℂ := fun p => derivWithin (fun r => c (p.1, r)) (Icc a b) p.2
  let XG : ℝ × ℝ → ℂ := fun p => derivWithin (fun t => G (p.1, p.2, t)) T 0
  let Xe : ℝ → ℝ → ℂ := fun j s => derivWithin (fun t => e j (s, t)) T 0
  obtain ⟨hv, hvd⟩ := contDiffOn_derivWithin_fiber hI hJ hc
  obtain ⟨hGs, hGd⟩ := contDiffOn_derivWithin_fiber (f := fun p : (ℝ × ℝ) × ℝ => G (p.1.1, p.1.2, p.2))
    (hI.prod hZu) hT (hG.comp (g := G) (by fun_prop) fun p hp => ⟨hp.1.1, hp.1.2, hp.2⟩)
  have hXG : ContDiffOn ℝ ∞ XG (I ×ˢ Z) :=
    hGs.comp (f := fun p : ℝ × ℝ => (p, (0 : ℝ))) (by fun_prop) fun p hp => ⟨hp, h0T⟩
  have hXe : ∀ j ∈ ({0, 1} : Set ℝ), ContDiffOn ℝ ∞ (Xe j) (Icc a b) := fun j hj' =>
    (contDiffOn_derivWithin_fiber hJ hT (he j hj')).1.comp (f := fun s : ℝ => (s, (0 : ℝ)))
      (by fun_prop) fun s hs => ⟨hs, h0T⟩
  have hed : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc a b,
      HasDerivWithinAt (fun t => e j (s, t)) (Xe j s) T 0 := fun j hj' s hs =>
    (contDiffOn_derivWithin_fiber hJ hT (he j hj')).2 s hs 0 h0T
  -- the cross fields agree at the two ends of the family
  have hXeq : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Z, XG (j, s) = Xe j s := fun j hj' s hs =>
    derivWithin_congr (fun t ht => hGe j hj' s hs t ht) (hGe j hj' s hs 0 h0T)
  have hv0 : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc a b, v (j, s) ≠ 0 := fun j hj' s hs h =>
    himme j hj' s hs (by simp [v] at h; simp [h])
  have hvG : ∀ u ∈ I, ∀ s ∈ Z, v (u, s) ≠ 0 := fun u hu s hs h =>
    himm u hu s hs (by simp [v] at h; simp [h])
  have hXG0 : ∀ u ∈ I, ∀ s ∈ Z, XG (u, s) ≠ 0 := fun u hu s hs h =>
    himm u hu s hs (by simp [XG, T] at h; simp [h])
  have hXe0 : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc a b, Xe j s ≠ 0 := fun j hj' s hs h =>
    himme j hj' s hs (by simp [Xe, T] at h; simp [h])
  -- the logarithm of the velocity
  let B : Set (ℝ × ℝ) := {q ∈ I ×ˢ Icc a b | q.1 = 0 ∨ q.1 = 1 ∨ q.2 = a ∨ q.2 = b}
  have hB : HasLogOn v B := by
    refine hasLogOn_velocity hab' hv.continuousOn hvd ?_ hi hl hr
    rintro ⟨u, s⟩ ⟨hu, hs⟩ ((rfl : u = 0) | (rfl : u = 1) | (rfl : s = a) | (rfl : s = b))
    · exact hv0 0 (by simp) s hs
    · exact hv0 1 (by simp) s hs
    · exact hvG u hu s (.inl (left_mem_Icc.2 ha.le))
    · exact hvG u hu s (.inr (right_mem_Icc.2 hb.le))
  have hBc : IsClosed B :=
    (isClosed_Icc.prod isClosed_Icc).inter ((isClosed_eq continuous_fst continuous_const).union
      ((isClosed_eq continuous_fst continuous_const).union
        ((isClosed_eq continuous_snd continuous_const).union
          (isClosed_eq continuous_snd continuous_const))))
  have hzone : ∀ p q : ℝ, p < q → Icc p q ⊆ Z → HasLogOn v (I ×ˢ Icc p q) := fun p q _ hpq =>
    hasLogOn_of_isCompact_convex (isCompact_Icc.prod isCompact_Icc)
      ((convex_Icc _ _).prod (convex_Icc _ _))
      (hv.continuousOn.mono (prod_mono_right (hpq.trans hZ)))
      fun x hx => hvG x.1 hx.1 x.2 (hpq hx.2)
  have hℓ₁ : HasLogOn v (B ∪ I ×ˢ Icc a a₃) := by
    refine hB.union hBc (isClosed_Icc.prod isClosed_Icc) ?_ (hzone a a₃ ha subset_union_left)
    have h : B ∩ I ×ˢ Icc a a₃ =
        ({0} : Set ℝ) ×ˢ Icc a a₃ ∪ Icc 0 1 ×ˢ {a} ∪ ({1} : Set ℝ) ×ˢ Icc a a₃ := by
      ext ⟨u, s⟩
      simp only [B, I, mem_inter_iff, mem_union, mem_prod, mem_singleton_iff, mem_ofPred_eq,
        mem_Icc]
      constructor
      · rintro ⟨⟨⟨hu, -⟩, h | h | h | h⟩, -, hs⟩
        · exact .inl (.inl ⟨h, hs⟩)
        · exact .inr ⟨h, hs⟩
        · exact .inl (.inr ⟨hu, h⟩)
        · exfalso; linarith [hs.2]
      · rintro ((⟨rfl, h1, h2⟩ | ⟨hu, rfl⟩) | ⟨rfl, h1, h2⟩)
        · exact ⟨⟨⟨by norm_num, h1, h2.trans (hab.trans hb).le⟩, .inl rfl⟩, by norm_num, h1, h2⟩
        · exact ⟨⟨⟨hu, le_rfl, hab'.le⟩, .inr (.inr (.inl rfl))⟩, hu, le_rfl, ha.le⟩
        · exact ⟨⟨⟨by norm_num, h1, h2.trans (hab.trans hb).le⟩, .inr (.inl rfl)⟩,
            by norm_num, h1, h2⟩
    rw [h]
    exact isPreconnected_three_sides (left_mem_Icc.2 ha.le)
  have hℓ₂ : HasLogOn v (B ∪ I ×ˢ Icc a a₃ ∪ I ×ˢ Icc b₃ b) := by
    refine hℓ₁.union (hBc.union (isClosed_Icc.prod isClosed_Icc))
      (isClosed_Icc.prod isClosed_Icc) ?_ (hzone b₃ b hb subset_union_right)
    have h : (B ∪ I ×ˢ Icc a a₃) ∩ I ×ˢ Icc b₃ b =
        ({0} : Set ℝ) ×ˢ Icc b₃ b ∪ Icc 0 1 ×ˢ {b} ∪ ({1} : Set ℝ) ×ˢ Icc b₃ b := by
      ext ⟨u, s⟩
      simp only [B, I, mem_inter_iff, mem_union, mem_prod, mem_singleton_iff, mem_ofPred_eq,
        mem_Icc]
      constructor
      · rintro ⟨⟨⟨hu, -⟩, h | h | h | h⟩ | ⟨-, -, h⟩, -, hs⟩
        · exact .inl (.inl ⟨h, hs⟩)
        · exact .inr ⟨h, hs⟩
        · exfalso; linarith [hs.1]
        · exact .inl (.inr ⟨hu, h⟩)
        · exfalso; linarith [hs.1]
      · rintro ((⟨rfl, h1, h2⟩ | ⟨hu, rfl⟩) | ⟨rfl, h1, h2⟩)
        · exact ⟨.inl ⟨⟨by norm_num, (ha.trans hab).le.trans h1, h2⟩, .inl rfl⟩,
            by norm_num, h1, h2⟩
        · exact ⟨.inl ⟨⟨hu, hab'.le, le_rfl⟩, .inr (.inr (.inr rfl))⟩, hu, hb.le, le_rfl⟩
        · exact ⟨.inl ⟨⟨by norm_num, (ha.trans hab).le.trans h1, h2⟩, .inr (.inl rfl)⟩,
            by norm_num, h1, h2⟩
    rw [h]
    exact isPreconnected_three_sides (right_mem_Icc.2 hb.le)
  obtain ⟨ℓ, hℓc, hℓv⟩ := hℓ₂
  have hIZ : I ×ˢ Z ⊆ B ∪ I ×ˢ Icc a a₃ ∪ I ×ˢ Icc b₃ b := by
    rintro ⟨u, s⟩ ⟨hu, hs | hs⟩
    · exact .inl (.inr ⟨hu, hs⟩)
    · exact .inr ⟨hu, hs⟩
  have hedge : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc a b,
      (j, s) ∈ B ∪ I ×ˢ Icc a a₃ ∪ I ×ˢ Icc b₃ b := fun j hj' s hs => .inl (.inl
    ⟨⟨hj j hj', hs⟩, by rcases hj' with rfl | rfl <;> simp⟩)
  have hℓ : ContDiffOn ℝ ∞ ℓ (I ×ˢ Z) :=
    contDiffOn_of_exp_eq (hv.mono (prod_mono_right hZ)) (hℓc.mono hIZ) fun x hx => hℓv x (hIZ hx)
  have hℓe : ∀ j ∈ ({0, 1} : Set ℝ), ContDiffOn ℝ ∞ (fun s => ℓ (j, s)) (Icc a b) := fun j hj' =>
    contDiffOn_of_exp_eq (f := fun s => v (j, s))
      (hv.comp (f := fun s : ℝ => (j, s)) (by fun_prop) fun s hs => ⟨hj j hj', hs⟩)
      (hℓc.comp (f := fun s : ℝ => (j, s)) (by fun_prop) fun s hs => hedge j hj' s hs)
      fun s hs => hℓv _ (hedge j hj' s hs)
  -- the ratios lie in one half plane
  let rG : ℝ × ℝ → ℂ := fun p => XG p / v p
  let re : ℝ → ℝ → ℂ := fun j s => Xe j s / v (j, s)
  have hrG : ContDiffOn ℝ ∞ rG (I ×ˢ Z) :=
    contDiffOn_div hXG (hv.mono (prod_mono_right hZ)) fun (p : ℝ × ℝ) (hp : p ∈ I ×ˢ Z) =>
      hvG p.1 hp.1 p.2 hp.2
  have hre : ∀ j ∈ ({0, 1} : Set ℝ), ContDiffOn ℝ ∞ (re j) (Icc a b) := fun j hj' =>
    contDiffOn_div (hXe j hj') (hv.comp (f := fun s : ℝ => (j, s)) (by fun_prop) fun s hs => ⟨hj j hj', hs⟩)
      fun s hs => hv0 j hj' s hs
  have hrej : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Z, rG (j, s) = re j s := fun j hj' s hs => by
    simp only [rG, re, hXeq j hj' s hs]
  set σ := (re 0 a).im
  have haZ : a ∈ Z := .inl (left_mem_Icc.2 ha.le)
  have hbZ : b ∈ Z := .inr (right_mem_Icc.2 hb.le)
  have haI : a ∈ Icc a b := left_mem_Icc.2 hab'.le
  have hbI : b ∈ Icc a b := right_mem_Icc.2 hab'.le
  have htrans : ∀ x y z : ℝ, 0 < x * y → 0 < y * z → 0 < x * z := fun x y z h h' => by
    rcases mul_pos_iff.1 h with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases mul_pos_iff.1 h' with ⟨p', q'⟩ | ⟨p', q'⟩
    all_goals first | linarith | positivity | exact mul_pos_of_neg_of_neg p q'
  have hline : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b,
      0 < (re j s).im * (re j s').im := fun j hj' s hs s' hs' =>
    mul_pos_of_preconnected isPreconnected_Icc
      (Complex.continuous_im.comp_continuousOn (hre j hj').continuousOn) (himme j hj') hs hs'
  have hrect : ∀ p q : ℝ, Icc p q ⊆ Z → ∀ x ∈ I ×ˢ Icc p q, ∀ y ∈ I ×ˢ Icc p q,
      0 < (rG x).im * (rG y).im := fun p q hpq x hx y hy =>
    mul_pos_of_preconnected (isPreconnected_Icc.prod isPreconnected_Icc)
      (Complex.continuous_im.comp_continuousOn (hrG.continuousOn.mono (prod_mono_right hpq)))
      (fun z hz => himm z.1 hz.1 z.2 (hpq hz.2)) hx hy
  have h0 : (0 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  have h1 : (1 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  have hσl : ∀ u ∈ I, ∀ s ∈ Icc a a₃, 0 < σ * (rG (u, s)).im := fun u hu s hs => by
    have := hrect a a₃ subset_union_left (0, a) ⟨hj 0 h0, left_mem_Icc.2 ha.le⟩ (u, s) ⟨hu, hs⟩
    rwa [hrej 0 h0 a haZ] at this
  have hσe : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc a b, 0 < σ * (re j s).im := fun j hj' s hs => by
    have h := hσl j (hj j hj') a (left_mem_Icc.2 ha.le)
    rw [hrej j hj' a haZ] at h
    exact htrans _ _ _ h (hline j hj' a haI s hs)
  have hσr : ∀ u ∈ I, ∀ s ∈ Icc b₃ b, 0 < σ * (rG (u, s)).im := fun u hu s hs => by
    have h := hrect b₃ b subset_union_right (0, b) ⟨hj 0 h0, right_mem_Icc.2 hb.le⟩ (u, s) ⟨hu, hs⟩
    rw [hrej 0 h0 b hbZ] at h
    exact htrans _ _ _ (hσe 0 h0 b hbI) h
  have hσG : ∀ u ∈ I, ∀ s ∈ Z, 0 < σ * (rG (u, s)).im := fun u hu s hs =>
    hs.elim (hσl u hu s) (hσr u hu s)
  -- the cutoff
  let a₁ := (a + a₃) / 2
  let a₂ := (a + 3 * a₃) / 4
  let b₁ := (b + b₃) / 2
  let b₂ := (b + 3 * b₃) / 4
  let χ : ℝ → ℝ := fun s => Real.smoothTransition ((s - a₁) / (a₂ - a₁)) *
    Real.smoothTransition ((b₁ - s) / (b₁ - b₂))
  have ha12 : 0 < a₂ - a₁ := by simp only [a₁, a₂]; linarith
  have hb12 : 0 < b₁ - b₂ := by simp only [b₁, b₂]; linarith
  have hχ : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hχI : ∀ s, χ s ∈ I := fun s =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  have hχ0 : ∀ s, s ≤ a₁ ∨ b₁ ≤ s → χ s = 0 := by
    rintro s (h | h)
    · simp [χ, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) ha12.le)]
    · simp [χ, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hb12.le)]
  have hχ1 : ∀ s, a₂ ≤ s → s ≤ b₂ → χ s = 1 := fun s h h' => by
    simp [χ, Real.smoothTransition.one_of_one_le ((one_le_div ha12).2 (by linarith : a₂ - a₁ ≤ s - a₁)),
      Real.smoothTransition.one_of_one_le ((one_le_div hb12).2 (by linarith : b₁ - b₂ ≤ b₁ - s))]
  have hχZ : ∀ s ∈ Icc a b, χ s ≠ 1 → s ∈ Z := fun s hs h => by
    rcases lt_or_ge s a₂ with h' | h'
    · exact .inl ⟨hs.1, h'.le.trans (by simp only [a₂]; linarith)⟩
    · exact .inr ⟨le_of_not_ge fun h2 => h (hχ1 s h' (h2.trans (by simp only [b₂]; linarith))),
        hs.2⟩
  have hcov : ∀ s ∈ Icc a b, Z ∈ 𝓝[Icc a b] s ∨ ∀ᶠ y in 𝓝 s, χ y = 1 := fun s hs => by
    rcases lt_or_ge s a₃ with h | h
    · refine .inl (mem_of_superset (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h))) ?_)
      exact fun y hy => .inl ⟨hy.1.1, le_of_lt hy.2⟩
    rcases lt_or_ge b₃ s with h' | h'
    · refine .inl (mem_of_superset (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h'))) ?_)
      exact fun y hy => .inr ⟨le_of_lt hy.2, hy.1.2⟩
    · exact .inr (mem_of_superset (Ioo_mem_nhds (a := a₂) (b := b₂)
        (by simp only [a₂]; linarith) (by simp only [b₂]; linarith))
        fun y hy => hχ1 y hy.1.le hy.2.le)
  -- the cross field
  let L : ℝ × ℝ → ℂ := fun p =>
    (1 - χ p.2) • ℓ p + χ p.2 • ((1 - p.1) • ℓ (0, p.2) + p.1 • ℓ (1, p.2))
  let R : ℝ × ℝ → ℂ := fun p =>
    (1 - χ p.2) • rG p + χ p.2 • ((1 - p.1) • re 0 p.2 + p.1 • re 1 p.2)
  let X : ℝ × ℝ → ℂ := fun p => Complex.exp (L p) * R p
  have hcov2 : ∀ x ∈ I ×ˢ Icc a b, I ×ˢ Z ∈ 𝓝[I ×ˢ Icc a b] x ∨
      ∀ᶠ y in 𝓝[I ×ˢ Icc a b] x, χ y.2 = 1 := fun x hx => (hcov x.2 hx.2).imp
    (fun h => mem_of_superset (inter_mem self_mem_nhdsWithin (continuous_snd.continuousWithinAt
      |>.tendsto_nhdsWithin (fun y hy => hy.2) h)) fun y hy => ⟨hy.1.1, hy.2⟩)
    fun h => (continuous_snd.continuousWithinAt.tendsto.eventually h)
  have hmix : ∀ (f : ℝ × ℝ → ℂ) (g : ℝ → ℝ → ℂ), ContDiffOn ℝ ∞ f (I ×ˢ Z) →
      (∀ j ∈ ({0, 1} : Set ℝ), ContDiffOn ℝ ∞ (g j) (Icc a b)) →
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (1 - χ p.2) • f p +
        χ p.2 • ((1 - p.1) • g 0 p.2 + p.1 • g 1 p.2)) (I ×ˢ Icc a b) := fun f g hf hg => by
    have hg' : ∀ j ∈ ({0, 1} : Set ℝ),
        ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g j p.2) (I ×ˢ Icc a b) := fun j hj' =>
      (hg j hj').comp contDiff_snd.contDiffOn fun p hp => hp.2
    exact (contDiffOn_cutoff (hχ.comp contDiff_snd).contDiffOn (hf.mono inter_subset_right)
      hcov2).add ((hχ.comp contDiff_snd).contDiffOn.smul
      (((contDiffOn_const.sub contDiff_fst.contDiffOn).smul (hg' 0 h0)).add
        (contDiff_fst.contDiffOn.smul (hg' 1 h1))))
  have hX : ContDiffOn ℝ ∞ X (I ×ˢ Icc a b) :=
    (hmix ℓ (fun j s => ℓ (j, s)) hℓ hℓe).cexp.mul (hmix rG re hrG hre)
  have hX0 : ∀ u ∈ I, ∀ s ∈ Icc a b, X (u, s) ≠ 0 := by
    intro u hu s hs
    refine mul_ne_zero (Complex.exp_ne_zero _) fun h => ?_
    have hval : 0 < σ * (R (u, s)).im := by
      have hA : 0 < (1 - u) * (σ * (re 0 s).im) + u * (σ * (re 1 s).im) := by
        have hu0 := hσe 0 h0 s hs
        have hu1 := hσe 1 h1 s hs
        rcases eq_or_lt_of_le hu.1 with h' | h'
        · simpa [← h'] using hu0
        · have := mul_pos h' hu1
          have := mul_nonneg (sub_nonneg.2 hu.2) hu0.le
          linarith
      have he' : σ * (R (u, s)).im = (1 - χ s) * (σ * (rG (u, s)).im) +
          χ s * ((1 - u) * (σ * (re 0 s).im) + u * (σ * (re 1 s).im)) := by
        simp [R]; ring
      rw [he']
      rcases eq_or_ne (χ s) 1 with h' | h'
      · simpa [h'] using hA
      · have h1' : 0 < 1 - χ s := sub_pos.2 (lt_of_le_of_ne (hχI s).2 h')
        have := mul_pos h1' (hσG u hu s (hχZ s hs h'))
        have := mul_nonneg (hχI s).1 hA.le
        linarith
    rw [h] at hval
    simp at hval
  have hXj : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc a b, X (j, s) = Xe j s := by
    intro j hj' s hs
    have hL : L (j, s) = ℓ (j, s) := by
      rcases hj' with rfl | rfl <;> simp [L] <;> ring
    have hR : R (j, s) = re j s := by
      rcases eq_or_ne (χ s) 1 with h | h
      · rcases hj' with rfl | rfl <;> simp [R, h]
      · have := hrej j hj' s (hχZ s hs h)
        rcases hj' with rfl | rfl <;> simp [R, this] <;> ring
    show Complex.exp (L (j, s)) * R (j, s) = _
    rw [hL, hR, ← hℓv _ (hedge j hj' s hs)]
    exact mul_div_cancel₀ _ (hv0 j hj' s hs)
  have hXz : ∀ u ∈ I, ∀ s ∈ Z, χ s = 0 → X (u, s) = XG (u, s) := by
    intro u hu s hs h
    show Complex.exp (L (u, s)) * R (u, s) = _
    have hL : L (u, s) = ℓ (u, s) := by simp [L, h]
    have hR : R (u, s) = rG (u, s) := by simp [R, h]
    rw [hL, hR, ← hℓv _ (hIZ ⟨hu, hs⟩)]
    exact mul_div_cancel₀ _ (hvG u hu s hs)
  -- the band
  let H : ℝ × ℝ × ℝ → ℂ := fun q => c (q.1, q.2.1) +
    (1 - χ q.2.1) • ((G q - c (q.1, q.2.1)) * (X (q.1, q.2.1) / XG (q.1, q.2.1))) +
    χ q.2.1 • ((1 - q.1) • ((e 0 q.2 - c (0, q.2.1)) * (X (q.1, q.2.1) / Xe 0 q.2.1)) +
      q.1 • ((e 1 q.2 - c (1, q.2.1)) * (X (q.1, q.2.1) / Xe 1 q.2.1)))
  refine ⟨H, ?_, ?_, ?_, ?_, ?_⟩
  · let D : Set (ℝ × ℝ × ℝ) := I ×ˢ (Icc a b ×ˢ T)
    let pr : ℝ × ℝ × ℝ → ℝ × ℝ := fun q => (q.1, q.2.1)
    have hprc : ContDiff ℝ ∞ pr := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
    have hpr : MapsTo pr D (I ×ˢ Icc a b) := fun q hq => ⟨hq.1, hq.2.1⟩
    have hc' : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => c (q.1, q.2.1)) D :=
      hc.comp hprc.contDiffOn hpr
    have hX' : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => X (q.1, q.2.1)) D :=
      hX.comp hprc.contDiffOn hpr
    have hs' : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
    have hterm : ∀ j ∈ ({0, 1} : Set ℝ), ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ =>
        (e j q.2 - c (j, q.2.1)) * (X (q.1, q.2.1) / Xe j q.2.1)) D := fun j hj' =>
      (((he j hj').comp contDiff_snd.contDiffOn fun q hq => hq.2).sub
        (hc.comp (contDiff_const.prodMk hs').contDiffOn fun q hq => ⟨hj j hj', hq.2.1⟩)).mul
        (contDiffOn_div hX' ((hXe j hj').comp hs'.contDiffOn fun q hq => hq.2.1)
          fun q hq => hXe0 j hj' _ hq.2.1)
    refine (hc'.add (contDiffOn_cutoff (hχ.comp hs').contDiffOn (A := I ×ˢ (Z ×ˢ T)) ?_ ?_)).add
      ((hχ.comp hs').contDiffOn.smul
        (((contDiffOn_const.sub contDiff_fst.contDiffOn).smul (hterm 0 h0)).add
          (contDiff_fst.contDiffOn.smul (hterm 1 h1))))
    · exact ((hG.mono inter_subset_right).sub (hc'.mono inter_subset_left)).mul
        (contDiffOn_div (hX'.mono inter_subset_left)
          (hXG.comp hprc.contDiffOn fun q hq => ⟨hq.2.1, hq.2.2.1⟩)
          fun q hq => hXG0 _ hq.2.1 _ hq.2.2.1)
    · intro q hq
      refine (hcov q.2.1 hq.2.1).imp (fun h => ?_) fun h => ?_
      · exact mem_of_superset (inter_mem self_mem_nhdsWithin
          (hs'.continuous.continuousWithinAt.tendsto_nhdsWithin (fun y hy => hy.2.1) h))
          fun y hy => ⟨hy.1.1, hy.2, hy.1.2.2⟩
      · exact hs'.continuous.continuousWithinAt.tendsto.eventually h
  · intro u hu s hs t ht
    have hsZ : s ∈ Z := hs.imp (fun h => ⟨h.1, h.2.trans (by linarith)⟩)
      fun h => ⟨le_trans (by linarith) h.1, h.2⟩
    have hχs := hχ0 s (hs.imp (fun h => h.2) fun h => h.1)
    simp [H, hχs, hXz u hu s hsZ hχs, div_self (hXG0 u hu s hsZ)]
  · intro j hj' s hs t ht
    have hd : X (j, s) / Xe j s = 1 := by
      rw [hXj j hj' s hs]
      exact div_self (hXe0 j hj' s hs)
    rcases eq_or_ne (χ s) 1 with h | h
    · rcases hj' with rfl | rfl <;> simp [H, h, hd]
    · have hsZ := hχZ s hs h
      have hd' : X (j, s) / XG (j, s) = 1 := by rw [hXeq j hj' s hsZ]; exact hd
      have hg := hGe j hj' s hsZ t ht
      rcases hj' with rfl | rfl <;> simp [H, hd, hd', hg] <;> ring
  · intro u hu s hs
    have e0 := hce 0 h0 s hs
    have e1 := hce 1 h1 s hs
    rcases eq_or_ne (χ s) 1 with h | h
    · simp [H, h, e0, e1]
    · simp [H, e0, e1, hcG u hu s (hχZ s hs h)]
  · intro u hu s hs
    have hterm : ∀ j ∈ ({0, 1} : Set ℝ), HasDerivWithinAt
        (fun t => (e j (s, t) - c (j, s)) * (X (u, s) / Xe j s)) (X (u, s)) T 0 := fun j hj' => by
      have := ((hed j hj' s hs).sub_const (c (j, s))).mul_const (X (u, s) / Xe j s)
      rwa [mul_div_cancel₀ _ (hXe0 j hj' s hs)] at this
    have hG' : HasDerivWithinAt
        (fun t => (1 - χ s) • ((G (u, s, t) - c (u, s)) * (X (u, s) / XG (u, s))))
        ((1 - χ s) • X (u, s)) T 0 := by
      rcases eq_or_ne (χ s) 1 with h | h
      · simpa [h] using hasDerivWithinAt_const (0 : ℝ) T (0 : ℂ)
      · have hsZ := hχZ s hs h
        have hd : HasDerivWithinAt (fun t => G (u, s, t)) (XG (u, s)) T 0 :=
          hGd (u, s) ⟨hu, hsZ⟩ 0 h0T
        have := ((hd.sub_const (c (u, s))).mul_const (X (u, s) / XG (u, s))).const_smul (1 - χ s)
        rwa [mul_div_cancel₀ _ (hXG0 u hu s hsZ)] at this
    have hH : HasDerivWithinAt (fun t => H (u, s, t)) (X (u, s)) T 0 := by
      have := (((hasDerivWithinAt_const (0 : ℝ) T (c (u, s))).add hG').add
        ((((hterm 0 h0).const_smul (1 - u)).add ((hterm 1 h1).const_smul u)).const_smul (χ s)))
      refine this.congr_deriv ?_
      simp; ring
    rw [hH.derivWithin (hT 0 h0T)]
    exact hX0 u hu s hs

end FurtherTheory.ColouredRelUnique
