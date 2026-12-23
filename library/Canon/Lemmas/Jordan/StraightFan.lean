/-
Homeomorphisms of the plane between stars with straight legs.
-/
import Canon.Lemmas.Analysis.SimplicialMotion
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Stars with straight legs

Two points of a convex open set in the plane have three straight legs each, in the same cyclic
order.  Then a homeomorphism of the plane that fixes the points outside the set carries small pieces
of the first legs onto pieces of the second ones.  For the legs can be moved into each other by
linear motions, which extend to isotopies.

## Main definition

* `Jordan.IsFan`: three legs, the second one between the other two.

## Main results

* `Jordan.exists_homeomorph_of_lineMap`: legs that move linearly are carried along.
* `Jordan.IsFan.exists_homeomorph`: any two fans are carried onto each other.
* `Jordan.exists_isFan_comp`: three different legs form a fan in a suitable order.
-/

open Set AffineMap Filter Topology

namespace Jordan

section Motion

variable {ι E : Type*} [Fintype ι] [Nontrivial ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {H : Set E} {z p : E} {u v : ι → E}

/-- **Legs that move linearly are carried along.** -/
theorem exists_homeomorph_of_lineMap (hH : IsOpen H) (hc : Convex ℝ H) (hz : z ∈ H) (hp : p ∈ H)
    (hu : ∀ i, z + u i ∈ H) (hv : ∀ i, p + v i ∈ H)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, Pairwise fun i j =>
      ¬ SameRay ℝ (lineMap (u i) (v i) t) (lineMap (u j) (v j) t)) :
    ∃ ψ : E ≃ₜ E, (∀ x ∉ H, ψ x = x) ∧ ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ψ (z + s • u i) = p + s • v i := by
  classical
  let a : Option ι → E := fun o => o.elim z fun i => z + u i
  let b : Option ι → E := fun o => o.elim p fun i => p + v i
  have ha : ∀ o, a o ∈ H := by rintro (- | i); exacts [hz, hu i]
  have hb : ∀ o, b o ∈ H := by rintro (- | i); exacts [hp, hv i]
  obtain ⟨R, hR⟩ := ((finite_range a).union (finite_range b)).isBounded.subset_ball (0 : E)
  let K : Set (Finset (Option ι)) := {σ | ∃ i, σ ⊆ {none, some i}}
  have key (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (σ τ : Finset (Option ι)) (hσ : σ ∈ K) (hτ : τ ∈ K)
      (hd : Disjoint σ τ) (h₀ : none ∉ σ) :
      Disjoint (convexHull ℝ ((fun o => lineMap (a o) (b o) t) '' σ))
        (convexHull ℝ ((fun o => lineMap (a o) (b o) t) '' τ)) := by
    obtain ⟨i, hi⟩ := hσ
    obtain ⟨j, hj⟩ := hτ
    have hσ' : σ ⊆ {some i} := fun o ho => by
      have := hi ho
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      exact this.resolve_left fun h => h₀ (h ▸ ho)
    rcases Finset.subset_singleton_iff.1 hσ' with rfl | rfl
    · simp
    obtain ⟨k, hk, hτk⟩ : ∃ k ≠ i, τ ⊆ {none, some k} := by
      by_cases hij : j = i
      · obtain ⟨k, hk⟩ := exists_ne i
        refine ⟨k, hk, fun o ho => ?_⟩
        have h₁ := hj ho
        simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ ⊢
        refine .inl (h₁.resolve_right fun h => ?_)
        rw [hij] at h
        exact Finset.disjoint_left.1 hd (by simp [h]) ho
      · exact ⟨j, hij, hj⟩
    have h₁ : convexHull ℝ ((fun o => lineMap (a o) (b o) t) '' (τ : Set (Option ι))) ⊆
        segment ℝ (lineMap z p t) (lineMap (z + u k) (p + v k) t) := by
      refine convexHull_min ?_ (convex_segment _ _)
      rintro _ ⟨o, ho, rfl⟩
      have := hτk ho
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
    refine Disjoint.mono_right h₁ ?_
    simp only [Finset.coe_singleton, image_singleton, convexHull_singleton, disjoint_singleton_left]
    intro h₂
    refine h t ht hk ?_
    rw [segment_eq_image'] at h₂
    obtain ⟨θ, hθ, h₂⟩ := h₂
    have e (x : E) (y : E) : lineMap (z + x) (p + y) t = lineMap z p t + lineMap x y t := by
      simp only [lineMap_apply_module]
      module
    simp only [a, b, Option.elim_some, e, add_sub_cancel_left, add_right_inj] at h₂
    rw [← h₂]
    exact SameRay.sameRay_nonneg_smul_right _ hθ.1
  obtain ⟨ψ, -, -, h₁, h₂⟩ := SimplicialMotion.exists_isotopy (hH.inter Metric.isOpen_ball)
    (hc.inter (convex_ball 0 R)) (Metric.isBounded_ball.subset inter_subset_right) (a := a) (b := b)
    (K := K) (fun o => .inr ⟨⟨ha o, hR (.inl ⟨o, rfl⟩)⟩, hb o, hR (.inr ⟨o, rfl⟩)⟩)
    (fun σ ⟨i, hi⟩ τ hτ => ⟨i, hτ.trans hi⟩) fun t ht σ hσ τ hτ hd => by
      by_cases h₀ : none ∈ σ
      · exact (key t ht τ σ hτ hσ hd.symm (Finset.disjoint_left.1 hd h₀)).symm
      · exact key t ht σ τ hσ hτ hd h₀
  refine ⟨ψ 1, fun x hx => h₁ 1 x fun h => hx h.1, fun i s hs => ?_⟩
  have := h₂ 1 (right_mem_Icc.2 zero_le_one) {none, some i} ⟨i, subset_rfl⟩
    (fun o => o.elim (1 - s) fun j => if j = i then s else 0) ⟨?_, ?_⟩ ?_
  · simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, lineMap_apply_one, a, b] at this
    convert this using 1
    · congr 1
      module
    · module
  · rintro (- | j)
    · simpa using hs.2
    · simp only [Option.elim_some]
      split_ifs
      exacts [hs.1, le_rfl]
  · simp [Fintype.sum_option]
  · rintro (- | j) hj
    · simp at hj
    · rw [Finset.mem_insert, not_or] at hj
      exact if_neg fun h => hj.2 (by simp [h])

/-- Short pieces of legs that move linearly are carried along. -/
theorem exists_homeomorph_of_sameRay (hH : IsOpen H) (hc : Convex ℝ H) (hz : z ∈ H) (hp : p ∈ H)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, Pairwise fun i j =>
      ¬ SameRay ℝ (lineMap (u i) (v i) t) (lineMap (u j) (v j) t)) :
    ∃ ψ : E ≃ₜ E, (∀ x ∉ H, ψ x = x) ∧
      ∀ᶠ s : ℝ in 𝓝[≥] 0, ∀ i, ψ (z + s • u i) = p + s • v i := by
  have key {x : E} (hx : x ∈ H) (w : ι → E) : ∀ᶠ ε : ℝ in 𝓝 0, ∀ i, x + ε • w i ∈ H :=
    eventually_all.2 fun i => by
      have : Tendsto (fun ε : ℝ => x + ε • w i) (𝓝 0) (𝓝 (x + (0 : ℝ) • w i)) :=
        (by fun_prop : Continuous fun ε : ℝ => x + ε • w i).tendsto 0
      rw [zero_smul, add_zero] at this
      exact this.eventually (hH.mem_nhds hx)
  obtain ⟨ε, ⟨h₁, h₂⟩, hε⟩ := (((key hz u).and (key hp v)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0)) |>.exists
  have hε : 0 < ε := hε
  obtain ⟨ψ, h₃, h₄⟩ := exists_homeomorph_of_lineMap (u := ε • u) (v := ε • v) hH hc hz hp h₁ h₂
    fun t ht i j hij => by
      have e (x y : E) : lineMap (ε • x) (ε • y) t = ε • lineMap x y t := by
        simp only [lineMap_apply_module]
        module
      simp only [Pi.smul_apply, e]
      exact mt (SameRay.sameRay_map_iff (LinearEquiv.smulOfNeZero ℝ E ε hε.ne')).1 (h t ht hij)
  refine ⟨ψ, h₃, ?_⟩
  filter_upwards [Icc_mem_nhdsGE hε] with s hs i
  have := h₄ i (s / ε) ⟨div_nonneg hs.1 hε.le, (div_le_one hε).2 hs.2⟩
  simpa [smul_smul, div_mul_cancel₀ _ hε.ne'] using this

end Motion

/-- Three legs, the second one between the first one on its left and the third one on its right. -/
structure IsFan (u : Fin 3 → ℂ) : Prop where
  /-- The first leg is on the left of the second one. -/
  left : 0 < (u 0 / u 1).im
  /-- The third leg is on the right of the second one. -/
  right : (u 2 / u 1).im < 0

namespace IsFan

variable {u v : Fin 3 → ℂ} {H : Set ℂ} {z p m : ℂ}

/-- The cyclic order in terms of the real and the imaginary parts. -/
theorem of_pos (h₀ : 0 < (u 0).im * (u 1).re - (u 0).re * (u 1).im)
    (h₂ : 0 < (u 1).im * (u 2).re - (u 1).re * (u 2).im) : IsFan u := by
  have h : 0 < Complex.normSq (u 1) := Complex.normSq_pos.2 fun h => by simp [h] at h₀
  constructor <;> rw [Complex.div_im, ← sub_div]
  · exact div_pos h₀ h
  · exact div_neg_of_neg_of_pos (by linarith) h

/-- The legs are different. -/
theorem pairwise (h : IsFan u) : Pairwise fun i j => ¬ SameRay ℝ (u i) (u j) := by
  have key {x y : ℂ} (hxy : SameRay ℝ x y) : (x / y).im = 0 := by
    rw [Complex.sameRay_iff_arg_div_eq_zero, Complex.arg_eq_zero_iff] at hxy
    exact hxy.2
  have h₀ : ¬ SameRay ℝ (u 0) (u 1) := fun h' => h.left.ne' (key h')
  have h₂ : ¬ SameRay ℝ (u 2) (u 1) := fun h' => h.right.ne (key h')
  have h₁ : ¬ SameRay ℝ (u 0) (u 2) := fun h' => by
    obtain ⟨r, hr, e⟩ := h'.exists_nonneg_right fun e => by simpa [e] using h.right
    have := h.left
    rw [e, Complex.real_smul, mul_div_assoc, Complex.im_ofReal_mul] at this
    exact (mul_nonpos_of_nonneg_of_nonpos hr h.right.le).not_gt this
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | assumption | exact mt SameRay.symm ‹_›

/-- A fan turned and stretched. -/
theorem smul (h : IsFan u) (hm : m ≠ 0) : IsFan (m • u) where
  left := by simpa [mul_div_mul_left _ _ hm] using h.left
  right := by simpa [mul_div_mul_left _ _ hm] using h.right

/-- A fan is carried onto the fan turned by less than half a turn. -/
theorem exists_homeomorph_smul (h : IsFan u) (hm : m ≠ 0) (hm' : 0 ≤ m.re) (hH : IsOpen H)
    (hc : Convex ℝ H) (hz : z ∈ H) (hp : p ∈ H) : ∃ ψ : ℂ ≃ₜ ℂ, (∀ x ∉ H, ψ x = x) ∧
      ∀ᶠ s : ℝ in 𝓝[≥] 0, ∀ i, ψ (z + s • u i) = p + s • (m • u) i := by
  refine exists_homeomorph_of_sameRay hH hc hz hp fun t ht => ?_
  have h₁ : lineMap 1 m t ≠ 0 := fun h₀ => by
    rcases ht.2.eq_or_lt with rfl | h₁
    · exact hm (by simpa using h₀)
    · have := congrArg Complex.re h₀
      simp [lineMap_apply_module] at this
      nlinarith [mul_nonneg ht.1 hm']
  have e (i) : lineMap (u i) ((m • u) i) t = (lineMap 1 m t • u) i := by
    simp only [lineMap_apply_module, Pi.smul_apply, smul_eq_mul, add_mul, smul_mul_assoc, one_mul]
  simpa only [e] using (h.smul h₁).pairwise

/-- **Any two fans are carried onto each other** by a homeomorphism of the plane that fixes the
points outside a given convex open set. -/
theorem exists_homeomorph (hu : IsFan u) (hv : IsFan v) (hH : IsOpen H) (hc : Convex ℝ H)
    (hz : z ∈ H) (hp : p ∈ H) : ∃ ψ : ℂ ≃ₜ ℂ, (∀ x ∉ H, ψ x = x) ∧
      ∀ᶠ s : ℝ in 𝓝[≥] 0, ∀ i, ψ (z + s • u i) = p + s • v i := by
  have hu₁ : u 1 ≠ 0 := fun h => by simpa [h] using hu.left
  have hv₁ : v 1 ≠ 0 := fun h => by simpa [h] using hv.left
  obtain ⟨m, hm, hm'⟩ : ∃ m : ℂ, v 1 / u 1 = m * m ∧ 0 ≤ m.re := by
    obtain ⟨m, hm⟩ := IsAlgClosed.exists_eq_mul_self (v 1 / u 1)
    rcases le_total 0 m.re with h | h
    exacts [⟨m, hm, h⟩, ⟨-m, by simpa using hm, by simpa using h⟩]
  have hm₀ : m ≠ 0 := fun h => div_ne_zero hv₁ hu₁ (by simp [hm, h])
  obtain ⟨ψ₁, h₁, h₁'⟩ := hu.exists_homeomorph_smul hm₀ hm' hH hc hz hp
  obtain ⟨ψ₂, h₂, h₂'⟩ := (hu.smul hm₀).exists_homeomorph_smul hm₀ hm' hH hc hp hp
  have e : (m • m • u) 1 = v 1 := by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← hm, div_mul_cancel₀ _ hu₁]
  obtain ⟨ψ₃, h₃, h₃'⟩ := exists_homeomorph_of_sameRay (u := m • m • u) (v := v) hH hc hp hp
    fun t ht => by
      have hw := (hu.smul hm₀).smul hm₀
      have e' (i) : (lineMap ((m • m • u) i) (v i) t / lineMap ((m • m • u) 1) (v 1) t).im =
          (1 - t) * ((m • m • u) i / (m • m • u) 1).im + t * (v i / v 1).im := by
        rw [e, lineMap_same_apply, lineMap_apply_module]
        simp [add_div, mul_div_assoc]
      refine pairwise (u := fun i => lineMap ((m • m • u) i) (v i) t) ⟨?_, ?_⟩
      · rw [e']
        rcases ht.2.eq_or_lt with rfl | h
        · simpa using hv.left
        · have := mul_pos (sub_pos.2 h) hw.left
          nlinarith [mul_nonneg ht.1 hv.left.le]
      · rw [e']
        rcases ht.2.eq_or_lt with rfl | h
        · simpa using hv.right
        · have := mul_neg_of_pos_of_neg (sub_pos.2 h) hw.right
          nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.1 hv.right.le]
  refine ⟨(ψ₁.trans ψ₂).trans ψ₃, fun x hx => by simp [h₁ x hx, h₂ x hx, h₃ x hx], ?_⟩
  filter_upwards [h₁', h₂', h₃'] with s k₁ k₂ k₃ i
  simp only [Homeomorph.trans_apply, k₁, k₂, k₃]

end IsFan

/-- Different legs on one line are opposite to each other. -/
theorem exists_eq_neg_smul {a b : ℂ} (h : ¬ SameRay ℝ a b) (h' : a.im * b.re - a.re * b.im = 0) :
    ∃ r : ℝ, 0 < r ∧ a = -r • b := by
  have hb : b ≠ 0 := fun e => h (e ▸ .zero_right a)
  have e : a = (a / b).re • b := by
    rw [Complex.real_smul, ← div_eq_iff hb]
    refine Complex.ext rfl ?_
    rw [Complex.div_im, ← sub_div, h', zero_div, Complex.ofReal_im]
  refine ⟨-(a / b).re, neg_pos.2 (not_le.1 fun h₀ => h ?_), by rwa [neg_neg]⟩
  rw [e]
  exact .sameRay_nonneg_smul_left b h₀

/-- Two different legs are the outer legs of a fan. -/
theorem exists_isFan {a b : ℂ} (h : ¬ SameRay ℝ a b) :
    ∃ m, IsFan ![a, m, b] ∨ IsFan ![b, m, a] := by
  rcases lt_trichotomy (a.im * b.re - a.re * b.im) 0 with h' | h' | h'
  · exact ⟨a + b, .inr (.of_pos (by simp; linarith) (by simp; linarith))⟩
  · obtain ⟨r, hr, rfl⟩ := exists_eq_neg_smul h h'
    have hb : 0 < b.re * b.re + b.im * b.im := Complex.normSq_pos.2 fun e => h (by simp [e])
    exact ⟨Complex.I * b, .inl (.of_pos (by simp; nlinarith) (by simp; nlinarith))⟩
  · exact ⟨a + b, .inl (.of_pos (by simp; linarith) (by simp; linarith))⟩

/-- **Three different legs form a fan** in a suitable order. -/
theorem exists_isFan_comp {u : Fin 3 → ℂ} (h : Pairwise fun i j => ¬ SameRay ℝ (u i) (u j)) :
    ∃ σ : Equiv.Perm (Fin 3), IsFan (u ∘ σ) := by
  let D (i j : Fin 3) : ℝ := (u i).im * (u j).re - (u i).re * (u j).im
  have hD (i j) : D i j = -D j i := by simp only [D]; ring
  have key (σ : Equiv.Perm (Fin 3)) (h₀ : 0 < D (σ 0) (σ 1)) (h₂ : 0 < D (σ 1) (σ 2)) :
      ∃ σ : Equiv.Perm (Fin 3), IsFan (u ∘ σ) := ⟨σ, .of_pos h₀ h₂⟩
  -- two legs on one line are on different sides of the third one
  have hline (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (h₀ : D i j = 0) :
      0 < D j k * D k i := by
    obtain ⟨r, hr, e⟩ := exists_eq_neg_smul (h hij) h₀
    have h₁ : D k i = r * D j k := by
      simp [D, e]
      ring
    have h₂ : D j k ≠ 0 := fun h₂ => by
      obtain ⟨r', hr', e'⟩ := exists_eq_neg_smul (h hjk) h₂
      refine h hik ?_
      rw [e, e', smul_smul, neg_mul_neg]
      exact .sameRay_nonneg_smul_left _ (mul_pos hr hr').le
    rw [h₁]
    nlinarith [mul_pos hr (mul_self_pos.2 h₂)]
  have h₀ := hline 0 1 2 (by decide) (by decide) (by decide)
  have h₁ := hline 1 2 0 (by decide) (by decide) (by decide)
  have h₂ := hline 2 0 1 (by decide) (by decide) (by decide)
  have k₁ : 0 < D 0 1 → 0 < D 1 2 → _ := key 1
  have k₂ : 0 < D 1 2 → 0 < D 2 0 → _ := key (finRotate 3)
  have k₃ : 0 < D 2 0 → 0 < D 0 1 → _ := key (finRotate 3)⁻¹
  have k₄ : 0 < D 2 1 → 0 < D 1 0 → _ := key (Equiv.swap 0 2)
  have k₅ : 0 < D 1 0 → 0 < D 0 2 → _ := key (Equiv.swap 0 1)
  have k₆ : 0 < D 0 2 → 0 < D 2 1 → _ := key (Equiv.swap 1 2)
  rw [hD 2 1, hD 1 0, neg_pos, neg_pos] at k₄
  rw [hD 1 0, hD 0 2, neg_pos, neg_pos] at k₅
  rw [hD 0 2, hD 2 1, neg_pos, neg_pos] at k₆
  rcases lt_trichotomy (D 0 1) 0 with h₃ | h₃ | h₃ <;>
    rcases lt_trichotomy (D 1 2) 0 with h₄ | h₄ | h₄ <;>
      rcases lt_trichotomy (D 2 0) 0 with h₅ | h₅ | h₅ <;>
        first | exact k₁ h₃ h₄ | exact k₂ h₄ h₅ | exact k₃ h₅ h₃ | exact k₄ h₄ h₃ | exact k₅ h₃ h₅ |
          exact k₆ h₅ h₄ | nlinarith [h₀ h₃] | nlinarith [h₁ h₄] | nlinarith [h₂ h₅]

end Jordan
