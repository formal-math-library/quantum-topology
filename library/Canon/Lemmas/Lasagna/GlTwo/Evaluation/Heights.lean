/-
Laws of slabs: they depend only on their ends, and compose.
-/
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Step
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Homotopy

/-!
# Laws of slabs

Two rested monotone paths of heights over one parameter, between two regular heights and moving
together, have one map.  Hence slabs compose and are the identity when their ends agree.

## Main results

* `CappedSystem.pathMap_eq_of_profile`: monotone paths with the same ends have one map.
* `CappedSystem.slab_refl`, `CappedSystem.slab_slab`: identity and composition.
-/

open Set Filter
open scoped ContDiff

noncomputable section

namespace Lasagna.GlTwo.CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type}
  [DecidableEq ι] (X : CappedSystem P ι) {J : Finset ι} {p : P} {a b : ℝ}

/-- The derivative of a path of heights over one parameter. -/
theorem deriv_heightPath {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    deriv (fun s => (p, g s)) t = ((0 : P), deriv g t) :=
  ((hasDerivAt_const t p).prodMk (hg.differentiable (by simp) t).hasDerivAt).deriv

/-- A path of heights is transversal when at each time it moves or is at a regular height. -/
theorem isTransversal_heightPath {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hrest : ∃ ε > 0, (∀ t < ε, g t = g 0) ∧ ∀ t > 1 - ε, g t = g 1)
    (hdom : ∀ t, (p, g t) ∈ (X.family J).dom)
    (h : ∀ t, deriv g t ≠ 0 ∨ (X.family J).IsRegular (p, g t)) :
    (X.family J).IsTransversal fun t => (p, g t) := by
  have hc : ContDiff ℝ ∞ fun t => (p, g t) := contDiff_const.prodMk hg
  obtain ⟨ε, hε, h0, h1⟩ := hrest
  refine ⟨hc, ⟨ε, hε, fun t ht => Prod.ext rfl (h0 t ht), fun t ht => Prod.ext rfl (h1 t ht)⟩, hdom,
    fun U F hF z hz y => ?_⟩
  rcases h z.2 with hd | hr
  · obtain ⟨v, hv⟩ := X.isSurfaceOver' J p U F hF (z.1, g z.2) hz (hdom _) y
    refine ⟨(v.1, v.2 / deriv g z.2), ?_⟩
    rw [LevelFamily.fderiv_comp_pathPoint hc hF hz.1, deriv_heightPath hg]
    show fderiv ℝ F _ ((v.2 / deriv g z.2) • ((0 : P), deriv g z.2), v.1) = y
    rw [show (v.2 / deriv g z.2) • ((0 : P), deriv g z.2) = ((0 : P), v.2) by
      simp [div_mul_cancel₀ _ hd]]
    exact hv
  · obtain ⟨v, hv⟩ := hr.2 U F hF z.1 hz y
    refine ⟨(v, 0), ?_⟩
    rw [LevelFamily.fderiv_comp_pathPoint hc hF hz.1]
    simpa [pathPoint] using hv

variable {k : Type} [Field k] (A : SpaceTheory k) {L M : SpaceLink}

/-- **Monotone paths of heights with the same ends have one map.**  At each time one of them moves
or both are at the same end. -/
theorem pathMap_eq_of_profile {g₀ g₁ : ℝ → ℝ} (hg₀ : ContDiff ℝ ∞ g₀) (hg₁ : ContDiff ℝ ∞ g₁)
    (h₀ : (X.family J).IsTransversal fun t => (p, g₀ t))
    (h₁ : (X.family J).IsTransversal fun t => (p, g₁ t))
    (e0 : g₀ 0 = g₁ 0) (e1 : g₀ 1 = g₁ 1) (hd₀ : ∀ t, 0 ≤ deriv g₀ t) (hd₁ : ∀ t, 0 ≤ deriv g₁ t)
    (hkey : ∀ t, 0 < deriv g₀ t + deriv g₁ t ∨
      (g₀ t = g₁ t ∧ (X.family J).IsRegular (p, g₀ t)))
    (hL₀ : (X.family J).IsLevelLink (p, g₀ 0) L) (hM₀ : (X.family J).IsLevelLink (p, g₀ 1) M)
    (hL₁ : (X.family J).IsLevelLink (p, g₁ 0) L) (hM₁ : (X.family J).IsLevelLink (p, g₁ 1) M)
    (n : ℤ) : A.pathMap h₀ hL₀ hM₀ n = A.pathMap h₁ hL₁ hM₁ n := by
  obtain ⟨S, hS⟩ := LevelFamily.exists_pathCobordism h₀ hL₀ hM₀
  obtain ⟨S', hS'⟩ := LevelFamily.exists_pathCobordism h₁ hL₁ hM₁
  rw [A.pathMap_eq _ _ _ hS, A.pathMap_eq _ _ _ hS']
  obtain ⟨ε, hε, hb, ht⟩ := h₀.2.1
  obtain ⟨ε', hε', hb', ht'⟩ := h₁.2.1
  set H : ℝ → ℝ → P × ℝ := fun u t => (p, (1 - u) * g₀ t + u * g₁ t)
  have hH : ContDiff ℝ ∞ fun q : ℝ × ℝ => H q.1 q.2 :=
    contDiff_const.prodMk (((contDiff_const.sub contDiff_fst).mul (hg₀.comp contDiff_snd)).add
      (contDiff_fst.mul (hg₁.comp contDiff_snd)))
  have hends : ∀ u t, (t < min ε ε' → H u t = H 0 0) ∧
      (1 - min ε ε' < t → H u t = H 0 1) := by
    intro u t
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have a₀ : g₀ t = g₀ 0 := congrArg Prod.snd (hb t (h.trans_le (min_le_left _ _)))
      have a₁ : g₁ t = g₁ 0 := congrArg Prod.snd (hb' t (h.trans_le (min_le_right _ _)))
      simp only [H, a₀, a₁, ← e0]
      exact Prod.ext rfl (by ring)
    · have a₀ : g₀ t = g₀ 1 := congrArg Prod.snd (ht t (by linarith [min_le_left ε ε']))
      have a₁ : g₁ t = g₁ 1 := congrArg Prod.snd (ht' t (by linarith [min_le_right ε ε']))
      simp only [H, a₀, a₁, ← e1]
      exact Prod.ext rfl (by ring)
  have hW : ∀ u ∈ Icc (0 : ℝ) 1, (X.family J).IsTransversal (H u) := by
    rintro u ⟨hu0, hu1⟩
    rcases hu0.eq_or_lt with rfl | hu0'
    · simpa [H] using h₀
    rcases hu1.eq_or_lt with rfl | hu1'
    · simpa [H] using h₁
    refine X.isTransversal_heightPath ((contDiff_const.mul hg₀).add (contDiff_const.mul hg₁))
      ⟨min ε ε', lt_min hε hε', fun t h => ?_, fun t h => ?_⟩ (fun t => ?_) fun t => ?_
    · exact congrArg Prod.snd (((hends u t).1 h).trans ((hends u 0).1 (lt_min hε hε')).symm)
    · exact congrArg Prod.snd (((hends u t).2 h).trans
        ((hends u 1).2 (by linarith [lt_min hε hε'])).symm)
    · have m₀ := h₀.2.2.1 t
      have m₁ := h₁.2.2.1 t
      rcases le_total (g₀ t) (g₁ t) with h | h
      · exact X.mem_dom_of_between m₀ m₁ (by nlinarith) (by nlinarith)
      · exact X.mem_dom_of_between m₁ m₀ (by nlinarith) (by nlinarith)
    · have hd : deriv (fun t => (1 - u) * g₀ t + u * g₁ t) t =
          (1 - u) * deriv g₀ t + u * deriv g₁ t :=
        (((hg₀.differentiable (by simp) t).hasDerivAt.const_mul (1 - u)).add
          ((hg₁.differentiable (by simp) t).hasDerivAt.const_mul u)).deriv
      rcases hkey t with hp | ⟨he, hr⟩
      · left
        rw [hd]
        rcases (hd₀ t).eq_or_lt with h | h
        · rw [← h] at hp ⊢
          exact (by nlinarith : (0 : ℝ) < (1 - u) * 0 + u * deriv g₁ t).ne'
        · exact (by nlinarith [mul_nonneg hu0 (hd₁ t)] :
            (0 : ℝ) < (1 - u) * deriv g₀ t + u * deriv g₁ t).ne'
      · right
        rw [show (1 - u) * g₀ t + u * g₁ t = g₀ t by rw [← he]; ring]
        exact hr
  have hH0 : H 0 = fun t => (p, g₀ t) := by funext t; simp [H]
  have hH1 : H 1 = fun t => (p, g₁ t) := by funext t; simp [H]
  exact congrFun (A.map_isotopic' S S' (LevelFamily.isotopicB_of_homotopy hH hW
    ⟨_, lt_min hε hε', hends⟩ S S' (hH0 ▸ hS) (hH1 ▸ hS'))) n

/-- The heights of a slab. -/
def slabHeight (a b : ℝ) (t : ℝ) : ℝ := a + restProfile t * (b - a)

theorem slabPath_eq (p : P) (a b : ℝ) : slabPath p a b = fun t => (p, slabHeight a b t) := by
  funext t
  simp [slabPath, slabHeight]

theorem contDiff_slabHeight (a b : ℝ) : ContDiff ℝ ∞ (slabHeight a b) :=
  contDiff_const.add (contDiff_restProfile.mul contDiff_const)

theorem deriv_slabHeight (a b t : ℝ) :
    deriv (slabHeight a b) t = deriv restProfile t * (b - a) :=
  (((contDiff_restProfile.differentiable (by simp) t).hasDerivAt.mul_const (b - a)).const_add
    a).deriv

theorem deriv_slabHeight_nonneg {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    0 ≤ deriv (slabHeight a b) t := by
  rw [deriv_slabHeight]
  exact mul_nonneg (deriv_restProfile_nonneg t) (sub_nonneg.2 hab)

/-- A slab between equal heights is a path at rest. -/
theorem slabPath_self (p : P) (a : ℝ) : slabPath p a a = fun _ => (p, a) := by
  funext t
  simp [slabPath]

theorem pathMap_congr {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W : LevelFamily Q}
    {γ γ' : ℝ → Q} (e : γ = γ') (hγ : W.IsTransversal γ) (hL : W.IsLevelLink (γ 0) L)
    (hM : W.IsLevelLink (γ 1) M) (hγ' : W.IsTransversal γ') (hL' : W.IsLevelLink (γ' 0) L)
    (hM' : W.IsLevelLink (γ' 1) M) (n : ℤ) : A.pathMap hγ hL hM n = A.pathMap hγ' hL' hM' n := by
  subst e
  rfl

/-- A slab of height zero is the identity. -/
theorem slab_refl (h h' : X.IsLevel J (p, a)) (n : ℤ) :
    X.slab A le_rfl h h' n = LinearMap.id := by
  rw [slab, pathMap_congr A (slabPath_self p a) _ _ _ h.isRegular.isTransversal_const
    (X.isLevelLink_link h) (X.isLevelLink_link h)]
  exact A.pathMap_const h.isRegular (X.isLevelLink_link h) n

/-- Going from `a` to `b` and then from `b` to `c` along slabs is going from `a` to `c`. -/
theorem pathMap_slab_join {c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (ha : X.IsLevel J (p, a))
    (hb : X.IsLevel J (p, b)) (hc : X.IsLevel J (p, c)) {N : SpaceLink}
    (hL : (X.family J).IsLevelLink (p, a) L) (hM : (X.family J).IsLevelLink (p, b) M)
    (hN : (X.family J).IsLevelLink (p, c) N) (n : ℤ) :
    A.pathMap (X.isTransversal_slabPath hbc hb hc) (by rwa [slabPath_zero])
        (by rwa [slabPath_one]) n ∘ₗ
      A.pathMap (X.isTransversal_slabPath hab ha hb) (L := L) (M := M) (by rwa [slabPath_zero])
        (by rwa [slabPath_one]) n =
      A.pathMap (X.isTransversal_slabPath (hab.trans hbc) ha hc) (L := L) (M := N)
        (by rwa [slabPath_zero]) (by rwa [slabPath_one]) n := by
  have T₁ := X.isTransversal_slabPath hab ha hb
  have T₂ := X.isTransversal_slabPath hbc hb hc
  have T₃ := X.isTransversal_slabPath (hab.trans hbc) ha hc
  have he : slabPath p a b 1 = slabPath p b c 0 := by rw [slabPath_one, slabPath_zero]
  have hj0 : pathJoin (slabPath p a b) (slabPath p b c) 0 = (p, a) := by
    simp only [pathJoin, if_pos (show (0 : ℝ) ≤ 1 / 2 by norm_num), mul_zero, sub_zero,
      slabPath_zero]
  have hj1 : pathJoin (slabPath p a b) (slabPath p b c) 1 = (p, c) := by
    simp only [pathJoin, if_neg (show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num), mul_one,
      show (2 : ℝ) - 1 = 1 by norm_num, slabPath_one]
  rw [← A.pathMap_join T₁ T₂ he (by rwa [slabPath_zero]) (by rwa [slabPath_one])
    (by rwa [slabPath_one]) (by rwa [hj0]) (by rwa [hj1])]
  set g₀ : ℝ → ℝ := fun t => (pathJoin (slabPath p a b) (slabPath p b c) t).2
  have hgj : pathJoin (slabPath p a b) (slabPath p b c) = fun t => (p, g₀ t) := by
    funext t
    refine Prod.ext ?_ rfl
    simp only [pathJoin]
    split_ifs <;> simp [slabPath_eq]
  have hd : ∀ t, deriv g₀ t = if t ≤ 1 / 2 then 2 * deriv (slabHeight a b) (2 * t - 0)
      else 2 * deriv (slabHeight b c) (2 * t - 1) := by
    intro t
    have hev := LevelFamily.eventually_pathJoin T₁ T₂ he t
    have key : ∀ (x y r : ℝ), (∀ᶠ s in nhds t, pathJoin (slabPath p a b) (slabPath p b c) s =
        slabPath p x y (2 * s - r)) → deriv g₀ t = 2 * deriv (slabHeight x y) (2 * t - r) := by
      intro x y r h
      have h1 : g₀ =ᶠ[nhds t] fun s => slabHeight x y (2 * s - r) := by
        filter_upwards [h] with s hs
        show (pathJoin (slabPath p a b) (slabPath p b c) s).2 = _
        rw [hs, slabPath_eq]
      have hl : HasDerivAt (fun s : ℝ => 2 * s - r) 2 t := by
        simpa using ((hasDerivAt_id' t).const_mul 2).sub_const r
      have h2 : HasDerivAt (fun s => slabHeight x y (2 * s - r))
          (deriv (slabHeight x y) (2 * t - r) * 2) t :=
        HasDerivAt.comp (h₂ := slabHeight x y) (h := fun s : ℝ => 2 * s - r) t
          ((contDiff_slabHeight x y).differentiable (by simp) (2 * t - r)).hasDerivAt hl
      rw [h1.deriv_eq, h2.deriv]
      ring
    split_ifs with ht
    · exact key a b 0 (hev.1 ht)
    · exact key b c 1 (hev.2 (le_of_not_ge ht))
  rw [pathMap_congr A hgj _ _ _ (hgj ▸ T₁.join T₂ he) (by rw [← congrFun hgj 0, hj0]; exact hL)
      (by rw [← congrFun hgj 1, hj1]; exact hN),
    pathMap_congr A (slabPath_eq p a c) T₃ _ _ (slabPath_eq p a c ▸ T₃)
      (by rw [← congrFun (slabPath_eq p a c) 0, slabPath_zero]; exact hL)
      (by rw [← congrFun (slabPath_eq p a c) 1, slabPath_one]; exact hN)]
  refine X.pathMap_eq_of_profile A ?_ (contDiff_slabHeight a c) _ _ ?_ ?_ (fun t => ?_)
    (deriv_slabHeight_nonneg (hab.trans hbc)) (fun t => ?_) _ _ _ _ n
  · exact contDiff_snd.comp (T₁.join T₂ he).1
  · simp only [g₀, hj0, slabHeight, restProfile_of_le (show (0 : ℝ) ≤ 1 / 8 by norm_num)]
    ring
  · simp only [g₀, hj1, slabHeight, restProfile_of_ge (show (7 / 8 : ℝ) ≤ 1 by norm_num)]
    ring
  · rw [hd]
    split_ifs
    exacts [mul_nonneg two_pos.le (deriv_slabHeight_nonneg hab _),
      mul_nonneg two_pos.le (deriv_slabHeight_nonneg hbc _)]
  · have hj : g₀ t = if t ≤ 1 / 2 then slabHeight a b (2 * t - 0)
        else slabHeight b c (2 * t - 1) := by
      simp only [g₀, pathJoin]
      split_ifs <;> simp [slabPath_eq]
    have hn : 0 ≤ deriv g₀ t := by
      rw [hd]
      split_ifs
      exacts [mul_nonneg two_pos.le (deriv_slabHeight_nonneg hab _),
        mul_nonneg two_pos.le (deriv_slabHeight_nonneg hbc _)]
    rcases (hab.trans hbc).eq_or_lt with hac | hac
    · subst hac
      obtain rfl : a = b := le_antisymm hab hbc
      refine Or.inr ⟨?_, ?_⟩
      · rw [hj]; split_ifs <;> simp [slabHeight]
      · rw [hj]; split_ifs <;> simpa [slabHeight] using ha.isRegular
    rcases le_or_gt t (1 / 8) with h1 | h1
    · rcases le_or_gt t (1 / 16) with h2 | h2
      · refine Or.inr ?_
        rw [hj, if_pos (by linarith)]
        simp only [slabHeight, restProfile_of_le h1,
          restProfile_of_le (show 2 * t - 0 ≤ 1 / 8 by linarith), zero_mul, add_zero]
        exact ⟨trivial, ha.isRegular⟩
      · rcases hab.eq_or_lt with rfl | hlt
        · refine Or.inr ?_
          rw [hj, if_pos (by linarith)]
          simp only [slabHeight, restProfile_of_le h1, sub_self, mul_zero, zero_mul, add_zero]
          exact ⟨trivial, ha.isRegular⟩
        · refine Or.inl ?_
          rw [hd, if_pos (by linarith)]
          have := deriv_slabHeight_nonneg (hab.trans hbc) t
          rw [deriv_slabHeight a b]
          nlinarith [deriv_restProfile_pos (show 1 / 8 < 2 * t - 0 by linarith) (by linarith)]
    rcases lt_or_ge t (7 / 8) with h2 | h2
    · refine Or.inl ?_
      rw [deriv_slabHeight a c]
      nlinarith [deriv_restProfile_pos h1 h2]
    · rcases le_or_gt (15 / 16) t with h3 | h3
      · refine Or.inr ?_
        rw [hj, if_neg (by linarith)]
        simp only [slabHeight, restProfile_of_ge h2,
          restProfile_of_ge (show 7 / 8 ≤ 2 * t - 1 by linarith), one_mul, add_sub_cancel]
        exact ⟨trivial, hc.isRegular⟩
      · rcases hbc.eq_or_lt with rfl | hlt
        · refine Or.inr ?_
          rw [hj, if_neg (by linarith)]
          simp only [slabHeight, restProfile_of_ge h2, sub_self, mul_zero, one_mul, add_zero,
            add_sub_cancel]
          exact ⟨trivial, hb.isRegular⟩
        · refine Or.inl ?_
          rw [hd, if_neg (by linarith)]
          have := deriv_slabHeight_nonneg (hab.trans hbc) t
          rw [deriv_slabHeight b c]
          nlinarith [deriv_restProfile_pos (show 1 / 8 < 2 * t - 1 by linarith) (by linarith)]

/-- **Slabs compose.** -/
theorem slab_slab {c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (ha : X.IsLevel J (p, a))
    (hb : X.IsLevel J (p, b)) (hc : X.IsLevel J (p, c)) (n : ℤ) :
    X.slab A hbc hb hc n ∘ₗ X.slab A hab ha hb n = X.slab A (hab.trans hbc) ha hc n :=
  X.pathMap_slab_join A hab hbc ha hb hc (X.isLevelLink_link ha) (X.isLevelLink_link hb)
    (X.isLevelLink_link hc) n

end Lasagna.GlTwo.CappedSystem

end
