/-
Monotone configurations of strands in the cylinder and the official pure braids in a box.
-/
import Canon.Lemmas.LinkHomotopy.Monotone
import Canon.Lemmas.Tangle.PureBraidSet
import Canon.Other.Proofs.Lemmas.Analysis.SmoothExtension
import Canon.Tangle.PureBraidSet

/-!
# Monotone configurations and pure braids

A configuration of strands in the cylinder is monotone when the height of every strand is its
parameter.  An official pure braid is a subset of a box that consists of smooth strands nowhere
tangent to a horizontal plane.  For points on the real axis the two notions agree: a configuration
fills a pure braid exactly when its strands are those of a monotone configuration of smooth
strands, and that configuration is unique.

## Main results

* `isPureBraidSet_iff`: the configurations whose strands form a pure braid.
* `isPureBraidSet_iff_isSmooth`: a monotone configuration is a pure braid when it is smooth.
* `existsUnique_isMonotone`: every pure braid comes from one monotone configuration.
-/

open Set Function
open LinkHomotopy
open scoped unitInterval ContDiff

noncomputable section

namespace Published2.Links.PureBraid

variable {n : ℕ}

/-! ### The strands of a configuration -/

/-- The strands are smooth up to their end points. -/
def IsSmooth {p : Fin n → ℂ} (c : Config p) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (c.curve i) (Icc 0 1)

/-- The points of a configuration. -/
def support {p : Fin n → ℂ} (c : Config p) : Set (ℂ × ℝ) :=
  ⋃ i, range (c.path i)

/-- Configurations over the same points with the same support have the same strands. -/
theorem range_eq_of_support_eq {p : Fin n → ℂ} {c c' : Config p} (h : support c = support c')
    (i : Fin n) : range (c.path i) = range (c'.path i) := by
  have key : ∀ {c c' : Config p}, support c = support c' →
      range (c.path i) ⊆ range (c'.path i) := by
    intro c c' h
    have hcl : ∀ j, IsClosed (range (c'.path j)) := fun j =>
      (isCompact_range (c'.path j).continuous).isClosed
    have hpre : IsPreconnected (range (c.path i)) := isPreconnected_range (c.path i).continuous
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 hpre (range (c'.path i))
      (⋃ j : {j // j ≠ i}, range (c'.path j)) (hcl i) (isClosed_iUnion_of_finite fun j => hcl j)
      ?_ ?_).resolve_right fun hsub => ?_
    · intro q hq
      obtain ⟨j, hj⟩ := mem_iUnion.1 (h ▸ mem_iUnion.2 ⟨i, hq⟩ : q ∈ support c')
      rcases eq_or_ne j i with rfl | hji
      · exact Or.inl hj
      · exact Or.inr (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩)
    · refine eq_empty_of_forall_notMem ?_
      rintro q ⟨-, ⟨s, rfl⟩, hq⟩
      obtain ⟨⟨j, hj⟩, t, ht⟩ := mem_iUnion.1 hq
      exact c'.path_ne j i hj t s ht
    · obtain ⟨⟨j, hj⟩, t, ht⟩ := mem_iUnion.1 (hsub ⟨0, rfl⟩)
      exact c'.path_ne j i hj t 0 (by rw [ht, Path.source, Path.source])
  exact (key h).antisymm (key h.symm)

/-- A monotone configuration is determined by its support. -/
theorem eq_of_support_eq {p : Fin n → ℂ} {c c' : Config p} (hc : c.IsMonotone)
    (hc' : c'.IsMonotone) (h : support c = support c') : c = c' := by
  ext1 i t
  obtain ⟨s, hs⟩ := (range_eq_of_support_eq h i).subset ⟨t, rfl⟩
  obtain rfl : s = t := Subtype.ext ((hc' i s).symm.trans ((congrArg Prod.snd hs).trans (hc i t)))
  exact hs.symm

/-! ### The cylinder and the box -/

/-- The affine map of the cylinder to the box `[w₀, w₀ + 1] × [-1, 1] × [h₀, h₁]` which multiplies
the disc by `r`, sends its real axis to the plane `y = 0` and the axis of the cylinder to that of
the box. -/
def place (r w₀ h₀ h₁ : ℝ) (q : ℂ × ℝ) : ℝ × ℝ × ℝ :=
  (w₀ + 1 / 2 + r * q.1.re, r * q.1.im, h₀ + (h₁ - h₀) * q.2)

variable {r w₀ h₀ h₁ : ℝ}

/-- The map of the cylinder to the box is injective. -/
theorem injective_place (hr : 0 < r) (hh : h₀ < h₁) : Injective (place r w₀ h₀ h₁) := by
  intro q q' e
  have e1 : w₀ + 1 / 2 + r * q.1.re = w₀ + 1 / 2 + r * q'.1.re := congrArg Prod.fst e
  have e2 : r * q.1.im = r * q'.1.im := congrArg (fun u : ℝ × ℝ × ℝ => u.2.1) e
  have e3 : h₀ + (h₁ - h₀) * q.2 = h₀ + (h₁ - h₀) * q'.2 :=
    congrArg (fun u : ℝ × ℝ × ℝ => u.2.2) e
  exact Prod.ext (Complex.ext (mul_left_cancel₀ hr.ne' (add_left_cancel e1))
    (mul_left_cancel₀ hr.ne' e2)) (mul_left_cancel₀ (sub_pos.2 hh).ne' (add_left_cancel e3))

/-! ### From monotone configurations to pure braids -/

/-- A monotone configuration of smooth strands over real points, placed in the box so that it stays
off the vertical faces, is an official pure braid. -/
theorem isPureBraidSet_of_isMonotone (hr : 0 < r) (hh : h₀ < h₁) {x : Fin n → ℝ}
    {b : Config fun i => (x i : ℂ)} (hb : b.IsMonotone) (hs : IsSmooth b)
    (hbox : ∀ i t, |r * (b.path i t).1.re| < 1 / 2 ∧ |r * (b.path i t).1.im| < 1) :
    TangleB.IsPureBraidSet w₀ (w₀ + 1) h₀ h₁ (fun i => w₀ + 1 / 2 + r * x i)
      (place r w₀ h₀ h₁ '' support b) := by
  have hH : 0 < h₁ - h₀ := sub_pos.2 hh
  choose γ hγ hγb using fun i => Canon.exists_contDiff_eqOn_Icc zero_lt_one (hs i)
  have hγc : ∀ i (t : I), γ i t = b.path i t := fun i t =>
    (hγb i t.2).trans (Config.curve_coe b i t)
  let g : Fin n → ℝ → ℝ × ℝ × ℝ := fun i s =>
    (1 / 2 + r * (γ i s).1.re, r * (γ i s).1.im, (h₁ - h₀) * s)
  have hre : ∀ i, ContDiff ℝ ∞ fun s => (γ i s).1.re := fun i =>
    Complex.reCLM.contDiff.comp (contDiff_fst.comp (hγ i))
  have him : ∀ i, ContDiff ℝ ∞ fun s => (γ i s).1.im := fun i =>
    Complex.imCLM.contDiff.comp (contDiff_fst.comp (hγ i))
  have hg : ∀ i, ContDiff ℝ ∞ (g i) := fun i =>
    (contDiff_const.add (contDiff_const.mul (hre i))).prodMk
      ((contDiff_const.mul (him i)).prodMk (contDiff_const.mul contDiff_id))
  have hd : ∀ i t, (deriv (g i) t).2.2 = h₁ - h₀ := fun i t => by
    have e1 : HasDerivAt (fun s => (g i s).2.2) (deriv (g i) t).2.2 t :=
      (((hg i).differentiable (by simp)) t).hasDerivAt.snd.snd
    have e2 : HasDerivAt (fun s => (h₁ - h₀) * s) (h₁ - h₀) t :=
      ((hasDerivAt_id t).const_mul (h₁ - h₀)).congr_deriv (mul_one _)
    exact e1.unique e2
  have hγ0 : ∀ i, γ i 0 = ((x i : ℂ), 0) := fun i => (hγc i 0).trans (b.path i).source
  have hγ1 : ∀ i, γ i 1 = ((x i : ℂ), 1) := fun i => (hγc i 1).trans (b.path i).target
  have hx : ∀ i, |r * x i| < 1 / 2 := fun i => by simpa using (hbox i 0).1
  let T : TangleB n 0 := TangleB.ofStrands 1 (h₁ - h₀) one_pos hH g hg
    (fun i t _ h => hH.ne' (by rw [← hd i t, h]; rfl))
    (fun i i' t ht t' ht' h => by
      obtain rfl : t = t' :=
        mul_left_cancel₀ hH.ne' (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h)
      refine ⟨?_, rfl⟩
      by_contra hii
      have e1 : 1 / 2 + r * (γ i t).1.re = 1 / 2 + r * (γ i' t).1.re := congrArg Prod.fst h
      have e2 : r * (γ i t).1.im = r * (γ i' t).1.im :=
        congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h
      refine b.path_ne i i' hii ⟨t, ht⟩ ⟨t, ht⟩ (Prod.ext (Complex.ext ?_ ?_) (by rw [hb, hb])) <;>
        rw [← hγc, ← hγc]
      · exact mul_left_cancel₀ hr.ne' (add_left_cancel e1)
      · exact mul_left_cancel₀ hr.ne' e2)
    (fun i t ht => by
      have h1 := abs_lt.1 (hbox i ⟨t, ht.1.le, ht.2.le⟩).1
      have h2 := abs_lt.1 (hbox i ⟨t, ht.1.le, ht.2.le⟩).2
      rw [← hγc] at h1 h2
      refine ⟨?_, ?_, h2.1, h2.2, mul_pos hH ht.1, ?_⟩
      · show 0 < 1 / 2 + r * (γ i t).1.re
        linarith [h1.1]
      · show 1 / 2 + r * (γ i t).1.re < 1
        linarith [h1.2]
      · show (h₁ - h₀) * t < h₁ - h₀
        nlinarith [ht.2])
    (fun i => by
      have := abs_lt.1 (hx i)
      refine ⟨?_, ?_, ?_, Or.inl ?_⟩ <;>
        simp only [g, hγ0, Complex.ofReal_re, Complex.ofReal_im] <;> linarith)
    (fun i => by
      have := abs_lt.1 (hx i)
      refine ⟨?_, ?_, ?_, Or.inr ?_⟩ <;>
        simp only [g, hγ1, Complex.ofReal_re, Complex.ofReal_im] <;> linarith)
  have hT : ∀ i, T.arc i = g i := fun _ => rfl
  have hplace : ∀ i (t : I), g i t + (w₀, 0, h₀) = place r w₀ h₀ h₁ (b.path i t) := fun i t => by
    have hbt := hb i t
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show 1 / 2 + r * (γ i t).1.re + w₀ = w₀ + 1 / 2 + r * (b.path i t).1.re
      rw [hγc]; ring
    · show r * (γ i t).1.im + 0 = r * (b.path i t).1.im
      rw [hγc, add_zero]
    · show (h₁ - h₀) * t + h₀ = h₀ + (h₁ - h₀) * (b.path i t).2
      rw [hbt, add_comm]
  have hK : place r w₀ h₀ h₁ '' support b = (fun q => q + (w₀, 0, h₀)) '' T.carrier := by
    rw [TangleB.carrier_eq_iUnion_arc, support, image_iUnion, image_iUnion]
    refine iUnion_congr fun i => ?_
    ext q
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨g i t, ⟨t, t.2, rfl⟩, hplace i t⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨_, ⟨⟨t, ht⟩, rfl⟩, (hplace i ⟨t, ht⟩).symm⟩
  refine ⟨⟨by ring, T, (add_sub_cancel_left w₀ 1).symm, rfl, hK, fun i => ?_⟩, T,
    (add_sub_cancel_left w₀ 1).symm, rfl, hK, fun i t _ => by rw [hT, hd]; exact hH.ne'⟩
  have e0 := hplace i 0
  have e1 := hplace i 1
  rw [Path.source] at e0
  rw [Path.target] at e1
  rw [hT, show g i 0 + (w₀, 0, h₀) = _ from e0, show g i 1 + (w₀, 0, h₀) = _ from e1, pair_comm]
  simp [place]

/-! ### From pure braids to monotone configurations -/

/-- A smooth strand that descends from the height `H` to the height `0` and is nowhere horizontal
can be parametrised by the part of the height it has lost. -/
theorem exists_isIncrDiffeo {H : ℝ} (hH : 0 < H) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (h0 : h 0 = H)
    (h1 : h 1 = 0) (hd : ∀ t ∈ Icc (0 : ℝ) 1, deriv h t ≠ 0) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ τ 0 = 1 ∧ τ 1 = 0 ∧ (∀ s ∈ Icc (0 : ℝ) 1, τ s ∈ Icc (0 : ℝ) 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, h (τ s) = H * s) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, τ s = u := by
  have hcont : Continuous (deriv h) := hh.continuous_deriv (by simp)
  have hneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv (fun s => H - h s) t := by
    intro t ht
    rw [deriv_const_sub]
    refine neg_pos.2 (lt_of_not_ge fun hge => ?_)
    obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope h (zero_lt_one' ℝ) hh.continuous.continuousOn
      (hh.differentiable (by simp)).differentiableOn
    rw [h0, h1, sub_zero, div_one, zero_sub] at hcd
    obtain ⟨u, hu, hu0⟩ := isPreconnected_Icc.intermediate_value (Ioo_subset_Icc_self hc) ht
      hcont.continuousOn ⟨by rw [hcd]; linarith, hge⟩
    exact hd u hu hu0
  obtain ⟨G, hG, hGe⟩ := TangleB.IsIncrDiffeo.exists_extension zero_le_one isOpen_univ
    (subset_univ _) (contDiff_const.sub hh).contDiffOn hneg
  have hG0 : G 0 = 0 := (hGe (by simp)).trans (by simp [h0])
  have hG1 : G 1 = H := (hGe (by simp)).trans (by simp [h1])
  have hmem : ∀ c ∈ Icc (0 : ℝ) H, invFun G c ∈ Icc (0 : ℝ) 1 := fun c hc =>
    ⟨hG.strictMono.le_iff_le.1 (by rw [hG0, hG.apply_invFun]; exact hc.1),
      hG.strictMono.le_iff_le.1 (by rw [hG1, hG.apply_invFun]; exact hc.2)⟩
  have hc : ∀ s ∈ Icc (0 : ℝ) 1, H * (1 - s) ∈ Icc 0 H := fun s hs =>
    ⟨mul_nonneg hH.le (by linarith [hs.2]), by nlinarith [hs.1]⟩
  refine ⟨fun s => invFun G (H * (1 - s)), hG.invFun.contDiff.comp (by fun_prop), ?_, ?_,
    fun s hs => hmem _ (hc s hs), fun s hs => ?_, fun u hu => ?_⟩
  · simp only [sub_zero, mul_one]
    rw [← hG1, hG.invFun_apply]
  · simp only [sub_self, mul_zero]
    exact (congrArg _ hG0.symm).trans (hG.invFun_apply 0)
  · have := hGe (hmem _ (hc s hs))
    rw [hG.apply_invFun] at this
    linarith
  · have hGu : G u ∈ Icc 0 H :=
      ⟨hG0 ▸ hG.strictMono.monotone hu.1, hG1 ▸ hG.strictMono.monotone hu.2⟩
    refine ⟨1 - G u / H, ⟨sub_nonneg.2 ((div_le_one hH).2 hGu.2), sub_le_self _
      (div_nonneg hGu.1 hH.le)⟩, ?_⟩
    simp only [sub_sub_cancel, mul_div_cancel₀ _ hH.ne']
    exact hG.invFun_apply u

/-- The box of an official pure braid has positive height. -/
theorem lt_of_isPureBraidSet {w₁ : ℝ} {y : Fin n → ℝ} {K : Set (ℝ × ℝ × ℝ)}
    (hK : TangleB.IsPureBraidSet w₀ w₁ h₀ h₁ y K) : h₀ < h₁ := by
  obtain ⟨-, T, -, hT, -, -⟩ := hK
  exact sub_pos.1 (hT ▸ T.height_pos)

/-- An official pure braid that lies in the placed cylinder is a monotone configuration of smooth
strands. -/
theorem exists_isMonotone (hr : 0 < r) {x : Fin n → ℝ} {K : Set (ℝ × ℝ × ℝ)}
    (hK : TangleB.IsPureBraidSet w₀ (w₀ + 1) h₀ h₁ (fun i => w₀ + 1 / 2 + r * x i) K)
    (hKc : K ⊆ place r w₀ h₀ h₁ '' DiscStringLink.cylinder) :
    ∃ b : Config fun i => (x i : ℂ), b.IsMonotone ∧ IsSmooth b ∧
      place r w₀ h₀ h₁ '' support b = K := by
  have hh : h₀ < h₁ := lt_of_isPureBraidSet hK
  obtain ⟨⟨-, T, hTw, hTh, hTK, hends⟩, T₀, hw₀, hh₀, hK₀, hd₀⟩ := hK
  have hd := TangleB.deriv_height_ne_zero_of_carrier_eq (hw₀.trans hTw.symm) (hh₀.trans hTh.symm)
    ((add_left_injective _).image_injective (hK₀.symm.trans hTK)) hd₀
  have hH : 0 < h₁ - h₀ := sub_pos.2 hh
  -- the same set, run through downwards
  obtain ⟨S, hSw, hSh, hST, hS⟩ := T.exists_descending_carrier_eq (fun i => 1 / 2 + r * x i)
    fun i => by
      have e := congrArg (fun A => (fun q : ℝ × ℝ × ℝ => q - (w₀, 0, h₀)) '' A) (hends i)
      simp only [image_pair, add_sub_cancel_right] at e
      have e' : ∀ h, ((w₀ + 1 / 2 + r * x i, 0, h) : ℝ × ℝ × ℝ) - (w₀, 0, h₀) =
          (1 / 2 + r * x i, 0, h - h₀) := fun h =>
        Prod.ext (by show w₀ + 1 / 2 + r * x i - w₀ = _; ring) (Prod.ext (sub_zero _) rfl)
      rw [e, hTh, e', e', sub_self]
  have hdS := TangleB.deriv_height_ne_zero_of_carrier_eq hSw.symm hSh.symm hST.symm hd
  rw [hTh] at hS
  choose τ hτ hτ0 hτ1 hτm hτh hτs using fun i => exists_isIncrDiffeo hH
    (contDiff_snd.comp (contDiff_snd.comp (S.arc_contDiff i)))
    (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (hS i).1)
    (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (hS i).2) fun t ht => by
      rw [show deriv (Prod.snd ∘ Prod.snd ∘ S.arc i) t = (deriv (S.arc i) t).2.2 from
        (S.hasDerivAt_arc_height i t).deriv]
      exact hdS i t ht
  let g : Fin n → ℝ → ℝ × ℝ × ℝ := fun i s => S.arc i (τ i s)
  have hg : ∀ i, ContDiff ℝ ∞ (g i) := fun i => (S.arc_contDiff i).comp (hτ i)
  let z : Fin n → ℝ → ℂ := fun i s =>
    Complex.equivRealProdCLM.symm (((g i s).1 - 1 / 2) / r, (g i s).2.1 / r)
  have hz : ∀ i, ContDiff ℝ ∞ (z i) := fun i => Complex.equivRealProdCLM.symm.contDiff.comp
    ((((contDiff_fst.comp (hg i)).sub contDiff_const).div_const r).prodMk
      ((contDiff_fst.comp (contDiff_snd.comp (hg i))).div_const r))
  have hplace : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      place r w₀ h₀ h₁ (z i s, s) = g i s + (w₀, 0, h₀) := fun i s hs => by
    have hz := hτh i s hs
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show w₀ + 1 / 2 + r * (((g i s).1 - 1 / 2) / r) = (g i s).1 + w₀
      rw [mul_div_cancel₀ _ hr.ne']
      ring
    · show r * ((g i s).2.1 / r) = (g i s).2.1 + 0
      rw [mul_div_cancel₀ _ hr.ne', add_zero]
    · show h₀ + (h₁ - h₀) * s = (g i s).2.2 + h₀
      rw [← hz, add_comm]
      rfl
  have hKz : K = ⋃ i, (fun s => place r w₀ h₀ h₁ (z i s, s)) '' Icc 0 1 := by
    rw [hTK, ← hST, TangleB.carrier_eq_iUnion_arc, image_iUnion]
    refine iUnion_congr fun i => ?_
    ext q
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      obtain ⟨s, hs, rfl⟩ := hτs i u hu
      exact ⟨s, hs, hplace i s hs⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨_, ⟨τ i s, hτm i s hs, rfl⟩, (hplace i s hs).symm⟩
  have hend : ∀ i s, (s = 0 ∨ s = 1) → z i s = x i := by
    intro i s hs
    have e : (g i s).1 = 1 / 2 + r * x i ∧ (g i s).2.1 = 0 := by
      rcases hs with rfl | rfl
      · simp only [g, hτ0, (hS i).2, and_self]
      · simp only [g, hτ1, (hS i).1, and_self]
    refine Complex.ext ?_ ?_
    · show ((g i s).1 - 1 / 2) / r = x i
      rw [e.1, add_sub_cancel_left, mul_div_cancel_left₀ _ hr.ne']
    · show (g i s).2.1 / r = 0
      rw [e.2, zero_div]
  let b : Config fun i => (x i : ℂ) := Config.ofPlanar
    (fun i => ⟨fun t => z i t, (hz i).continuous.comp continuous_subtype_val⟩)
    (fun i => hend i 0 (Or.inl rfl)) (fun i => hend i 1 (Or.inr rfl))
    (fun i t => by
      have hmem : place r w₀ h₀ h₁ (z i t, t) ∈ K := by
        rw [hKz]
        exact mem_iUnion.2 ⟨i, t, t.2, rfl⟩
      obtain ⟨q, hq, e⟩ := hKc hmem
      rw [injective_place hr hh e] at hq
      exact hq.1)
    (fun i j hij t e => hij (S.arc_injective i j _ (hτm i t t.2) _ (hτm j t t.2)
      (add_right_cancel ((hplace i t t.2).symm.trans
        ((congrArg (fun w => place r w₀ h₀ h₁ (w, t)) e).trans (hplace j t t.2))))).1)
  refine ⟨b, fun _ _ => rfl, fun i => ?_, ?_⟩
  · exact ((hz i).prodMk contDiff_id).contDiffOn.congr fun s hs => Config.curve_coe b i ⟨s, hs⟩
  · rw [hKz, support, image_iUnion]
    refine iUnion_congr fun i => ?_
    ext q
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, t.2, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨_, ⟨⟨s, hs⟩, rfl⟩, rfl⟩

/-! ### The two notions -/

/-- The points of a configuration lie in the cylinder. -/
theorem support_subset {p : Fin n → ℂ} (c : Config p) : support c ⊆ DiscStringLink.cylinder := by
  refine iUnion_subset fun i => ?_
  rintro _ ⟨t, rfl⟩
  exact c.mem i t

/-- Let a configuration over points of the real axis be placed in a box, with its cylinder off the
vertical faces.  It is an official pure braid exactly when its strands are those of a monotone
configuration with smooth strands. -/
theorem isPureBraidSet_iff (hr : 0 < r) (hr' : r < 1 / 2) (hh : h₀ < h₁) {x : Fin n → ℝ}
    (c : Config fun i => (x i : ℂ)) :
    TangleB.IsPureBraidSet w₀ (w₀ + 1) h₀ h₁ (fun i => w₀ + 1 / 2 + r * x i)
        (place r w₀ h₀ h₁ '' support c) ↔
      ∃ b : Config fun i => (x i : ℂ), b.IsMonotone ∧ IsSmooth b ∧
        ∀ i, range (b.path i) = range (c.path i) := by
  constructor
  · intro h
    obtain ⟨b, hb, hs, e⟩ := exists_isMonotone hr h (image_mono (support_subset c))
    exact ⟨b, hb, hs, range_eq_of_support_eq ((injective_place hr hh).image_injective e)⟩
  · rintro ⟨b, hb, hs, e⟩
    rw [show support c = support b from iUnion_congr fun i => (e i).symm]
    refine isPureBraidSet_of_isMonotone hr hh hb hs fun i t => ?_
    have h1 := mem_closedBall_zero_iff.1 (b.mem i t).1
    have h2 := Complex.abs_re_le_norm (b.path i t).1
    have h3 := Complex.abs_im_le_norm (b.path i t).1
    rw [abs_mul, abs_mul, abs_of_pos hr]
    constructor <;> nlinarith

/-- A monotone configuration over points of the real axis, placed in a box with its cylinder off the
vertical faces, is an official pure braid exactly when its strands are smooth. -/
theorem isPureBraidSet_iff_isSmooth (hr : 0 < r) (hr' : r < 1 / 2) (hh : h₀ < h₁) {x : Fin n → ℝ}
    {c : Config fun i => (x i : ℂ)} (hc : c.IsMonotone) :
    TangleB.IsPureBraidSet w₀ (w₀ + 1) h₀ h₁ (fun i => w₀ + 1 / 2 + r * x i)
      (place r w₀ h₀ h₁ '' support c) ↔ IsSmooth c := by
  rw [isPureBraidSet_iff hr hr' hh]
  refine ⟨fun ⟨b, hb, hs, e⟩ => ?_, fun hs => ⟨c, hc, hs, fun _ => rfl⟩⟩
  rwa [eq_of_support_eq hc hb (iUnion_congr fun i => (e i).symm)]

/-- Every official pure braid, in any box, consists of the strands of exactly one monotone
configuration, placed with the cylinder around the box; the strands are smooth. -/
theorem existsUnique_isMonotone {w₁ : ℝ} {y : Fin n → ℝ} {K : Set (ℝ × ℝ × ℝ)}
    (hK : TangleB.IsPureBraidSet w₀ w₁ h₀ h₁ y K) :
    ∃! b : Config fun i => (((y i - w₀ - 1 / 2) / 2 : ℝ) : ℂ),
      b.IsMonotone ∧ IsSmooth b ∧ place 2 w₀ h₀ h₁ '' support b = K := by
  obtain rfl : w₁ = w₀ + 1 := by linarith [hK.1.1]
  have hh := lt_of_isPureBraidSet hK
  have hy : (fun i => w₀ + 1 / 2 + 2 * ((y i - w₀ - 1 / 2) / 2)) = y := funext fun i => by ring
  obtain ⟨b, hb, hs, e⟩ := exists_isMonotone (r := 2) two_pos (by rwa [hy]) fun q hq => by
    obtain ⟨-, T, hTw, hTh, rfl, -⟩ := hK.1
    obtain ⟨q, hq, rfl⟩ := hq
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := T.mem_closedBox_of_mem_carrier hq
    rw [hTw, add_sub_cancel_left] at h2
    rw [hTh] at h6
    have hH := sub_pos.2 hh
    refine ⟨(⟨(q.1 - 1 / 2) / 2, q.2.1 / 2⟩, q.2.2 / (h₁ - h₀)), ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff]
      refine abs_le_of_sq_le_sq' ?_ zero_le_one |>.2
      rw [Complex.sq_norm, Complex.normSq_mk]
      nlinarith
    · exact div_nonneg h5 hH.le
    · exact (div_le_one hH).2 h6
    · refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show w₀ + 1 / 2 + 2 * ((q.1 - 1 / 2) / 2) = q.1 + w₀
        ring
      · show 2 * (q.2.1 / 2) = q.2.1 + 0
        ring
      · show h₀ + (h₁ - h₀) * (q.2.2 / (h₁ - h₀)) = q.2.2 + h₀
        rw [mul_div_cancel₀ _ hH.ne', add_comm]
  exact ⟨b, ⟨hb, hs, e⟩, fun b' ⟨hb', _, e'⟩ =>
    eq_of_support_eq hb' hb ((injective_place two_pos hh).image_injective (e'.trans e.symm))⟩

end Published2.Links.PureBraid
