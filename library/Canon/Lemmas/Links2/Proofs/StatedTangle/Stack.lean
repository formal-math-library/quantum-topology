/-
The stacking products of stated tangles given by framed curves and by bands.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.Relation
import Canon.Lemmas.FieldTheoryResults.RTDefect.LineSqueeze
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Regular
import Canon.Other.Proofs.Skein.Stated.TangleMonoid
import Canon.Published2.StatedTangle.Stack

/-!
# Stacking stated tangles

The product of two stated tangles puts the first above the second. For framed curves in `F × (0, 1)`
the heights of the first are moved above `1 / 2` and those of the second below; for bands in `F × ℝ`
they become positive and negative. Tangles given by bands along framed curves have products of the
same kind.

## Main results

* `Published2.Links.StatedTangle.represents_stack`: the official product represents the product of
  the proofs.
-/

noncomputable section

open Set Filter Canon Canon.Skein Skein Skein.MarkedBridge
open scoped Manifold ContDiff Topology

namespace Published2.Links.StatedTangle

/-! ### Changes of height -/

/-- The line can be squeezed between `0` and `1` with a compact part of this interval left fixed. -/
theorem exists_squeeze_fixing {K : Set ℝ} (hK : IsCompact K) (h : K ⊆ Ioo 0 1) :
    ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧ (∀ y, 0 < deriv s y) ∧ (∀ y, s y ∈ Ioo (0 : ℝ) 1) ∧
      ∀ y ∈ K, s y = y ∧ HasDerivAt s 1 y := by
  obtain ⟨l, r, hl, hlr, hr, hlK⟩ : ∃ l r : ℝ, 0 < l ∧ l < r ∧ r < 1 ∧ K ⊆ Ioo l r := by
    have hK' : IsCompact (insert (1 / 2) K) := hK.insert _
    have h' : insert (1 / 2) K ⊆ Ioo (0 : ℝ) 1 := insert_subset (by norm_num) h
    obtain ⟨m, hm, hmin⟩ := hK'.exists_isLeast ⟨_, mem_insert _ _⟩
    obtain ⟨M, hM, hmax⟩ := hK'.exists_isGreatest ⟨_, mem_insert _ _⟩
    have hmM := hmin hM
    exact ⟨m / 2, (M + 1) / 2, by linarith [(h' hm).1], by linarith [(h' hm).1, (h' hM).2],
      by linarith [(h' hM).2], fun y hy => ⟨by linarith [(h' hm).1, hmin (mem_insert_of_mem _ hy)],
        by linarith [(h' hM).2, hmax (mem_insert_of_mem _ hy)]⟩⟩
  have hd : 0 < r - l := sub_pos.2 hlr
  have hμ : 0 < min l (1 - r) := lt_min hl (by linarith)
  obtain ⟨f, hf, hfd, hfm, hfe⟩ := FieldTheoryResults.RTDefect.exists_squeeze hlr (div_pos hμ hd)
  refine ⟨fun y => l + (r - l) * f y, contDiff_const.add (contDiff_const.mul hf), fun y => ?_,
    fun y => ?_, fun y hy => ?_⟩
  · have := ((hf.differentiable (by simp) y).hasDerivAt.const_mul (r - l)).const_add l
    rw [this.deriv]
    exact mul_pos hd (hfd y)
  · obtain ⟨h1, h2⟩ := hfm y
    have e : (r - l) * (min l (1 - r) / (r - l)) = min l (1 - r) := mul_div_cancel₀ _ hd.ne'
    have h3 := mul_lt_mul_of_pos_left h1 hd
    have h4 := mul_lt_mul_of_pos_left h2 hd
    rw [mul_neg, e] at h3
    rw [mul_add, e] at h4
    constructor <;> linarith [min_le_left l (1 - r), min_le_right l (1 - r)]
  · have key : ∀ x ∈ Ioo l r, l + (r - l) * f x = x := fun x hx => by
      rw [hfe x ⟨hx.1.le, hx.2.le⟩, mul_div_cancel₀ _ hd.ne']
      ring
    exact ⟨key y (hlK hy), (hasDerivAt_id y).congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhds (hlK hy).1 (hlK hy).2) key)⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The differential of a change of height, where it has the speed `a`. -/
theorem hasMFDerivAt_heights {g : ℝ → ℝ} {a : ℝ} {y : F × ℝ} (hg : HasDerivAt g a y.2) :
    HasMFDerivAt thickeningModel thickeningModel (Prod.map (id : F → F) g) y
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).prod
        (a • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)) := by
  have h : HasFDerivAt g (a • ContinuousLinearMap.id ℝ ℝ) y.2 :=
    hg.hasFDerivAt.congr_fderiv (by ext; simp)
  exact (hasMFDerivAt_fst y).prodMk (HasMFDerivAt.comp y h.hasMFDerivAt (hasMFDerivAt_snd y))

/-- A framed point which follows a band does so after a change of height which is affine there. -/
theorem Follows.heights {p : FramedPoint F} {z : F × ℝ} {u v : Vec3} (h : Follows p z u v)
    {g : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hg : g z.2 = a * z.2 + b) :
    Follows (heightMap a b p) (Prod.map id g z) (u.1, a * u.2) (v.1, a * v.2) := by
  refine ⟨?_, fun x y e => h.2 x y ?_⟩
  · show (p.proj.1, a * p.proj.2 + b) = (z.1, g z.2)
    rw [h.1, hg]
  · have e' : (p.vector.1, a * p.vector.2) =
        (x • u.1 + y • v.1, x * (a * u.2) + y * (a * v.2)) := e
    rw [Prod.mk.injEq] at e'
    refine Prod.ext e'.1 (mul_left_cancel₀ ha.ne' (e'.2.trans ?_))
    show _ = a * (x * u.2 + y * v.2)
    ring

/-- A framed point which follows a closed band at its core line does so after a change of height. -/
theorem follows_loop_heights {p : FramedPoint F} {c : ℝ × ℝ → F × ℝ} {q : ℝ × ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) thickeningModel c q)
    (h : Follows p (c q) (loopVel c q) (loopAcross c q)) {g : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hg : g (c q).2 = a * (c q).2 + b) (hd : HasDerivAt g a (c q).2) :
    Follows (heightMap a b p) ((Prod.map id g ∘ c) q) (loopVel (Prod.map id g ∘ c) q)
      (loopAcross (Prod.map id g ∘ c) q) := by
  have e := ((hasMFDerivAt_heights hd).comp q hc.hasMFDerivAt).mfderiv
  have h' := h.heights ha hg
  rwa [show (((loopVel c q).1, a * (loopVel c q).2) : Vec3) = loopVel (Prod.map id g ∘ c) q from
      (DFunLike.congr_fun e ((1 : ℝ), (0 : ℝ))).symm,
    show (((loopAcross c q).1, a * (loopAcross c q).2) : Vec3) = loopAcross (Prod.map id g ∘ c) q
      from (DFunLike.congr_fun e ((0 : ℝ), (1 : ℝ))).symm] at h'

/-- A framed point which follows a band with ends at its core line does so after a change of
height. -/
theorem follows_arc_heights {p : FramedPoint F} {c : ℝ × ℝ → F × ℝ} {q : ℝ × ℝ}
    (hq : q ∈ bandRect) (hc : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) thickeningModel c bandRect q)
    (h : Follows p (c q) (bandVel c q) (bandAcross c q)) {g : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hg : g (c q).2 = a * (c q).2 + b) (hd : HasDerivAt g a (c q).2) :
    Follows (heightMap a b p) ((Prod.map id g ∘ c) q) (bandVel (Prod.map id g ∘ c) q)
      (bandAcross (Prod.map id g ∘ c) q) := by
  have e := ((hasMFDerivAt_heights hd).comp_hasMFDerivWithinAt q
    hc.hasMFDerivWithinAt).mfderivWithin (TangleStack.uniqueMDiffOn_bandRect q hq)
  have h' := h.heights ha hg
  rwa [show (((bandVel c q).1, a * (bandVel c q).2) : Vec3) = bandVel (Prod.map id g ∘ c) q from
      (DFunLike.congr_fun e ((1 : ℝ), (0 : ℝ))).symm,
    show (((bandAcross c q).1, a * (bandAcross c q).2) : Vec3) = bandAcross (Prod.map id g ∘ c) q
      from (DFunLike.congr_fun e ((0 : ℝ), (1 : ℝ))).symm] at h'

/-! ### The product -/

variable [IsManifold (𝓡∂ 2) ∞ F] {α β : Canon.Skein.StatedTangle F}
  {T U W : StatedSurfaceTangle (𝓡∂ 2) F}

/-- Put the bands along the curves of two stated tangles above and below the height `1 / 2`, by
changes of height which on the curves are those of the product. The result runs along the curves of
the product. -/
theorem IsBandsOf.stack (hα : IsBandsOf α T) (hβ : IsBandsOf β U) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContDiff ℝ ∞ g₁) (hd₁ : ∀ y, 0 < deriv g₁ y) (hg₂ : ContDiff ℝ ∞ g₂)
    (hd₂ : ∀ y, 0 < deriv g₂ y) (hsep : ∀ x y, g₁ x ≠ g₂ y)
    (h₁ : ∀ z ∈ α.image, g₁ z.2 = 1 / 2 * z.2 + 1 / 2 ∧ HasDerivAt g₁ (1 / 2) z.2)
    (h₂ : ∀ z ∈ β.image, g₂ z.2 = 1 / 2 * z.2 + 0 ∧ HasDerivAt g₂ (1 / 2) z.2)
    (hW : W.1 = (Prod.map id g₁ '' T.1.1 ∪ Prod.map id g₂ '' U.1.1,
      fun l => Prod.map id g₁ '' T.1.2 l ∪ Prod.map id g₂ '' U.1.2 l)) :
    IsBandsOf (α.stack β) W := by
  obtain ⟨c₁, a₁, hp₁, hT, hl₁, ha₁⟩ := hα
  obtain ⟨c₂, a₂, hp₂, hU, hl₂, ha₂⟩ := hβ
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ((t, 0) : ℝ × ℝ) ∈ bandRect := fun t ht =>
    ⟨ht, by norm_num⟩
  have loop : ∀ {γ : Canon.Skein.StatedTangle F} (i t), (γ.loop i t).proj ∈ γ.image :=
    fun i t => mem_image_of_mem _ (.inl (mem_iUnion.2 ⟨i, mem_range_self t⟩))
  have arc : ∀ {γ : Canon.Skein.StatedTangle F} (j), ∀ t ∈ Icc (0 : ℝ) 1,
      (γ.arc j t).proj ∈ γ.image :=
    fun j t ht => mem_image_of_mem _ (.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ ht⟩))
  refine ⟨Fin.append (fun i => Prod.map id g₁ ∘ c₁ i) (fun i => Prod.map id g₂ ∘ c₂ i),
    Fin.append (fun j => Prod.map id g₁ ∘ a₁ j) (fun j => Prod.map id g₂ ∘ a₂ j),
    TangleStack.isTangleParam_layers hp₁ hp₂ hg₁ hd₁ hg₂ hd₂ fun p _ q _ => hsep p.2 q.2, ?_,
    fun i t => ?_, fun j t ht => ?_⟩
  · rw [hW, hT, hU]
    refine Prod.ext ?_ (funext fun l => ?_)
    · simp only [TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp]
    · simp only [TangleStack.bandEnds_append, TangleStack.bandEnds_comp]
  · induction i using Fin.addCases with
    | left i =>
      have h := h₁ _ (loop i t)
      rw [(hl₁ i t).1] at h
      simpa only [Fin.append_left] using follows_loop_heights
        ((hp₁.1.1.1 i).mdifferentiable (by simp) _) (hl₁ i t) one_half_pos h.1 h.2
    | right i =>
      have h := h₂ _ (loop i t)
      rw [(hl₂ i t).1] at h
      simpa only [Fin.append_right] using follows_loop_heights
        ((hp₂.1.1.1 i).mdifferentiable (by simp) _) (hl₂ i t) one_half_pos h.1 h.2
  · induction j using Fin.addCases with
    | left j =>
      have h := h₁ _ (arc j t ht)
      rw [(ha₁ j t ht).1] at h
      simpa only [Fin.append_left] using follows_arc_heights (hmem t ht)
        ((hp₁.1.2.1 j).mdifferentiableOn (by simp) _ (hmem t ht)) (ha₁ j t ht) one_half_pos h.1 h.2
    | right j =>
      have h := h₂ _ (arc j t ht)
      rw [(ha₂ j t ht).1] at h
      simpa only [Fin.append_right] using follows_arc_heights (hmem t ht)
        ((hp₂.1.2.1 j).mdifferentiableOn (by simp) _ (hmem t ht)) (ha₂ j t ht) one_half_pos h.1 h.2

/-- **Stacking.** If up to isotopy the bands of the official tangles `T` and `U` run along the
framed curves of `α` and `β`, then those of the official product of `T` and `U` run along the framed
curves of the product of `α` and `β`, and the ends have the same states. -/
theorem represents_stack (hα : Represents α T) (hβ : Represents β U) :
    Represents (α.stack β) (Published2.StatedTangle.stack T U) := by
  obtain ⟨α', T', iα, hα', n₁, m₁, c₁, a₁, σ₁, hs₁, ht₁, e₁, e₁'⟩ := hα
  obtain ⟨β', U', iβ, hβ', n₂, m₂, c₂, a₂, σ₂, hs₂, ht₂, e₂, e₂'⟩ := hβ
  have hK : ∀ γ : Canon.Skein.StatedTangle F, Prod.snd '' γ.image ⊆ Ioo (0 : ℝ) 1 := by
    rintro γ _ ⟨_, ⟨p, hp | hp, rfl⟩, rfl⟩
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
      exact γ.isTangleBand.loop_height i t
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hp
      exact γ.isTangleBand.arc_height j t ht
  obtain ⟨s, hs, hsd, hsm, hfix⟩ := exists_squeeze_fixing
    ((α'.isCompact_image.image continuous_snd).union (β'.isCompact_image.image continuous_snd))
    (union_subset (hK α') (hK β'))
  have hd : ∀ b y, HasDerivAt (fun y => 1 / 2 * s y + b) (1 / 2 * deriv s y) y := fun b y =>
    ((hs.differentiable (by simp) y).hasDerivAt.const_mul _).add_const b
  have hg : ∀ b, ContDiff ℝ ∞ fun y => 1 / 2 * s y + b := fun b =>
    (contDiff_const.mul hs).add contDiff_const
  have hgd : ∀ b y, 0 < deriv (fun y => 1 / 2 * s y + b) y := fun b y => by
    rw [(hd b y).deriv]
    exact mul_pos one_half_pos (hsd y)
  have hval : ∀ b, ∀ y ∈ Prod.snd '' α'.image ∪ Prod.snd '' β'.image,
      1 / 2 * s y + b = 1 / 2 * y + b ∧ HasDerivAt (fun y => 1 / 2 * s y + b) (1 / 2) y :=
    fun b y hy => ⟨by rw [(hfix y hy).1], by
      simpa [(hfix y hy).2.deriv] using hd b y⟩
  have hsep : ∀ x y, 1 / 2 * s x + 1 / 2 ≠ 1 / 2 * s y + 0 := fun x y => by
    have h1 := (hsm x).1
    have h2 := (hsm y).2
    intro h
    linarith
  refine ⟨α'.stack β', ⟨_, TangleStack.isStatedTangle_layers T'.2 U'.2 (hg (1 / 2)) (hgd (1 / 2))
    (hg 0) (hgd 0) hsep⟩, StatedTangle.isIsotopic_stack iα iβ,
    hα'.stack hβ' (hg _) (hgd _) (hg _) (hgd _) hsep
      (fun z hz => hval _ _ (.inl (mem_image_of_mem _ hz)))
      (fun z hz => hval _ _ (.inr (mem_image_of_mem _ hz))) rfl, ?_⟩
  -- the isotopies of the factors and the changes of height at the same time
  obtain ⟨hs', ht'⟩ := TangleStack.layers_deformation hs₁ ht₁ hs₂ ht₂
    (H₁ := Height.mix (fun y => 1 / 2 * s y + 1 / 2) Height.up)
    (H₂ := Height.mix (fun y => 1 / 2 * s y + 0) Height.down)
    (Height.contDiff_mix (hg _) Height.contDiff_up)
    (Height.deriv_mix_pos ((hg _).differentiable (by simp))
      (Height.contDiff_up.differentiable (by simp)) (hgd _) Height.deriv_up_pos)
    (Height.contDiff_mix (hg _) Height.contDiff_down)
    (Height.deriv_mix_pos ((hg _).differentiable (by simp))
      (Height.contDiff_down.differentiable (by simp)) (hgd _) Height.deriv_down_pos)
    fun u _ p _ q _ => ne_of_gt ((Height.mix_lt (a := 1 / 2) (b := 0)
      (by linarith [(hsm q.2).2]) (Height.down_neg _) u).trans (Height.lt_mix
        (by linarith [(hsm p.2).1]) (Height.up_pos _) u))
  refine ⟨n₁ + n₂, m₁ + m₂, _, _, Fin.append σ₁ σ₂, hs', ht', ?_, ?_⟩
  · simp only [e₁, e₂, funext (Height.mix_zero _ _), TangleStack.bandSystemSet_append,
      TangleStack.bandSystemSet_comp, funext (TangleStack.bandEnds_append _ _ _ _),
      TangleStack.bandEnds_comp]
  · show (Prod.map id Height.up '' T.1.1 ∪ Prod.map id Height.down '' U.1.1,
      fun l => Prod.map id Height.up '' T.1.2 l ∪ Prod.map id Height.down '' U.1.2 l) = _
    simp only [e₁', e₂', funext (Height.mix_one _ _), TangleStack.bandSystemSet_append,
      TangleStack.bandSystemSet_comp, funext (TangleStack.bandEnds_append _ _ _ _),
      TangleStack.bandEnds_comp]

end Published2.Links.StatedTangle
