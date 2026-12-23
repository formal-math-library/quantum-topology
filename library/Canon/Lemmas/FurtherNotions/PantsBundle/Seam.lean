/-
The seam of a surface bundle over the pair of pants.
-/
import Canon.Lemmas.BordismPresentation.Signature.Wall.Additive
import Canon.Lemmas.Manifold.SmallFundamentalCycle
import Canon.Lemmas.NegativeDefiniteFilling.Components.FundamentalCycle
import Canon.Lemmas.FurtherNotions.PantsBundle.Corner

/-!
# The seam of a surface bundle over the pair of pants

A fundamental cycle of the bundle is the sum of a chain in the left part and a chain in the right
part.  The part in the strip of the boundary of the first one has its own boundary over the two
arcs of the outer circle in the strip, where it takes the values of a fundamental cycle of the upper
fibre minus that of the lower one.

The sign is found at a point over the origin, by the outward convention for boundaries of chains,
used once for the left part and once for the upper half of the strip.

## Main results

* `FurtherNotions.PantsBundle.exists_seam`.
-/

open Set Function Module AlgebraicTopology Topology
open BordismPresentation.SignatureLayer
open Bundle (Trivialization)
open Manifold (halfLineCoord halfLineMk)
open PlanarDomain (planeOrientation)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.PantsBundle

section Arc

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {E : Type} [TopologicalSpace E] [ChartedSpace (EuclideanHalfSpace 4) E] {p : E → pants}

/-- The boundary points over the strip lie over the outer circle. -/
theorem norm_eq_of_mem_boundary (hp : ∀ b, ∃ e : Trivialization F p, b ∈ e.baseSet) {x : E}
    (hx : x ∈ (𝓡∂ 4).boundary E) (h : |(p x : ℂ).re| ≤ 1 / 4) : ‖(p x : ℂ)‖ = 3 := by
  have h1 := abs_le.1 h
  rcases (mem_boundary_iff hp x).1 hx with h2 | h2 | h2
  · exact h2
  · have h3 := (le_abs_self _).trans (Complex.abs_re_le_norm ((p x : ℂ) + 1))
    rw [h2, Complex.add_re, Complex.one_re] at h3
    linarith
  · have h3 := (neg_le_abs _).trans (Complex.abs_re_le_norm ((p x : ℂ) - 1))
    rw [h2, Complex.sub_re, Complex.one_re] at h3
    linarith

/-- A cycle over the upper or over the lower arc of the outer circle in the strip has the values of
its image in the fibre over the middle of the arc. -/
theorem linearCombination_push_eq_of_arc (hp : ∀ b, ∃ e : Trivialization F p, b ∈ e.baseSet)
    {R : E → F} {J : pants × F → E} (h : IsStripCoord p R J) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {w : pants} (hw : (w : ℂ) = 3 * ε * Complex.I) {η : C(F, E)} (hη : ∀ y, η y = J (w, y))
    {r : C(↥(leftPart p ∩ rightPart p), F)} (hr : ∀ x, r x = R x)
    {Φ : singularCochain E ℝ (1 + 1)}
    (hΦ : IsVanishingOn (singularCoboundary ℝ E ℝ (1 + 1) Φ)
      ((𝓡∂ 4).boundary E ∩ leftPart p ∩ rightPart p))
    {d : singularChain ↥(leftPart p ∩ rightPart p) (1 + 1)}
    (hd : d ∈ singularChainsIn _ {x : ↥(leftPart p ∩ rightPart p) |
      (x : E) ∈ (𝓡∂ 4).boundary E ∧ 0 ≤ ε * (p x : ℂ).im} (1 + 1))
    (hd0 : singularChainBoundary _ (1 + 1) d = 0) :
    Finsupp.linearCombination ℤ Φ
        (singularChainPush (1 + 1) ((ContinuousMap.id E).restrict _) d) =
      Finsupp.linearCombination ℤ Φ
        (singularChainPush (1 + 1) η (singularChainPush (1 + 1) r d)) := by
  have hpc := continuous_of_trivialization hp
  have hpC : Continuous fun x => (p x : ℂ) := continuous_subtype_val.comp hpc
  set A : Set ↥(leftPart p ∩ rightPart p) :=
    {x | (x : E) ∈ (𝓡∂ 4).boundary E ∧ 0 ≤ ε * (p x : ℂ).im} with hA
  obtain ⟨d', rfl⟩ := hd
  have hd' : singularChainBoundary _ (1 + 1) d' = 0 :=
    singularChainPush_injective _ (f := (ContinuousMap.id ↥(leftPart p ∩ rightPart p)).restrict A)
      Subtype.val_injective (by rw [← singularChainBoundary_singularChainPush, map_zero]; exact hd0)
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hx4 : ∀ x : ↥(leftPart p ∩ rightPart p), |(p x : ℂ).re| < 1 / 4 := fun x =>
    abs_lt.2 ⟨x.2.2.1, x.2.1⟩
  let θ : unitInterval × A → ℝ := fun q => (1 - (q.1 : ℝ)) * (p q.2 : ℂ).re
  have hθ : Continuous θ := (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    (Complex.continuous_re.comp (hpC.comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))
  have hθ4 : ∀ q, |θ q| < 1 / 4 := fun q => by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 q.1.2.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [q.1.2.1])).trans_lt (hx4 q.2)
  have hs : ∀ q, (ε * √(9 - θ q ^ 2)) ^ 2 = 9 - θ q ^ 2 := fun q => by
    have h1 := abs_lt.1 (hθ4 q)
    rw [mul_pow, Real.sq_sqrt (by nlinarith), sq ε, hεε, one_mul]
  have hn : ∀ q, ‖(⟨θ q, ε * √(9 - θ q ^ 2)⟩ : ℂ)‖ = 3 := fun q => by
    rw [Complex.norm_eq_sqrt_sq_add_sq, hs, add_sub_cancel, show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  let g : unitInterval × A → pants := fun q => ⟨⟨θ q, ε * √(9 - θ q ^ 2)⟩, by
    have h1 := abs_lt.1 (hθ4 q)
    refine mem_pants_of_sq (c := 1) (Or.inl rfl) (hn q).le ?_ ?_ <;> rw [hs] <;> nlinarith⟩
  have hg : Continuous g := (Complex.equivRealProdCLM.symm.continuous.comp (hθ.prodMk
    (continuous_const.mul (continuous_const.sub (hθ.pow 2)).sqrt))).subtype_mk _
  let G : C(unitInterval × A, E) := ⟨fun q => J (g q, r q.2), h.continuous_param.comp
    (hg.prodMk (r.continuous.comp (continuous_subtype_val.comp continuous_snd)))⟩
  have hpG : ∀ q, p (G q) = g q := fun q => h.proj_param _ _ (hθ4 q).le
  have hGT : ∀ q, G q ∈ (𝓡∂ 4).boundary E ∩ leftPart p ∩ rightPart p := fun q => by
    have h1 := abs_lt.1 (hθ4 q)
    refine ⟨⟨(mem_boundary_iff hp _).2 (Or.inl (by rw [hpG]; exact hn q)), ?_⟩, ?_, fun h2 => ?_⟩
    · show (p (G q) : ℂ).re < 1 / 4
      rw [hpG]
      exact h1.2
    · rw [hpG]
      exact h1.1
    · rw [hpG] at h2
      have h3 := hs q
      rw [show ε * √(9 - θ q ^ 2) = 0 from h2] at h3
      nlinarith
  have key := linearCombination_singularChainPush_eq_of_homotopy_real G hGT hΦ hd'
  have e0 : homotopySlice G 0 = ((ContinuousMap.id E).restrict (leftPart p ∩ rightPart p)).comp
      ((ContinuousMap.id ↥(leftPart p ∩ rightPart p)).restrict A) := ContinuousMap.ext fun x => by
    show J (g (0, x), r x) = x
    have h1 := norm_eq_of_mem_boundary hp x.2.1 (hx4 x).le
    have h2 : θ (0, x) = (p x : ℂ).re := by simp [θ]
    have h3 : g (0, x) = p x := Subtype.ext (Complex.ext h2 (by
      show ε * √(9 - θ (0, x) ^ 2) = _
      have h4 : 9 - (p x : ℂ).re ^ 2 = (ε * (p x : ℂ).im) ^ 2 := by
        have h5 := Complex.sq_norm (p x : ℂ)
        rw [h1, Complex.normSq_apply] at h5
        rw [mul_pow, sq ε, hεε]
        linarith
      rw [h2, h4, Real.sqrt_sq x.2.2, ← mul_assoc, hεε, one_mul]))
    rw [h3, hr]
    exact h.param_coord _ (hx4 x).le
  have e1 : homotopySlice G 1 = (η.comp r).comp
      ((ContinuousMap.id ↥(leftPart p ∩ rightPart p)).restrict A) := ContinuousMap.ext fun x => by
    show J (g (1, x), r x) = η (r x)
    have h2 : θ (1, x) = 0 := by simp [θ]
    have h3 : g (1, x) = w := Subtype.ext (by
      rw [hw]
      refine Complex.ext (h2.trans (by simp)) ?_
      show ε * √(9 - θ (1, x) ^ 2) = _
      rw [h2, show (9 - 0 ^ 2 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      simp [mul_comm])
    rw [h3, hη]
  rw [e0, e1, singularChainPush_comp, singularChainPush_comp, singularChainPush_comp] at key
  exact key.symm

end Arc

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {oF : Manifold.Orientation (𝓡 2) F}

variable {E : Type} [TopologicalSpace E] [T2Space E]
  [ChartedSpace (EuclideanHalfSpace 4) E] [IsManifold (𝓡∂ 4) ∞ E]
  {oE : Manifold.Orientation (𝓡∂ 4) E} {p : E → pants}

/-- Let the boundary of a chain of the left part which represents the orientation over the origin be
the sum of a chain `d` of the strip and a chain in the boundary.  With the imaginary part and the
coordinate of the fibre, `d` represents at the height of the origin the orientation opposite to the
product one. -/
theorem isLocalCycleAt_push_height (hp : ∀ b, ∃ e : Trivialization F p, b ∈ e.baseSet)
    {R : E → F} {J : pants × F → E} (h : IsStripCoord p R J) {e : Trivialization F p}
    (he : ∀ᶠ z in 𝓝 origin, ∀ x, p x = z → R x = (e x).2)
    (ho : ∀ x, p x = origin →
      oE.PreservesAt (planeOrientation.prod oF) (fun y => ((p y : ℂ), (e y).2)) x)
    {pr : C(↥(leftPart p ∩ rightPart p), EuclideanHalfSpace 1 × F)}
    (hpr : ∀ x, pr x = (halfLineMk (1 - (p x : ℂ).im), R x))
    {a : singularChain E (2 + 1 + 1)} (ha : a ∈ singularChainsIn E (leftPart p) (2 + 1 + 1))
    (hloc : ∀ x, p x = origin → Manifold.IsLocalCycleAt oE a x)
    {d : singularChain ↥(leftPart p ∩ rightPart p) (2 + 1)} {s : singularChain E (2 + 1)}
    (hs : s ∈ singularChainsIn E ((𝓡∂ 4).boundary E ∩ leftPart p) (2 + 1))
    (hd : singularChainBoundary E (2 + 1 + 1) a =
      singularChainPush (2 + 1) ((ContinuousMap.id E).restrict (leftPart p ∩ rightPart p)) d + s)
    (hd' : singularChainBoundary _ (2 + 1) d ∈
      singularChainsIn _ {x : ↥(leftPart p ∩ rightPart p) | (p x : ℂ).im ≠ 0} 2) (y : F) :
    Manifold.IsLocalCycleAt (-(BordismB.halfLine.prod oF)) (singularChainPush (2 + 1) pr d)
      (halfLineMk 1, y) := by
  have hpc := continuous_of_trivialization hp
  have hpC : Continuous fun x => (p x : ℂ) := continuous_subtype_val.comp hpc
  have hRe : Continuous fun x => (p x : ℂ).re := Complex.continuous_re.comp hpC
  have hIm : Continuous fun x => (p x : ℂ).im := Complex.continuous_im.comp hpC
  have hre : ∀ q, |(cornerPoint q : ℂ).re| ≤ 1 / 8 := fun q =>
    abs_fall_le (by norm_num) (Manifold.halfLineCoord_nonneg q.1)
  let κ : C(EuclideanHalfSpace 1 × (EuclideanHalfSpace 1 × F), E) :=
    ⟨fun q => J (cornerPoint (q.1, q.2.1), q.2.2), h.continuous_param.comp
      ((continuous_cornerPoint.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd))⟩
  have hpκ : ∀ q, p (κ q) = cornerPoint (q.1, q.2.1) := fun q =>
    h.proj_param _ _ ((hre _).trans (by norm_num))
  have hRκ : ∀ q, R (κ q) = q.2.2 := fun q => h.coord_param _ _ ((hre _).trans (by norm_num))
  have hmk : ∀ {t : ℝ}, 0 < t → halfLineCoord (halfLineMk t) = t := fun ht =>
    Manifold.halfLineCoord_mk_of_nonneg ht.le
  have h0 : p (κ (halfLineMk (1 / 8), (halfLineMk 1, y))) = origin :=
    (hpκ _).trans cornerPoint_eq_origin
  -- the part of the fibre coordinate `y` over the segment to the right of the origin
  set K : Set E := {x | |(p x : ℂ).re| ≤ 1 / 4} ∩ R ⁻¹' {y} ∩
    {x | (p x : ℂ).im = 0 ∧ 0 ≤ (p x : ℂ).re} with hK
  have hKc : IsClosed K := (h.continuousOn_coord.preimage_isClosed_of_isClosed
    (isClosed_le hRe.abs continuous_const) isClosed_singleton).inter
      ((isClosed_eq hIm continuous_const).inter (isClosed_le continuous_const hRe))
  have hA : IsOpen (leftPart p) := isOpen_leftPart hpc
  have hL : IsOpen (leftPart p ∩ rightPart p) := hA.inter (isOpen_rightPart hpc)
  have hint : (𝓡∂ 4).IsInteriorPoint (κ (halfLineMk (1 / 8), (halfLineMk 1, y))) :=
    ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => by
      have h1 := (mem_boundary_iff hp _).1 hb
      rw [h0] at h1
      norm_num [origin] at h1
  have hprq : ∀ x : ↥(leftPart p ∩ rightPart p), pr x = (halfLineMk 1, y) →
      (p x : ℂ).im = 0 ∧ R x = y := fun x hx => by
    rw [hpr] at hx
    have h1 := congrArg halfLineCoord (congrArg Prod.fst hx)
    rw [hmk one_pos, Manifold.halfLineCoord_mk] at h1
    refine ⟨?_, congrArg Prod.snd hx⟩
    rcases max_choice (1 - (p x : ℂ).im) 0 with h2 | h2 <;> rw [h2] at h1 <;> linarith
  have : T2Space (EuclideanHalfSpace 1) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
  refine isLocalCycleAt_push_of_isLocalCycleAt (A := leftPart p) (L := leftPart p ∩ rightPart p)
    (N := leftPart p ∩ Kᶜ) (s := 1 / 8) (o := -(BordismB.halfLine.prod oF)) (by simp) (by simp) ?_
    (by norm_num) κ ?_ hint hA hL (hA.inter hKc.isOpen_compl) ?_ (fun q => ?_) (fun q => ?_)
    (fun q hq => ?_) pr (fun x hx hxq => ?_) ?_ ha (hloc _ h0) ?_ hd ?_
  · exact isInteriorPoint_halfLineMk one_pos BoundarylessManifold.isInteriorPoint
  · intro b hb
    rw [Manifold.Orientation.prod_neg, Manifold.Orientation.neg_neg] at hb
    exact isLocalCycleAt_push_corner hp h he ho κ (fun _ => rfl) y hb
  · rintro x ⟨hx, hx0⟩
    by_cases hxK : x ∈ K
    · refine Or.inl ⟨hx, by linarith [hxK.2.2], fun _ => hxK.2.2.lt_of_ne fun h1 => hx0 ?_⟩
      have h2 : p x = origin := Subtype.ext (Complex.ext h1.symm hxK.2.1)
      refine (h.param_coord x hxK.1.1).symm.trans (congrArg J (Prod.ext ?_ hxK.1.2))
      exact h2.trans cornerPoint_eq_origin.symm
    · exact Or.inr ⟨hx, hxK⟩
  · show (p (κ q) : ℂ).re < 1 / 4
    rw [hpκ]
    exact (le_abs_self _).trans_lt ((hre _).trans_lt (by norm_num))
  · have h1 : (cornerPoint (halfLineMk 0, q.1) : ℂ).re = 1 / 8 := by
      show fall (1 / 8) (halfLineCoord (halfLineMk 0)) = 1 / 8
      rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, fall, min_eq_left (by norm_num), sub_zero]
    refine ⟨?_, ?_, fun _ => ?_⟩
    · show (p (κ _) : ℂ).re < 1 / 4
      rw [hpκ, h1]
      norm_num
    · rw [hpκ, h1]
      norm_num
    · rw [hpκ, h1]
      norm_num
  · refine ⟨?_, fun hqK => hq ?_⟩
    · show (p (κ q) : ℂ).re < 1 / 4
      rw [hpκ]
      exact (le_abs_self _).trans_lt ((hre _).trans_lt (by norm_num))
    · have h1 := hqK.2
      rw [mem_ofPred_eq, hpκ] at h1
      refine ⟨(fall_nonneg_iff (by norm_num)).1 h1.2, Prod.ext (Manifold.halfLine_ext ?_) ?_⟩
      · rw [hmk one_pos]
        exact (fall_eq_zero_iff one_pos).1 h1.1
      · exact (hRκ q).symm.trans hqK.1.2
  · obtain ⟨h1, h2⟩ := hprq x hxq
    exact hx.2 ⟨⟨abs_le.2 ⟨x.2.2.1.le, x.2.1.le⟩, h2⟩, h1, (x.2.2.2 h1).le⟩
  · have h1 : Filter.Tendsto (fun x : EuclideanHalfSpace 1 × F => halfLineCoord x.1)
        (𝓝 (halfLineMk 1, y)) (𝓝 1) := by
      have h2 := (Manifold.continuous_halfLineCoord.comp continuous_fst).tendsto
        ((halfLineMk 1, y) : EuclideanHalfSpace 1 × F)
      rwa [show (halfLineCoord ∘ Prod.fst) ((halfLineMk 1, y) : EuclideanHalfSpace 1 × F) = 1 from
        hmk one_pos] at h2
    filter_upwards [h1.eventually_lt_const one_lt_two] with x hx
    rw [hpr]
    refine Prod.ext ?_ (hRκ _)
    show halfLineMk (1 - (p (κ (halfLineMk 0, x)) : ℂ).im) = x.1
    rw [hpκ, show (cornerPoint (halfLineMk 0, x.1) : ℂ).im = 1 - halfLineCoord x.1 by
      show fall 1 (halfLineCoord x.1) = _
      rw [fall, min_eq_left (by linarith)], sub_sub_cancel, Manifold.halfLineMk_coord]
  · refine singularChainsIn_mono (show (𝓡∂ 4).boundary E ∩ leftPart p ⊆ leftPart p ∩ Kᶜ from
      fun x hx => ⟨hx.2, fun hxK => ?_⟩) _ hs
    have h1 := norm_eq_of_mem_boundary hp hx.1 hxK.1.1
    have h2 : |(p x : ℂ).re| ≤ 1 / 4 := hxK.1.1
    rw [Complex.abs_re_eq_norm.2 hxK.2.1, h1] at h2
    norm_num at h2
  · exact singularChainPush_mem_singularChainsIn 2 pr
      (S := {x : ↥(leftPart p ∩ rightPart p) | (p x : ℂ).im ≠ 0}) (T := {(halfLineMk 1, y)}ᶜ)
      (fun x hx hxq => hx (hprq x hxq).1) hd'

/-- Let the boundary of a chain of the left part which represents the orientation over the origin be
the sum of a chain `d` of the strip and a chain in the boundary.  The boundary of `d` takes the
values of a fundamental cycle of the upper fibre minus that of the lower one. -/
theorem exists_isFundamentalCycle_of_seam (hp : ∀ b, ∃ e : Trivialization F p, b ∈ e.baseSet)
    {R : E → F} {J : pants × F → E} (h : IsStripCoord p R J) {e : Trivialization F p}
    (he : ∀ᶠ z in 𝓝 origin, ∀ x, p x = z → R x = (e x).2)
    (ho : ∀ x, p x = origin →
      oE.PreservesAt (planeOrientation.prod oF) (fun y => ((p y : ℂ), (e y).2)) x)
    {z₀ z₁ : pants} (hz₀ : (z₀ : ℂ) = 3 * Complex.I) (hz₁ : (z₁ : ℂ) = -(3 * Complex.I))
    {η₀ η₁ : C(F, E)} (hη₀ : ∀ y, η₀ y = J (z₀, y)) (hη₁ : ∀ y, η₁ y = J (z₁, y))
    {a : singularChain E (2 + 1 + 1)} (ha : a ∈ singularChainsIn E (leftPart p) (2 + 1 + 1))
    (hloc : ∀ x, p x = origin → Manifold.IsLocalCycleAt oE a x)
    {d : singularChain ↥(leftPart p ∩ rightPart p) (2 + 1)} {s : singularChain E (2 + 1)}
    (hs : s ∈ singularChainsIn E ((𝓡∂ 4).boundary E ∩ leftPart p) (2 + 1))
    (hd : singularChainBoundary E (2 + 1 + 1) a =
      singularChainPush (2 + 1) ((ContinuousMap.id E).restrict (leftPart p ∩ rightPart p)) d + s)
    (hd' : singularChainBoundary E (2 + 1)
        (singularChainPush (2 + 1) ((ContinuousMap.id E).restrict (leftPart p ∩ rightPart p)) d) ∈
      singularChainsIn E ((𝓡∂ 4).boundary E ∩ leftPart p ∩ rightPart p) 2) :
    ∃ w : singularChain F (1 + 1), Manifold.IsFundamentalCycle oF w ∧
      singularChainBoundary F (1 + 1) w = 0 ∧
      ∀ Φ : singularCochain E ℝ (1 + 1), IsVanishingOn (singularCoboundary ℝ E ℝ (1 + 1) Φ)
          ((𝓡∂ 4).boundary E ∩ leftPart p ∩ rightPart p) →
        Finsupp.linearCombination ℤ Φ (singularChainBoundary E (2 + 1) (singularChainPush (2 + 1)
            ((ContinuousMap.id E).restrict (leftPart p ∩ rightPart p)) d)) =
          Finsupp.linearCombination ℤ Φ (singularChainPush (1 + 1) η₀ w) -
            Finsupp.linearCombination ℤ Φ (singularChainPush (1 + 1) η₁ w) := by
  have hpc := continuous_of_trivialization hp
  have hpC : Continuous fun x => (p x : ℂ) := continuous_subtype_val.comp hpc
  have hpush : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
      (c : singularChain X (2 + 1)),
      singularChainBoundary Y (2 + 1) (singularChainPush (2 + 1) f c) =
        singularChainPush (1 + 1) f (singularChainBoundary X (2 + 1) c) := fun f c =>
    singularChainBoundary_singularChainPush (2 + 1) f c
  let ι : C(↥(leftPart p ∩ rightPart p), E) := (ContinuousMap.id E).restrict _
  have hx4 : ∀ x : ↥(leftPart p ∩ rightPart p), |(p x : ℂ).re| < 1 / 4 := fun x =>
    abs_lt.2 ⟨x.2.2.1, x.2.1⟩
  let r : C(↥(leftPart p ∩ rightPart p), F) := ⟨fun x => R x,
    h.continuousOn_coord.comp_continuous continuous_subtype_val fun x => (hx4 x).le⟩
  let pr : C(↥(leftPart p ∩ rightPart p), EuclideanHalfSpace 1 × F) :=
    ⟨fun x => (halfLineMk (1 - (p x : ℂ).im), r x), (Manifold.continuous_halfLineMk.comp
      (continuous_const.sub (Complex.continuous_im.comp (hpC.comp continuous_subtype_val)))).prodMk
        r.continuous⟩
  -- the boundary of the seam lies over two arcs
  let T : ℝ → Set ↥(leftPart p ∩ rightPart p) := fun ε =>
    {x | (x : E) ∈ (𝓡∂ 4).boundary E ∧ 0 ≤ ε * (p x : ℂ).im}
  have hT : ∀ ε, IsClosed (T ε) := fun ε =>
    ((ModelWithCorners.isClosed_boundary (I := 𝓡∂ 4) (M := E) (n := ∞) (by simp)).preimage
      continuous_subtype_val).inter (isClosed_le continuous_const
        (continuous_const.mul (Complex.continuous_im.comp (hpC.comp continuous_subtype_val))))
  have him : ∀ x : ↥(leftPart p ∩ rightPart p), (x : E) ∈ (𝓡∂ 4).boundary E → (p x : ℂ).im ≠ 0 :=
    fun x hx h0 => by
      have h1 := norm_eq_of_mem_boundary hp hx (hx4 x).le
      have h2 := hx4 x
      rw [Complex.abs_re_eq_norm.2 h0, h1] at h2
      norm_num at h2
  have hTd : Disjoint (T 1) (T (-1)) := disjoint_left.2 fun x h1 h2 =>
    him x h1.1 (le_antisymm (by linarith [h2.2]) (by linarith [h1.2]))
  have hdT : singularChainBoundary _ (2 + 1) d ∈ singularChainsIn _ (T 1 ∪ T (-1)) (1 + 1) :=
    mem_singularChainsIn_of_singularChainPush_mem (f := ι) Subtype.val_injective (by
      rw [← hpush]
      refine singularChainsIn_mono (show (𝓡∂ 4).boundary E ∩ leftPart p ∩ rightPart p ⊆
        ι '' (T 1 ∪ T (-1)) from fun x hx => ⟨⟨x, hx.1.2, hx.2⟩, ?_, rfl⟩) _ hd'
      rcases le_total 0 (p x : ℂ).im with h1 | h1
      · exact Or.inl ⟨hx.1.1, by linarith⟩
      · exact Or.inr ⟨hx.1.1, by linarith⟩)
  obtain ⟨d₀, hd₀, d₁, hd₁, hdd⟩ := exists_add_of_mem_singularChainsIn_union_of_isClosed (hT 1)
    (hT (-1)) hTd hdT
  have h01 : singularChainBoundary _ (1 + 1) d₀ = -singularChainBoundary _ (1 + 1) d₁ := by
    rw [eq_neg_iff_add_eq_zero, ← map_add, ← hdd]
    exact singularChainBoundary_singularChainBoundary _ d
  have hd₀0 : singularChainBoundary _ (1 + 1) d₀ = 0 :=
    eq_zero_of_mem_singularChainsIn_of_disjoint hTd (singularChainBoundary_mem_singularChainsIn hd₀)
      (h01 ▸ Submodule.neg_mem _ (singularChainBoundary_mem_singularChainsIn hd₁))
  have hd₁0 : singularChainBoundary _ (1 + 1) d₁ = 0 := by
    rw [← neg_eq_zero, ← h01, hd₀0]
  have hpush' : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
      (c : singularChain X (1 + 1)), singularChainBoundary X (1 + 1) c = 0 →
        singularChainBoundary Y (1 + 1) (singularChainPush (1 + 1) f c) = 0 := fun f c hc => by
    rw [singularChainBoundary_singularChainPush, hc, map_zero]
  refine ⟨singularChainPush (1 + 1) r d₀, ⟨by simp, by
    rw [hpush' r d₀ hd₀0]
    exact Submodule.zero_mem _, fun y _ => ?_⟩, hpush' r d₀ hd₀0, fun Φ hΦ => ?_⟩
  · have h1 := isLocalCycleAt_push_height hp h he ho (pr := pr) (fun _ => rfl) ha hloc hs hd
      (singularChainsIn_mono (show T 1 ∪ T (-1) ⊆ {x | (p x : ℂ).im ≠ 0} from fun x hx =>
        hx.elim (fun hx => him x hx.1) fun hx => him x hx.1) _ hdT) y
    have h2 := isLocalCycleAt_push_snd (by simp) BoundarylessManifold.isInteriorPoint h1
      (t := singularChainPush (1 + 1) pr d₀)
      (r := singularChainPush (1 + 1) pr d₁) ?_ ?_ ?_ (hpush' pr d₀ hd₀0)
    · rwa [← singularChainPush_comp] at h2
    · refine singularChainPush_mem_singularChainsIn _ pr (S := T 1) (fun x hx => ?_) hd₀
      show halfLineCoord (halfLineMk (1 - (p x : ℂ).im)) < 1
      rw [Manifold.halfLineCoord_mk]
      exact max_lt (by linarith [(by simpa using hx.2 : 0 ≤ (p x : ℂ).im).lt_of_ne' (him x hx.1)])
        one_pos
    · refine singularChainPush_mem_singularChainsIn _ pr (S := T (-1)) (fun x hx => ?_) hd₁
      show 1 < halfLineCoord (halfLineMk (1 - (p x : ℂ).im))
      rw [Manifold.halfLineCoord_mk]
      exact (by linarith [(by simpa using hx.2 : (p x : ℂ).im ≤ 0).lt_of_ne (him x hx.1)] :
        1 < 1 - (p x : ℂ).im).trans_le (le_max_left _ _)
    · exact (hpush pr d).trans (by rw [hdd, map_add])
  · have e₀ := linearCombination_push_eq_of_arc hp h (Or.inl rfl) (w := z₀) (by rw [hz₀]; simp) hη₀
      (r := r) (fun _ => rfl) hΦ hd₀ hd₀0
    have e₁ := linearCombination_push_eq_of_arc hp h (Or.inr rfl) (w := z₁) (by rw [hz₁]; simp) hη₁
      (r := r) (fun _ => rfl) hΦ hd₁ hd₁0
    have e₂ : singularChainPush (1 + 1) r d₁ = singularChainBoundary F (2 + 1)
        (singularChainPush (2 + 1) r d) - singularChainPush (1 + 1) r d₀ := by
      rw [hpush, hdd, map_add, add_sub_cancel_left]
    have e₃ : Finsupp.linearCombination ℤ Φ (singularChainPush (1 + 1) η₁
        (singularChainBoundary F (2 + 1) (singularChainPush (2 + 1) r d))) = 0 := by
      rw [← hpush, ← linearCombination_singularCoboundary_eq (R := ℝ)]
      refine hΦ.linearCombination_eq_zero (singularChainPush_mem_singularChainsIn_of_forall _ η₁
        (fun y => ?_) _)
      have h1 : (p (η₁ y) : ℂ) = -(3 * Complex.I) := by
        rw [hη₁, h.proj_param _ _ (by rw [hz₁]; simp), hz₁]
      refine ⟨⟨(mem_boundary_iff hp _).2 (Or.inl (by rw [h1]; simp)), ?_⟩, ?_, ?_⟩
      · show (p (η₁ y) : ℂ).re < 1 / 4
        rw [h1]
        simp
      · rw [h1]
        simp
      · rw [h1]
        simp
    rw [hpush, hdd, map_add, map_add, e₀, e₁, e₂, map_sub, map_sub, e₃, zero_sub, sub_eq_add_neg]

variable [CompactSpace E]

/-- **The seam.**  A fundamental cycle of the bundle is the sum of a chain of the left part and a
chain of the right part such that the part in the strip of the boundary of the first one has, as its
own boundary, the values of a fundamental cycle of the upper fibre minus that of the lower one. -/
theorem exists_seam (hp : ∀ b, ∃ e : Trivialization F p, b ∈ e.baseSet) {R : E → F}
    {J : pants × F → E} (h : IsStripCoord p R J) {e : Trivialization F p}
    (he : ∀ᶠ z in 𝓝 origin, ∀ x, p x = z → R x = (e x).2)
    (ho : ∀ x, p x = origin →
      oE.PreservesAt (planeOrientation.prod oF) (fun y => ((p y : ℂ), (e y).2)) x)
    {z₀ z₁ : pants} (hz₀ : (z₀ : ℂ) = 3 * Complex.I) (hz₁ : (z₁ : ℂ) = -(3 * Complex.I))
    {η₀ η₁ : C(F, E)} (hη₀ : ∀ y, η₀ y = J (z₀, y)) (hη₁ : ∀ y, η₁ y = J (z₁, y)) :
    ∃ (z a b : singularChain E (1 + 1 + (1 + 1))) (s c : singularChain E (1 + 1 + (1 + 1) - 1))
      (w : singularChain F (1 + 1)),
      Manifold.IsFundamentalCycle oE z ∧ Manifold.IsFundamentalCycle oF w ∧
      singularChainBoundary F (1 + 1) w = 0 ∧ z = a + b ∧
      a ∈ singularChainsIn E (leftPart p) (1 + 1 + (1 + 1)) ∧
      b ∈ singularChainsIn E (rightPart p) (1 + 1 + (1 + 1)) ∧
      s ∈ singularChainsIn E ((𝓡∂ 4).boundary E ∩ leftPart p) (1 + 1 + (1 + 1) - 1) ∧
      c ∈ singularChainsIn E (leftPart p ∩ rightPart p) (1 + 1 + (1 + 1) - 1) ∧
      singularChainBoundary E (1 + 1 + (1 + 1)) a = s + c ∧
      ∀ Φ : singularCochain E ℝ (1 + 1), IsVanishingOn (singularCoboundary ℝ E ℝ (1 + 1) Φ)
          ((𝓡∂ 4).boundary E ∩ leftPart p ∩ rightPart p) →
        Finsupp.linearCombination ℤ Φ (singularChainBoundary E (1 + 1 + (1 + 1) - 1) c) =
          Finsupp.linearCombination ℤ Φ (singularChainPush (1 + 1) η₀ w) -
            Finsupp.linearCombination ℤ Φ (singularChainPush (1 + 1) η₁ w) := by
  have hpc := continuous_of_trivialization hp
  obtain ⟨z', hz'⟩ := Manifold.exists_isFundamentalCycle_halfSpace (m := 3) oE
  obtain ⟨z, hz, hsmall, -⟩ := Manifold.IsFundamentalCycle.exists_small (p := 3) (q := 0) hz'
    (𝒰 := {leftPart p, rightPart p}) (by
      rw [biUnion_pair, (isOpen_leftPart hpc).interior_eq, (isOpen_rightPart hpc).interior_eq]
      exact leftPart_union_rightPart p)
  obtain ⟨a, ha, b, hb, hab⟩ := exists_eq_add_of_forall_mem_pair hsmall
  obtain ⟨s, hs, c, hc, hsc, -, hcS⟩ := exists_split_boundary hz.2.1 hab ha hb
  have hloc : ∀ x, p x = origin → Manifold.IsLocalCycleAt oE a x := fun x hx => by
    have hint : (𝓡∂ 4).IsInteriorPoint x :=
      ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => by
        have h1 := (mem_boundary_iff hp x).1 hb
        rw [hx] at h1
        norm_num [origin] at h1
    refine Manifold.IsLocalCycleAt.of_homologousRel (hz.2.2 x hint) ⟨0, -b, Submodule.neg_mem _
      (singularChainsIn_mono (fun y hy hyx => ?_) _ hb), by rw [map_zero, hab]; abel⟩
    have h1 := hy.2
    rw [show y = x from hyx, hx] at h1
    exact lt_irrefl _ (h1 rfl)
  have hc' := hc
  obtain ⟨d, rfl⟩ := hc'
  obtain ⟨w, hw, hw0, hΦ⟩ := exists_isFundamentalCycle_of_seam (oF := oF) hp h he ho hz₀ hz₁ hη₀ hη₁
    ha hloc (d := d) hs (hsc.trans (add_comm _ _)) hcS
  exact ⟨z, a, b, s, _, w, hz, hw, hw0, hab, ha, hb, hs, hc, hsc, hΦ⟩

end FurtherNotions.PantsBundle
