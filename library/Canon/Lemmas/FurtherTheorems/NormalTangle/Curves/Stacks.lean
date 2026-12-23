/-
Stacks of framed tangles in standard position.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Vertical

/-!
# Stacks of framed tangles

Every stack of two framed tangles is isotopic to the standard one, with the lower tangle pressed
into the lower third and the upper one into the upper third.

## Main definitions

* `FurtherTheorems.FramedCurves.IsJoin`: the standard stack.

## Main statements

* `FurtherTheorems.FramedCurves.IsStack.exists_isJoin`
-/

open Set Filter Topology HigherBord
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherTheorems.FramedCurves

variable {k : ℕ} {a b c d : List Bool}

/-- The height multiplied by three. -/
def lower (q : ℝ × ℝ) : ℝ := 3 * q.1

/-- The height multiplied by three, minus two. -/
def upper (q : ℝ × ℝ) : ℝ := 3 * q.1 - 2

/-- The set `S` with the bases `g` consists of `M`, pressed into the lower third, and `N`, pressed
into the
upper third. -/
def IsJoin (S : Set (EuclideanSpace ℝ (Fin (k + 2))))
    (g : EuclideanSpace ℝ (Fin (k + 2)) → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2)))
    (M : FramedCurves k a b) (N : FramedCurves k b c) : Prop :=
  ∀ x, (x height ≤ 1 / 2 → (x ∈ S ↔ raise lower (x, 0) ∈ M.carrier) ∧
      (x ∈ S → g x = raiseFrame lower (x, 0) (M.frameAt (raise lower (x, 0))))) ∧
    (1 / 2 ≤ x height → (x ∈ S ↔ raise upper (x, 0) ∈ N.carrier) ∧
      (x ∈ S → g x = raiseFrame upper (x, 0) (N.frameAt (raise upper (x, 0)))))

variable {T T' : Set (EuclideanSpace ℝ (Fin (k + 2)) × ℝ)}
  {f f' : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}
  {M : FramedCurves k a b} {N : FramedCurves k b c} {L : FramedCurves k a c}

theorem IsJoin.curves_eq (h : IsFamily a c T f) (h' : IsFamily a c T' f') {u u' : ℝ}
    (hj : IsJoin {x | (x, u) ∈ T} (fun x => f (x, u)) M N)
    (hj' : IsJoin {x | (x, u') ∈ T'} (fun x => f' (x, u')) M N) : h.curves u = h'.curves u' := by
  have key : ∀ x, ((x, u) ∈ T ↔ (x, u') ∈ T') ∧ ((x, u) ∈ T → f (x, u) = f' (x, u')) := fun x => by
    obtain ⟨h1, h2⟩ := hj x
    obtain ⟨h1', h2'⟩ := hj' x
    rcases le_total (x height) (1 / 2) with hx | hx
    · have h3 := (h1 hx).1.trans (h1' hx).1.symm
      exact ⟨h3, fun h4 => ((h1 hx).2 h4).trans ((h1' hx).2 (h3.1 h4)).symm⟩
    · have h3 := (h2 hx).1.trans (h2' hx).1.symm
      exact ⟨h3, fun h4 => ((h2 hx).2 h4).trans ((h2' hx).2 (h3.1 h4)).symm⟩
  exact eq_of_carrier_eq (Set.ext fun x => (key x).1) fun x hx _ => (key x).2 hx

/-- The two parts of a stack. -/
theorem IsStack.exists_cut (h : L.IsStack M N) : ∃ t ∈ Ioo (0 : ℝ) 1,
    IsStandard M.carrier M.frameAt (Ici t) b ∧ IsStandard N.carrier N.frameAt (Iic t) b ∧
    (∀ x, x height ≤ t → (x ∈ L.carrier ↔ x ∈ M.carrier) ∧
      (x ∈ L.carrier → L.frameAt x = M.frameAt x)) ∧
    ∀ x, t ≤ x height → (x ∈ L.carrier ↔ x ∈ N.carrier) ∧
      (x ∈ L.carrier → L.frameAt x = N.frameAt x) := by
  obtain ⟨t, ht, hM, hN, h1, h2⟩ := h
  refine ⟨t, ht, NormalFraming.isStandard hM (show (1 : ℝ) ∈ Ici t from ht.2.le) M.hasSigns_top
    fun x hx => M.frameAt_eq hx, NormalFraming.isStandard hN (show (0 : ℝ) ∈ Iic t from ht.1.le)
    N.hasSigns_bottom fun x hx => N.frameAt_eq hx, fun x hx => ⟨(h1 x hx).1, fun hxL => ?_⟩,
    fun x hx => ⟨(h2 x hx).1, fun hxL => ?_⟩⟩
  · have hxM := (h1 x hx).1.1 hxL
    rw [L.frameAt_eq hxL, M.frameAt_eq hxM, (h1 x hx).2 hxL hxM]
  · have hxN := (h2 x hx).1.1 hxL
    rw [L.frameAt_eq hxL, N.frameAt_eq hxN, (h2 x hx).2 hxL hxN]

theorem fderiv_lerp {θ φ : ℝ → ℝ} {s : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hφ : ContDiff ℝ ∞ φ)
    (hs : ContDiff ℝ ∞ s) (z : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => (1 - s q.2) * θ q.1 + s q.2 * φ q.1) z (1, 0) =
      (1 - s z.2) * deriv θ z.1 + s z.2 * deriv φ z.1 := by
  have h1 : HasDerivAt (fun t : ℝ => (1 - s z.2) * θ t + s z.2 * φ t)
      ((1 - s z.2) * deriv θ z.1 + s z.2 * deriv φ z.1) z.1 :=
    ((hθ.differentiable (by simp) z.1).hasDerivAt.const_mul _).add
      ((hφ.differentiable (by simp) z.1).hasDerivAt.const_mul _)
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - s q.2) * θ q.1 + s q.2 * φ q.1 := by fun_prop
  have h3 : HasDerivAt (fun t : ℝ => (t, z.2)) (1, 0) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const _ _)
  have h4 := (h2.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.1 h3
  exact h4.unique h1

theorem raise_congr {ψ ψ' : ℝ × ℝ → ℝ} {x : EuclideanSpace ℝ (Fin (k + 2))} {u u' : ℝ}
    (h : ψ (x height, u) = ψ' (x height, u')) : raise ψ (x, u) = raise ψ' (x, u') := by
  simp only [raise, h]

theorem raiseFrame_congr {ψ ψ' : ℝ × ℝ → ℝ} {x : EuclideanSpace ℝ (Fin (k + 2))} {u u' : ℝ}
    {g : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}
    (h : fderiv ℝ ψ (x height, u) (1, 0) = fderiv ℝ ψ' (x height, u') (1, 0)) :
    raiseFrame ψ (x, u) g = raiseFrame ψ' (x, u') g := by
  funext j
  simp only [raiseFrame, h]

theorem raise_eq_self {ψ : ℝ × ℝ → ℝ} {x : EuclideanSpace ℝ (Fin (k + 2))} {u : ℝ}
    (h : ψ (x height, u) = x height) : raise ψ (x, u) = x := by
  simp [raise, h]

theorem raiseFrame_eq_self {ψ : ℝ × ℝ → ℝ} {x : EuclideanSpace ℝ (Fin (k + 2))} {u : ℝ}
    {g : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))} (h : fderiv ℝ ψ (x height, u) (1, 0) = 1) :
    raiseFrame ψ (x, u) g = g := by
  funext j
  simp [raiseFrame, h]

theorem fderiv_lower (z : ℝ × ℝ) : fderiv ℝ lower z (1, 0) = 3 := by
  have h : HasFDerivAt lower ((3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst.const_mul 3
  rw [h.fderiv]
  simp

theorem fderiv_upper (z : ℝ × ℝ) : fderiv ℝ upper z (1, 0) = 3 := by
  have h : HasFDerivAt upper ((3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    (hasFDerivAt_fst.const_mul 3).sub_const 2
  rw [h.fderiv]
  simp

/-- **Stacks are joined to juxtapositions in height.** -/
theorem IsStack.exists_isJoin (h : L.IsStack M N) : ∃ T f, ∃ hT : IsFamily a c T f,
    IsJoin {x | (x, 1) ∈ T} (fun x => f (x, 1)) M N ∧ L.IsIsotopic (hT.curves 1) := by
  obtain ⟨t, ht, hM, hN, hLM, hLN⟩ := h.exists_cut
  obtain ⟨θ, hθ, hθ0, hθ1, hθt, hθt', hθd, hθv, δ, hδ, hδ1, hδ2, hflat⟩ := exists_flat ht
  set s := Real.smoothTransition
  have hs : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff
  have hs0 : ∀ u, 0 ≤ s u := Real.smoothTransition.nonneg
  have hs1 : ∀ u, s u ≤ 1 := Real.smoothTransition.le_one
  -- the two parts agree at the cut
  have hcut : ∀ {x y : EuclideanSpace ℝ (Fin (k + 2))}, SameRow x y → t ≤ x height → y height ≤ t →
      (x ∈ M.carrier ↔ y ∈ N.carrier) ∧ (x ∈ M.carrier → M.frameAt x = N.frameAt y ∧
        ∃ i, M.frameAt x = signFrame i) := by
    intro x y hxy hx hy
    set z := mapCoord height (fun _ => t) x
    have hz : z height = t := by simp [z]
    have hxz : SameRow x z := fun i => (mapCoord_of_ne (Fin.castSucc_ne_last i) x).symm
    obtain ⟨h1, h2⟩ := hM.sameRow hxz hx hz.ge
    obtain ⟨h3, h4⟩ := hN.sameRow (fun i => (hxy i).symm.trans (hxz i)) hy hz.le
    obtain ⟨h5, h6⟩ := hLM z hz.le
    obtain ⟨h7, h8⟩ := hLN z hz.ge
    refine ⟨h1.trans (h5.symm.trans (h7.trans h3.symm)), fun hxM => ?_⟩
    have hzL := h5.2 (h1.1 hxM)
    refine ⟨?_, (h2 hxM).2⟩
    rw [(h2 hxM).1, ← h6 hzL, h8 hzL, (h4 (h3.2 (h7.1 hzL))).1]
  have hsign : ∀ z ∈ L.carrier, z height = t → ∃ i, L.frameAt z = signFrame i := fun z hz hzt => by
    rw [(hLM z hzt.le).2 hz]
    exact ((hcut (x := z) (y := z) (fun _ => rfl) hzt.ge hzt.le).2 ((hLM z hzt.le).1.1 hz)).2
  -- first a vertical piece
  let ψ : ℝ × ℝ → ℝ := fun q => (1 - s q.2) * θ q.1 + s q.2 * q.1
  have hψ : ContDiff ℝ ∞ ψ := by fun_prop
  have hA := L.isFamily_still.raise' (ψ := ψ) hψ
    (fun h hh u => by
      have := mul_nonneg (sub_nonneg.2 (hs1 u)) (neg_nonneg.2 (hθ0 h hh))
      have := mul_nonneg (hs0 u) (neg_nonneg.2 hh)
      simp only [ψ]
      linarith)
    (fun h hh u => by
      have := mul_nonneg (sub_nonneg.2 (hs1 u)) (sub_nonneg.2 (hθ1 h hh))
      have := mul_nonneg (hs0 u) (sub_nonneg.2 hh)
      simp only [ψ]
      linarith) fun y hy hd => by
    have hd' := fderiv_lerp hθ (by fun_prop : ContDiff ℝ ∞ fun h : ℝ => h) hs (y.1 height, y.2)
    rw [deriv_id'', mul_one] at hd'
    rw [show fderiv ℝ ψ (y.1 height, y.2) (1, 0) = _ from hd'] at hd
    have h1 := mul_nonneg (sub_nonneg.2 (hs1 y.2)) (hθd (y.1 height))
    have h2 : s y.2 = 0 := le_antisymm (by linarith) (hs0 _)
    have h3 : θ (y.1 height) = t := hθv _ (by simpa [h2] using hd)
    refine hsign _ hy ?_
    rw [raise_height]
    simp [ψ, h2, h3]
  -- then the two parts are changed separately
  let φ₁ : ℝ × ℝ → ℝ := fun q => (1 - s q.2) * θ q.1 + s q.2 * (3 * q.1)
  let φ₂ : ℝ × ℝ → ℝ := fun q => (1 - s q.2) * θ q.1 + s q.2 * (3 * q.1 - 2)
  have hφ₁ : ContDiff ℝ ∞ φ₁ := by fun_prop
  have hφ₂ : ContDiff ℝ ∞ φ₂ := by fun_prop
  have hd₁ : ∀ z : ℝ × ℝ, fderiv ℝ φ₁ z (1, 0) = (1 - s z.2) * deriv θ z.1 + s z.2 * 3 :=
    fun z => by
    have h1 : deriv (fun h : ℝ => 3 * h) z.1 = 3 := by simp
    have := fderiv_lerp hθ (by fun_prop : ContDiff ℝ ∞ fun h : ℝ => 3 * h) hs z
    rwa [h1] at this
  have hd₂ : ∀ z : ℝ × ℝ, fderiv ℝ φ₂ z (1, 0) = (1 - s z.2) * deriv θ z.1 + s z.2 * 3 :=
    fun z => by
    have h1 : deriv (fun h : ℝ => 3 * h - 2) z.1 = 3 := by simp
    have := fderiv_lerp hθ (by fun_prop : ContDiff ℝ ∞ fun h : ℝ => 3 * h - 2) hs z
    rwa [h1] at this
  have hzero : ∀ z : ℝ × ℝ, (1 - s z.2) * deriv θ z.1 + s z.2 * 3 = 0 → s z.2 = 0 ∧ θ z.1 = t :=
    fun z hz => by
    have h1 := mul_nonneg (sub_nonneg.2 (hs1 z.2)) (hθd z.1)
    have h2 : s z.2 = 0 := le_antisymm (by linarith) (hs0 _)
    exact ⟨h2, hθv _ (by simpa [h2] using hz)⟩
  have hB := M.isFamily_still.raise' (ψ := φ₁) hφ₁
    (fun h hh u => by
      have := mul_nonneg (sub_nonneg.2 (hs1 u)) (neg_nonneg.2 (hθ0 h hh))
      have := mul_nonneg (hs0 u) (neg_nonneg.2 hh)
      simp only [φ₁]
      linarith)
    (fun h hh u => by
      have := mul_nonneg (sub_nonneg.2 (hs1 u)) (sub_nonneg.2 (hθ1 h hh))
      have := mul_nonneg (hs0 u) (sub_nonneg.2 hh)
      simp only [φ₁]
      linarith [hs0 u]) fun y hy hd => by
    rw [hd₁] at hd
    obtain ⟨h2, h3⟩ := hzero _ hd
    refine ((hcut (x := raise φ₁ y) (y := raise φ₁ y) (fun _ => rfl) (le_of_eq ?_) (le_of_eq ?_)).2
      hy).2 <;>
    · rw [raise_height]
      simp only at h2 h3
      simp [φ₁, h2, h3]
  have hC := N.isFamily_still.raise' (ψ := φ₂) hφ₂
    (fun h hh u => by
      have := mul_nonneg (sub_nonneg.2 (hs1 u)) (neg_nonneg.2 (hθ0 h hh))
      have := mul_nonneg (hs0 u) (neg_nonneg.2 hh)
      simp only [φ₂]
      linarith [hs0 u])
    (fun h hh u => by
      have := mul_nonneg (sub_nonneg.2 (hs1 u)) (sub_nonneg.2 (hθ1 h hh))
      have := mul_nonneg (hs0 u) (sub_nonneg.2 hh)
      simp only [φ₂]
      linarith) fun y hy hd => by
    rw [hd₂] at hd
    obtain ⟨h2, h3⟩ := hzero _ hd
    have h4 : raise φ₂ y height = t := by
      rw [raise_height]
      simp only at h2 h3
      simp [φ₂, h2, h3]
    obtain ⟨h5, h6⟩ := hcut (x := raise φ₂ y) (y := raise φ₂ y) (fun _ => rfl) h4.ge h4.le
    obtain ⟨h7, i, h8⟩ := h6 (h5.2 hy)
    exact ⟨i, h7.symm.trans h8⟩
  set A := {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ | (raise φ₁ y, y.2) ∈ M.still} with hAdef
  set B := {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ | (raise φ₂ y, y.2) ∈ N.still} with hBdef
  set p := fun y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ =>
    raiseFrame φ₁ y (M.frameAt (raise φ₁ y)) with hp
  set q := fun y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ =>
    raiseFrame φ₂ y (N.frameAt (raise φ₂ y)) with hq
  let g : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → ℝ := fun y => y.1 height - t
  have hg : Continuous g := by fun_prop
  have hAB : AgreeNear g A B p q := by
    refine fun y hy =>
      ⟨{z | z.1 height ∈ Ioo (t - δ) (t + δ)}, isOpen_Ioo.preimage (by fun_prop), ?_,
      fun z hz => ?_⟩
    · rw [Set.mem_ofPred_eq, sub_eq_zero.1 hy]
      constructor <;> linarith
    · obtain ⟨hz1, hz2⟩ := hz
      have hθz := hflat _ ⟨hz1, hz2⟩
      have h1 := hcut (x := raise φ₁ z) (y := raise φ₂ z)
        (fun i => (sameRow_raise z i).trans (sameRow_raise z i).symm) (by
          rw [raise_height]
          have := mul_nonneg (hs0 z.2) (by linarith : 0 ≤ 3 * z.1 height - t)
          simp only [φ₁, hθz]
          linarith) (by
          rw [raise_height]
          have := mul_nonneg (hs0 z.2) (by linarith [ht.2] : 0 ≤ t - (3 * z.1 height - 2))
          simp only [φ₂, hθz]
          linarith)
      refine ⟨h1.1, fun hzA => ?_⟩
      obtain ⟨h2, h3⟩ := h1.2 hzA
      simp only [hp, hq]
      rw [raiseFrame_of_signFrame h3, raiseFrame_of_signFrame (h2 ▸ h3), h2]
  have hG := hB.glue hC hg hAB
    (fun u => (hB.bottom u).congr fun x hx => ⟨(hAB.of_nonpos (y := (x, u))
      (sub_nonpos.2 (le_trans hx ht.1.le))).1, fun _ => (hAB.of_nonpos (y := (x, u))
      (sub_nonpos.2 (le_trans hx ht.1.le))).2⟩)
    fun u => (hC.top u).congr fun x hx => ⟨(hAB.of_nonneg (y := (x, u))
      (sub_nonneg.2 (le_trans ht.2.le hx))).1, (hAB.of_nonneg (y := (x, u))
      (sub_nonneg.2 (le_trans ht.2.le hx))).2⟩
  have e0 : s 0 = 0 := Real.smoothTransition.zero
  have e1 : s 1 = 1 := Real.smoothTransition.one
  have hA1 : ∀ x, ((x, 1) ∈ A ↔ raise lower (x, 0) ∈ M.carrier) ∧
      p (x, 1) = raiseFrame lower (x, 0) (M.frameAt (raise lower (x, 0))) := fun x => by
    have h1 : raise φ₁ (x, 1) = raise lower (x, 0) := raise_congr (by simp [φ₁, e1, lower])
    refine ⟨by rw [← h1]; rfl, ?_⟩
    rw [← h1]
    exact raiseFrame_congr (by rw [hd₁, fderiv_lower]; simp [e1])
  have hB1 : ∀ x, ((x, 1) ∈ B ↔ raise upper (x, 0) ∈ N.carrier) ∧
      q (x, 1) = raiseFrame upper (x, 0) (N.frameAt (raise upper (x, 0))) := fun x => by
    have h1 : raise φ₂ (x, 1) = raise upper (x, 0) := raise_congr (by simp [φ₂, e1, upper])
    refine ⟨by rw [← h1]; rfl, ?_⟩
    rw [← h1]
    exact raiseFrame_congr (by rw [hd₂, fderiv_upper]; simp [e1])
  have hmid : ∀ x, t ≤ 3 * x height → 3 * x height - 2 ≤ t →
      ((x, 1) ∈ A ↔ (x, 1) ∈ B) ∧ ((x, 1) ∈ A → p (x, 1) = q (x, 1)) := fun x h1 h2 => by
    obtain ⟨h3, h4⟩ := hcut (x := raise lower (x, 0)) (y := raise upper (x, 0))
      (fun i => (sameRow_raise _ i).trans (sameRow_raise _ i).symm) (by simpa [lower] using h1)
      (by simpa [upper] using h2)
    refine ⟨(hA1 x).1.trans (h3.trans (hB1 x).1.symm), fun h5 => ?_⟩
    obtain ⟨h6, h7⟩ := h4 ((hA1 x).1.1 h5)
    rw [(hA1 x).2, (hB1 x).2, raiseFrame_of_signFrame h7, raiseFrame_of_signFrame (h6 ▸ h7), h6]
  refine ⟨_, _, hG, fun x => ⟨fun hx => ?_, fun hx => ?_⟩, ?_⟩
  · rcases le_total (x height) t with hxt | hxt
    · obtain ⟨h1, h2⟩ := hAB.of_nonpos (y := (x, 1)) (sub_nonpos.2 hxt)
      exact ⟨h1.trans (hA1 x).1, fun _ => h2.trans (hA1 x).2⟩
    · obtain ⟨h1, h2⟩ := hAB.of_nonneg (y := (x, 1)) (sub_nonneg.2 hxt)
      obtain ⟨h3, h4⟩ := hmid x (by linarith [ht.1]) (by linarith [ht.1])
      exact ⟨h1.trans (h3.symm.trans (hA1 x).1), fun h5 => (h2 (h1.1 h5)).trans
        ((h4 (h3.2 (h1.1 h5))).symm.trans (hA1 x).2)⟩
  · rcases le_total (x height) t with hxt | hxt
    · obtain ⟨h1, h2⟩ := hAB.of_nonpos (y := (x, 1)) (sub_nonpos.2 hxt)
      obtain ⟨h3, h4⟩ := hmid x (by linarith [ht.2]) (by linarith [ht.2])
      exact ⟨h1.trans (h3.trans (hB1 x).1), fun h5 => h2.trans ((h4 (h1.1 h5)).trans (hB1 x).2)⟩
    · obtain ⟨h1, h2⟩ := hAB.of_nonneg (y := (x, 1)) (sub_nonneg.2 hxt)
      exact ⟨h1.trans (hB1 x).1, fun h5 => (h2 (h1.1 h5)).trans (hB1 x).2⟩
  · refine .trans (.symm (hA.isIsotopic (M := hG.curves 0) ?_ ?_))
      (hG.isIsotopic (hG.has_curves 0) (hG.has_curves 1))
    · have key : ∀ x, ((x, (0 : ℝ)) ∈ glueSet g A B ↔ raise ψ (x, 0) ∈ L.carrier) ∧
          ((x, (0 : ℝ)) ∈ glueSet g A B → glueFrame g p q (x, 0) =
            raiseFrame ψ (x, 0) (L.frameAt (raise ψ (x, 0)))) := fun x => by
        have hψh : raise ψ (x, (0 : ℝ)) height = θ (x height) := by
          rw [raise_height]
          simp [ψ, e0]
        have hψd : fderiv ℝ ψ (x height, 0) (1, 0) = deriv θ (x height) := by
          have hd' := fderiv_lerp hθ (by fun_prop : ContDiff ℝ ∞ fun h : ℝ => h) hs (x height, 0)
          refine hd'.trans ?_
          simp [e0]
        rcases le_total (x height) t with hxt | hxt
        · obtain ⟨h1, h2⟩ := hAB.of_nonpos (y := (x, (0 : ℝ))) (sub_nonpos.2 hxt)
          have h3 : raise φ₁ (x, 0) = raise ψ (x, 0) := raise_congr (by simp [φ₁, ψ, e0])
          obtain ⟨h4, h5⟩ := hLM (raise ψ (x, 0)) (hψh.trans_le (hθt _ hxt))
          have h6 : (x, (0 : ℝ)) ∈ A ↔ raise ψ (x, 0) ∈ L.carrier := by
            rw [h4, ← h3]
            rfl
          refine ⟨h1.trans h6, fun h7 => h2.trans ?_⟩
          rw [h5 (h6.1 (h1.1 h7)), ← h3]
          exact raiseFrame_congr (by rw [hd₁, hψd]; simp [e0])
        · obtain ⟨h1, h2⟩ := hAB.of_nonneg (y := (x, (0 : ℝ))) (sub_nonneg.2 hxt)
          have h3 : raise φ₂ (x, 0) = raise ψ (x, 0) := raise_congr (by simp [φ₂, ψ, e0])
          obtain ⟨h4, h5⟩ := hLN (raise ψ (x, 0)) ((hθt' _ hxt).trans_eq hψh.symm)
          have h6 : (x, (0 : ℝ)) ∈ B ↔ raise ψ (x, 0) ∈ L.carrier := by
            rw [h4, ← h3]
            rfl
          refine ⟨h1.trans h6, fun h7 => (h2 (h1.1 h7)).trans ?_⟩
          rw [h5 (h6.1 (h1.1 h7)), ← h3]
          exact raiseFrame_congr (by rw [hd₂, hψd]; simp [e0])
      exact ⟨fun x => (key x).1.symm, fun x hx => ((key x).2 hx).symm⟩
    · have h1 : ∀ x : EuclideanSpace ℝ (Fin (k + 2)), raise ψ (x, 1) = x := fun x =>
        raise_eq_self (by simp [ψ, e1])
      refine ⟨fun x => ?_, fun x hx => ?_⟩
      · change raise ψ (x, 1) ∈ L.carrier ↔ _
        rw [h1]
      · change raiseFrame ψ (x, 1) (L.frameAt (raise ψ (x, 1))) = _
        rw [h1, ← L.frameAt_eq hx]
        refine raiseFrame_eq_self ?_
        have hd' := fderiv_lerp hθ (by fun_prop : ContDiff ℝ ∞ fun h : ℝ => h) hs (x height, 1)
        refine hd'.trans ?_
        simp [e1]

end FurtherTheorems.FramedCurves
