/-
Turns and complex structures on direct sums.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Commuting

/-!
# Paths of operators on direct sums

Paths of bounded operators on two Hilbert spaces give such paths on the direct sum.  If they commute
with the inverses of two Green operators up to bounded terms, so does the direct sum.  In the same
way one gets complex structures on pairs of values, which may exchange the two values.

## Main definitions

* `FurtherProofs.InstantonKnot.sumPath b b'`: the direct sum of two paths.
* `FurtherProofs.InstantonKnot.pairPath P Q`: the path `(x, y) ↦ (P x - Q y, Q x - P y)`.

## Main results

* `FurtherProofs.InstantonKnot.CommutesUpTo.sum`,
  `FurtherProofs.InstantonKnot.CommutesUpTo.pair`: they commute with the inverse of the direct sum
  up to bounded terms.
* `FurtherProofs.InstantonKnot.IsTurn.sum`, `FurtherProofs.InstantonKnot.IsTurnPath.sum`: turns
  of direct sums.
-/

open scoped Topology BoundedContinuousFunction
open Set Filter MeasureTheory WithLp
open FloerAnalysis (fibreMul coeFn_fibreMul)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H']

/-- The operators `ι ∘ b ∘ π`. -/
private def between (ι : H' →L[ℝ] H) (π : H →L[ℝ] H') (b : ℝ →ᵇ H' →L[ℝ] H') : ℝ →ᵇ H →L[ℝ] H :=
  (ContinuousLinearMap.compL ℝ H H' H ι ∘L
    (ContinuousLinearMap.compL ℝ H H' H').flip π).compLeftContinuousBounded ℝ b

private theorem fibreMul_between (ι : H' →L[ℝ] H) (π : H →L[ℝ] H') (b : ℝ →ᵇ H' →L[ℝ] H')
    (f : SquarePaths H) : fibreMul volume 2 (between ι π b) f =
      ι.compLpL 2 volume (fibreMul volume 2 b (π.compLpL 2 volume f)) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fibreMul (between ι π b) f,
    ι.coeFn_compLpL (p := 2) (fibreMul volume 2 b (π.compLpL 2 volume f)),
    coeFn_fibreMul b (π.compLpL 2 volume f), π.coeFn_compLpL (p := 2) f] with t h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  rfl

private theorem CommutesUpTo.between {R : PathOperator H} {R' : PathOperator H'}
    {b c : ℝ →ᵇ H' →L[ℝ] H'} (h : CommutesUpTo R' b c) {ι : H' →L[ℝ] H} {π : H →L[ℝ] H'}
    (hι : ∀ g, R (ι.compLpL 2 volume g) = ι.compLpL 2 volume (R' g))
    (hπ : ∀ f, π.compLpL 2 volume (R f) = R' (π.compLpL 2 volume f)) :
    CommutesUpTo R (InstantonKnot.between ι π b) (InstantonKnot.between ι π c) := fun f => by
  rw [fibreMul_between, fibreMul_between, fibreMul_between, hπ, ← map_add, hι, h]

variable {R : PathOperator H} {R' : PathOperator H'}

private theorem greenSum_lpInl (f : SquarePaths H) :
    greenSum R R' ((lpInl H H').compLpL 2 volume f) = (lpInl H H').compLpL 2 volume (R f) := by
  have h1 (f : SquarePaths H) :
      (lpInl H H').compLpL 2 volume f = (lpProd H H' volume).symm (f, 0) := by
    change _ = (lpInl H H').compLpL 2 volume f + (lpInr H H').compLpL 2 volume 0
    rw [map_zero, add_zero]
  refine (lpProd H H' volume).injective ?_
  rw [lpProd_greenSum, h1, h1, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  exact Prod.ext rfl (map_zero R')

private theorem greenSum_lpInr (f : SquarePaths H') :
    greenSum R R' ((lpInr H H').compLpL 2 volume f) = (lpInr H H').compLpL 2 volume (R' f) := by
  have h1 (f : SquarePaths H') :
      (lpInr H H').compLpL 2 volume f = (lpProd H H' volume).symm (0, f) := by
    change _ = (lpInl H H').compLpL 2 volume 0 + (lpInr H H').compLpL 2 volume f
    rw [map_zero, zero_add]
  refine (lpProd H H' volume).injective ?_
  rw [lpProd_greenSum, h1, h1, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  exact Prod.ext (map_zero R) rfl

private theorem fst_greenSum (f : SquarePaths (WithLp 2 (H × H'))) :
    (fstL 2 ℝ H H').compLpL 2 volume (greenSum R R' f) =
      R ((fstL 2 ℝ H H').compLpL 2 volume f) :=
  congrArg Prod.fst (lpProd_greenSum f)

private theorem snd_greenSum (f : SquarePaths (WithLp 2 (H × H'))) :
    (sndL 2 ℝ H H').compLpL 2 volume (greenSum R R' f) =
      R' ((sndL 2 ℝ H H').compLpL 2 volume f) :=
  congrArg Prod.snd (lpProd_greenSum f)

/-- The direct sum of two paths of operators. -/
def sumPath (b : ℝ →ᵇ H →L[ℝ] H) (b' : ℝ →ᵇ H' →L[ℝ] H') :
    ℝ →ᵇ WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H') :=
  between (lpInl H H') (fstL 2 ℝ H H') b + between (lpInr H H') (sndL 2 ℝ H H') b'

/-- The path of operators `(x, y) ↦ (P x - Q y, Q x - P y)` on pairs. -/
def pairPath (P Q : ℝ →ᵇ H →L[ℝ] H) : ℝ →ᵇ WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H) :=
  (between (lpInl H H) (fstL 2 ℝ H H) P + between (lpInr H H) (fstL 2 ℝ H H) Q) -
    (between (lpInl H H) (sndL 2 ℝ H H) Q + between (lpInr H H) (sndL 2 ℝ H H) P)

theorem sumPath_apply (b : ℝ →ᵇ H →L[ℝ] H) (b' : ℝ →ᵇ H' →L[ℝ] H') (t : ℝ)
    (p : WithLp 2 (H × H')) : sumPath b b' t p = toLp 2 (b t p.fst, b' t p.snd) :=
  ofLp_injective 2 (Prod.ext (add_zero _) (zero_add _))

theorem pairPath_apply (P Q : ℝ →ᵇ H →L[ℝ] H) (t : ℝ) (p : WithLp 2 (H × H)) :
    pairPath P Q t p = toLp 2 (P t p.fst - Q t p.snd, Q t p.fst - P t p.snd) :=
  ofLp_injective 2 (Prod.ext (congrArg₂ (· - ·) (add_zero _) (add_zero _))
    (congrArg₂ (· - ·) (zero_add _) (zero_add _)))

namespace CommutesUpTo

/-- **Direct sums.** -/
theorem sum {b c : ℝ →ᵇ H →L[ℝ] H} {b' c' : ℝ →ᵇ H' →L[ℝ] H'} (h : CommutesUpTo R b c)
    (h' : CommutesUpTo R' b' c') : CommutesUpTo (greenSum R R') (sumPath b b') (sumPath c c') :=
  (h.between greenSum_lpInl fst_greenSum).add (h'.between greenSum_lpInr snd_greenSum)

/-- **Complex structures on pairs.** -/
theorem pair {P Q C D : ℝ →ᵇ H →L[ℝ] H} (hP : CommutesUpTo R P C) (hQ : CommutesUpTo R Q D) :
    CommutesUpTo (greenSum R R) (pairPath P Q) (pairPath C D) := by
  have h1 := (hP.between greenSum_lpInl fst_greenSum).add (hQ.between greenSum_lpInr fst_greenSum)
  have h2 := (hQ.between greenSum_lpInl snd_greenSum).add (hP.between greenSum_lpInr snd_greenSum)
  have h3 := h1.add (h2.smul (-1))
  rwa [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h3

end CommutesUpTo

section Turns

variable {b b₂ : ℝ →ᵇ H →L[ℝ] H} {b' b₂' : ℝ →ᵇ H' →L[ℝ] H'}

private theorem sumPath_one : sumPath (1 : ℝ →ᵇ H →L[ℝ] H) (1 : ℝ →ᵇ H' →L[ℝ] H') = 1 := by
  ext t p
  rw [sumPath_apply]
  rfl

private theorem continuous_sumPath {Z : Type*} [TopologicalSpace Z] {b : Z → ℝ →ᵇ H →L[ℝ] H}
    {b' : Z → ℝ →ᵇ H' →L[ℝ] H'} (h : Continuous b) (h' : Continuous b') :
    Continuous fun z => sumPath (b z) (b' z) :=
  ((ContinuousLinearMap.continuous _).comp h).add ((ContinuousLinearMap.continuous _).comp h')

private theorem sumPath_comp_eq_id (h : ∀ t, b t ∘L b₂ t = .id ℝ H)
    (h' : ∀ t, b' t ∘L b₂' t = .id ℝ H') (t : ℝ) :
    sumPath b b' t ∘L sumPath b₂ b₂' t = .id ℝ (WithLp 2 (H × H')) := by
  refine ContinuousLinearMap.ext fun p => ?_
  change sumPath b b' t (sumPath b₂ b₂' t p) = p
  rw [sumPath_apply, sumPath_apply]
  exact ofLp_injective 2 (Prod.ext (DFunLike.congr_fun (h t) p.fst)
    (DFunLike.congr_fun (h' t) p.snd))

private theorem isTurn_sumPath {U B : ℝ →ᵇ H →L[ℝ] H} {U' B' : ℝ →ᵇ H' →L[ℝ] H'}
    (h : IsTurn R U B) (h' : IsTurn R' U' B') :
    IsTurn (greenSum R R') (sumPath U U') (sumPath B B') where
  comm f := (CommutesUpTo.sum (R := R) (R' := R') (b := U) (c := B) (b' := U') (c' := B')
    (fun f => (h.comm f).symm) (fun f => (h'.comm f).symm) f).symm
  exists_inverse := by
    obtain ⟨V, C, h1, h2, h3, h4⟩ := h.exists_inverse
    obtain ⟨V', C', h1', h2', h3', h4'⟩ := h'.exists_inverse
    refine ⟨sumPath V V', sumPath C C', sumPath_comp_eq_id h1 h1', sumPath_comp_eq_id h2 h2',
      fun t => ContinuousLinearMap.ext fun p => ?_, fun f =>
      (CommutesUpTo.sum (R := R) (R' := R') (b := V) (c := C) (b' := V') (c' := C')
        (fun f => (h4 f).symm) (fun f => (h4' f).symm) f).symm⟩
    change sumPath U U' t (sumPath C C' t p) + sumPath B B' t (sumPath V V' t p) = 0
    rw [sumPath_apply, sumPath_apply, sumPath_apply, sumPath_apply]
    exact ofLp_injective 2 (Prod.ext (DFunLike.congr_fun (h3 t) p.fst)
      (DFunLike.congr_fun (h3' t) p.snd))

/-- The direct sum of two invertible operators. -/
def unitSum (u : (H →L[ℝ] H)ˣ) (u' : (H' →L[ℝ] H')ˣ) :
    (WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H'))ˣ where
  val := termSum u.1 u'.1
  inv := termSum u⁻¹.1 u'⁻¹.1
  val_inv := by
    ext1 p
    exact ofLp_injective 2 (Prod.ext (DFunLike.congr_fun u.mul_inv p.fst)
      (DFunLike.congr_fun u'.mul_inv p.snd))
  inv_val := by
    ext1 p
    exact ofLp_injective 2 (Prod.ext (DFunLike.congr_fun u.inv_mul p.fst)
      (DFunLike.congr_fun u'.inv_mul p.snd))

theorem sumPath_const (c : H →L[ℝ] H) (c' : H' →L[ℝ] H') :
    sumPath (.const ℝ c) (.const ℝ c') = .const ℝ (termSum c c') := by
  ext t p
  rw [sumPath_apply]
  rfl

/-- **Direct sums of turns** which do not depend on the time. -/
theorem IsTurn.sum {g c : H →L[ℝ] H} {g' c' : H' →L[ℝ] H'} (h : IsTurn R (.const ℝ g) (.const ℝ c))
    (h' : IsTurn R' (.const ℝ g') (.const ℝ c')) :
    IsTurn (greenSum R R') (.const ℝ (termSum g g')) (.const ℝ (termSum c c')) := by
  rw [← sumPath_const, ← sumPath_const]
  exact isTurn_sumPath h h'

/-- **Paths of turns on direct sums.** -/
theorem IsTurnPath.sum {σ : ℝ} {U B : unitInterval → ℝ →ᵇ H →L[ℝ] H}
    {c₀ c₁ : unitInterval → (H →L[ℝ] H) × (H →L[ℝ] H)}
    {U' B' : unitInterval → ℝ →ᵇ H' →L[ℝ] H'}
    {c₀' c₁' : unitInterval → (H' →L[ℝ] H') × (H' →L[ℝ] H')} (h : IsTurnPath σ R U B c₀ c₁)
    (h' : IsTurnPath σ R' U' B' c₀' c₁') :
    IsTurnPath σ (greenSum R R') (fun z => sumPath (U z) (U' z)) (fun z => sumPath (B z) (B' z))
      (fun z => (termSum (c₀ z).1 (c₀' z).1, termSum (c₀ z).2 (c₀' z).2))
      fun z => (termSum (c₁ z).1 (c₁' z).1, termSum (c₁ z).2 (c₁' z).2) := by
  have h1 {l : Filter ℝ} {b : ℝ → H →L[ℝ] H} {b' : ℝ → H' →L[ℝ] H'} {c : H →L[ℝ] H}
      {c' : H' →L[ℝ] H'} (h : Tendsto b l (𝓝 c)) (h' : Tendsto b' l (𝓝 c')) :
      Tendsto (fun t => termSum (b t) (b' t)) l (𝓝 (termSum c c')) :=
    Tendsto.comp (f := fun t => (b t, b' t)) (g := fun c => termSum c.1 c.2)
      ((continuous_termSum continuous_fst continuous_snd).tendsto (c, c')) (h.prodMk_nhds h')
  have h2 (b : ℝ →ᵇ H →L[ℝ] H) (b' : ℝ →ᵇ H' →L[ℝ] H') (t : ℝ) :
      termSum (b t) (b' t) = sumPath b b' t := by
    ext1 p
    rw [sumPath_apply]
    rfl
  have h3 {l : Filter ℝ} {e : ℝ → ℝ} {b d : ℝ →ᵇ H →L[ℝ] H} {b' d' : ℝ →ᵇ H' →L[ℝ] H'}
      {x y : H →L[ℝ] H} {x' y' : H' →L[ℝ] H'}
      (h : Tendsto (fun t => (b (e t), d (e t))) l (𝓝 (x, y)))
      (h' : Tendsto (fun t => (b' (e t), d' (e t))) l (𝓝 (x', y'))) :
      Tendsto (fun t => (sumPath b b' (e t), sumPath d d' (e t))) l
        (𝓝 (termSum x x', termSum y y')) := by
    have h4 := h.fst_nhds
    have h4' := h'.fst_nhds
    have h5 := h.snd_nhds
    have h5' := h'.snd_nhds
    exact Tendsto.prodMk_nhds ((h1 h4 h4').congr fun t => h2 b b' (e t))
      ((h1 h5 h5').congr fun t => h2 d d' (e t))
  exact {
    isTurn z := isTurn_sumPath (h.isTurn z) (h'.isTurn z)
    continuous := continuous_sumPath h.continuous h'.continuous
    continuous_term := continuous_sumPath h.continuous_term h'.continuous_term
    apply_zero := by
      exact (congrArg₂ sumPath h.apply_zero h'.apply_zero).trans sumPath_one
    term_zero := by
      rw [h.term_zero, h'.term_zero]
      ext t p
      rw [sumPath_apply]
      rfl
    tendsto_atBot z := by
      exact h3 (h.tendsto_atBot z) (h'.tendsto_atBot z)
    tendsto_atTop z := by
      exact h3 (h.tendsto_atTop z) (h'.tendsto_atTop z) }

end Turns

end FurtherProofs.InstantonKnot
