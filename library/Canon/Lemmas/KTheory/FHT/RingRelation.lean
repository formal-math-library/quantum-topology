/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PairFrames
import Canon.Lemmas.KTheory.FHT.ThomPush
import Canon.Lemmas.KTheory.FHT.TubeProduct

/-!
# The Pontryagin product of push-forwards from the identity

Push-forwards from the identity of products with the Thom class are supported near the unit, where
a section of frames makes the twisting constant.  There the embedding of the Pontryagin product is
isotopic to the exchange of the factors, so the relation of the product holds for three such
push-forwards as soon as the exchange takes the triple product of the classes at the unit with
the Thom classes to the product of their product with them.

## Main definitions

* `KTheory.ConjugationTwisting.expCoord`: the squeezed logarithm near the unit.
* `KTheory.ConjugationTwisting.expTarget`: the target near the unit in exponential coordinates.
* `KTheory.ConjugationTwisting.HasExchangeRelation`: the relation at a given scale, given the
  exchange of the factors.

## Main results

* `KTheory.ConjugationTwisting.isTubeProduct_of_exchange`: the relation.
-/

open Topology Metric Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace KTheory.ConjugationTwisting

open CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction
-- Products and conjugations first: the search through the ambient unitary group is slow.
attribute [local instance high] Prod.mulAction Prod.continuousSMul Conjugation.instMulAction
  Conjugation.instContinuousSMulOfIsTopologicalGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {d : ℕ}

/-- The squeezed logarithm of a point of an exponential neighbourhood of the unit. -/
def expCoord (ε : ℝ) (y : FixedPoint G × ThomSpace G d) : lieSubmodule G :=
  squeeze ε (liePoint y.2.1)

omit [CompactSpace G] in
/-- The squeezed logarithm is continuous. -/
theorem continuous_expCoord (ε : ℝ) :
    Continuous (expCoord ε : FixedPoint G × ThomSpace G d → lieSubmodule G) :=
  continuous_squeeze.comp (continuous_fst.comp continuous_snd)

omit [CompactSpace G] in
/-- The squeezed logarithm is equivariant. -/
theorem expCoord_smul (ε : ℝ) (g : G) (y : FixedPoint G × ThomSpace G d) :
    expCoord ε (g • y) = adjointLinear g (expCoord ε y) :=
  congrArg liePoint (adjointPoint_squeeze_smul ε g y.2.1)

/-- The point of `(G × ℝ^d × M) × (𝔤 × ℝ^d)` with given exponential coordinates near the unit. -/
def expTarget (y : RingTarget G d) :
    (Suspended G (Conjugation G) d × MatrixConj G) × ThomSpace G d :=
  (((Conjugation.mk (expGroup (liePoint y.1.1.2.1)), y.1.1.2.2), y.1.2), y.2)

/-- The exponential coordinates are continuous. -/
theorem continuous_expTarget : Continuous (expTarget : RingTarget G d → _) :=
  (((continuous_expGroup.comp (continuous_fst.comp (continuous_snd.comp
    (continuous_fst.comp continuous_fst)))).prodMk (continuous_snd.comp (continuous_snd.comp
      (continuous_fst.comp continuous_fst)))).prodMk (continuous_snd.comp continuous_fst)).prodMk
    continuous_snd

/-- The exponential coordinates are equivariant. -/
theorem expTarget_smul (g : G) (y : RingTarget G d) : expTarget (g • y) = g • expTarget y :=
  Prod.ext (Prod.ext (Prod.ext (mk_expGroup_smul g y.1.1.2.1) rfl) rfl) rfl

/-- The exponential coordinates are injective near the unit. -/
theorem eq_of_expTarget_eq {r : ℝ} (hinj : InjOn (expGroup : lieSubmodule G → G) (ball 0 r))
    {x y : RingTarget G d} (hx : ‖liePoint x.1.1.2.1‖ < r) (hy : ‖liePoint y.1.1.2.1‖ < r)
    (h : expTarget x = expTarget y) : x = y := by
  simp only [expTarget, Prod.mk.injEq] at h
  refine Prod.ext (Prod.ext (Prod.ext (Subsingleton.elim _ _) (Prod.ext ?_ h.1.1.2)) h.1.2) h.2
  exact hinj (mem_ball_zero_iff.2 hx) (mem_ball_zero_iff.2 hy) h.1.1.1

omit [CompactSpace G] in
/-- Charts of the source near the unit. -/
theorem hasModel_ringSource : HasModel (RingSource G d)
    (((lieSubmodule G × EuclideanSpace ℝ (Fin d)) × (lieSubmodule G × EuclideanSpace ℝ (Fin d))) ×
      Matrix n n ℂ) :=
  (hasModel_fixedPoint_thomSpace.prod hasModel_fixedPoint_thomSpace).prod hasModel_matrixConj

variable {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) H P} {r : ℝ} {p : P}
  {π : G →* unitary (H →L[ℂ] H)} {s : lieSubmodule G → P}

-- The twisted groups over the product spaces agree by unfolding long instance paths.
set_option maxHeartbeats 1000000 in
/-- **Push-forwards along the ends of an isotopy near the unit agree.** -/
private theorem push_eq_of_smallIsotopy (hs : IsFrameSection τ r p π s) (hr : 0 < r)
    (hinj : InjOn (expGroup : lieSubmodule G → G) (ball 0 r))
    {h : ℝ → RingSource G d → RingTarget G d} (hh : IsSmallIsotopy r h)
    {k₀ k₁ : RingSource G d → (Suspended G (Conjugation G) d × MatrixConj G) × ThomSpace G d}
    (hk₀ : ∀ y, k₀ y = expTarget (h 0 y)) (hk₁ : ∀ y, k₁ y = expTarget (h 1 y))
    {F₀ F₁ : τ.PullbackFrames (Conjugation.oneMap (RingSource G d)) →
      τ.PullbackFrames (targetMap (G := G) d)}
    (hF₀ : IsBundleMap (τ.pullback (Conjugation.oneMap (RingSource G d)))
      (τ.pullback (targetMap d)) k₀ F₀)
    (hF₁ : IsBundleMap (τ.pullback (Conjugation.oneMap (RingSource G d)))
      (τ.pullback (targetMap d)) k₁ F₁)
    (ho₀ : IsOpenEmbedding k₀) (ho₁ : IsOpenEmbedding k₁)
    (hv₀ : ∀ q u, q.1.2 = τ.act p u →
      (F₀ q).1 = (k₀ q.1.1, τ.act (s (liePoint (h 0 q.1.1).1.1.2.1)) u))
    (hv₁ : ∀ q u, q.1.2 = τ.act p u →
      (F₁ q).1 = (k₁ q.1.1, τ.act (s (liePoint (h 1 q.1.1).1.1.2.1)) u))
    {z : equivariantK0 (τ.pullback (Conjugation.oneMap (RingSource G d))).action}
    (hz : z ∈ (τ.pullback (Conjugation.oneMap (RingSource G d))).twistedK) :
    hF₀.push ho₀ z = hF₁.push ho₁ z := by
  have : FiniteDimensional ℝ (Matrix n n ℂ) := inferInstance
  have : FiniteDimensional ℝ (lieSubmodule G × EuclideanSpace ℝ (Fin d)) := inferInstance
  let k : ℝ → RingSource G d → (Suspended G (Conjugation G) d × MatrixConj G) × ThomSpace G d :=
    fun t y => expTarget (h t y)
  have hkc : Continuous fun q : RingSource G d × ℝ => k q.2 q.1 :=
    continuous_expTarget.comp hh.continuous
  have ho := isOpenEmbedding_family hasModel_ringSource (hasModel_target (G := G) (d := d))
    (by simp only [Module.finrank_prod]; ring) k hkc fun t ht x y e =>
      hh.injective t ht (eq_of_expTarget_eq hinj (hh.norm_lt t ht x) (hh.norm_lt t ht y) e)
  let kk : EquivariantMap G (RingSource G d × WithTrivialAction G (Icc (0 : ℝ) 1))
      ((Suspended G (Conjugation G) d × MatrixConj G) × ThomSpace G d) :=
    ⟨⟨fun x => k (x.2.out : ℝ) x.1,
      hkc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩, fun g x => by
      show expTarget (h (x.2.out : ℝ) (g • x.1)) = g • expTarget (h (x.2.out : ℝ) x.1)
      rw [hh.smul _ x.2.out.2, expTarget_smul]⟩
  let w : RingSource G d × WithTrivialAction G (Icc (0 : ℝ) 1) → lieSubmodule G := fun x =>
    liePoint (h (x.2.out : ℝ) x.1).1.1.2.1
  have hwc : Continuous w :=
    (continuous_fst.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))).comp
      (hh.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have hfam := hs.exists_family (T := Icc (0 : ℝ) 1) (b := targetMap d) hr kk w hwc
    (fun x => hh.norm_lt _ x.2.out.2 x.1) (fun g x => by
      show liePoint (h (x.2.out : ℝ) (g • x.1)).1.1.2.1 = _
      rw [hh.smul _ x.2.out.2]
      rfl) fun _ => rfl
  let F := hfam.choose
  have hF := hfam.choose_spec.1
  have hFc := hfam.choose_spec.2.1
  have hFv := hfam.choose_spec.2.2
  have hiso := IsBundleMap.push_eq_of_isotopy (j := fun (t : Icc (0 : ℝ) 1) y => k t y) hF ho.2
    hFc ho.1 hz ⟨0, left_mem_Icc.2 zero_le_one⟩ ⟨1, right_mem_Icc.2 zero_le_one⟩
  refine ((IsBundleMap.push_congr hF₀ ho₀ (hF _) (ho.2 _) ?_ z).trans hiso).trans
    (IsBundleMap.push_congr hF₁ ho₁ (hF _) (ho.2 _) ?_ z).symm
  · refine hs.bundleMap_ext hr fun q u hu =>
      (hv₀ q u hu).trans (Eq.trans ?_ (hFv ⟨0, left_mem_Icc.2 zero_le_one⟩ q u hu).symm)
    exact Prod.ext (hk₀ q.1.1) rfl
  · refine hs.bundleMap_ext hr fun q u hu =>
      (hv₁ q u hu).trans (Eq.trans ?_ (hFv ⟨1, right_mem_Icc.2 zero_le_one⟩ q u hu).symm)
    exact Prod.ext (hk₁ q.1.1) rfl

-- The twisted groups over the product spaces agree by unfolding long instance paths.
set_option maxHeartbeats 1000000 in
/-- **Over one embedding the product of two sections is joined to the section at the logarithm
of the product.** -/
private theorem push_eq_of_pairSection (hs : IsFrameSection τ r p π s) (hr : 0 < r)
    (hinj : InjOn (expGroup : lieSubmodule G → G) (ball 0 r)) {ε : ℝ} (hε : 0 < ε) (hεr : ε ≤ r)
    {σ : lieSubmodule G × lieSubmodule G → P}
    (hσc : ContinuousOn σ (ball 0 r ×ˢ ball 0 r)) (hσ₀ : σ (0, 0) = p)
    (hσp : ∀ a b, ‖a‖ < r → ‖b‖ < r →
      τ.proj (σ (a, b)) = Conjugation.mk (expGroup a * expGroup b))
    (hσg : ∀ (g : G) a b, ‖a‖ < r → ‖b‖ < r →
      g • σ (a, b) = τ.act (σ (adjointLinear g a, adjointLinear g b)) (π g))
    {w : RingSource G d → lieSubmodule G} (hwc : Continuous w) (hw : ∀ q, ‖w q‖ < r)
    (hwg : ∀ (g : G) q, w (g • q) = adjointLinear g (w q))
    (hwe : ∀ q, expGroup (w q) = expGroup (expCoord ε q.1.1) * expGroup (expCoord ε q.1.2))
    {k : EquivariantMap G (RingSource G d)
      ((Suspended G (Conjugation G) d × MatrixConj G) × ThomSpace G d)}
    (hk : IsOpenEmbedding k.1)
    (hkw : ∀ q, (targetMap d).1 (k.1 q) = Conjugation.mk (expGroup (w q)))
    {F₀ F₁ : τ.PullbackFrames (Conjugation.oneMap (RingSource G d)) →
      τ.PullbackFrames (targetMap (G := G) d)}
    (hF₀ : IsBundleMap (τ.pullback (Conjugation.oneMap (RingSource G d)))
      (τ.pullback (targetMap d)) k.1 F₀)
    (hF₁ : IsBundleMap (τ.pullback (Conjugation.oneMap (RingSource G d)))
      (τ.pullback (targetMap d)) k.1 F₁)
    (hv₀ : ∀ q u, q.1.2 = τ.act p u →
      (F₀ q).1 = (k.1 q.1.1, τ.act (s (w q.1.1)) u))
    (hv₁ : ∀ q u, q.1.2 = τ.act p u →
      (F₁ q).1 = (k.1 q.1.1, τ.act (σ (expCoord ε q.1.1.1.1, expCoord ε q.1.1.1.2)) u))
    {z : equivariantK0 (τ.pullback (Conjugation.oneMap (RingSource G d))).action}
    (hz : z ∈ (τ.pullback (Conjugation.oneMap (RingSource G d))).twistedK) :
    hF₀.push hk z = hF₁.push hk z := by
  have hlt : ∀ y : FixedPoint G × ThomSpace G d, ‖expCoord ε y‖ < r := fun y =>
    (norm_squeeze_lt hε _).trans_le hεr
  let σ₀ : RingSource G d → P := fun q => s (w q)
  let σ₁ : RingSource G d → P := fun q => σ (expCoord ε q.1.1, expCoord ε q.1.2)
  let x : EquivariantMap G (RingSource G d) (Conjugation G) :=
    ⟨(targetMap d).1.comp k.1, fun g q => (congrArg _ (k.2 g q)).trans ((targetMap d).2 g _)⟩
  -- scaling of the coordinates in the two copies of the Lie algebra
  let shrink : RingSource G d × WithTrivialAction G (Icc (0 : ℝ) 1) → RingSource G d := fun q =>
    (((q.1.1.1.1, ((q.2.out : ℝ) • q.1.1.1.2.1, q.1.1.1.2.2)),
      (q.1.1.2.1, ((q.2.out : ℝ) • q.1.1.2.2.1, q.1.1.2.2.2))), q.1.2)
  have hscale : ∀ {Y : Type _} [TopologicalSpace Y] {a : Y → AdjointSpace G} {t : Y → ℝ},
      Continuous a → Continuous t → Continuous fun y => t y • a y := fun {Y} _ {a t} ha ht =>
    (show Continuous fun y => t y • liePoint (a y) from ht.smul ha)
  have ht : Continuous fun q : RingSource G d × WithTrivialAction G (Icc (0 : ℝ) 1) =>
      (q.2.out : ℝ) := continuous_subtype_val.comp continuous_snd
  have hshrink : Continuous shrink := by
    have hc : Continuous fun q : RingSource G d × WithTrivialAction G (Icc (0 : ℝ) 1) => q.1 :=
      continuous_fst
    exact (((continuous_fst.comp (continuous_fst.comp (continuous_fst.comp hc))).prodMk
      ((hscale (continuous_fst.comp (continuous_snd.comp (continuous_fst.comp
        (continuous_fst.comp hc)))) ht).prodMk (continuous_snd.comp (continuous_snd.comp
          (continuous_fst.comp (continuous_fst.comp hc)))))).prodMk
      ((continuous_fst.comp (continuous_snd.comp (continuous_fst.comp hc))).prodMk
        ((hscale (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
          (continuous_fst.comp hc)))) ht).prodMk (continuous_snd.comp (continuous_snd.comp
            (continuous_snd.comp (continuous_fst.comp hc))))))).prodMk (continuous_snd.comp hc)
  let m : EquivariantMap G (RingSource G d × WithTrivialAction G (Icc (0 : ℝ) 1))
      (RingSource G d) :=
    ⟨⟨shrink, hshrink⟩, fun g q => Prod.ext (Prod.ext
      (Prod.ext rfl (Prod.ext (adjoint_smul_comm _ g _) rfl))
      (Prod.ext rfl (Prod.ext (adjoint_smul_comm _ g _) rfl))) rfl⟩
  have h₀c : Continuous σ₀ :=
    hs.continuousOn.comp_continuous hwc fun q => mem_ball_zero_iff.2 (hw q)
  have h₀p : ∀ q, τ.proj (σ₀ q) = x.1 q := fun q =>
    (hs.proj_eq _ (hw q)).trans (hkw q).symm
  have h₀g : ∀ (g : G) q, g • σ₀ q = τ.act (σ₀ (g • q)) (π g) := fun g q =>
    (hs.smul_eq g _ (hw q)).trans (congrArg (fun X => τ.act (s X) (π g)) (hwg g q).symm)
  have hE₁ : Continuous fun q : RingSource G d => expCoord ε q.1.1 :=
    (continuous_expCoord ε).comp (continuous_fst.comp continuous_fst)
  have hE₂ : Continuous fun q : RingSource G d => expCoord ε q.1.2 :=
    (continuous_expCoord ε).comp (continuous_snd.comp continuous_fst)
  have h₁c : Continuous σ₁ := hσc.comp_continuous (hE₁.prodMk hE₂)
    fun q => ⟨mem_ball_zero_iff.2 (hlt _), mem_ball_zero_iff.2 (hlt _)⟩
  have h₁p : ∀ q, τ.proj (σ₁ q) = x.1 q := fun q =>
    (hσp _ _ (hlt q.1.1) (hlt q.1.2)).trans
      ((congrArg Conjugation.mk (hwe q).symm).trans (hkw q).symm)
  have h₁g : ∀ (g : G) q, g • σ₁ q = τ.act (σ₁ (g • q)) (π g) := fun g q =>
    (hσg g _ _ (hlt q.1.1) (hlt q.1.2)).trans (congrArg₂ (fun a b => τ.act (σ (a, b)) (π g))
      (expCoord_smul ε g q.1.1).symm (expCoord_smul ε g q.1.2).symm)
  have hzero : ∀ q, σ₁ (m.1 (q, WithTrivialAction.mk ⟨0, left_mem_Icc.2 zero_le_one⟩)) =
      σ₀ (m.1 (q, WithTrivialAction.mk ⟨0, left_mem_Icc.2 zero_le_one⟩)) := fun q => by
    have hz₁ : ∀ a : AdjointSpace G, squeeze ε (liePoint ((0 : ℝ) • a)) = 0 := fun a => by
      have h0 : liePoint ((0 : ℝ) • a) = (0 : lieSubmodule G) := zero_smul ℝ (liePoint a)
      rw [h0]
      simp [squeeze]
    have h1 : expCoord ε (m.1 (q, WithTrivialAction.mk
        ⟨0, left_mem_Icc.2 zero_le_one⟩)).1.1 = 0 := hz₁ q.1.1.2.1
    have h2 : expCoord ε (m.1 (q, WithTrivialAction.mk
        ⟨0, left_mem_Icc.2 zero_le_one⟩)).1.2 = 0 := hz₁ q.1.2.2.1
    have hw0 : w (m.1 (q, WithTrivialAction.mk ⟨0, left_mem_Icc.2 zero_le_one⟩)) = 0 := by
      refine hinj (mem_ball_zero_iff.2 (hw _)) (mem_ball_self hr) ?_
      have h3 : expGroup (0 : lieSubmodule G) = 1 := injective_toMatrix (by
        rw [toMatrix_expGroup]
        exact (by simp : NormedSpace.exp ((0 : lieSubmodule G) : Matrix n n ℂ) = 1))
      rw [hwe, h1, h2, h3, one_mul]
    exact (congrArg σ (Prod.ext h1 h2)).trans (hσ₀.trans (hs.map_zero.symm.trans
      (congrArg s hw0).symm))
  have hint := τ.exists_interpolate_section
    (W' := RingSource G d × WithTrivialAction G (Icc (0 : ℝ) 1))
    (x := x) (c := Conjugation.oneMap (RingSource G d)) (σ₀ := σ₀) (σ₁ := σ₁) (π := fun g => π g)
    (fun _ => (hs.proj_base hr).symm) hs.smul_base h₀c h₀p h₀g h₁c h₁p h₁g EquivariantMap.fst m
  let σt := hint.choose
  have hσtc : Continuous σt := hint.choose_spec.1
  have hσtp := hint.choose_spec.2.1
  have hσtg := hint.choose_spec.2.2.1
  have hσt1 := hint.choose_spec.2.2.2.1
  have hσt0 := hint.choose_spec.2.2.2.2
  have hfam := τ.exists_bundleMap_family (T := Icc (0 : ℝ) 1) (b := targetMap d)
    (c := Conjugation.oneMap (RingSource G d)) (fun _ => (hs.proj_base hr).symm) hs.smul_base
    ⟨k.1.comp ⟨Prod.fst, continuous_fst⟩, fun g q => k.2 g q.1⟩ hσtc hσtp hσtg
  let F := hfam.choose
  have hF := hfam.choose_spec.1
  have hFc := hfam.choose_spec.2.1
  have hFv := hfam.choose_spec.2.2
  have hiso := IsBundleMap.push_eq_of_isotopy (j := fun _ : Icc (0 : ℝ) 1 => k.1) hF (fun _ => hk)
    hFc (hk.prodMap IsOpenEmbedding.id) hz ⟨0, left_mem_Icc.2 zero_le_one⟩
    ⟨1, right_mem_Icc.2 zero_le_one⟩
  refine ((IsBundleMap.push_congr hF₀ hk (hF _) hk ?_ z).trans hiso).trans
    (IsBundleMap.push_congr hF₁ hk (hF _) hk ?_ z).symm
  · refine hs.bundleMap_ext hr fun q u hu => (hv₀ q u hu).trans
      (Eq.trans ?_ (hFv ⟨0, left_mem_Icc.2 zero_le_one⟩ q u hu).symm)
    refine Prod.ext rfl (congrArg (fun a => τ.act a u)
      (hσt0 (q.1.1, WithTrivialAction.mk ⟨0, left_mem_Icc.2 zero_le_one⟩) ?_).symm)
    exact hzero q.1.1
  · refine hs.bundleMap_ext hr fun q u hu => (hv₁ q u hu).trans
      (Eq.trans ?_ (hFv ⟨1, right_mem_Icc.2 zero_le_one⟩ q u hu).symm)
    refine Prod.ext rfl (congrArg (fun a => τ.act a u)
      (hσt1 (q.1.1, WithTrivialAction.mk ⟨1, right_mem_Icc.2 zero_le_one⟩) ?_).symm)
    exact Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext (one_smul ℝ _) rfl))
      (Prod.ext rfl (Prod.ext (one_smul ℝ _) rfl))) rfl

-- The twisted groups over the product spaces agree by unfolding long instance paths.
set_option maxHeartbeats 1000000 in
/-- **The product of two push-forwards of classes near the unit** is the push-forward of their
product along the product of the sections. -/
private theorem exists_pairPush (hs : IsFrameSection τ r p π s) (hr : 0 < r)
    (μ : MultiplicationIso τ)
    {ε : ℝ} (hε : 0 < ε) (hεr : ε ≤ r)
    {σ : lieSubmodule G × lieSubmodule G → P}
    (hσc : ContinuousOn σ (ball 0 r ×ˢ ball 0 r))
    (hσp : ∀ a b, ‖a‖ < r → ‖b‖ < r →
      τ.proj (σ (a, b)) = Conjugation.mk (expGroup a * expGroup b))
    (hσg : ∀ (g : G) a b, ‖a‖ < r → ‖b‖ < r →
      g • σ (a, b) = τ.act (σ (adjointLinear g a, adjointLinear g b)) (π g))
    (hσv : ∀ (u v w : unitary (H →L[ℂ] H)), μ.frame (τ.act p u) (τ.act p v) = τ.act p w → ∀ a b,
      μ.frame (τ.act (s a) u) (τ.act (s b) v) = τ.act (σ (a, b)) w)
    {je : EquivariantMap G (FixedPoint G × ThomSpace G d) (Suspended G (Conjugation G) d)}
    (hje : IsOpenEmbedding je.1)
    (hjev : ∀ y, je.1 y = (Conjugation.mk (expGroup (expCoord ε y)), y.2.2))
    {F : τ.PullbackFrames (Conjugation.oneMap (FixedPoint G × ThomSpace G d)) →
      τ.PullbackFrames (EquivariantMap.fst :
        EquivariantMap G (Suspended G (Conjugation G) d) (Conjugation G))}
    (hF : IsBundleMap (τ.pullback (Conjugation.oneMap (FixedPoint G × ThomSpace G d)))
      (τ.pullback EquivariantMap.fst) je.1 F)
    (hFv : ∀ q u, q.1.2 = τ.act p u → (F q).1 = (je.1 q.1.1, τ.act (s (expCoord ε q.1.1)) u)) :
    ∃ (F₂ : τ.PullbackFrames (Conjugation.oneMap
        ((FixedPoint G × ThomSpace G d) × (FixedPoint G × ThomSpace G d))) →
          τ.PullbackFrames (pairMul (G := G) d))
      (hF₂ : IsBundleMap (τ.pullback (Conjugation.oneMap
        ((FixedPoint G × ThomSpace G d) × (FixedPoint G × ThomSpace G d))))
          (τ.pullback (pairMul d)) (Prod.map je.1 je.1) F₂),
      (∀ q u, q.1.2 = τ.act p u → (F₂ q).1 =
        (Prod.map je.1 je.1 q.1.1, τ.act (σ (expCoord ε q.1.1.1, expCoord ε q.1.1.2)) u)) ∧
      ∀ {zV zW zP}, (constSquare (FixedPoint G × ThomSpace G d) (FixedPoint G × ThomSpace G d)
          μ).IsProduct zV zW zP →
        (suspendedSquare μ d).IsProduct (hF.push hje zV) (hF.push hje zW)
          (hF₂.push (hje.prodMap hje) zP) := by
  have hlt : ∀ y : FixedPoint G × ThomSpace G d, ‖expCoord ε y‖ < r := fun y =>
    (norm_squeeze_lt hε _).trans_le hεr
  have hfam := τ.exists_bundleMap_family (T := PUnit.{1}) (b := pairMul (G := G) d)
    (c := Conjugation.oneMap ((FixedPoint G × ThomSpace G d) × (FixedPoint G × ThomSpace G d)))
    (fun _ => (hs.proj_base hr).symm) hs.smul_base
    ⟨⟨fun x => (je.1 x.1.1, je.1 x.1.2), (je.1.continuous.comp (continuous_fst.comp
      continuous_fst)).prodMk (je.1.continuous.comp (continuous_snd.comp continuous_fst))⟩,
      fun g x => Prod.ext (je.2 g x.1.1) (je.2 g x.1.2)⟩
    (σ := fun x => σ (expCoord ε x.1.1, expCoord ε x.1.2))
    (hσc.comp_continuous (((continuous_expCoord ε).comp (continuous_fst.comp continuous_fst)).prodMk
      ((continuous_expCoord ε).comp (continuous_snd.comp continuous_fst)))
      fun x => ⟨mem_ball_zero_iff.2 (hlt _), mem_ball_zero_iff.2 (hlt _)⟩)
    (fun x => by
      rw [hσp _ _ (hlt _) (hlt _)]
      change _ = Conjugation.mk ((je.1 x.1.1).1.out * (je.1 x.1.2).1.out)
      rw [hjev, hjev]
      rfl)
    (fun g x => by
      rw [hσg g _ _ (hlt _) (hlt _)]
      exact congrArg (τ.act · _) (congrArg₂ (fun a b => σ (a, b))
        (expCoord_smul ε g x.1.1).symm (expCoord_smul ε g x.1.2).symm))
  let Φ := hfam.choose
  have hΦ := hfam.choose_spec.1
  have hΦv := hfam.choose_spec.2.2
  refine ⟨Φ PUnit.unit, hΦ PUnit.unit, hΦv PUnit.unit, fun {zV zW zP} h => ?_⟩
  refine Pairing.IsProduct.push (μ' := suspendedSquare μ d) hF hF (hΦ PUnit.unit) hje hje
    (hje.prodMap hje) rfl rfl (fun q₁ q₂ => ?_) IsHomeomorph.id (fun _ => rfl) h
  obtain ⟨u, hu⟩ := τ.exists_act_eq p q₁.1.2 ((hs.proj_base hr).trans q₁.2)
  obtain ⟨v, hv⟩ := τ.exists_act_eq p q₂.1.2 ((hs.proj_base hr).trans q₂.2)
  have hpp : τ.proj p = τ.proj (μ.frame q₁.1.2 q₂.1.2) :=
    (hs.proj_base hr).trans (((congrArg Conjugation.mk (one_mul (1 : G))).symm.trans
      (congrArg₂ (fun a b : Conjugation G => Conjugation.mulMap.1 (a, b))
        q₁.2 q₂.2)).trans (μ.proj_frame _ _).symm)
  obtain ⟨w, hw⟩ := τ.exists_act_eq p (μ.frame q₁.1.2 q₂.1.2) hpp
  have h₁ : (F q₁).1.2 = τ.act (s (expCoord ε q₁.1.1)) u :=
    congrArg Prod.snd (hFv q₁ u hu.symm)
  have h₂ : (F q₂).1.2 = τ.act (s (expCoord ε q₂.1.1)) v :=
    congrArg Prod.snd (hFv q₂ v hv.symm)
  have h₃ : μ.frame (τ.act p u) (τ.act p v) = τ.act p w :=
    (congrArg₂ μ.frame hu hv).trans hw.symm
  refine Subtype.ext (Eq.trans ?_ (hΦv PUnit.unit
    ((constSquare _ _ μ).frame q₁ q₂) w hw.symm).symm)
  exact Prod.ext (Prod.ext (hF.proj_map q₁) (hF.proj_map q₂))
    ((congrArg₂ μ.frame h₁ h₂).trans (hσv u v w h₃ _ _))

/-- The exponential coordinates of a pair of points near the unit. -/
private theorem tubeMap_pair {ρ : MatrixConj G →ₗ[ℝ] AdjointSpace G} {ε : ℝ}
    {je : EquivariantMap G (FixedPoint G × ThomSpace G d) (Suspended G (Conjugation G) d)}
    (hjev : ∀ y, je.1 y = (Conjugation.mk (expGroup (expCoord ε y)), y.2.2))
    (q : RingSource G d) :
    tubeMap ρ (squeeze ε) (Prod.map (Prod.map je.1 je.1) id q) =
      tubeMap ρ (squeeze ε)
        (((Conjugation.mk (expGroup (squeeze ε (liePoint q.1.1.2.1))), q.1.1.2.2),
          (Conjugation.mk (expGroup (squeeze ε (liePoint q.1.2.2.1))), q.1.2.2.2)), q.2) :=
  congrArg (tubeMap ρ (squeeze ε)) (Prod.ext (Prod.ext (hjev q.1.1) (hjev q.1.2)) rfl)

-- The twisted groups over the product spaces agree by unfolding long instance paths.
set_option maxHeartbeats 1000000 in
/-- **The maps of twistings at the ends of an isotopy near the unit.** -/
private theorem exists_endPush (hs : IsFrameSection τ r p π s) (hr : 0 < r)
    (hinj : InjOn (expGroup : lieSubmodule G → G) (ball 0 r))
    {h : ℝ → RingSource G d → RingTarget G d} (hh : IsSmallIsotopy r h) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ (k : EquivariantMap G (RingSource G d)
        ((Suspended G (Conjugation G) d × MatrixConj G) × ThomSpace G d))
      (F : τ.PullbackFrames (Conjugation.oneMap (RingSource G d)) →
        τ.PullbackFrames (targetMap (G := G) d))
      (_ : IsBundleMap (τ.pullback (Conjugation.oneMap (RingSource G d)))
        (τ.pullback (targetMap d)) k.1 F),
      IsOpenEmbedding k.1 ∧ (∀ y, k.1 y = expTarget (h t y)) ∧
      ∀ q u, q.1.2 = τ.act p u →
        (F q).1 = (k.1 q.1.1, τ.act (s (liePoint (h t q.1.1).1.1.2.1)) u) := by
  have : FiniteDimensional ℝ (Matrix n n ℂ) := inferInstance
  have : FiniteDimensional ℝ (lieSubmodule G × EuclideanSpace ℝ (Fin d)) := inferInstance
  have hc : Continuous fun y : RingSource G d => h t y :=
    hh.continuous.comp (continuous_id.prodMk continuous_const)
  have ho := isOpenEmbedding_family hasModel_ringSource (hasModel_target (G := G) (d := d))
    (by simp only [Module.finrank_prod]; ring) (fun t y => expTarget (h t y))
    (continuous_expTarget.comp hh.continuous) fun t ht x y e =>
      hh.injective t ht (eq_of_expTarget_eq hinj (hh.norm_lt t ht x) (hh.norm_lt t ht y) e)
  let k : EquivariantMap G (RingSource G d)
      ((Suspended G (Conjugation G) d × MatrixConj G) × ThomSpace G d) :=
    ⟨⟨fun y => expTarget (h t y), continuous_expTarget.comp hc⟩, fun g y => by
      show expTarget (h t (g • y)) = g • expTarget (h t y)
      rw [hh.smul t ht, expTarget_smul]⟩
  have hF := hs.exists_bundleMap (b := targetMap d) hr k
    (fun y => liePoint (h t y).1.1.2.1)
    ((continuous_fst.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))).comp hc)
    (fun y => hh.norm_lt t ht y) (fun g y => by
      show liePoint (h t (g • y)).1.1.2.1 = _
      rw [hh.smul t ht]
      rfl) fun _ => rfl
  exact ⟨k, hF.choose, hF.choose_spec.1, ho.2 ⟨t, ht⟩, fun _ => rfl, hF.choose_spec.2⟩

-- The twisted groups over the product spaces agree by unfolding long instance paths.
set_option maxHeartbeats 2000000 in
/-- **The push-forwards along the embedding of the product near the unit and along the exchange
agree.** -/
private theorem push_eq_push_exchange (hs : IsFrameSection τ r p π s) (hr : 0 < r)
    (hinj : InjOn (expGroup : lieSubmodule G → G) (ball 0 r)) {ε : ℝ} (hε : 0 < ε) (hεr : ε ≤ r)
    {ρ : MatrixConj G →ₗ[ℝ] AdjointSpace G}
    {σ : lieSubmodule G × lieSubmodule G → P}
    (hσc : ContinuousOn σ (ball 0 r ×ˢ ball 0 r)) (hσ₀ : σ (0, 0) = p)
    (hσp : ∀ a b, ‖a‖ < r → ‖b‖ < r →
      τ.proj (σ (a, b)) = Conjugation.mk (expGroup a * expGroup b))
    (hσg : ∀ (g : G) a b, ‖a‖ < r → ‖b‖ < r →
      g • σ (a, b) = τ.act (σ (adjointLinear g a, adjointLinear g b)) (π g))
    {je : EquivariantMap G (FixedPoint G × ThomSpace G d) (Suspended G (Conjugation G) d)}
    (hjev : ∀ y, je.1 y = (Conjugation.mk (expGroup (expCoord ε y)), y.2.2))
    {h₁ h₂ h₃ : ℝ → RingSource G d → RingTarget G d} (hh₁ : IsSmallIsotopy r h₁)
    (hh₂ : IsSmallIsotopy r h₂) (hh₃ : IsSmallIsotopy r h₃)
    (he₁ : ∀ q : RingSource G d, expTarget (h₁ 1 q) =
      tubeMap ρ (squeeze ε) (Prod.map (Prod.map je.1 je.1) id q))
    (he₁₂ : ∀ q, h₁ 0 q = h₂ 1 q) (he₂₃ : ∀ q, h₂ 0 q = h₃ 0 q)
    (he₃ : ∀ q, h₃ 1 q =
      (((q.1.1.1, (adjointPoint (squeeze ε (liePoint q.1.1.2.1)), q.1.1.2.2)), q.2), q.1.2.2))
    {kA kR : RingSource G d → (Suspended G (Conjugation G) d × MatrixConj G) × ThomSpace G d}
    (hkA : ∀ q, kA q = tubeMap ρ (squeeze ε) (Prod.map (Prod.map je.1 je.1) id q))
    (hkR : ∀ q, kR q = ((je.1 q.1.1, q.2), q.1.2.2))
    {FA FR : τ.PullbackFrames (Conjugation.oneMap (RingSource G d)) →
      τ.PullbackFrames (targetMap (G := G) d)}
    (hFA : IsBundleMap (τ.pullback (Conjugation.oneMap (RingSource G d)))
      (τ.pullback (targetMap d)) kA FA)
    (hFR : IsBundleMap (τ.pullback (Conjugation.oneMap (RingSource G d)))
      (τ.pullback (targetMap d)) kR FR)
    (hoA : IsOpenEmbedding kA) (hoR : IsOpenEmbedding kR)
    (hvA : ∀ q u, q.1.2 = τ.act p u →
      (FA q).1 = (kA q.1.1, τ.act (σ (expCoord ε q.1.1.1.1, expCoord ε q.1.1.1.2)) u))
    (hvR : ∀ q u, q.1.2 = τ.act p u →
      (FR q).1 = (kR q.1.1, τ.act (s (expCoord ε q.1.1.1.1)) u))
    {z : equivariantK0 (τ.pullback (Conjugation.oneMap (RingSource G d))).action}
    (hz : z ∈ (τ.pullback (Conjugation.oneMap (RingSource G d))).twistedK) :
    hFA.push hoA z = hFR.push hoR z := by
  have h₁₁ := exists_endPush hs hr hinj hh₁ (right_mem_Icc.2 zero_le_one)
  have h₁₀ := exists_endPush hs hr hinj hh₁ (left_mem_Icc.2 zero_le_one)
  have h₂₀ := exists_endPush hs hr hinj hh₂ (left_mem_Icc.2 zero_le_one)
  have hB := h₁₁.choose_spec.choose_spec.choose
  have hBo := h₁₁.choose_spec.choose_spec.choose_spec.1
  have hBk := h₁₁.choose_spec.choose_spec.choose_spec.2.1
  have hBv := h₁₁.choose_spec.choose_spec.choose_spec.2.2
  have hC := h₁₀.choose_spec.choose_spec.choose
  have hCo := h₁₀.choose_spec.choose_spec.choose_spec.1
  have hCk := h₁₀.choose_spec.choose_spec.choose_spec.2.1
  have hCv := h₁₀.choose_spec.choose_spec.choose_spec.2.2
  have hD := h₂₀.choose_spec.choose_spec.choose
  have hDo := h₂₀.choose_spec.choose_spec.choose_spec.1
  have hDk := h₂₀.choose_spec.choose_spec.choose_spec.2.1
  have hDv := h₂₀.choose_spec.choose_spec.choose_spec.2.2
  have hkB : kA = h₁₁.choose.1 := funext fun q => (hkA q).trans ((he₁ q).symm.trans (hBk q).symm)
  have hFA' : IsBundleMap (τ.pullback (Conjugation.oneMap (RingSource G d)))
      (τ.pullback (targetMap d)) h₁₁.choose.1 FA := hkB ▸ hFA
  have h0 : hB.push hBo z = hFA'.push hBo z := by
    refine push_eq_of_pairSection hs hr hinj hε hεr hσc hσ₀ hσp hσg
      (w := fun q => liePoint (h₁ 1 q).1.1.2.1) ?_ (fun q => hh₁.norm_lt 1
        (right_mem_Icc.2 zero_le_one) q) (fun g q => ?_) (fun q => ?_) hBo (fun q => ?_) hB hFA'
      hBv (fun q u hu => (hvA q u hu).trans (Prod.ext (congrFun hkB q.1.1) rfl)) hz
    · exact (continuous_fst.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))).comp
        (hh₁.continuous.comp (continuous_id.prodMk continuous_const))
    · show liePoint (h₁ 1 (g • q)).1.1.2.1 = _
      rw [hh₁.smul 1 (right_mem_Icc.2 zero_le_one)]
      rfl
    · exact congrArg (fun y : (Suspended G (Conjugation G) d × MatrixConj G) × ThomSpace G d =>
        y.1.1.1.out) ((he₁ q).trans (tubeMap_pair hjev q))
    · exact congrArg (targetMap d).1 (hBk q)
  have h1 : hC.push hCo z = hB.push hBo z :=
    push_eq_of_smallIsotopy hs hr hinj hh₁ hCk hBk hC hB hCo hBo hCv hBv hz
  have h2 : hD.push hDo z = hC.push hCo z :=
    push_eq_of_smallIsotopy hs hr hinj hh₂ hDk
      (fun q => (hCk q).trans (congrArg expTarget (he₁₂ q))) hD hC hDo hCo hDv
      (fun q u hu => (hCv q u hu).trans (Prod.ext rfl
        (congrArg (fun y : RingTarget G d => τ.act (s (liePoint y.1.1.2.1)) u) (he₁₂ q.1.1)))) hz
  have h3 : hD.push hDo z = hFR.push hoR z := by
    refine push_eq_of_smallIsotopy hs hr hinj hh₃
      (fun q => (hDk q).trans (congrArg expTarget (he₂₃ q))) (fun q => ?_) hD hFR hDo hoR
      (fun q u hu => (hDv q u hu).trans (Prod.ext rfl
        (congrArg (fun y : RingTarget G d => τ.act (s (liePoint y.1.1.2.1)) u) (he₂₃ q.1.1))))
      (fun q u hu => (hvR q u hu).trans (Prod.ext rfl
        (congrArg (fun y : RingTarget G d => τ.act (s (liePoint y.1.1.2.1)) u)
          (he₃ q.1.1).symm))) hz
    rw [he₃, hkR, hjev]
    rfl
  exact (IsBundleMap.push_congr hFA hoA hFA' hBo (fun _ => rfl) z).trans
    (h0.symm.trans (h1.symm.trans (h2.symm.trans h3)))

set_option synthInstance.maxHeartbeats 100000 in
/-- At scale `ε`: three push-forwards from the unit of classes times the Thom class are in the
relation of the Pontryagin product as soon as the exchange of the factors takes the product of the
first two classes with the Thom class of the matrices to the product of the third with the Thom
classes of the matrices and of `𝔤 × ℝ^d`. -/
def HasExchangeRelation (μ : MultiplicationIso τ) (S : SpinOrientation G d) (p : P)
    (s : lieSubmodule G → P) (ε : ℝ) : Prop :=
  ∀ (je : EquivariantMap G (FixedPoint G × ThomSpace G d) (Suspended G (Conjugation G) d))
    (hje : IsOpenEmbedding je.1)
    (_ : ∀ y, je.1 y = (Conjugation.mk (expGroup (expCoord ε y)), y.2.2))
    (F : τ.PullbackFrames (Conjugation.oneMap (FixedPoint G × ThomSpace G d)) →
      τ.PullbackFrames (EquivariantMap.fst :
        EquivariantMap G (Suspended G (Conjugation G) d) (Conjugation G)))
    (hF : IsBundleMap (τ.pullback (Conjugation.oneMap (FixedPoint G × ThomSpace G d)))
      (τ.suspension d) je.1 F)
    (_ : ∀ q u, q.1.2 = τ.act p u →
      (F q).1 = (je.1 q.1.1, τ.act (s (expCoord ε q.1.1)) u))
    (zV zW zU : equivariantK0
      (τ.pullback (Conjugation.oneMap (FixedPoint G × ThomSpace G d))).action)
    (zP : equivariantK0 (τ.pullback (Conjugation.oneMap
      ((FixedPoint G × ThomSpace G d) × (FixedPoint G × ThomSpace G d)))).action)
    (zE : equivariantK0 (τ.pullback (Conjugation.oneMap (RingSource G d))).action)
    (zM : equivariantK0 (τ.pullback (Conjugation.oneMap
      ((FixedPoint G × ThomSpace G d) × MatrixConj G))).action)
    (zF : equivariantK0 (τ.pullback (Conjugation.oneMap (RingTarget G d))).action)
    (_ : (constSquare (FixedPoint G × ThomSpace G d) (FixedPoint G × ThomSpace G d)
      μ).IsProduct zV zW zP)
    (_ : (constScalar τ ((FixedPoint G × ThomSpace G d) × (FixedPoint G × ThomSpace G d))
      (MatrixConj G)).IsProduct zP S.matrices.thomClass zE)
    (_ : (constScalar τ (FixedPoint G × ThomSpace G d) (MatrixConj G)).IsProduct zU
      S.matrices.thomClass zM)
    (_ : (constScalar τ ((FixedPoint G × ThomSpace G d) × MatrixConj G)
      (ThomSpace G d)).IsProduct zM S.lie.thomClass zF)
    (X : EquivariantMap G (RingSource G d) (RingTarget G d)) (hX : IsOpenEmbedding X.1)
    (_ : ∀ q, X.1 q = (((q.1.1.1, q.1.1.2), q.2), q.1.2.2))
    (_ : τ.pushOpen (Conjugation.oneMap (RingSource G d))
      (Conjugation.oneMap (RingTarget G d)) X (fun _ => rfl) hX zE = zF)
    (a b y : τ.TwistedKDegree d), a.val = hF.push hje zV → b.val = hF.push hje zW →
      y.val = hF.push hje zU → IsTubeProduct τ μ S a b y

-- The twisted groups over the product spaces agree by unfolding long instance paths.
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- **The relation of the Pontryagin product near the unit.**  All small scales have
the exchange relation. -/
theorem isTubeProduct_of_exchange (hs : IsFrameSection τ r p π s) (hr : 0 < r)
    (hinj : InjOn (expGroup : lieSubmodule G → G) (ball 0 r)) (μ : MultiplicationIso τ)
    (S : SpinOrientation G d) :
    ∃ ε₀ > 0, ε₀ ≤ r ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → HasExchangeRelation μ S p s ε := by
  have hρ := exists_equivariantProjection (G := G)
  let ρ := hρ.choose
  have hρ₁ : ∀ A : AdjointSpace G, ρ A.out = A := hρ.choose_spec.1
  have hρ₂ : ∀ (g : G) A, ρ (g • A) = g • ρ A := hρ.choose_spec.2
  have hi := exists_ringIsotopy (d := d) hρ₁ hρ₂ hr hinj
  have ht := exists_tubeMap_of_le (d := d) hρ₁ hρ₂
  have hpsec := hs.exists_pairSection hr μ
  refine ⟨min r (min hi.choose ht.choose),
    lt_min hr (lt_min hi.choose_spec.1 ht.choose_spec.1), min_le_left _ _, ?_⟩
  intro ε hε hεle je hje hjev F hF hFv zV zW zU zP zE zM zF hzP hzE hzM hzF X hX hXv hpush a b y
    ha hb hy
  let σ := hpsec.choose
  have hσc := hpsec.choose_spec.1
  have hσ₀ := hpsec.choose_spec.2.1
  have hσp := hpsec.choose_spec.2.2.1
  have hσg := hpsec.choose_spec.2.2.2.1
  have hσv := hpsec.choose_spec.2.2.2.2
  have hεr : ε ≤ r := hεle.trans (min_le_left _ _)
  have hεε₁ := hεle.trans ((min_le_right r _).trans (min_le_left _ _))
  have hεδ := hεle.trans ((min_le_right r _).trans (min_le_right _ _))
  have hh := hi.choose_spec.2 ε hε hεε₁
  have hhs := hh.choose_spec.choose_spec.choose_spec
  have hh₁ := hhs.1
  have hh₂ := hhs.2.1
  have hh₃ := hhs.2.2.1
  have he₁ := hhs.2.2.2.1
  have he₁₂ := hhs.2.2.2.2.1
  have he₂₃ := hhs.2.2.2.2.2.1
  have he₃ := hhs.2.2.2.2.2.2
  have hj' := ht.choose_spec.2 ε hε hεδ
  let j := hj'.choose
  have hj : IsOpenEmbedding j.1 := hj'.choose_spec.1
  have hjX := hj'.choose_spec.2.1
  have hjq := hj'.choose_spec.2.2.1
  have hpair := exists_pairPush hs hr μ hε hεr hσc hσp hσg hσv hje hjev hF hFv
  have hF₂ := hpair.choose_spec.choose
  have hF₂v := hpair.choose_spec.choose_spec.1
  have hF₂p := hpair.choose_spec.choose_spec.2 hzP
  have hE := exists_isBundleMap_compFst (MatrixConj G) hF₂
  have hF₃ := hE.choose_spec.1
  have hF₃v := hE.choose_spec.2
  have hM := exists_isBundleMap_compFst (MatrixConj G) hF
  have hFM := hM.choose_spec.1
  have hFMv := hM.choose_spec.2
  have hT := exists_isBundleMap_compFst (ThomSpace G d) hFM
  have hFT := hT.choose_spec.1
  have hFTv := hT.choose_spec.2
  have hoP := hje.prodMap hje
  have hoM := hje.prodMap (IsOpenEmbedding.id (X := MatrixConj G))
  have hoE := hoP.prodMap (IsOpenEmbedding.id (X := MatrixConj G))
  have hoT := hoM.prodMap (IsOpenEmbedding.id (X := ThomSpace G d))
  refine ⟨ρ, j, hj, hjX, hF₂.push hoP zP, hF₃.push hoE zE, hFM.push hoM zM, hFT.push hoT zF,
    hρ₁, hρ₂, hj'.choose_spec.2.2.2, ?_, IsThomImage.push hzE hF₂ hoP hF₃ hF₃v, ?_,
    IsThomImage.push hzF hFM hoM hFT hFTv, ?_⟩
  · exact (congrArg₂ (fun u v => (suspendedSquare μ d).IsProduct u v (hF₂.push hoP zP))
      ha hb).mpr hF₂p
  · exact (congrArg (fun u => τ.IsThomImage (EquivariantMap.fst : EquivariantMap G
      (Suspended G (Conjugation G) d) (Conjugation G)) S.matrices u (hFM.push hoM zM)) hy).mpr
        (IsThomImage.push hzM hF hje hFM hFMv)
  have hz : zE ∈ (τ.pullback (Conjugation.oneMap (RingSource G d))).twistedK :=
    hzE.augmentation_product
  have hA := τ.isBundleMap_frameMap (sourceMap (G := G) d) (targetMap d) j hjX
  have hR := τ.isBundleMap_frameMap (Conjugation.oneMap (RingSource G d))
    (Conjugation.oneMap (RingTarget G d)) X fun _ => rfl
  refine ((hA.push_push hj hF₃ hoE zE).trans ?_).trans
    ((hFT.push_push hoT hR hX zE).symm.trans (congrArg (hFT.push hoT) hpush))
  refine push_eq_push_exchange hs hr hinj hε hεr (ρ := ρ) hσc hσ₀ hσp hσg hjev hh₁ hh₂ hh₃
    (fun q => (he₁ q).trans (tubeMap_pair hjev q).symm) he₁₂ he₂₃ he₃ (fun q => hjq _)
    (fun q => congrArg (Prod.map (Prod.map je.1 id) id) (hXv q))
    (hA.comp hF₃) (hFT.comp hR) _ _ (fun q u hu => ?_) (fun q u hu => ?_) hz
  · refine Prod.ext (congrArg (fun w : PairSpace G d × MatrixConj G => j.1 w)
      (congrArg Prod.fst (hF₃v q))) ?_
    exact (congrArg Prod.snd (hF₃v q)).trans
      (congrArg Prod.snd (hF₂v ⟨(q.1.1.1, q.1.2), q.2⟩ u hu))
  · let q' := τ.frameMap (Conjugation.oneMap (RingSource G d))
      (Conjugation.oneMap (RingTarget G d)) X (fun _ => rfl) q
    refine Prod.ext ?_ ?_
    · exact (congrArg Prod.fst (hFTv q')).trans rfl
    · have h₁ := congrArg Prod.snd (hFTv q')
      have h₂ := congrArg Prod.snd (hFMv ⟨(q'.1.1.1, q'.1.2), q'.2⟩)
      have h₃ := congrArg Prod.snd (hFv ⟨(q'.1.1.1.1, q'.1.2), q'.2⟩ u hu)
      have h₄ : q'.1.1.1.1 = q.1.1.1.1 := congrArg (fun w : RingTarget G d => w.1.1) (hXv q.1.1)
      refine (h₁.trans (Eq.trans h₂ h₃)).trans ?_
      exact congrArg (fun c => τ.act (s (expCoord ε c)) u) h₄

end KTheory.ConjugationTwisting
