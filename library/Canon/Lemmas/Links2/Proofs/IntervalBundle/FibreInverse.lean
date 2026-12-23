/-
Inverses of smooth families of increasing bijections of an open interval.
-/
import Canon.Lemmas.Manifold.CornerInverse
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Inverses of smooth families of increasing bijections

Let `g (y, ·)` be increasing bijections of the interval `(-1/2, 1/2)` with positive derivatives,
depending smoothly on a point `y` of a manifold, possibly with boundary and corners.  Then the
inverse bijections depend smoothly on `y`.

## Main results

* `Published2.Links.IntervalBundle.exists_fibrewise_inverse`: the inverses.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.IntervalBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- The interval `(-1/2, 1/2)` of heights above a zero section. -/
abbrev heights : TopologicalSpace.Opens ℝ := ⟨Ioo (-(1 / 2) : ℝ) (1 / 2), isOpen_Ioo⟩

/-- A family of increasing bijections of the interval of heights, over an open part `U` of a
manifold, smooth and with positive derivatives. -/
structure IsHeightFamily (I : ModelWithCorners ℝ E H) (U : TopologicalSpace.Opens F)
    (g : F × ℝ → ℝ) : Prop where
  /-- The family is smooth. -/
  contMDiffAt : ∀ y ∈ U, ∀ a ∈ heights, ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ g (y, a)
  /-- Heights go to heights. -/
  mapsTo : ∀ y ∈ U, ∀ a ∈ heights, g (y, a) ∈ heights
  /-- Every height is attained. -/
  surjOn : ∀ y ∈ U, ∀ c ∈ heights, ∃ a ∈ heights, g (y, a) = c
  /-- The derivatives are positive. -/
  deriv_pos : ∀ y ∈ U, ∀ a ∈ heights, 0 < deriv (fun a => g (y, a)) a

namespace IsHeightFamily

variable {U : TopologicalSpace.Opens F} {g : F × ℝ → ℝ} (hg : IsHeightFamily I U g)
include hg

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- Each map of the family is differentiable. -/
theorem differentiableAt {y : F} (hy : y ∈ U) {a : ℝ} (ha : a ∈ heights) :
    DifferentiableAt ℝ (fun a => g (y, a)) a :=
  (contMDiffAt_iff_contDiffAt.1 ((hg.contMDiffAt y hy a ha).comp a
    (contMDiff_const.prodMk contMDiff_id).contMDiffAt)).differentiableAt (by simp)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- Each map of the family is strictly increasing. -/
theorem strictMonoOn {y : F} (hy : y ∈ U) : StrictMonoOn (fun a => g (y, a)) heights :=
  strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun _ ha => (hg.differentiableAt hy ha).continuousAt.continuousWithinAt)
    fun a ha => hg.deriv_pos y hy a (interior_subset ha)

/-- The family as one map of the product with the interval. -/
def totalMap (x : U × heights) : U × heights :=
  (x.1, ⟨g (x.1, x.2), hg.mapsTo x.1 x.1.2 x.2 x.2.2⟩)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The total map is smooth. -/
theorem contMDiff_totalMap : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ hg.totalMap := by
  refine contMDiff_fst.prodMk (Manifold.contMDiff_opens_iff.2 fun x => ?_)
  have h1 : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞
      fun x : U × heights => ((x.1 : F), (x.2 : ℝ)) :=
    (contMDiff_subtype_val.comp contMDiff_fst).prodMk
      (contMDiff_subtype_val.comp contMDiff_snd)
  exact ContMDiffAt.comp x (g := g) (hg.contMDiffAt x.1 x.1.2 x.2 x.2.2) h1.contMDiffAt

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The total map is bijective. -/
theorem bijective_totalMap : Bijective hg.totalMap := by
  refine ⟨fun x x' h => ?_, fun w => ?_⟩
  · have h1 : x.1 = x'.1 := (Prod.ext_iff.1 h).1
    have h2 : g (x.1, x.2) = g (x'.1, x'.2) := congrArg Subtype.val (Prod.ext_iff.1 h).2
    rw [← h1] at h2
    exact Prod.ext h1 (Subtype.ext ((hg.strictMonoOn x.1.2).injOn x.2.2 x'.2.2 h2))
  · obtain ⟨a, ha, h⟩ := hg.surjOn w.1 w.1.2 w.2 w.2.2
    exact ⟨(w.1, ⟨a, ha⟩), Prod.ext rfl (Subtype.ext h)⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The inverse of the total map is continuous. -/
theorem continuous_symm_totalMap :
    Continuous (Equiv.ofBijective hg.totalMap hg.bijective_totalMap).symm := by
  set e := Equiv.ofBijective hg.totalMap hg.bijective_totalMap with he
  have h1 : ∀ w, (e.symm w).1 = w.1 := fun w => (Prod.ext_iff.1 (e.apply_symm_apply w)).1
  have h2 : ∀ w, g (w.1, (e.symm w).2) = w.2 := fun w => by
    rw [← h1]
    exact congrArg Subtype.val (Prod.ext_iff.1 (e.apply_symm_apply w)).2
  have hc : ∀ a ∈ heights, Continuous fun w : U × heights => g (w.1, a) := fun a ha =>
    continuous_iff_continuousAt.2 fun w => ContinuousAt.comp (g := g)
      (hg.contMDiffAt w.1 w.1.2 a ha).continuousAt
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const).continuousAt
  refine Continuous.prodMk (f := fun w => (e.symm w).1) (g := fun w => (e.symm w).2) ?_ ?_
  · simp only [h1]
    exact continuous_fst
  refine Continuous.subtype_mk (f := fun w => ((e.symm w).2 : ℝ)) ?_ _
  refine continuous_iff_continuousAt.2 fun w₀ => tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨a', ha', hlt⟩ := exists_between (max_lt ha (e.symm w₀).2.2.1)
    have hmem : a' ∈ heights := ⟨(le_max_right _ _).trans_lt ha', hlt.trans (e.symm w₀).2.2.2⟩
    have h3 : g (w₀.1, a') < w₀.2 := by
      rw [← h2 w₀]
      exact hg.strictMonoOn w₀.1.2 hmem (e.symm w₀).2.2 hlt
    filter_upwards [(hc a' hmem).continuousAt.eventually_lt
      (continuous_subtype_val.comp continuous_snd).continuousAt h3] with w hw
    rw [comp_apply, ← h2 w] at hw
    exact ((le_max_left _ _).trans_lt ha').trans
      ((hg.strictMonoOn w.1.2).lt_iff_lt hmem (e.symm w).2.2 |>.1 hw)
  · obtain ⟨a', hlt, ha'⟩ := exists_between (lt_min ha (e.symm w₀).2.2.2)
    have hmem : a' ∈ heights := ⟨(e.symm w₀).2.2.1.trans hlt, ha'.trans_le (min_le_right _ _)⟩
    have h3 : (w₀.2 : ℝ) < g (w₀.1, a') := by
      rw [← h2 w₀]
      exact hg.strictMonoOn w₀.1.2 (e.symm w₀).2.2 hmem hlt
    filter_upwards [(continuous_subtype_val.comp continuous_snd).continuousAt.eventually_lt
      (hc a' hmem).continuousAt h3] with w hw
    rw [comp_apply, ← h2 w] at hw
    exact ((hg.strictMonoOn w.1.2).lt_iff_lt (e.symm w).2.2 hmem |>.1 hw).trans
      (ha'.trans_le (min_le_left _ _))

/-- The total map as a homeomorphism. -/
def totalHomeomorph : U × heights ≃ₜ U × heights where
  toEquiv := Equiv.ofBijective hg.totalMap hg.bijective_totalMap
  continuous_toFun := hg.contMDiff_totalMap.continuous
  continuous_invFun := hg.continuous_symm_totalMap

omit [IsManifold I ∞ F] in
/-- The differential of the total map is bijective. -/
theorem bijective_mfderiv_totalMap (x : U × heights) :
    Bijective (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) hg.totalMap x) := by
  have hd : MDifferentiable (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) hg.totalMap :=
    hg.contMDiff_totalMap.mdifferentiable (by simp)
  have hinj : ∀ v : TangentSpace (I.prod 𝓘(ℝ)) x,
      mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) hg.totalMap x v = 0 → v = 0 := fun v hv => by
    have h1 : v.1 = 0 := by
      have h := mfderiv_comp_apply (I' := I.prod 𝓘(ℝ)) x
        (contMDiff_fst.mdifferentiableAt (n := 1) one_ne_zero) (hd x) v (I'' := I)
        (g := (Prod.fst : U × heights → U))
      rw [hv, map_zero] at h
      have h' : (Prod.fst : U × heights → U) ∘ hg.totalMap = Prod.fst := rfl
      rw [h', mfderiv_fst] at h
      exact h
    let c : heights → U × heights := fun a => (x.1, a)
    let r : U × heights → ℝ := fun w => w.2
    have hc : MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) c x.2 :=
      (contMDiff_const.prodMk contMDiff_id).mdifferentiableAt (n := 1) one_ne_zero
    have hr : MDifferentiable (I.prod 𝓘(ℝ)) 𝓘(ℝ) r :=
      (contMDiff_subtype_val.comp contMDiff_snd).mdifferentiable (n := 1) one_ne_zero
    have hcv : mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ)) c x.2 v.2 = v := by
      rw [show mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ)) c x.2 = _ from mfderiv_prod_right]
      exact Prod.ext h1.symm rfl
    have h2 : mfderiv 𝓘(ℝ) 𝓘(ℝ) (r ∘ hg.totalMap ∘ c) x.2 v.2 = 0 := by
      rw [mfderiv_comp_apply (I' := I.prod 𝓘(ℝ)) x.2 (hr _) ((hd (c x.2)).comp x.2 hc) v.2,
        mfderiv_comp_apply (I' := I.prod 𝓘(ℝ)) x.2 (hd (c x.2)) hc v.2, hcv]
      exact (congrArg _ hv).trans (map_zero _)
    have h3 : mfderiv 𝓘(ℝ) 𝓘(ℝ) (r ∘ hg.totalMap ∘ c) x.2 v.2 =
        mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun a : ℝ => g (x.1, a)) x.2 v.2 := by
      have h := mfderiv_comp_apply (I' := 𝓘(ℝ)) (I'' := 𝓘(ℝ)) x.2
        (g := fun a : ℝ => g (x.1, a)) (f := (Subtype.val : heights → ℝ))
        (hg.differentiableAt x.1.2 x.2.2).mdifferentiableAt
        (contMDiff_subtype_val.mdifferentiableAt (n := 1) one_ne_zero) v.2
      rw [Manifold.mfderiv_opens_subtype_val] at h
      exact h
    have h4 : v.2 * deriv (fun a : ℝ => g (x.1, a)) x.2 = 0 := by
      have h : fderiv ℝ (fun a : ℝ => g (x.1, a)) x.2 v.2 = 0 := by
        rw [← mfderiv_eq_fderiv]
        exact h3.symm.trans h2
      simpa using h
    exact Prod.ext h1 ((mul_eq_zero.1 h4).resolve_right (hg.deriv_pos x.1 x.1.2 x.2 x.2.2).ne')
  have hinj' : Injective (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) hg.totalMap x) :=
    (injective_iff_map_eq_zero _).2 hinj
  let L : E × ℝ →L[ℝ] E × ℝ := mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) hg.totalMap x
  exact ⟨hinj', (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hinj'⟩

end IsHeightFamily

/-- The inverses of a smooth family of increasing bijections of an interval form a smooth family. -/
theorem exists_fibrewise_inverse {U : TopologicalSpace.Opens F} {g : F × ℝ → ℝ}
    (hg : IsHeightFamily I U g) :
    ∃ k : F × ℝ → ℝ, ∀ y ∈ U, ∀ a ∈ heights, ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ k (y, a) ∧
      k (y, a) ∈ heights ∧ g (y, k (y, a)) = a ∧ k (y, g (y, a)) = a := by
  classical
  have hs := Manifold.contMDiff_homeomorph_symm_of_bijective_mfderiv hg.totalHomeomorph
    hg.contMDiff_totalMap hg.bijective_mfderiv_totalMap
  let V : TopologicalSpace.Opens (F × ℝ) :=
    ⟨(U : Set F) ×ˢ (heights : Set ℝ), U.isOpen.prod heights.isOpen⟩
  let lift : V → U × heights := fun w => (⟨w.1.1, w.2.1⟩, ⟨w.1.2, w.2.2⟩)
  have hlift : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ lift :=
    (Manifold.contMDiff_opens_iff.2 (contMDiff_fst.comp contMDiff_subtype_val)).prodMk
      (Manifold.contMDiff_opens_iff.2 (contMDiff_snd.comp contMDiff_subtype_val))
  let k : F × ℝ → ℝ := fun w => if h : w ∈ V then (hg.totalHomeomorph.symm (lift ⟨w, h⟩)).2 else 0
  have hk : ∀ (y : F) (hy : y ∈ U) (a : ℝ) (ha : a ∈ heights),
      k (y, a) = (hg.totalHomeomorph.symm (⟨y, hy⟩, ⟨a, ha⟩)).2 := fun y hy a ha =>
    dif_pos (show (y, a) ∈ V from ⟨hy, ha⟩)
  refine ⟨k, fun y hy a ha => ⟨?_, ?_, ?_, ?_⟩⟩
  · refine (contMDiffAt_subtype_iff (U := V) (x := ⟨(y, a), hy, ha⟩)).1 ?_
    have h : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
        fun w : V => ((hg.totalHomeomorph.symm (lift w)).2 : ℝ) :=
      contMDiff_subtype_val.comp (contMDiff_snd.comp (hs.comp hlift))
    exact (h _).congr_of_eventuallyEq (.of_forall fun w => dif_pos w.2)
  · rw [hk y hy a ha]
    exact Subtype.prop _
  · rw [hk y hy a ha]
    have h := hg.totalHomeomorph.apply_symm_apply (⟨y, hy⟩, ⟨a, ha⟩)
    have h1 : ((hg.totalHomeomorph.symm (⟨y, hy⟩, ⟨a, ha⟩)).1 : F) = y :=
      congrArg Subtype.val (Prod.ext_iff.1 h).1
    have h2 := congrArg Subtype.val (Prod.ext_iff.1 h).2
    exact (congrArg (fun z => g (z, _)) h1.symm).trans h2
  · rw [hk y hy _ (hg.mapsTo y hy a ha)]
    exact congrArg (fun w : U × heights => (w.2 : ℝ))
      (hg.totalHomeomorph.symm_apply_apply (⟨y, hy⟩, ⟨a, ha⟩))

end Published2.Links.IntervalBundle

end
