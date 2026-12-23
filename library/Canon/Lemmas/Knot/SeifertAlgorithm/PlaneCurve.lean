/-
The Seifert circles of a picture are smooth curves inside the windows.
-/
import Canon.Lemmas.Knot.SeifertAlgorithm.Picture
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smoothness of the Seifert circles inside the windows

Inside the window of a crossing the Seifert circles of a picture are the two arcs `|x| = ρ y` of
the smoothing, which are smooth regular curves.  Hence a Seifert circle is a smooth regular curve
near each of its points in the open square of a window, as soon as the circles are pairwise
disjoint and meet the window squares in these arcs.

## Main statements

* `Knot.SeifertAlgorithm.IsPlaneCurveAt.of_inter_eq`: being a smooth curve near a point depends
  only on the set near the point.
* `Knot.SeifertAlgorithm.SeifertPicture.isPlaneCurveAt_win_image`: windows carry smooth curves to
  smooth curves.
* `Knot.SeifertAlgorithm.isPlaneCurveAt_arcs`: the arcs of the smoothing are smooth curves.
* `Knot.SeifertAlgorithm.SeifertPicture.isPlaneCurveAt_circle_of_mem_win`: a Seifert circle is a
  smooth curve near its points in the open square of a window.
-/

open Set
open scoped ContDiff

namespace Knot.SeifertAlgorithm

/-- Being a smooth regular curve near a point depends only on the set near the point. -/
theorem IsPlaneCurveAt.of_inter_eq {C C' : Set E2} {p : E2} {V : Set E2} (hV : IsOpen V)
    (hp : p ∈ V) (h : C ∩ V = C' ∩ V) (hC : IsPlaneCurveAt C p) : IsPlaneCurveAt C' p := by
  obtain ⟨U, f, hU, hpU, hf, hdf, hCU⟩ := hC
  refine ⟨U ∩ V, f, hU.inter hV, ⟨hpU, hp⟩, hf.mono inter_subset_left, hdf, ?_⟩
  ext z
  constructor
  · rintro ⟨hz, hzU, hzV⟩
    have hzC : z ∈ C ∩ V := h ▸ (⟨hz, hzV⟩ : z ∈ C' ∩ V)
    have hz0 : z ∈ {z | f z = 0} ∩ U := hCU ▸ (⟨hzC.1, hzU⟩ : z ∈ C ∩ U)
    exact ⟨hz0.1, hzU, hzV⟩
  · rintro ⟨hz, hzU, hzV⟩
    have hzC : z ∈ C ∩ U := hCU ▸ (⟨hz, hzU⟩ : z ∈ {z | f z = 0} ∩ U)
    have hzC' : z ∈ C' ∩ V := h ▸ (⟨hzC.1, hzV⟩ : z ∈ C ∩ V)
    exact ⟨hzC'.1, hzU, hzV⟩

/-- The two arcs `|x| = ρ y` of the smoothing of the standard crossing form a smooth regular
curve: they are the zero set of `x² - (ρ y)²`, and `ρ` is positive. -/
theorem isPlaneCurveAt_arcs (M : BandModel) {a : E2} (ha : a ∈ arcs M.ρ) :
    IsPlaneCurveAt (arcs M.ρ) a := by
  have hf : ContDiff ℝ ∞ fun p : E2 => p 0 ^ 2 - M.ρ (p 1) ^ 2 :=
    ((contDiff_euclidean.1 contDiff_id 0).pow 2).sub
      ((M.contDiff_ρ.comp (contDiff_euclidean.1 contDiff_id 1)).pow 2)
  refine ⟨univ, _, isOpen_univ, mem_univ a, hf.contDiffOn, ?_, ?_⟩
  · -- the derivative in the direction of the first axis is `2 x`, and `|x| = ρ y > 0`
    intro h0
    have hd := (hf.differentiable (by simp)).differentiableAt.hasFDerivAt (x := a)
    rw [h0] at hd
    have hline : HasDerivAt (fun t : ℝ => a + t • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).const_add a
    have hd' := hd.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    have he : HasDerivAt (fun t : ℝ => (a 0 + t) ^ 2 - M.ρ (a 1) ^ 2) (2 * a 0) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (a 0 + t) ^ 2) (2 * a 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (a 0)).fun_pow 2
      simpa using h1.sub_const (M.ρ (a 1) ^ 2)
    have hfun : (fun p : E2 => p 0 ^ 2 - M.ρ (p 1) ^ 2) ∘
        (fun t : ℝ => a + t • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) =
        fun t : ℝ => (a 0 + t) ^ 2 - M.ρ (a 1) ^ 2 := by
      funext t
      simp
    rw [hfun] at hd'
    have h2 : (2 : ℝ) * a 0 = 0 := by simpa using he.unique hd'
    have hpos := M.ρ_pos (a 1)
    have ha' : |a 0| = M.ρ (a 1) := ha
    have ha0 : a 0 = 0 := by linarith
    rw [ha0, abs_zero] at ha'
    linarith
  · ext p
    have hρ := M.ρ_pos (p 1)
    simp only [arcs, mem_inter_iff, mem_ofPred_eq, mem_univ, and_true]
    rw [sub_eq_zero, ← sq_abs (p 0)]
    constructor
    · intro h
      rw [h]
    · intro h
      exact (sq_eq_sq₀ (abs_nonneg _) hρ.le).1 h

namespace SeifertPicture

variable {ι κ : Type*} (S : SeifertPicture ι κ)

/-- The image of a set under the window of a crossing is its preimage under the inverse affine
map. -/
theorem image_win_eq_preimage (c : κ) (T : Set E2) :
    S.win c '' T = (fun q => (S.frame c).symm (q - S.center c)) ⁻¹' T := by
  ext q
  constructor
  · rintro ⟨b, hb, rfl⟩
    simpa only [mem_preimage, win, add_sub_cancel_left,
      ContinuousLinearEquiv.symm_apply_apply] using hb
  · intro hq
    refine ⟨_, hq, ?_⟩
    simp only [win, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]

/-- The window of a crossing carries closed sets to closed sets. -/
theorem isClosed_image_win (c : κ) {T : Set E2} (hT : IsClosed T) : IsClosed (S.win c '' T) := by
  rw [S.image_win_eq_preimage]
  exact hT.preimage ((S.frame c).symm.continuous.comp (continuous_id.sub continuous_const))

/-- The window of a crossing carries smooth regular curves to smooth regular curves. -/
theorem isPlaneCurveAt_win_image (c : κ) {C : Set E2} {a : E2} (hC : IsPlaneCurveAt C a) :
    IsPlaneCurveAt (S.win c '' C) (S.win c a) := by
  obtain ⟨U, f, hU, haU, hf, hdf, hCU⟩ := hC
  -- the inverse of the window
  let g : E2 → E2 := fun q => (S.frame c).symm (q - S.center c)
  have hg1 : ∀ q, g (S.win c q) = q := fun q => by
    simp only [g, win, add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply]
  have hg2 : ∀ q, S.win c (g q) = q := fun q => by
    simp only [g, win, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
  have hgc : ContDiff ℝ ∞ g := (S.frame c).symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have hgd : ∀ q, HasFDerivAt g ((S.frame c).symm : E2 →L[ℝ] E2) q := fun q => by
    have h := ((S.frame c).symm : E2 →L[ℝ] E2).hasFDerivAt.comp q
      ((hasFDerivAt_id q).sub_const (S.center c))
    rw [ContinuousLinearMap.comp_id] at h
    exact h
  have hmem : ∀ q, q ∈ S.win c '' C ↔ g q ∈ C := fun q =>
    ⟨fun ⟨b, hb, hbq⟩ => by rw [← hbq, hg1]; exact hb, fun h => ⟨g q, h, hg2 q⟩⟩
  refine ⟨g ⁻¹' U, f ∘ g, hU.preimage hgc.continuous, by simpa [hg1] using haU,
    hf.comp hgc.contDiffOn fun q hq => hq, ?_, ?_⟩
  · -- the differential of `f ∘ g` is the differential of `f` composed with the inverse frame
    have hfd : HasFDerivAt f (fderiv ℝ f a) (g (S.win c a)) := by
      rw [hg1]
      exact ((hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds haU)).hasFDerivAt
    have hcomp := hfd.comp (S.win c a) (hgd (S.win c a))
    rw [hcomp.fderiv]
    intro h0
    apply hdf
    ext v
    have h1 := congrArg (fun L : E2 →L[ℝ] ℝ => L (S.frame c v)) h0
    simpa using h1
  · ext q
    simp only [mem_inter_iff, hmem, mem_preimage, mem_ofPred_eq, Function.comp_apply]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : g q ∈ {z | f z = 0} ∩ U := hCU ▸ (⟨h1, h2⟩ : g q ∈ C ∩ U)
      exact ⟨h3.1, h2⟩
    · rintro ⟨h1, h2⟩
      have h3 : g q ∈ C ∩ U := hCU ▸ (⟨h1, h2⟩ : g q ∈ {z | f z = 0} ∩ U)
      exact ⟨h3.1, h2⟩

/-- A Seifert circle of a picture is compact: it is a finite union of arcs. -/
theorem isCompact_circle (j : ι) : IsCompact (S.circle j) :=
  (S.chain j).finite_toSet.isCompact_biUnion fun a _ => isCompact_range a.continuous

variable {S}

/-- **The Seifert circles are smooth inside the windows.**  Let the Seifert circles of a picture
be pairwise disjoint and meet the square of every window in the two arcs of the smoothing.  Then
every Seifert circle is a smooth regular curve near each of its points in the open square of a
window. -/
theorem isPlaneCurveAt_circle_of_mem_win [Finite ι] {M : BandModel}
    (hdisj : Pairwise fun j j' => Disjoint (S.circle j) (S.circle j'))
    (hinter : ∀ c, (⋃ j, S.circle j) ∩ S.win c '' square = S.win c '' (arcs M.ρ ∩ square))
    {j : ι} {c : κ} {a : E2} (ha0 : |a 0| < 1) (ha1 : |a 1| < 1)
    (hp : S.win c a ∈ S.circle j) : IsPlaneCurveAt (S.circle j) (S.win c a) := by
  -- the inverse of the window
  let g : E2 → E2 := fun q => (S.frame c).symm (q - S.center c)
  have hg1 : ∀ q, g (S.win c q) = q := fun q => by
    simp only [g, win, add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply]
  have hg2 : ∀ q, S.win c (g q) = q := fun q => by
    simp only [g, win, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
  have hgc : Continuous g := (S.frame c).symm.continuous.comp (continuous_id.sub continuous_const)
  -- the open square of the window, without the other circles
  have hclosed : IsClosed (⋃ j' ∈ {j' : ι | j' ≠ j}, S.circle j') :=
    (toFinite _).isClosed_biUnion fun j' _ => (S.isCompact_circle j').isClosed
  have hopen : IsOpen {q : E2 | |g q 0| < 1 ∧ |g q 1| < 1} :=
    (isOpen_lt (continuous_abs.comp ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp hgc))
      continuous_const).inter
    (isOpen_lt (continuous_abs.comp ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp hgc))
      continuous_const)
  have hsq : ∀ q : E2, |g q 0| < 1 ∧ |g q 1| < 1 → q ∈ S.win c '' square := fun q hq =>
    ⟨g q, ⟨hq.1.le, hq.2.le⟩, hg2 q⟩
  have harcs : ∀ q ∈ (⋃ j, S.circle j) ∩ S.win c '' square, g q ∈ arcs M.ρ := fun q hq => by
    rw [hinter c] at hq
    obtain ⟨b, hb, rfl⟩ := hq
    rw [hg1]
    exact hb.1
  have hga : |g (S.win c a) 0| < 1 ∧ |g (S.win c a) 1| < 1 := by
    rw [hg1]
    exact ⟨ha0, ha1⟩
  have haa : a ∈ arcs M.ρ := by
    have h := harcs (S.win c a) ⟨mem_iUnion.2 ⟨j, hp⟩, hsq _ hga⟩
    rwa [hg1] at h
  refine IsPlaneCurveAt.of_inter_eq
    (V := {q : E2 | |g q 0| < 1 ∧ |g q 1| < 1} ∩ (⋃ j' ∈ {j' : ι | j' ≠ j}, S.circle j')ᶜ)
    (hopen.inter hclosed.isOpen_compl) ⟨hga, ?_⟩ ?_
    (S.isPlaneCurveAt_win_image c (isPlaneCurveAt_arcs M haa))
  · -- the point lies on no other circle
    intro h
    obtain ⟨j', hj', hpj'⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (hdisj hj') hpj' hp
  · ext q
    constructor
    · rintro ⟨⟨b, hb, rfl⟩, hq, hq'⟩
      have hq2 : |g (S.win c b) 0| < 1 ∧ |g (S.win c b) 1| < 1 := hq
      rw [hg1] at hq2
      have hbs : S.win c b ∈ S.win c '' (arcs M.ρ ∩ square) :=
        ⟨b, ⟨hb, hq2.1.le, hq2.2.le⟩, rfl⟩
      rw [← hinter c] at hbs
      obtain ⟨j', hj'⟩ := mem_iUnion.1 hbs.1
      by_cases hjj : j' = j
      · exact ⟨hjj ▸ hj', hq, hq'⟩
      · exact absurd (mem_iUnion₂.2 ⟨j', hjj, hj'⟩) hq'
    · rintro ⟨hqj, hq, hq'⟩
      exact ⟨⟨g q, harcs q ⟨mem_iUnion.2 ⟨j, hqj⟩, hsq q hq⟩, hg2 q⟩, hq, hq'⟩

end SeifertPicture

end Knot.SeifertAlgorithm
