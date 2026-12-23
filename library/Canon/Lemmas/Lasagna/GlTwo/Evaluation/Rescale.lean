/-
Capped systems moved by scalings of space-time that carry levels to levels.
-/
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.System
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Comap

/-!
# Rescaled capped systems

Over a space `Q` of parameters a scaling moves time affinely and stretches space, by a factor that
may vary with the time, from a moving origin.  When the stretch below the tops of the caps of a
capped system over `P` is that of the time, its image over `Q`, along a map to `P`, is a capped
system.

## Main definitions

* `Lasagna.GlTwo.LevelScaling Q`: the scalings.
* `CappedSystem.rescale`: the image of a capped system.
-/

open Set Metric
open scoped ContDiff

noncomputable section

namespace Lasagna.GlTwo

/-- Moving maps of space-time, affine in time and a stretch from the origin at each time. -/
structure LevelScaling (Q : Type*) [NormedAddCommGroup Q] [NormedSpace ℝ Q] where
  /-- The image of the origin. -/
  origin : Q → R3 × ℝ
  /-- It moves smoothly. -/
  origin_contDiff' : ContDiff ℝ ∞ origin
  /-- The factor of time. -/
  factor : Q → ℝ
  /-- It moves smoothly. -/
  factor_contDiff' : ContDiff ℝ ∞ factor
  /-- It is positive. -/
  factor_pos' : ∀ q, 0 < factor q
  /-- The stretch of space at a time. -/
  spread : Q × ℝ → ℝ
  /-- It varies smoothly. -/
  spread_contDiff' : ContDiff ℝ ∞ spread
  /-- It is positive. -/
  spread_pos' : ∀ q, 0 < spread q

namespace LevelScaling

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] (Λ : LevelScaling Q)

/-- The image of a point. -/
def toPoint (q : Q) (w : R3 × ℝ) : R3 × ℝ :=
  ((Λ.origin q).1 + Λ.spread (q, w.2) • w.1, (Λ.origin q).2 + Λ.factor q * w.2)

/-- The time that is carried to a height. -/
def time (q : Q × ℝ) : ℝ := (q.2 - (Λ.origin q.1).2) / Λ.factor q.1

/-- The point that is carried to a point. -/
def back (q : Q) (z : R3 × ℝ) : R3 × ℝ :=
  ((Λ.spread (q, Λ.time (q, z.2)))⁻¹ • (z.1 - (Λ.origin q).1), Λ.time (q, z.2))

theorem back_toPoint (q : Q) (w : R3 × ℝ) : Λ.back q (Λ.toPoint q w) = w := by
  have ht : Λ.time (q, (Λ.toPoint q w).2) = w.2 := by
    simp [time, toPoint, (Λ.factor_pos' q).ne']
  refine Prod.ext ?_ ht
  show (Λ.spread (q, Λ.time (q, (Λ.toPoint q w).2)))⁻¹ • _ = _
  rw [ht]
  simp [toPoint, (Λ.spread_pos' (q, w.2)).ne']

theorem toPoint_back (q : Q) (z : R3 × ℝ) : Λ.toPoint q (Λ.back q z) = z := by
  refine Prod.ext ?_ ?_
  · simp [toPoint, back, (Λ.spread_pos' _).ne']
  · simp only [toPoint, back, time]
    rw [mul_div_cancel₀ _ (Λ.factor_pos' q).ne', add_sub_cancel]

theorem time_lt_iff {q : Q} {u a : ℝ} :
    Λ.time (q, u) < a ↔ u < (Λ.origin q).2 + Λ.factor q * a := by
  rw [time, div_lt_iff₀ (Λ.factor_pos' q), sub_lt_iff_lt_add', mul_comm]

theorem lt_time_iff {q : Q} {u a : ℝ} :
    a < Λ.time (q, u) ↔ (Λ.origin q).2 + Λ.factor q * a < u := by
  rw [time, lt_div_iff₀ (Λ.factor_pos' q), lt_sub_iff_add_lt', mul_comm]

theorem contDiff_time : ContDiff ℝ ∞ Λ.time :=
  (contDiff_snd.sub ((contDiff_snd.comp Λ.origin_contDiff').comp contDiff_fst)).div
    (Λ.factor_contDiff'.comp contDiff_fst) fun q => (Λ.factor_pos' q.1).ne'

theorem contDiff_back {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Q}
    {g : E → R3 × ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => Λ.back (f x) (g x) :=
  (((Λ.spread_contDiff'.comp (hf.prodMk (Λ.contDiff_time.comp
      (hf.prodMk (contDiff_snd.comp hg))))).inv fun _ => (Λ.spread_pos' _).ne').smul
    ((contDiff_fst.comp hg).sub ((contDiff_fst.comp Λ.origin_contDiff').comp hf))).prodMk
    (Λ.contDiff_time.comp (hf.prodMk (contDiff_snd.comp hg)))

theorem contDiff_toPoint (q : Q) : ContDiff ℝ ∞ (Λ.toPoint q) :=
  (contDiff_const.add ((Λ.spread_contDiff'.comp (contDiff_const.prodMk contDiff_snd)).smul
    contDiff_fst)).prodMk (contDiff_const.add (contDiff_const.mul contDiff_snd))

/-- The differential of the way back is onto. -/
theorem surjective_fderiv_back (q : Q) (z : R3 × ℝ) :
    Function.Surjective (fderiv ℝ (Λ.back q) z) := by
  intro w
  have hb : DifferentiableAt ℝ (Λ.back q) (Λ.toPoint q (Λ.back q z)) :=
    (Λ.contDiff_back contDiff_const contDiff_id).differentiable (by simp) _
  have ht := (Λ.contDiff_toPoint q).differentiable (by simp) (Λ.back q z)
  have h := fderiv_comp (Λ.back q z) hb ht
  rw [show Λ.back q ∘ Λ.toPoint q = id from funext (Λ.back_toPoint q), fderiv_id, Λ.toPoint_back]
    at h
  exact ⟨fderiv ℝ (Λ.toPoint q) (Λ.back q z) w,
    (DFunLike.congr_fun h w).symm.trans rfl⟩

/-- The point of a family over `P` under a point over `Q`. -/
def pull (φ : Q → P) (x : (Q × ℝ) × R3) : (P × ℝ) × R3 :=
  ((φ x.1.1, Λ.time x.1), (Λ.spread (x.1.1, Λ.time x.1))⁻¹ • (x.2 - (Λ.origin x.1.1).1))

theorem contDiff_pull {φ : Q → P} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (Λ.pull φ) :=
  ((hφ.comp (contDiff_fst.comp contDiff_fst)).prodMk (Λ.contDiff_time.comp contDiff_fst)).prodMk
    (((Λ.spread_contDiff'.comp ((contDiff_fst.comp contDiff_fst).prodMk
      (Λ.contDiff_time.comp contDiff_fst))).inv fun _ => (Λ.spread_pos' _).ne').smul
      (contDiff_snd.sub
        ((contDiff_fst.comp Λ.origin_contDiff').comp (contDiff_fst.comp contDiff_fst))))

variable {φ : Q → P} (hφ : ContDiff ℝ ∞ φ) {W W₁ W₂ : LevelFamily (P × ℝ)}

theorem fderiv_comp_pull (hφ : ContDiff ℝ ∞ φ) {W : LevelFamily (P × ℝ)} {U : Set ((P × ℝ) × R3)}
    {g : (P × ℝ) × R3 → ℝ × ℝ} (hg : W.IsEquation U g) {x : (Q × ℝ) × R3}
    (hx : Λ.pull φ x ∈ U) (v : (Q × ℝ) × R3) :
    fderiv ℝ (g ∘ Λ.pull φ) x v = fderiv ℝ g (Λ.pull φ x) (fderiv ℝ (Λ.pull φ) x v) := by
  obtain ⟨hU, hgs, -, -⟩ := W.isEquation' U g hg
  rw [fderiv_comp x ((hgs.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
    ((Λ.contDiff_pull hφ).differentiable (by simp) x)]
  rfl

include hφ in
/-- On space-time over a parameter the differential is that of the way back. -/
theorem fderiv_pull_spaceTime (x : (Q × ℝ) × R3) (v : R3 × ℝ) :
    fderiv ℝ (Λ.pull φ) x ((0, v.2), v.1) =
      ((0, (fderiv ℝ (Λ.back x.1.1) (x.2, x.1.2) v).2),
        (fderiv ℝ (Λ.back x.1.1) (x.2, x.1.2) v).1) := by
  set j : R3 × ℝ → (Q × ℝ) × R3 := fun z => ((x.1.1, z.2), z.1)
  have hj : HasFDerivAt j (((0 : R3 × ℝ →L[ℝ] Q).prod (ContinuousLinearMap.snd ℝ R3 ℝ)).prod
      (ContinuousLinearMap.fst ℝ R3 ℝ)) (x.2, x.1.2) :=
    ((hasFDerivAt_const _ _).prodMk hasFDerivAt_snd).prodMk hasFDerivAt_fst
  have h1 := ((Λ.contDiff_pull hφ).differentiable (by simp) (j (x.2, x.1.2))).hasFDerivAt.comp
    _ hj
  have h2 := (((hasFDerivAt_const (φ x.1.1) (Λ.back x.1.1 (x.2, x.1.2))).prodMk
    (hasFDerivAt_snd (E := R3) (F := ℝ) (𝕜 := ℝ))).prodMk hasFDerivAt_fst).comp (x.2, x.1.2)
      ((Λ.contDiff_back (contDiff_const (c := x.1.1)) contDiff_id).differentiable (by simp)
        (x.2, x.1.2)).hasFDerivAt
  exact DFunLike.congr_fun (h1.unique h2) v

include hφ in
/-- Over a parameter the pulled back equations stay submersions of space-time. -/
theorem surjective_spaceTime (hW : ∀ p, W.IsSurfaceOver p) {U : Set ((P × ℝ) × R3)}
    {g : (P × ℝ) × R3 → ℝ × ℝ} (hg : W.IsEquation U g) {x : (Q × ℝ) × R3}
    (hxU : Λ.pull φ x ∈ U) (hxW : Λ.pull φ x ∈ W.carrier) (hd : (Λ.pull φ x).1 ∈ W.dom) :
    Function.Surjective fun v : R3 × ℝ =>
      fderiv ℝ (g ∘ Λ.pull φ) x ((0, v.2), v.1) := by
  intro y
  obtain ⟨w, hw⟩ := hW (φ x.1.1) U g hg (Λ.back x.1.1 (x.2, x.1.2)) ⟨hxU, hxW⟩ hd y
  obtain ⟨v, hv⟩ := Λ.surjective_fderiv_back x.1.1 (x.2, x.1.2) w
  refine ⟨v, ?_⟩
  show fderiv ℝ (g ∘ Λ.pull φ) x ((0, v.2), v.1) = y
  rw [Λ.fderiv_comp_pull hφ hg hxU, Λ.fderiv_pull_spaceTime hφ x v, hv]
  exact hw

/-- The parameters over those of a family. -/
theorem isOpen_preimage_dom (hφ : ContDiff ℝ ∞ φ) (W : LevelFamily (P × ℝ)) :
    IsOpen ((fun q : Q × ℝ => (φ q.1, Λ.time q)) ⁻¹' W.dom) :=
  W.isOpen_dom'.preimage ((hφ.continuous.comp continuous_fst).prodMk Λ.contDiff_time.continuous)

/-- The image of a family of surfaces of space-time. -/
def family (hW : ∀ p, W.IsSurfaceOver p) : LevelFamily (Q × ℝ) :=
  W.comap (((fun q : Q × ℝ => (φ q.1, Λ.time q)) ⁻¹' W.dom) ×ˢ univ)
    ((Λ.isOpen_preimage_dom hφ W).prod isOpen_univ) (Λ.pull φ) (Λ.contDiff_pull hφ).contDiffOn
    ((fun q : Q × ℝ => (φ q.1, Λ.time q)) ⁻¹' W.dom) (Λ.isOpen_preimage_dom hφ W)
    (fun _ _ h => h)
    (fun _ _ hg _ hxd hxU hxW y =>
      let ⟨_, hv⟩ := Λ.surjective_spaceTime hφ hW hg hxU hxW hxd.1 y
      ⟨_, hv⟩)
    (fun K hK hKc => by
      set S : Q × ℝ → P × ℝ := fun q => (φ q.1, Λ.time q)
      have hS : Continuous S :=
        (hφ.continuous.comp continuous_fst).prodMk Λ.contDiff_time.continuous
      have hC := W.proper' (S '' K) (image_subset_iff.2 hK) (hKc.image hS)
      have hcl : IsClosed (K ×ˢ univ ∩ Λ.pull φ ⁻¹' (W.carrier ∩ (S '' K) ×ˢ univ)) :=
        (hKc.isClosed.prod isClosed_univ).inter
          (hC.isClosed.preimage (Λ.contDiff_pull hφ).continuous)
      have hcont : Continuous fun z : (Q × ℝ) × R3 =>
          (z.1, (Λ.origin z.1.1).1 + Λ.spread (z.1.1, Λ.time z.1) • z.2) :=
        continuous_fst.prodMk (((continuous_fst.comp Λ.origin_contDiff'.continuous).comp
          (continuous_fst.comp continuous_fst)).add ((Λ.spread_contDiff'.continuous.comp
            ((continuous_fst.comp continuous_fst).prodMk
              (Λ.contDiff_time.continuous.comp continuous_fst))).smul continuous_snd))
      convert ((hKc.prod (hC.image continuous_snd)).image hcont).of_isClosed_subset hcl ?_ using 1
      · ext z
        simp only [mem_inter_iff, mem_ofPred_eq, mem_univ, mem_prod, and_true, mem_preimage]
        exact ⟨fun h => ⟨h.2, h.1.2, _, h.2, rfl⟩, fun h => ⟨⟨hK h.1, h.2.1⟩, h.1⟩⟩
      · rintro z ⟨⟨hz, -⟩, hzC⟩
        refine ⟨(z.1, (Λ.pull φ z).2), ⟨hz, _, hzC, rfl⟩, Prod.ext rfl ?_⟩
        simp [pull, (Λ.spread_pos' _).ne'])

theorem mem_dom_family {hW : ∀ p, W.IsSurfaceOver p} {q : Q × ℝ} :
    q ∈ (Λ.family hφ hW).dom ↔ (φ q.1, Λ.time q) ∈ W.dom := Iff.rfl

theorem mem_family {hW : ∀ p, W.IsSurfaceOver p} {x : (Q × ℝ) × R3} :
    x ∈ (Λ.family hφ hW).carrier ↔ (φ x.1.1, Λ.time x.1) ∈ W.dom ∧ Λ.pull φ x ∈ W.carrier :=
  and_congr_left' ((and_iff_left (mem_univ _)).trans Iff.rfl)

/-- An image is a surface over each parameter. -/
theorem isSurfaceOver_family (hW : ∀ p, W.IsSurfaceOver p) (q : Q) :
    (Λ.family hφ hW).IsSurfaceOver q := by
  rintro _ _ ⟨U, g, hg, rfl, rfl⟩ z hz hd
  exact Λ.surjective_spaceTime hφ hW hg hz.1.2 hz.2.2 hd

/-- In space at one time the differential is a contraction by the stretch. -/
theorem fderiv_pull_space (hφ : ContDiff ℝ ∞ φ) (q : Q × ℝ) (x v : R3) :
    fderiv ℝ (Λ.pull φ) (q, x) (0, v) = (0, (Λ.spread (q.1, Λ.time q))⁻¹ • v) := by
  have e : HasFDerivAt (fun x : R3 => Λ.pull φ (q, x))
      ((0 : R3 →L[ℝ] P × ℝ).prod ((Λ.spread (q.1, Λ.time q))⁻¹ • ContinuousLinearMap.id ℝ R3)) x :=
    (hasFDerivAt_const (φ q.1, Λ.time q) x).prodMk
      (HasFDerivAt.const_smul (R := ℝ) ((hasFDerivAt_id x).sub_const (Λ.origin q.1).1)
        (Λ.spread (q.1, Λ.time q))⁻¹)
  exact DFunLike.congr_fun (((((Λ.contDiff_pull hφ).differentiable (by simp)
    (q, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right q x))).unique e) v

/-- Regular parameters lie under regular ones. -/
theorem isRegular_family (hW : ∀ p, W.IsSurfaceOver p) {q : Q × ℝ}
    (h : W.IsRegular (φ q.1, Λ.time q)) : (Λ.family hφ hW).IsRegular q := by
  refine ⟨h.1, ?_⟩
  rintro _ _ ⟨U, g, hg, rfl, rfl⟩ x hx y
  obtain ⟨v, hv⟩ := h.2 U g hg _ ⟨hx.1.2, hx.2.2⟩ y
  refine ⟨Λ.spread (q.1, Λ.time q) • v, ?_⟩
  show fderiv ℝ (g ∘ Λ.pull φ) (q, x) (0, Λ.spread (q.1, Λ.time q) • v) = y
  rw [Λ.fderiv_comp_pull hφ hg hx.1.2, Λ.fderiv_pull_space hφ,
    inv_smul_smul₀ (Λ.spread_pos' _).ne']
  exact hv

/-- Unions go to unions. -/
theorem isUnion_family (hW : ∀ p, W.IsSurfaceOver p) (hW₁ : ∀ p, W₁.IsSurfaceOver p)
    (hW₂ : ∀ p, W₂.IsSurfaceOver p) {O : Set (P × ℝ)} (h : LevelFamily.IsUnion W W₁ W₂ O) :
    LevelFamily.IsUnion (Λ.family hφ hW) (Λ.family hφ hW₁) (Λ.family hφ hW₂)
      ((fun q : Q × ℝ => (φ q.1, Λ.time q)) ⁻¹' O) := by
  refine ⟨h.isOpen.preimage
      ((hφ.continuous.comp continuous_fst).prodMk Λ.contDiff_time.continuous),
    ⟨fun q hq => h.subset.1 hq, fun q hq => h.subset.2.1 hq, fun q hq => h.subset.2.2 hq⟩,
    fun q hq x => ?_, fun q hq x h₁ h₂ => h.disjoint _ hq _ h₁.2 h₂.2, ?_, ?_⟩
  · rw [Λ.mem_family hφ, Λ.mem_family hφ, Λ.mem_family hφ,
      and_iff_right (show (φ q.1, Λ.time q) ∈ W.dom from h.subset.1 hq),
      and_iff_right (show (φ q.1, Λ.time q) ∈ W₁.dom from h.subset.2.1 hq),
      and_iff_right (show (φ q.1, Λ.time q) ∈ W₂.dom from h.subset.2.2 hq)]
    exact h.carrier _ hq _
  · rintro _ _ _ _ ⟨U, g, hg, rfl, rfl⟩ ⟨U', g', hg', rfl, rfl⟩ x hx hO hU hU' a b ha hb
    rw [Λ.fderiv_comp_pull hφ hg hU.2] at ha hb
    rw [Λ.fderiv_comp_pull hφ hg' hU'.2, Λ.fderiv_comp_pull hφ hg' hU'.2]
    exact h.compatible U g U' g' hg hg' _ hx.2 hO hU.2 hU'.2 _ _ ha hb
  · rintro _ _ _ _ ⟨U, g, hg, rfl, rfl⟩ ⟨U', g', hg', rfl, rfl⟩ x hx hO hU hU' a b ha hb
    rw [Λ.fderiv_comp_pull hφ hg hU.2] at ha hb
    rw [Λ.fderiv_comp_pull hφ hg' hU'.2, Λ.fderiv_comp_pull hφ hg' hU'.2]
    exact h.compatible₂ U g U' g' hg hg' _ hx.2 hO hU.2 hU'.2 _ _ ha hb

end LevelScaling

theorem dist_stretch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ} (hr : 0 < r)
    (o x c : E) : dist x (o + r • c) = r * dist (r⁻¹ • (x - o)) c := by
  have e : x - (o + r • c) = r • (r⁻¹ • (x - o) - c) := by
    rw [smul_sub, smul_inv_smul₀ hr.ne', sub_sub]
  rw [dist_eq_norm, dist_eq_norm, e, norm_smul, Real.norm_of_nonneg hr.le]

namespace CappedSystem

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] {ι : Type} [DecidableEq ι] (X : CappedSystem P ι)

/-- Sections are surfaces of space-time. -/
theorem sect_isSurfaceOver (i : ι) (p : P) : (X.sect i).IsSurfaceOver p := fun U g hg z hz hd y =>
  let ⟨v, hv⟩ := (X.sect_regular' i _ hd).2 U g hg z.1 hz y
  ⟨(v, 0), hv⟩

/-- **The image of a capped system** under scalings that are similarities below its caps. -/
def rescale {φ : Q → P} (hφ : ContDiff ℝ ∞ φ) (Λ : LevelScaling Q)
    (hΛ : ∀ q i t, t < X.height i (φ q) + X.cap i (φ q) → Λ.spread (q, t) = Λ.factor q) :
    CappedSystem Q ι where
  height i q := (Λ.origin q).2 + Λ.factor q * X.height i (φ q)
  height_contDiff' i := (contDiff_snd.comp Λ.origin_contDiff').add
    (Λ.factor_contDiff'.mul ((X.height_contDiff' i).comp hφ))
  cap i q := Λ.factor q * X.cap i (φ q)
  cap_continuous' i := Λ.factor_contDiff'.continuous.mul
    ((X.cap_continuous' i).comp hφ.continuous)
  cap_pos' i q := mul_pos (Λ.factor_pos' q) (X.cap_pos' i _)
  centre i q := (Λ.origin q).1 + Λ.factor q • X.centre i (φ q)
  centre_contDiff' i := (contDiff_fst.comp Λ.origin_contDiff').add
    (Λ.factor_contDiff'.smul ((X.centre_contDiff' i).comp hφ))
  radius i q := Λ.factor q.1 * X.radius i (φ q.1, Λ.time q)
  radius_contDiff' i := (Λ.factor_contDiff'.comp contDiff_fst).contDiffOn.mul
    ((X.radius_contDiff' i).comp ((hφ.comp contDiff_fst).prodMk Λ.contDiff_time).contDiffOn
      fun q hq => ⟨Λ.lt_time_iff.2 hq.1, Λ.time_lt_iff.2 (by rw [mul_add]; linarith [hq.2])⟩)
  radius_pos' i q h₁ h₂ := mul_pos (Λ.factor_pos' _) (X.radius_pos' i _ (Λ.lt_time_iff.2 h₁)
    (Λ.time_lt_iff.2 (by rw [mul_add]; linarith)))
  family J := Λ.family hφ (X.isSurfaceOver' J)
  dom_family' J q := (Λ.mem_dom_family hφ).trans ((X.dom_family' J _).trans (and_congr
    (forall₂_congr fun i _ => Λ.time_lt_iff.trans (by rw [mul_add, add_assoc]))
    (forall₂_congr fun i _ => Λ.lt_time_iff)))
  isSurfaceOver' J := Λ.isSurfaceOver_family hφ (X.isSurfaceOver' J)
  sect i := Λ.family hφ (X.sect_isSurfaceOver i)
  dom_sect' i := by
    ext q
    rw [Λ.mem_dom_family hφ, X.dom_sect']
    exact and_congr Λ.lt_time_iff (Λ.time_lt_iff.trans (by rw [mul_add, add_assoc]))
  sect_regular' i q hq := Λ.isRegular_family hφ _ (X.sect_regular' i _ hq)
  sect_mem_ball' i q hq x hx := by
    have hq' : (φ q.1, Λ.time q) ∈ (X.sect i).dom := hq
    have h := mem_ball.1 (X.sect_mem_ball' i _ hq' _ hx.2)
    rw [X.dom_sect'] at hq'
    simp only [hΛ q.1 i _ hq'.2] at h
    rw [mem_ball, dist_stretch (Λ.factor_pos' _)]
    exact mul_lt_mul_of_pos_left h (Λ.factor_pos' _)
  family_notMem_ball' J i hi q hq hqs x hx := by
    have hq' : (φ q.1, Λ.time q) ∈ (X.sect i).dom := hqs
    have h := mem_closedBall.not.1 (X.family_notMem_ball' J i hi _ hq hq' _ hx.2)
    rw [X.dom_sect'] at hq'
    simp only [hΛ q.1 i _ hq'.2] at h
    rw [mem_closedBall, dist_stretch (Λ.factor_pos' _)]
    exact not_le.2 (mul_lt_mul_of_pos_left (not_le.1 h) (Λ.factor_pos' _))
  isUnion' J i hi := Λ.isUnion_family hφ _ _ _ (X.isUnion' J i hi)
  balls_disjoint' i j hij q hi hj := by
    have hi' : (φ q.1, Λ.time q) ∈ (X.sect i).dom := hi
    have hj' : (φ q.1, Λ.time q) ∈ (X.sect j).dom := hj
    refine Set.disjoint_left.2 fun x h₁ h₂ => ?_
    rw [mem_closedBall, dist_stretch (Λ.factor_pos' _)] at h₁ h₂
    exact Set.disjoint_left.1 (X.balls_disjoint' i j hij _ hi' hj')
      (mem_closedBall.2 (le_of_mul_le_mul_left h₁ (Λ.factor_pos' _)))
      (mem_closedBall.2 (le_of_mul_le_mul_left h₂ (Λ.factor_pos' _)))
  exists_empty' q₀ := by
    obtain ⟨U, hU, t₀, h⟩ := X.exists_empty' (φ q₀)
    set b : Q → ℝ := fun q => (Λ.origin q).2 + Λ.factor q * t₀
    have hb : Continuous b := ((continuous_snd.comp Λ.origin_contDiff'.continuous).add
      (Λ.factor_contDiff'.continuous.mul continuous_const))
    refine ⟨φ ⁻¹' U ∩ {q | b q₀ - 1 < b q}, Filter.inter_mem
      (hφ.continuous.continuousAt.preimage_mem_nhds hU)
      (hb.continuousAt.eventually_const_lt (sub_one_lt _)), b q₀ - 1, ?_⟩
    rintro q ⟨hq, hq'⟩ u hu J x hd hx
    exact h (φ q) hq _ (Λ.time_lt_iff.2 (hu.trans_lt hq')).le J _ hd hx.2

end CappedSystem

end Lasagna.GlTwo

end
