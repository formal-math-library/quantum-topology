/-
Maps of the thickened annulus that are affine in the distance from the axis and monotone in the
height, and the isotopies their paths give.
-/
import Canon.Lemmas.Homfly.AnnulusStack
import Canon.Lemmas.Homfly.EmbeddingPath
import Canon.Lemmas.Manifold3.FlatCrossing
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Radial maps of the thickened annulus

`radialMap a b g` takes the distance `r` from the vertical axis to `a r + b`, keeps the angle and
takes the height `h` to `g h`.  Finitely many such maps form an embedding family of the annulus
into itself as soon as their images are separated in the distance or in the height.

## Main results

* `Homfly.Annulus.isEmbeddingFamily_radialMap`: the criterion for an embedding family.
* `Homfly.Annulus.mk_eq_radialMap`: a smooth path of such families gives an isotopy.
* `Homfly.Annulus.image_pushPoints_radialHalf`: the maps onto the two halves are radial maps.
-/

noncomputable section

namespace Homfly.Annulus

open Set Function Metric
open scoped ContDiff

/-- The distance from the vertical axis, written with products. -/
def axisDist (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (p 0 * p 0 + p 1 * p 1)

/-- The thickened annulus is the set at distance strictly between `1` and `2` from the axis. -/
theorem mem_thickening_region_axisDist {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ thickening region ↔ 1 < axisDist p ∧ axisDist p < 2 := by
  rw [mem_thickening_region, norm_shadow, axisDist, sq, sq]

/-- The square of the distance from the axis is the sum of two squares of coordinates. -/
theorem axisDist_mul_self (p : EuclideanSpace ℝ (Fin 3)) :
    axisDist p * axisDist p = p 0 * p 0 + p 1 * p 1 :=
  Real.mul_self_sqrt (by nlinarith [mul_self_nonneg (p 0), mul_self_nonneg (p 1)])

/-- The map that takes the distance `r` from the axis to `a r + b`, keeps the angle and takes the
height `h` to `g h`. -/
def radialMap (a b : ℝ) (g : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(a + b / axisDist p) * p 0, (a + b / axisDist p) * p 1, g (p 2)]

/-- A radial map takes the distance `r` to `a r + b` where that is non-negative. -/
theorem axisDist_radialMap {a b : ℝ} {g : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : 0 < axisDist p) (hab : 0 ≤ a * axisDist p + b) :
    axisDist (radialMap a b g p) = a * axisDist p + b := by
  rw [axisDist, show radialMap a b g p 0 * radialMap a b g p 0 +
      radialMap a b g p 1 * radialMap a b g p 1 =
      (a * axisDist p + b) * (a * axisDist p + b) by
    simp [radialMap]
    field_simp
    linear_combination -(a * axisDist p + b) ^ 2 * axisDist_mul_self p]
  exact Real.sqrt_mul_self hab

/-- Composition of two radial maps. -/
theorem radialMap_comp {a b a' b' : ℝ} {g g' : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : 0 < axisDist p) (hab : 0 < a' * axisDist p + b') :
    radialMap a b g (radialMap a' b' g' p) =
      radialMap (a * a') (a * b' + b) (g ∘ g') p := by
  have e := axisDist_radialMap (g := g') hp hab.le
  rw [radialMap, e]
  ext i
  fin_cases i <;> simp [radialMap] <;> field_simp <;> ring

/-- A smooth path of radial maps is smooth off the axis. -/
theorem contDiffOn_radialMap {a b : ℝ → ℝ} {g : ℝ → ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hg : ContDiff ℝ ∞ fun q : ℝ × ℝ => g q.1 q.2) :
    ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => radialMap (a q.1) (b q.1) (g q.1) q.2)
      (univ ×ˢ {p | 0 < axisDist p}) := by
  intro q hq
  have hr : 0 < axisDist q.2 := hq.2
  have h0 : q.2 0 * q.2 0 + q.2 1 * q.2 1 ≠ 0 := by
    rw [← axisDist_mul_self]
    positivity
  have hd : ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => axisDist q.2) q :=
    ContDiffAt.sqrt (by fun_prop) h0
  have hφ : ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
      a q.1 + b q.1 / axisDist q.2) q :=
    (ha.comp contDiff_fst).contDiffAt.add ((hb.comp contDiff_fst).contDiffAt.div hd hr.ne')
  refine ContDiffAt.contDiffWithinAt ((contDiffAt_piLp 2).2 fun i => ?_)
  fin_cases i
  · exact hφ.mul (by fun_prop)
  · exact hφ.mul (by fun_prop)
  · exact (hg.comp (contDiff_fst.prodMk (by fun_prop))).contDiffAt

/-- The Jacobian determinant of a radial map is the product of `a + b / r`, the slope in the
distance and the slope in the height. -/
theorem det_fderiv_radialMap {a b g' : ℝ} {g : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : 0 < axisDist p) (hg : HasDerivAt g g' (p 2)) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        (fun j => fderiv ℝ (radialMap a b g) p (EuclideanSpace.single j (1 : ℝ))) =
      (a + b / axisDist p) * a * g' := by
  let P : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have hP : ∀ i, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y i) (P i) p := fun i =>
    (P i).hasFDerivAt
  have hq := ((hP 0).mul (hP 0)).add ((hP 1).mul (hP 1))
  have hd : HasFDerivAt axisDist _ p :=
    hq.sqrt (by
      rw [Pi.add_apply, Pi.mul_apply, Pi.mul_apply, ← axisDist_mul_self]
      positivity)
  have hφ := (((hasDerivAt_inv hp.ne').comp_hasFDerivAt p hd).const_mul b).const_add a
  have h0 : HasFDerivAt (fun y => radialMap a b g y 0) _ p :=
    (hφ.mul (hP 0)).congr_of_eventuallyEq (.of_forall fun y => by
      simp [radialMap, div_eq_mul_inv])
  have h1 : HasFDerivAt (fun y => radialMap a b g y 1) _ p :=
    (hφ.mul (hP 1)).congr_of_eventuallyEq (.of_forall fun y => by
      simp [radialMap, div_eq_mul_inv])
  have h2 : HasFDerivAt (fun y => radialMap a b g y 2) (g' • P 2) p :=
    (hg.comp_hasFDerivAt p (hP 2)).congr_of_eventuallyEq (.of_forall fun y => by simp [radialMap])
  have hd' : DifferentiableAt ℝ (radialMap a b g) p := (differentiableAt_piLp 2).2 fun l => by
    fin_cases l
    exacts [h0.differentiableAt, h1.differentiableAt, h2.differentiableAt]
  have key : ∀ l v, fderiv ℝ (radialMap a b g) p v l =
      fderiv ℝ (fun y => radialMap a b g y l) p v := fun l v => by
    have e := ((EuclideanSpace.proj l : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp p
      hd'.hasFDerivAt).fderiv
    exact (DFunLike.congr_fun e v).symm
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, key, h0.fderiv, h1.fderiv, h2.fderiv]
  simp [P, ← axisDist.eq_def]
  field_simp
  linear_combination 4 * g' * axisDist p ^ 2 * b * (b + a * axisDist p) * axisDist_mul_self p

/-- The criterion for radial maps to form an embedding family of the annulus into itself: each
keeps the annulus inside itself and the orientation, and any two images are separated. -/
theorem isEmbeddingFamily_radialMap {k : ℕ} {a b : Fin k → ℝ} {g : Fin k → ℝ → ℝ}
    (ha : ∀ i, 0 < a i) (hlo : ∀ i, 1 ≤ a i + b i) (hhi : ∀ i, 2 * a i + b i ≤ 2)
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hg' : ∀ i t, 0 < deriv (g i) t)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ Ioo (1 : ℝ) 2, ∀ y ∈ Ioo (1 : ℝ) 2, ∀ s t,
      a i * x + b i = a j * y + b j → g i s ≠ g j t) :
    IsEmbeddingFamily (fun _ => region) region fun i => radialMap (a i) (b i) (g i) := by
  have hpos : ∀ i, ∀ p ∈ thickening region, 0 < axisDist p ∧
      a i * axisDist p + b i ∈ Ioo (1 : ℝ) 2 := fun i p hp => by
    obtain ⟨h1, h2⟩ := mem_thickening_region_axisDist.1 hp
    exact ⟨by linarith, by nlinarith [ha i, hlo i], by nlinarith [ha i, hhi i]⟩
  refine ⟨fun i => ?_, fun i p hp => ?_, fun i j p hp q hq e => ?_, fun i p hp => ?_⟩
  · exact (contDiffOn_radialMap (a := fun _ => a i) (b := fun _ => b i) (g := fun _ => g i)
      contDiff_const contDiff_const ((hg i).comp contDiff_snd)).comp
        ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id).contDiffOn
        fun p hp => ⟨mem_univ _, (hpos i p hp).1⟩
  · obtain ⟨h0, h1, -⟩ := hpos i p hp
    rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos,
      det_fderiv_radialMap h0 ((hg i).differentiable (by simp) (p 2)).hasDerivAt]
    refine mul_pos (mul_pos ?_ (ha i)) (hg' i _)
    rw [show a i + b i / axisDist p = (a i * axisDist p + b i) / axisDist p by field_simp]
    exact div_pos (by linarith) h0
  · obtain ⟨hp0, hp1⟩ := hpos i p hp
    obtain ⟨hq0, hq1⟩ := hpos j q hq
    have er : a i * axisDist p + b i = a j * axisDist q + b j := by
      rw [← axisDist_radialMap (g := g i) hp0 (by linarith [hp1.1]), e,
        axisDist_radialMap hq0 (by linarith [hq1.1])]
    have e2 : g i (p 2) = g j (q 2) := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
    by_cases hij : i = j
    · subst hij
      have ed : axisDist p = axisDist q := by
        have := mul_left_cancel₀ (ha i).ne' (by linarith : a i * axisDist p = a i * axisDist q)
        exact this
      have hc : a i + b i / axisDist p ≠ 0 := by
        rw [show a i + b i / axisDist p = (a i * axisDist p + b i) / axisDist p by field_simp]
        exact div_ne_zero (by linarith [hp1.1]) hp0.ne'
      refine ⟨rfl, ?_⟩
      have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e
      have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e
      simp [radialMap, ← ed] at e0 e1
      ext l
      fin_cases l
      · simpa [hc] using e0
      · simpa [hc] using e1
      · exact (strictMono_of_deriv_pos (hg' i)).injective e2
    · exact (hsep i j hij _ (mem_thickening_region_axisDist.1 hp) _
        (mem_thickening_region_axisDist.1 hq) _ _ er
        e2).elim
  · obtain ⟨h0, h1⟩ := hpos i p hp
    rw [mem_thickening_region_axisDist, axisDist_radialMap h0 (by linarith [h1.1])]
    exact h1

/-- A smooth path of separated radial maps gives an isotopy of the unions of images. -/
theorem mk_eq_radialMap {k : ℕ} {a b : Fin k → ℝ → ℝ} {g : Fin k → ℝ → ℝ → ℝ}
    (hac : ∀ i, ContDiff ℝ ∞ (a i)) (hbc : ∀ i, ContDiff ℝ ∞ (b i))
    (hgc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => g i q.1 q.2)
    (hfam : ∀ u ∈ Icc (0 : ℝ) 1,
      IsEmbeddingFamily (fun _ => region) region fun i => radialMap (a i u) (b i u) (g i u))
    (D : Fin k → ClosedLink region) (L L' : ClosedLink region)
    (hL : L.1.points = ⋃ i, pushPoints (radialMap (a i 0) (b i 0) (g i 0)) '' (D i).1.points)
    (hL' : L'.1.points = ⋃ i, pushPoints (radialMap (a i 1) (b i 1) (g i 1)) '' (D i).1.points) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle region ∅ ∅)) L = Quot.mk _ L' :=
  IsEmbeddingPath.mk_eq (H := fun i u => radialMap (a i u) (b i u) (g i u))
    ⟨fun i => (contDiffOn_radialMap (hac i) (hbc i) (hgc i)).mono
      (prod_mono Subset.rfl fun _ hp => by
        have := (mem_thickening_region_axisDist.1 hp).1
        exact show 0 < axisDist _ by linarith), hfam⟩ D L L' hL hL'

/-- The maps onto the two halves of the annulus are radial maps. -/
theorem radialHalf_eqOn (c : ℝ) :
    EqOn (radialHalf c) (radialMap (1 / 2) (c / 2) id) (thickening region) := by
  intro p hp
  have h0 : 0 < axisDist p := by linarith [(mem_thickening_region_axisDist.1 hp).1]
  ext l
  have hn : ‖({ re := p 0, im := p 1 } : ℂ)‖ = axisDist p := by
    rw [axisDist, ← sq, ← sq]; exact norm_shadow p
  fin_cases l <;> simp [radialHalf, radialMap, shadow, hn] <;> field_simp

/-- Framed points over the annulus are moved onto a half as by the radial map. -/
theorem image_pushPoints_radialHalf (c : ℝ) (L : ClosedLink region) :
    pushPoints (radialHalf c) '' L.1.points =
      pushPoints (radialMap (1 / 2) (c / 2) id) '' L.1.points :=
  image_congr fun _ hq => pushPoints_congr (isOpen_thickening _) (radialHalf_eqOn c)
    (IsEmbeddingFamily.fst_mem_thickening L.2 hq)

/-- Framed points over the annulus are moved by two radial maps as by their composition. -/
theorem image_pushPoints_radialMap_radialMap {a b a' b' : ℝ} {g g' : ℝ → ℝ}
    (ha' : 0 < a') (hlo' : 1 ≤ a' + b') (hg : ContDiff ℝ ∞ g) (hg' : ContDiff ℝ ∞ g')
    (L : ClosedLink region) :
    pushPoints (radialMap a b g) '' (pushPoints (radialMap a' b' g') '' L.1.points) =
      pushPoints (radialMap (a * a') (a * b' + b) (g ∘ g')) '' L.1.points := by
  have hsm : ∀ {α β : ℝ} {f : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ f →
      0 < axisDist p → DifferentiableAt ℝ (radialMap α β f) p := fun {α β f p} hf hp => by
    have h := (contDiffOn_radialMap (a := fun _ => α) (b := fun _ => β) (g := fun _ => f)
      contDiff_const contDiff_const (hf.comp contDiff_snd)).comp
        ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id).contDiffOn
        (s := {p | 0 < axisDist p}) fun q hq => ⟨mem_univ _, hq⟩
    refine (h.contDiffAt ((isOpen_lt continuous_const ?_).mem_nhds hp)).differentiableAt (by simp)
    unfold axisDist
    fun_prop
  rw [image_image]
  refine image_congr fun q hq => ?_
  have hq' := IsEmbeddingFamily.fst_mem_thickening L.2 hq
  obtain ⟨h1, -⟩ := mem_thickening_region_axisDist.1 hq'
  have h0 : 0 < axisDist q.1 := by linarith
  have hp : 0 < a' * axisDist q.1 + b' := by nlinarith
  rw [← pushPoints_comp (hsm hg (by rwa [axisDist_radialMap h0 hp.le])) (hsm hg' h0)]
  refine pushPoints_congr (isOpen_thickening region) (fun p hp' => ?_) hq'
  obtain ⟨h1', -⟩ := mem_thickening_region_axisDist.1 hp'
  exact radialMap_comp (by linarith) (by nlinarith)

end Homfly.Annulus
