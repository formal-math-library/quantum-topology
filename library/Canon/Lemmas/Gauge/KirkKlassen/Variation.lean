/-
The first variation of the Chern–Simons density along flat one-forms.
-/
import Canon.Lemmas.Gauge.ChernSimons.MulForm
import Canon.Lemmas.Gauge.CovariantSquare
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The first variation of the Chern–Simons density

Let `a (t, z)` be a family of one-forms on a normed space, read within a set, with values in a
normed algebra, and let `τ` be a linear map with `τ (X Y) = τ (Y X)`.

* `Gauge.csDensity`: the density `τ (a ∧ da + (2 / 3) a ∧ a ∧ a)`, for any space of parameters;
* `Gauge.contDiffOn_csDensity_apply`: it is as smooth as the derivative of the family.
* `Gauge.transgression`: the two-form `τ (a ∧ ȧ)`.
* `Gauge.hasDerivWithinAt_csDensity_apply_curvature`: the time derivative of the density is
  `2 τ (ȧ ∧ (da + a ∧ a))` minus the exterior derivative of the transgression.
* `Gauge.hasDerivWithinAt_csDensity_apply`: along flat forms only the second term is left.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Chern–Simons density `τ (a ∧ da + (2 / 3) a ∧ a ∧ a)` of a family of one-forms, at a
time (or parameter) and a point. -/
def csDensity {P : Type*} (τ : 𝔸 →L[ℝ] F) (a : P × E → E [⋀^Fin 1]→L[ℝ] 𝔸) (s : Set E)
    (p : P × E) :
    E [⋀^Fin 3]→L[ℝ] F :=
  τ.compContinuousAlternatingMap
    (Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ 𝔸) (a p)
        (extDerivWithin (fun z => a (p.1, z)) s p.2) +
      (2 / 3 : ℝ) • Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ 𝔸) (a p)
        (Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ 𝔸) (a p) (a p)))

/-- The transgression `τ (a ∧ ȧ)` of a family of one-forms, with the time derivative read as the
derivative in the direction `(1, 0)`. -/
def transgression (τ : 𝔸 →L[ℝ] F) (a : ℝ × E → E [⋀^Fin 1]→L[ℝ] 𝔸) (T : Set ℝ) (s : Set E)
    (p : ℝ × E) : E [⋀^Fin 2]→L[ℝ] F :=
  Manifold.wedgeOneAt (mulForm τ) (a p) (fderivWithin ℝ a (T ×ˢ s) p (1, 0))

/-- The value of the wedge product of two one-forms. -/
theorem wedgeOneAt_apply_two {V₁ V₂ V₃ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]
    (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃) (b : E [⋀^Fin 1]→L[ℝ] V₁) (c : E [⋀^Fin 1]→L[ℝ] V₂) (u v : E) :
    Manifold.wedgeOneAt B b c ![u, v] = B (b ![u]) (c ![v]) - B (b ![v]) (c ![u]) :=
  ContinuousAlternatingMap.alternatizeUncurryFin_wedge_apply_one B b c u v

/-- The value of the density on three vectors. -/
theorem csDensity_apply {P : Type*} (τ : 𝔸 →L[ℝ] F) (a : P × E → E [⋀^Fin 1]→L[ℝ] 𝔸)
    (s : Set E) (p : P × E) (u v w : E) :
    csDensity τ a s p ![u, v, w] =
      τ (a p ![u] * extDerivWithin (fun z => a (p.1, z)) s p.2 ![v, w] -
          a p ![v] * extDerivWithin (fun z => a (p.1, z)) s p.2 ![u, w] +
          a p ![w] * extDerivWithin (fun z => a (p.1, z)) s p.2 ![u, v] +
        (2 / 3 : ℝ) • (a p ![u] * (a p ![v] * a p ![w] - a p ![w] * a p ![v]) -
          a p ![v] * (a p ![u] * a p ![w] - a p ![w] * a p ![u]) +
          a p ![w] * (a p ![u] * a p ![v] - a p ![v] * a p ![u]))) := by
  have h : ∀ (b : E [⋀^Fin 1]→L[ℝ] 𝔸) (d : E [⋀^Fin 2]→L[ℝ] 𝔸),
      Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ 𝔸) b d ![u, v, w] =
        b ![u] * d ![v, w] - b ![v] * d ![u, w] + b ![w] * d ![u, v] := fun b d =>
    ContinuousAlternatingMap.alternatizeUncurryFin_wedge_apply_two _ b d u v w
  rw [csDensity, ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, h, h,
    wedgeOneAt_apply_two, wedgeOneAt_apply_two, wedgeOneAt_apply_two]
  rfl

/-- The exterior derivative of a one-form within a set, on two vectors. -/
theorem extDerivWithin_one_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {η : E → E [⋀^Fin 1]→L[ℝ] V} {s : Set E} {z : E} (h : DifferentiableWithinAt ℝ η s z)
    (hs : UniqueDiffWithinAt ℝ s z) (u v : E) :
    extDerivWithin η s z ![u, v] =
      fderivWithin ℝ η s z u ![v] - fderivWithin ℝ η s z v ![u] := by
  have h0 : Fin.removeNth (0 : Fin 2) ![u, v] = ![v] := by
    funext j; fin_cases j; rfl
  have h1 : Fin.removeNth (1 : Fin 2) ![u, v] = ![u] := by
    funext j; fin_cases j; rfl
  rw [extDerivWithin_apply h hs, Fin.sum_univ_two, h0, h1,
    fderivWithin_continuousAlternatingMap_apply_const_apply hs h,
    fderivWithin_continuousAlternatingMap_apply_const_apply hs h]
  simp [sub_eq_add_neg]

/-- The exterior derivative of a two-form within a set, on three vectors. -/
theorem extDerivWithin_two_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {η : E → E [⋀^Fin 2]→L[ℝ] V} {s : Set E} {z : E} (h : DifferentiableWithinAt ℝ η s z)
    (hs : UniqueDiffWithinAt ℝ s z) (u v w : E) :
    extDerivWithin η s z ![u, v, w] = fderivWithin ℝ (fun y => η y ![v, w]) s z u -
      fderivWithin ℝ (fun y => η y ![u, w]) s z v +
        fderivWithin ℝ (fun y => η y ![u, v]) s z w := by
  have h0 : Fin.removeNth (0 : Fin 3) ![u, v, w] = ![v, w] := by
    funext j; fin_cases j <;> rfl
  have h1 : Fin.removeNth (1 : Fin 3) ![u, v, w] = ![u, w] := by
    funext j; fin_cases j <;> rfl
  have h2 : Fin.removeNth (2 : Fin 3) ![u, v, w] = ![u, v] := by
    funext j; fin_cases j <;> rfl
  rw [extDerivWithin_apply h hs, Fin.sum_univ_three, h0, h1, h2]
  simp [sub_eq_add_neg]

/-- The algebra behind the first variation: `τ (X Y) = τ (Y X)`. -/
theorem variation_identity (τ : 𝔸 →L[ℝ] F) (hτ : ∀ X Y, τ (X * Y) = τ (Y * X))
    (A B C P Q R Muv Muw Mvu Mvw Mwu Mwv Duv Duw Dvw Dvu Dwu Dwv : 𝔸) :
    τ (P * (Dvw - Dwv) + A * (Mvw - Mwv) - (Q * (Duw - Dwu) + B * (Muw - Mwu)) +
        (R * (Duv - Dvu) + C * (Muv - Mvu)) +
        (2 / 3 : ℝ) • (P * (B * C - C * B) + A * (Q * C + B * R - (R * B + C * Q)) -
          (Q * (A * C - C * A) + B * (P * C + A * R - (R * A + C * P))) +
          (R * (A * B - B * A) + C * (P * B + A * Q - (Q * A + B * P))))) =
      (2 : ℝ) • τ (P * (Dvw - Dwv + (B * C - C * B)) - Q * (Duw - Dwu + (A * C - C * A)) +
          R * (Duv - Dvu + (A * B - B * A))) -
        ((τ (B * Muw + Duv * R) - τ (C * Muv + Duw * Q)) -
        (τ (A * Mvw + Dvu * R) - τ (C * Mvu + Dvw * P)) +
        (τ (A * Mwv + Dwu * Q) - τ (B * Mwu + Dwv * P))) := by
  have e₁ : ∀ X Y Z : 𝔸, τ (Y * X * Z) = τ (X * Z * Y) := fun X Y Z => by
    rw [mul_assoc, hτ, mul_assoc]
  have e₂ : ∀ X Y : 𝔸, τ (Y * X) = τ (X * Y) := fun X Y => hτ Y X
  simp only [mul_add, mul_sub, map_add, map_sub, map_smul, ← mul_assoc]
  simp only [e₁ P, e₁ Q, e₁ R, e₂ P, e₂ Q, e₂ R, ← mul_assoc]
  module

variable {T : Set ℝ} {s : Set E} {a : ℝ × E → E [⋀^Fin 1]→L[ℝ] 𝔸} {t : ℝ} {z : E}

/-- The time derivative of the family is its derivative in the time direction. -/
theorem hasDerivWithinAt_family (ha : DifferentiableWithinAt ℝ a (T ×ˢ s) (t, z)) (hz : z ∈ s) :
    HasDerivWithinAt (fun r => a (r, z)) (fderivWithin ℝ a (T ×ˢ s) (t, z) (1, 0)) T t := by
  have h2 : HasDerivWithinAt (fun r : ℝ => (r, z)) ((1 : ℝ), (0 : E)) T t :=
    (hasDerivWithinAt_id t T).prodMk (hasDerivWithinAt_const t T z)
  exact ha.hasFDerivWithinAt.comp_hasDerivWithinAt t h2 fun r hr => Set.mk_mem_prod hr hz

/-- The space derivative of a slice of the family. -/
theorem hasFDerivWithinAt_slice {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {a : P × E → E [⋀^Fin 1]→L[ℝ] 𝔸} {U : Set P} {s : Set E} {t : P} {z : E}
    (ha : DifferentiableWithinAt ℝ a (U ×ˢ s) (t, z)) (ht : t ∈ U) :
    HasFDerivWithinAt (fun y => a (t, y))
      ((fderivWithin ℝ a (U ×ˢ s) (t, z)).comp (ContinuousLinearMap.inr ℝ P E)) s z := by
  have h2 : HasFDerivWithinAt (fun y : E => (t, y)) (ContinuousLinearMap.inr ℝ P E) s z :=
    (hasFDerivWithinAt_const t z s).prodMk (hasFDerivWithinAt_id z s)
  exact ha.hasFDerivWithinAt.comp z h2 fun y hy => Set.mk_mem_prod ht hy

set_option maxSynthPendingDepth 3 in
/-- The density of a family is one time less smooth than the family. -/
theorem contDiffOn_csDensity_apply {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (τ : 𝔸 →L[ℝ] F) {a : P × E → E [⋀^Fin 1]→L[ℝ] 𝔸} {U : Set P} {s : Set E}
    (hU : UniqueDiffOn ℝ U) (hs : UniqueDiffOn ℝ s) {m : ℕ∞}
    (ha : ContDiffOn ℝ (m + 1 : ℕ∞) a (U ×ˢ s)) (x : Fin 3 → E) :
    ContDiffOn ℝ m (fun p => csDensity τ a s p x) (U ×ˢ s) := by
  set S := U ×ˢ s
  set D := fderivWithin ℝ a S
  have hD : ContDiffOn ℝ m D S := ha.fderivWithin (hU.prod hs) (by norm_cast)
  have hw : ∀ w : E, ContDiffOn ℝ m (fun p => a p ![w]) S := fun w =>
    (ContinuousAlternatingMap.apply ℝ E _ ![w]).contDiff.comp_contDiffOn
      (ha.of_le (by exact_mod_cast le_self_add))
  have hd : ∀ w w' : E, ContDiffOn ℝ m (fun p => D p (0, w) ![w'] - D p (0, w') ![w]) S :=
    fun w w' => ((ContinuousAlternatingMap.apply ℝ E _ ![w']).contDiff.comp_contDiffOn
      (hD.clm_apply contDiffOn_const)).sub
      ((ContinuousAlternatingMap.apply ℝ E _ ![w]).contDiff.comp_contDiffOn
      (hD.clm_apply contDiffOn_const))
  have hval : ∀ p ∈ S, ∀ w w', extDerivWithin (fun y => a (p.1, y)) s p.2 ![w, w'] =
      D p (0, w) ![w'] - D p (0, w') ![w] := by
    rintro ⟨r, y⟩ ⟨hr, hy⟩ w w'
    have h := hasFDerivWithinAt_slice
      (ha.differentiableOn (by simp) (r, y) (Set.mk_mem_prod hr hy)) hr
    rw [extDerivWithin_one_apply h.differentiableWithinAt (hs y hy), h.fderivWithin (hs y hy)]
    rfl
  have hx : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
  rw [hx]
  refine ContDiffOn.congr (τ.contDiff.comp_contDiffOn
    ((((hw (x 0)).mul (hd (x 1) (x 2))).sub ((hw (x 1)).mul (hd (x 0) (x 2)))).add
        ((hw (x 2)).mul (hd (x 0) (x 1))) |>.add
      (((((hw (x 0)).mul (((hw (x 1)).mul (hw (x 2))).sub ((hw (x 2)).mul (hw (x 1))))).sub
        ((hw (x 1)).mul (((hw (x 0)).mul (hw (x 2))).sub ((hw (x 2)).mul (hw (x 0)))))).add
        ((hw (x 2)).mul (((hw (x 0)).mul (hw (x 1))).sub ((hw (x 1)).mul (hw (x 0)))))).const_smul
        (2 / 3 : ℝ)))) fun p hp => ?_
  rw [csDensity_apply, hval p hp, hval p hp, hval p hp]
  rfl

set_option maxSynthPendingDepth 3 in
/-- **The first variation.**  The time derivative of the density is twice `τ (ȧ ∧ (da + a ∧ a))`
minus the exterior derivative of the transgression. -/
theorem hasDerivWithinAt_csDensity_apply_curvature (hT : UniqueDiffOn ℝ T) (hs : UniqueDiffOn ℝ s)
    (ha : ContDiffOn ℝ 2 a (T ×ˢ s)) (ht : t ∈ T) (hz : z ∈ s)
    (hcl : (t, z) ∈ closure (interior (T ×ˢ s)))
    (τ : 𝔸 →L[ℝ] F) (hτ : ∀ X Y, τ (X * Y) = τ (Y * X))
    (u v w : E) :
    HasDerivWithinAt (fun r => csDensity τ a s (r, z) ![u, v, w])
      ((2 : ℝ) • τ (fderivWithin ℝ a (T ×ˢ s) (t, z) (1, 0) ![u] *
            (extDerivWithin (fun y => a (t, y)) s z ![v, w] +
              (a (t, z) ![v] * a (t, z) ![w] - a (t, z) ![w] * a (t, z) ![v])) -
          fderivWithin ℝ a (T ×ˢ s) (t, z) (1, 0) ![v] *
            (extDerivWithin (fun y => a (t, y)) s z ![u, w] +
              (a (t, z) ![u] * a (t, z) ![w] - a (t, z) ![w] * a (t, z) ![u])) +
          fderivWithin ℝ a (T ×ˢ s) (t, z) (1, 0) ![w] *
            (extDerivWithin (fun y => a (t, y)) s z ![u, v] +
              (a (t, z) ![u] * a (t, z) ![v] - a (t, z) ![v] * a (t, z) ![u]))) -
        extDerivWithin (fun y => transgression τ a T s (t, y)) s z ![u, v, w]) T t := by
  have hU : UniqueDiffOn ℝ (T ×ˢ s) := hT.prod hs
  have hp : (t, z) ∈ T ×ˢ s := ⟨ht, hz⟩
  have hd : ∀ {r q}, r ∈ T → q ∈ s → DifferentiableWithinAt ℝ a (T ×ˢ s) (r, q) := fun hr hq =>
    ha.differentiableOn (by norm_num) _ (Set.mk_mem_prod hr hq)
  set D := fderivWithin ℝ a (T ×ˢ s)
  have hD1 : DifferentiableWithinAt ℝ D (T ×ˢ s) (t, z) :=
    (ha.fderivWithin hU (m := 1) (by norm_num)).differentiableOn one_ne_zero _ hp
  have hsymm : IsSymmSndFDerivWithinAt ℝ a (T ×ˢ s) (t, z) :=
    (ha _ hp).isSymmSndFDerivWithinAt (by simp) hU hcl hp
  set D₂ := fderivWithin ℝ D (T ×ˢ s) (t, z)
  have hmixed : ∀ x : E, D₂ (1, 0) (0, x) = D₂ (0, x) (1, 0) := fun x => hsymm _ _
  -- evaluation at a vector
  set ev : E → (E [⋀^Fin 1]→L[ℝ] 𝔸) →L[ℝ] 𝔸 := fun y =>
    ContinuousAlternatingMap.apply ℝ E 𝔸 ![y]
  set evD : ℝ × E → E → ((ℝ × E) →L[ℝ] E [⋀^Fin 1]→L[ℝ] 𝔸) →L[ℝ] 𝔸 := fun p y =>
    (ev y).comp (ContinuousLinearMap.apply ℝ _ p)
  -- the time derivatives
  have hcurve : HasDerivWithinAt (fun r : ℝ => (r, z)) ((1 : ℝ), (0 : E)) T t :=
    (hasDerivWithinAt_id t T).prodMk (hasDerivWithinAt_const t T z)
  have hslice : HasFDerivWithinAt (fun y : E => (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) s z :=
    (hasFDerivWithinAt_const t z s).prodMk (hasFDerivWithinAt_id z s)
  have hDt : HasDerivWithinAt (fun r => D (r, z)) (D₂ (1, 0)) T t :=
    hD1.hasFDerivWithinAt.comp_hasDerivWithinAt t hcurve fun r hr => Set.mk_mem_prod hr hz
  have hDs : HasFDerivWithinAt (fun y => D (t, y))
      (D₂.comp (ContinuousLinearMap.inr ℝ ℝ E)) s z :=
    hD1.hasFDerivWithinAt.comp z hslice fun y hy => Set.mk_mem_prod ht hy
  have hdt : ∀ x, HasDerivWithinAt (fun r => a (r, z) ![x]) (D (t, z) (1, 0) ![x]) T t :=
    fun x => (ev x).hasFDerivAt.comp_hasDerivWithinAt t (hasDerivWithinAt_family (hd ht hz) hz)
  have hdd : ∀ x y, HasDerivWithinAt (fun r => D (r, z) (0, x) ![y] - D (r, z) (0, y) ![x])
      (D₂ (1, 0) (0, x) ![y] - D₂ (1, 0) (0, y) ![x]) T t := fun x y =>
    ((evD (0, x) y).hasFDerivAt.comp_hasDerivWithinAt t hDt).sub
      ((evD (0, y) x).hasFDerivAt.comp_hasDerivWithinAt t hDt)
  -- the space derivatives
  have hsl : ∀ r ∈ T, ∀ x y, extDerivWithin (fun q => a (r, q)) s z ![x, y] =
      D (r, z) (0, x) ![y] - D (r, z) (0, y) ![x] := by
    intro r hr x y
    have h := hasFDerivWithinAt_slice (hd hr hz) hr
    rw [extDerivWithin_one_apply h.differentiableWithinAt (hs z hz), h.fderivWithin (hs z hz)]
    rfl
  have hda : ∀ x, HasFDerivWithinAt (fun q => a (t, q) ![x])
      ((ev x).comp ((D (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ E))) s z :=
    fun x => (ev x).hasFDerivAt.comp_hasFDerivWithinAt z (hasFDerivWithinAt_slice (hd ht hz) ht)
  have hdot : ∀ x, HasFDerivWithinAt (fun q => D (t, q) (1, 0) ![x])
      ((evD (1, 0) x).comp (D₂.comp (ContinuousLinearMap.inr ℝ ℝ E))) s z := fun x =>
    (evD (1, 0) x).hasFDerivAt.comp_hasFDerivWithinAt z hDs
  set Φ : E → E [⋀^Fin 2]→L[ℝ] F := fun q => transgression τ a T s (t, q) with hΦ
  have hΦv : ∀ x y (ζ : E), fderivWithin ℝ (fun q => Φ q ![x, y]) s z ζ =
      τ (a (t, z) ![x] * D₂ (0, ζ) (1, 0) ![y] + D (t, z) (0, ζ) ![x] * D (t, z) (1, 0) ![y]) -
      τ (a (t, z) ![y] * D₂ (0, ζ) (1, 0) ![x] +
        D (t, z) (0, ζ) ![y] * D (t, z) (1, 0) ![x]) := by
    intro x y ζ
    have h := ((mulForm τ).hasFDerivWithinAt_of_bilinear (hda x) (hdot y)).sub
      ((mulForm τ).hasFDerivWithinAt_of_bilinear (hda y) (hdot x))
    have h' := h.congr (f₁ := fun q => Φ q ![x, y]) (fun q _ => wedgeOneAt_apply_two _ _ _ x y)
      (wedgeOneAt_apply_two _ _ _ x y)
    rw [h'.fderivWithin (hs z hz), map_add, map_add]
    rfl
  have hΦd : DifferentiableWithinAt ℝ Φ s z := by
    have h1 := (hasFDerivWithinAt_slice (hd ht hz) ht).differentiableWithinAt
    have h2 := ((ContinuousLinearMap.apply ℝ _ ((1, 0) : ℝ × E)).hasFDerivAt.comp_hasFDerivWithinAt
      z hDs).differentiableWithinAt
    have h3 := ((Manifold.wedgeOneCurried (E := E) (k := 1)
      (mulForm τ)).differentiableAt.comp_differentiableWithinAt z h1).clm_apply h2
    refine ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E
      F).differentiableAt.comp_differentiableWithinAt z h3).congr (fun q _ => ?_) ?_ <;>
      rw [hΦ] <;> exact Manifold.wedgeOneAt_eq_alternatizeUncurryFin _ _ _
  -- both sides on the three vectors
  rw [extDerivWithin_two_apply hΦd (hs z hz), hΦv, hΦv, hΦv]
  refine HasDerivWithinAt.congr (f := fun r =>
    τ (a (r, z) ![u] * (D (r, z) (0, v) ![w] - D (r, z) (0, w) ![v]) -
        a (r, z) ![v] * (D (r, z) (0, u) ![w] - D (r, z) (0, w) ![u]) +
        a (r, z) ![w] * (D (r, z) (0, u) ![v] - D (r, z) (0, v) ![u]) +
      (2 / 3 : ℝ) • (a (r, z) ![u] * (a (r, z) ![v] * a (r, z) ![w] - a (r, z) ![w] * a (r, z) ![v])
        - a (r, z) ![v] * (a (r, z) ![u] * a (r, z) ![w] - a (r, z) ![w] * a (r, z) ![u]) +
        a (r, z) ![w] * (a (r, z) ![u] * a (r, z) ![v] - a (r, z) ![v] * a (r, z) ![u]))))
    ?_ (fun r hr => by simp only [csDensity_apply, hsl r hr])
    (by simp only [csDensity_apply, hsl t ht])
  refine (τ.hasFDerivAt.comp_hasDerivWithinAt t ((((hdt u).mul (hdd v w)).sub
    ((hdt v).mul (hdd u w))).add ((hdt w).mul (hdd u v)) |>.add
    (((((hdt u).mul (((hdt v).mul (hdt w)).sub ((hdt w).mul (hdt v)))).sub
    ((hdt v).mul (((hdt u).mul (hdt w)).sub ((hdt w).mul (hdt u))))).add
    ((hdt w).mul (((hdt u).mul (hdt v)).sub ((hdt v).mul (hdt u))))).const_smul
      (2 / 3 : ℝ)))).congr_deriv ?_
  simp only [hmixed, hsl t ht]
  exact variation_identity τ hτ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _


/-- **The first variation along flat forms.**  The time derivative of the density is minus the
exterior derivative of the transgression. -/
theorem hasDerivWithinAt_csDensity_apply (hT : UniqueDiffOn ℝ T) (hs : UniqueDiffOn ℝ s)
    (ha : ContDiffOn ℝ 2 a (T ×ˢ s)) (ht : t ∈ T) (hz : z ∈ s)
    (hcl : (t, z) ∈ closure (interior (T ×ˢ s)))
    (τ : 𝔸 →L[ℝ] F) (hτ : ∀ X Y, τ (X * Y) = τ (Y * X))
    (hflat : ∀ u v : E, extDerivWithin (fun y => a (t, y)) s z ![u, v] =
      -(a (t, z) ![u] * a (t, z) ![v] - a (t, z) ![v] * a (t, z) ![u]))
    (u v w : E) :
    HasDerivWithinAt (fun r => csDensity τ a s (r, z) ![u, v, w])
      (-(extDerivWithin (fun y => transgression τ a T s (t, y)) s z ![u, v, w])) T t := by
  refine (hasDerivWithinAt_csDensity_apply_curvature hT hs ha ht hz hcl τ hτ u v w).congr_deriv ?_
  simp [hflat]

end Gauge
