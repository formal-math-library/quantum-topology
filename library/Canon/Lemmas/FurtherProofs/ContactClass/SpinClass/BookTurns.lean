/-
The turns of spinors of a field across the pages along circles doubled by a half turn.
-/
import Canon.Lemmas.FloerApplications.Contact.PageTurn
import Canon.Lemmas.FloerAnalysis.SpinClass.CapTurning
import Canon.Lemmas.FurtherProofs.ContactClass.SpinClass.HalfTurn

/-!
# Turns against doubled arcs

An arc of a page of an open book with its copy by a half turn of the pages is a circle.  It
bounds the disc swept by the arc, and a lift to spinors over the disc of a field across the pages
turns zero times against the velocity of the circle: on the disc the velocity of the moved arc is
never a multiple of the field, and at the two ends on the binding it makes half turns in one
direction.

## Main definitions

* `FurtherProofs.ContactClass.IsDoubledArc`: the circles.

## Main results

* `FurtherProofs.ContactClass.len_mul_im_conj_normal`: areas of normal coordinates.
* `FurtherProofs.ContactClass.IsDoubledArc.winds_zero`: the turns.
-/

open Set Function Filter PoleDegree ComplexConjugate FloerAnalysis.SpinClass HeegaardFloer
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace FurtherProofs.ContactClass

/-- The area of the normal coordinates of two vectors is a positive multiple of their determinant
with the vector of the spinor. -/
theorem len_mul_im_conj_normal {v : ℝ × ℂ} {s : ℂ × ℂ} (h : IsSpinor v s) (X Y : ℝ × ℂ) :
    len v * (conj (normal s X) * normal s Y).im =
      (Complex.normSq s.1 + Complex.normSq s.2) ^ 2 * triple v X Y := by
  have e := h.eq
  rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, ← Complex.ofReal_sub] at e
  set N := Complex.normSq s.1 + Complex.normSq s.2 with hN
  have e1 : v.1 * N = len v * (Complex.normSq s.1 - Complex.normSq s.2) := by exact_mod_cast e.1
  have e2 : v.2.re * N = 2 * len v * (conj s.1 * s.2).re := by
    have := congrArg Complex.re e.2
    simp at this ⊢
    linear_combination this
  have e3 : v.2.im * N = 2 * len v * (conj s.1 * s.2).im := by
    have := congrArg Complex.im e.2
    simp at this ⊢
    linear_combination this
  have key : (conj (normal s X) * normal s Y).im = N * triple
      (Complex.normSq s.1 - Complex.normSq s.2, 2 * (conj s.1 * s.2)) X Y := by
    rw [normal_eq, normal_eq, hN]
    simp [triple, pow_two, Complex.normSq_apply]
    ring
  have key2 : N * triple v X Y = len v * triple
      (Complex.normSq s.1 - Complex.normSq s.2, 2 * (conj s.1 * s.2)) X Y := by
    simp only [triple, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      at e1 e2 e3 ⊢
    simp
    linear_combination (X.2.re * Y.2.im - X.2.im * Y.2.re) * e1 +
      (X.2.im * Y.1 - X.1 * Y.2.im) * e2 + (X.1 * Y.2.re - X.2.re * Y.1) * e3
  rw [key]
  linear_combination -N * key2

/-- Normal coordinates have the orientation of the vectors beside that of the spinor. -/
theorem im_conj_normal_pos {v X Y Z : ℝ × ℂ} {s : ℂ × ℂ} (h : IsSpinor v s) (hs : s ≠ 0) {a σ : ℝ}
    (ha : 0 < a) (hv : v = a • X) (hσ : 0 < σ * triple X Y Z) :
    0 < σ * (conj (normal s Y) * normal s Z).im := by
  have hX : v ≠ 0 := by
    rintro rfl
    rcases smul_eq_zero.1 hv.symm with h | rfl
    · exact ha.ne' h
    · simp [triple] at hσ
  have hN := EulerVect.normSq_add_pos hs
  have h3 := len_mul_im_conj_normal h Y Z
  have h4 : triple v Y Z = a * triple X Y Z := by
    rw [hv]
    simp [triple]
    ring
  rw [h4] at h3
  refine pos_of_mul_pos_right (a := len v) ?_ (len_pos hX).le
  calc (0 : ℝ) < (Complex.normSq s.1 + Complex.normSq s.2) ^ 2 * (a * (σ * triple X Y Z)) := by
        positivity
    _ = _ := by linear_combination -σ * h3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- The closed curve `c` is an *arc doubled by a half turn*: for `0 < t < π` it runs in the page of
angle `π`, radially near its two ends on the binding, and at the time `2 π - t` it is at the image
of its place at the time `t` under the turn of the pages by `ε π`. -/
structure IsDoubledArc (θ : M → ℂ) (T : Knot.Tube L) (H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (ε : ℝ)
    (c : ℝ → M) : Prop where
  /-- The curve is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c
  /-- It is closed. -/
  periodic : Periodic c (2 * π)
  /-- It is immersed. -/
  mfderiv_ne_zero : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t (1 : ℝ) ≠ 0
  /-- Its first half runs in the page. -/
  mem_page : ∀ t ∈ Ioo 0 π, c t ∉ ⋃ i, range (L i) ∧ θ (c t) = -1
  /-- Its second half is the moved first one. -/
  apply_sub : ∀ t ∈ Icc 0 π, c (2 * π - t) = H (ε * π) (c t)
  /-- It is radial near its start. -/
  start : ∃ (j : Fin n) (t₀ k : ℝ), k ≠ 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), c t = T j (t₀, ((k * t : ℝ) : ℂ))
  /-- It is radial near its end. -/
  finish : ∃ (j : Fin n) (t₀ k : ℝ), k ≠ 0 ∧
    ∀ᶠ t in 𝓝 π, c t = T j (t₀, ((k * (t - π) : ℝ) : ℂ))

/-! ### Velocities in a frame -/

/-- The velocity of a curve read in a frame. -/
def frameVel (E : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ) (f : ℝ → M) (t : ℝ) : ℝ × ℂ :=
  E (f t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f t (1 : ℝ))

variable {E : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}

/-- Curves that agree near a time have one velocity. -/
theorem frameVel_congr {f g : ℝ → M} {t : ℝ} (h : f =ᶠ[𝓝 t] g) :
    frameVel E f t = frameVel E g t := by
  have key : ∀ q, q = g t → ∀ X : EuclideanSpace ℝ (Fin 3), E q X = E (g t) X := by
    rintro q rfl X
    rfl
  rw [frameVel, h.mfderiv_eq]
  exact key _ h.self_of_nhds _

/-- The velocity of a curve run backwards. -/
theorem frameVel_comp_sub {f : ℝ → M} {a t : ℝ} (hf : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) f (a - t)) :
    frameVel E (fun t => f (a - t)) t = -frameVel E f (a - t) := by
  have h := mfderiv_comp_apply (g := f) (f := fun t : ℝ => a - t) t hf
    (differentiableAt_id.const_sub a).mdifferentiableAt (1 : ℝ)
  rw [mfderiv_eq_fderiv (f := fun t : ℝ => a - t), fderiv_const_sub, fderiv_fun_id] at h
  show E (f (a - t)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (f ∘ fun t => a - t) t (1 : ℝ)) = _
  rw [h]
  exact (congrArg (E (f (a - t))) (map_neg (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f (a - t)) (1 : ℝ))).trans
    (map_neg _ _)

/-- The velocity of a closed curve is periodic. -/
theorem periodic_frameVel {f : ℝ → M} {a : ℝ} (hf : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 3) f)
    (hp : Periodic f a) : Periodic (frameVel E f) a := fun t => by
  have h := mfderiv_comp_apply (g := f) (f := fun t : ℝ => t + a) t (hf (t + a))
    (differentiableAt_id.add_const a).mdifferentiableAt (1 : ℝ)
  rw [mfderiv_eq_fderiv (f := fun t : ℝ => t + a), fderiv_add_const, fderiv_fun_id] at h
  have h' : frameVel E (fun t => f (t + a)) t = frameVel E f (t + a) :=
    congrArg (E (f (t + a))) h
  rw [← h', funext hp]

/-- The velocity of a smooth curve in a continuous frame is continuous, also for the curves of a
smooth family. -/
theorem continuous_frameVel [IsManifold (𝓡 3) ∞ M]
    (hE : Continuous fun v : TangentBundle (𝓡 3) M => E v.1 v.2) {G : ℝ × ℝ → M}
    (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ G) :
    Continuous fun p : ℝ × ℝ => frameVel E (fun t => G (t, p.2)) p.1 := by
  have hvec : Continuous fun p : ℝ × ℝ =>
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm (p, ((1, 0) : ℝ × ℝ)) :
        TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  refine (hE.comp ((hG.continuous_tangentMap (by simp)).comp hvec)).congr fun p => ?_
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => (t, p.2)) p.1
      ((ContinuousLinearMap.id ℝ ℝ).prod 0) :=
    ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)).hasMFDerivAt
  have h2 := (((hG p).mdifferentiableAt (by simp)).hasMFDerivAt.comp p.1 h1).mfderiv
  show E (G p) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) G p (1, 0)) =
    E (G p) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (G ∘ fun t => (t, p.2)) p.1 (1 : ℝ))
  rw [h2]
  rfl

/-- The differential of a tube at a point of the core, read in a frame. -/
def tubeFrame (E : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ) (T : Knot.Tube L) (i : Fin n)
    (t : ℝ) : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ :=
  (E (T i (t, 0))).comp
    (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) ((t, 0) : ℝ × ℂ)).toLinearMap

/-- The velocity of a radial curve at the core. -/
theorem frameVel_radial (T : Knot.Tube L) (i : Fin n) (t a : ℝ) (z : ℂ) :
    frameVel E (fun x => T i (t, ((x - a : ℝ) : ℂ) * z)) a = tubeFrame E T i t (0, z) := by
  have h1 : HasDerivAt (fun x : ℝ => ((x - a : ℝ) : ℂ) * z) z a := by
    simpa using ((hasDerivAt_id a).sub_const a).ofReal_comp.mul_const z
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (fun x : ℝ => (t, ((x - a : ℝ) : ℂ) * z)) a
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.toSpanSingleton ℝ z)) :=
    (hasMFDerivAt_const t a).prodMk h1.hasFDerivAt.hasMFDerivAt
  have h3 := (((T.contMDiff i).mdifferentiableAt (by simp)).hasMFDerivAt.comp a h2).mfderiv
  have key : ∀ p : ℝ × ℂ, p = (t, 0) → ∀ v : ℝ × ℂ,
      E (T i p) (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p v) = tubeFrame E T i t v := by
    rintro _ rfl v
    rfl
  show E (T i (t, ((a - a : ℝ) : ℂ) * z)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
    (T i ∘ fun x : ℝ => (t, ((x - a : ℝ) : ℂ) * z)) a (1 : ℝ)) = _
  rw [h3]
  refine Eq.trans ?_ (key (t, ((a - a : ℝ) : ℂ) * z) (by simp) (0, z))
  refine congrArg (fun v => E (T i (t, ((a - a : ℝ) : ℂ) * z)) (mfderiv
    (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (t, ((a - a : ℝ) : ℂ) * z) v)) ?_
  exact Prod.ext rfl (one_smul ℝ z)

/-- A radial end of a curve turned about the core. -/
theorem frameVel_turned {T : Knot.Tube L} {H : ℝ → M → M}
    (htube : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → ∀ u : ℝ,
      H u (T i p) = T i (p.1, (Circle.exp u : ℂ) * p.2)) {c : ℝ → M} {a t k : ℝ} {i : Fin n}
    (h : ∀ᶠ x in 𝓝 a, c x = T i (t, ((k * (x - a) : ℝ) : ℂ))) (u : ℝ) :
    frameVel E (fun x => H u (c x)) a = tubeFrame E T i t (0, (Circle.exp u : ℂ) * k) := by
  rw [← frameVel_radial T i t a]
  refine frameVel_congr ?_
  have hk : Tendsto (fun x : ℝ => ‖((k * (x - a) : ℝ) : ℂ)‖) (𝓝 a) (𝓝 0) := by
    have h' : Continuous fun x : ℝ => ‖((k * (x - a) : ℝ) : ℂ)‖ := by fun_prop
    simpa using h'.tendsto a
  filter_upwards [h, hk.eventually_lt_const one_pos] with x h1 h2
  rw [h1, htube _ _ h2.le]
  congr 2
  push_cast
  ring

variable {θ : M → ℂ} {T : Knot.Tube L} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {ε : ℝ} {c : ℝ → M}

namespace IsDoubledArc

variable (hc : IsDoubledArc θ T H ε c)
include hc

/-- The second half is the moved first one also beyond the ends. -/
theorem eventually_apply_sub (hε : ε = 1 ∨ ε = -1)
    (htube : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → ∀ u : ℝ,
      H u (T i p) = T i (p.1, (Circle.exp u : ℂ) * p.2)) {t : ℝ} (ht : t ∈ Icc 0 π) :
    ∀ᶠ t' in 𝓝 t, H (ε * π) (c t') = c (2 * π - t') := by
  have he : (Circle.exp (ε * π) : ℂ) = -1 := by rcases hε with rfl | rfl <;> simp [Circle.coe_exp]
  have hsmall : ∀ k a : ℝ, ∀ᶠ t' in 𝓝 a, ‖((k * (t' - a) : ℝ) : ℂ)‖ ≤ 1 := fun k a => by
    have h : Tendsto (fun t' : ℝ => ‖((k * (t' - a) : ℝ) : ℂ)‖) (𝓝 a) (𝓝 0) := by
      have h' : Continuous fun t' : ℝ => ‖((k * (t' - a) : ℝ) : ℂ)‖ := by fun_prop
      simpa using h'.tendsto a
    exact (h.eventually_lt_const one_pos).mono fun _ h => h.le
  rcases ht.1.eq_or_lt with rfl | h0
  · obtain ⟨j, t₀, k, -, hk⟩ := hc.start
    have hk' : ∀ᶠ t' in 𝓝 (0 : ℝ), c (-t') = T j (t₀, ((k * -t' : ℝ) : ℂ)) :=
      (by simpa using (continuous_neg (G := ℝ)).tendsto 0 :
        Tendsto Neg.neg (𝓝 (0 : ℝ)) (𝓝 0)).eventually hk
    filter_upwards [hk, hk', hsmall k 0] with t' h1 h2 h3
    rw [sub_zero] at h3
    rw [h1, htube _ _ h3, he, sub_eq_neg_add, hc.periodic, h2]
    simp
  rcases ht.2.eq_or_lt with rfl | h1
  · obtain ⟨j, t₀, k, -, hk⟩ := hc.finish
    have hk' : ∀ᶠ t' in 𝓝 π, c (2 * π - t') = T j (t₀, ((k * (2 * π - t' - π) : ℝ) : ℂ)) :=
      (show Tendsto (fun t' : ℝ => 2 * π - t') (𝓝 π) (𝓝 π) by
        have h : Continuous fun t' : ℝ => 2 * π - t' := by fun_prop
        convert h.tendsto π using 2
        ring).eventually hk
    filter_upwards [hk, hk', hsmall k π] with t' h1 h2 h3
    rw [h1, htube _ _ h3, he, h2]
    congr 2
    push_cast
    ring
  · filter_upwards [Ioo_mem_nhds h0 h1] with t' ht'
    exact (hc.apply_sub t' (Ioo_subset_Icc_self ht')).symm

/-- Inside the page the velocity of the moved arc is not a multiple of a field across the pages. -/
theorem frameVel_ne_smul (hturn : IsContactDiagram.IsPageTurn L θ fun t => (H t).toHomeomorph)
    (hθ : ∀ x ∉ ⋃ i, range (L i), MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) θ x)
    (hEi : ∀ q, Injective (E q)) {u : ∀ q : M, TangentSpace (𝓡 3) q}
    (hu : ∀ x ∉ ⋃ i, range (L i), mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ x (u x) ≠ 0) {t : ℝ}
    (ht : t ∈ Ioo 0 π) (a r : ℝ) :
    frameVel E (fun t => H a (c t)) t ≠ r • E (H a (c t)) (u (H a (c t))) := by
  intro e
  obtain ⟨-, -, hfix, hang⟩ := hturn
  have hq : H a (c t) ∉ ⋃ i, range (L i) := fun h => (hc.mem_page t ht).1 <| by
    rwa [(H a).injective ((hfix a _ h).trans rfl)] at h
  have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c t := hc.contMDiff.mdifferentiableAt (by simp)
  have hHd : MDifferentiableAt (𝓡 3) (𝓡 3) (H a) (c t) :=
    (H a).contMDiff.mdifferentiableAt (by simp)
  set X : TangentSpace (𝓡 3) (H a (c t)) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => H a (c t)) t (1 : ℝ) with hX
  have hXu : X = r • u (H a (c t)) := hEi _ (by rw [map_smul]; exact e)
  have hθX : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ (H a (c t)) X = 0 := by
    have h := mfderiv_comp_apply (g := θ) (f := fun t => H a (c t)) t (hθ _ hq) (hHd.comp t hcd)
      (1 : ℝ)
    have hev : (θ ∘ fun t => H a (c t)) =ᶠ[𝓝 t] fun _ => (Circle.exp a : ℂ) * (-1) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t' ht'
      exact (hang _ _ (hc.mem_page t' ht').1).trans (by rw [(hc.mem_page t' ht').2])
    rw [hev.mfderiv_eq, mfderiv_const] at h
    exact h.symm
  have hr : r = 0 := by
    rw [hXu, map_smul] at hθX
    exact (smul_eq_zero.1 hθX).resolve_right (hu _ hq)
  have hX0 : mfderiv (𝓡 3) (𝓡 3) (H a) (c t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t (1 : ℝ)) = 0 :=
    (mfderiv_comp_apply (g := H a) (f := c) t hHd hcd (1 : ℝ)).symm.trans
      (hXu.trans (by rw [hr, zero_smul]))
  exact hc.mfderiv_ne_zero t (((H a).mfderivToContinuousLinearEquiv (by simp)
    (c t)).injective (hX0.trans (map_zero _).symm))

/-- **The turns of a field across the pages.** -/
theorem winds_zero [IsManifold (𝓡 3) ∞ M] (hε : ε = 1 ∨ ε = -1)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => H p.1 p.2)
    (hturn : IsContactDiagram.IsPageTurn L θ fun t => (H t).toHomeomorph)
    (htube : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → ∀ u : ℝ,
      H u (T i p) = T i (p.1, (Circle.exp u : ℂ) * p.2))
    (hθ : ∀ x ∉ ⋃ i, range (L i), MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) θ x)
    (hE : Continuous fun v : TangentBundle (𝓡 3) M => E v.1 v.2) (hEi : ∀ q, Injective (E q))
    {u : ∀ q : M, TangentSpace (𝓡 3) q}
    (hu : ∀ x ∉ ⋃ i, range (L i), mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ x (u x) ≠ 0)
    (huB : ∀ i t, ∃ a : ℝ, 0 < a ∧ E (T i (t, 0)) (u (T i (t, 0))) = a • tubeFrame E T i t (1, 0))
    {σ : ℝ} (hσ1 : σ = 1 ∨ σ = -1)
    (hσ : ∀ i t, T i (t, 0) = c 0 ∨ T i (t, 0) = c π → 0 < σ * triple (tubeFrame E T i t (1, 0))
      (tubeFrame E T i t (0, 1)) (tubeFrame E T i t (0, Complex.I)))
    {S : Set M} {s : M → ℂ × ℂ} (hs : ContinuousOn s S)
    (hsu : ∀ q ∈ S, IsSpinor (E q (u q)) (s q) ∧ s q ≠ 0)
    (hS : ∀ t ∈ Icc 0 π, ∀ τ ∈ Icc 0 π, H (ε * τ) (c t) ∈ S) :
    Winds (fun t => normal (s (c t)) (frameVel E c t)) 0 := by
  have h00 : (0 : ℝ) ∈ Icc 0 π := left_mem_Icc.2 Real.pi_pos.le
  have h1π : π ∈ Icc 0 π := right_mem_Icc.2 Real.pi_pos.le
  obtain ⟨-, hH0, hfix, -⟩ := id hturn
  replace hH0 : ∀ q, H 0 q = q := hH0
  set B := ⋃ i, range (L i) with hB
  have hoff : ∀ t, ∀ q ∉ B, H t q ∉ B := fun t q hq h => hq <| by
    rwa [(H t).injective ((hfix t _ h).trans rfl)] at h
  obtain ⟨j₀, t₀, k₀, hk₀, hst⟩ := hc.start
  obtain ⟨j₁, t₁, k₁, hk₁, hfi⟩ := hc.finish
  have hB0 : ∀ i t, T i (t, 0) ∈ B := fun i t => mem_iUnion.2 ⟨i, t, (T.core i t).symm⟩
  have hc0 : c 0 = T j₀ (t₀, 0) := by simpa using hst.self_of_nhds
  have hcπ : c π = T j₁ (t₁, 0) := by simpa using hfi.self_of_nhds
  -- the swept disc
  set G : ℝ × ℝ → M := fun p => H (ε * p.2) (c p.1) with hGdef
  have hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ G :=
    hH.comp (((contDiff_const.mul contDiff_snd).contMDiff).prodMk
      (hc.contMDiff.comp contDiff_fst.contMDiff))
  set V : ℝ × ℝ → ℝ × ℂ := fun p => frameVel E (fun t => G (t, p.2)) p.1 with hVdef
  have hV : Continuous V := continuous_frameVel hE hG
  have hG0 : ∀ τ, G (0, τ) = T j₀ (t₀, 0) := fun τ => by
    show H (ε * τ) (c 0) = _
    rw [hc0]
    exact hfix _ _ (hB0 _ _)
  have hGπ : ∀ τ, G (π, τ) = T j₁ (t₁, 0) := fun τ => by
    show H (ε * τ) (c π) = _
    rw [hcπ]
    exact hfix _ _ (hB0 _ _)
  have hV0 : ∀ τ, V (0, τ) = tubeFrame E T j₀ t₀ (0, (Circle.exp (ε * τ) : ℂ) * k₀) := fun τ =>
    frameVel_turned (H := fun t x => H t x) htube (by simpa using hst) _
  have hVπ : ∀ τ, V (π, τ) = tubeFrame E T j₁ t₁ (0, (Circle.exp (ε * τ) : ℂ) * k₁) := fun τ =>
    frameVel_turned (H := fun t x => H t x) htube hfi _
  have hfr : ∀ i t, Injective (tubeFrame E T i t) := fun i t =>
    (hEi _).comp (T.mfderiv_injective i _)
  -- nowhere a multiple of the field
  have hedge : ∀ i t k, k ≠ 0 → ∀ τ, ∀ r : ℝ, tubeFrame E T i t (0, (Circle.exp (ε * τ) : ℂ) * k) ≠
      r • E (T i (t, 0)) (u (T i (t, 0))) := fun i t k hk τ r e => by
    obtain ⟨a, -, ha⟩ := huB i t
    rw [ha, ← map_smul, ← map_smul] at e
    have h : (Circle.exp (ε * τ) : ℂ) * k = 0 := (congrArg Prod.snd (hfr i t e)).trans (by simp)
    exact mul_ne_zero (Circle.coe_ne_zero _) hk h
  have hu0 : ∀ q, E q (u q) ≠ 0 := fun q e => by
    have h0 : u q = 0 := hEi q (e.trans (map_zero _).symm)
    by_cases hq : q ∈ B
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
      rw [← T.core] at e
      obtain ⟨a, ha0, ha⟩ := huB i t
      rw [ha, ← map_smul] at e
      exact ha0.ne' (by simpa using congrArg Prod.fst (hfr i t (e.trans (map_zero _).symm)))
    · exact hu q hq (by rw [h0, map_zero])
  have hN0 : ∀ p ∈ Icc 0 π ×ˢ Icc 0 π, normal (s (G p)) (V p) ≠ 0 := by
    rintro ⟨t, τ⟩ ⟨ht, hτ⟩
    obtain ⟨h1, h2⟩ := hsu _ (hS t ht τ hτ)
    refine normal_ne_zero (hu0 _) h1 h2 fun r e => ?_
    rcases ht.1.eq_or_lt with rfl | h0
    · exact hedge _ _ _ (Complex.ofReal_ne_zero.2 hk₀) τ r
        ((hV0 τ).symm.trans (e.trans (congrArg (fun q => r • E q (u q)) (hG0 τ))))
    rcases ht.2.eq_or_lt with rfl | h1
    · exact hedge _ _ _ (Complex.ofReal_ne_zero.2 hk₁) τ r
        ((hVπ τ).symm.trans (e.trans (congrArg (fun q => r • E q (u q)) (hGπ τ))))
    exact hc.frameVel_ne_smul hturn hθ hEi hu ⟨h0, h1⟩ _ r e
  have hGS : MapsTo G (Icc 0 π ×ˢ Icc 0 π) S := fun p hp => hS _ hp.1 _ hp.2
  have hNc : ContinuousOn (fun p => normal (s (G p)) (V p)) (Icc 0 π ×ˢ Icc 0 π) :=
    continuous_normal.comp_continuousOn (f := fun p => (s (G p), V p))
      ((hs.comp hG.continuous.continuousOn hGS).prodMk hV.continuousOn)
  have hcS : ∀ t, c t ∈ S := fun t => by
    obtain ⟨t', ht', e⟩ := hc.periodic.exists_mem_Ico₀ Real.two_pi_pos t
    rw [e]
    rcases le_total t' π with h | h
    · simpa [hH0] using hS t' ⟨ht'.1, h⟩ 0 h00
    · have h' : 2 * π - t' ∈ Icc 0 π := ⟨sub_nonneg.2 ht'.2.le, sub_le_iff_le_add.2
        ((two_mul _).trans_le (add_le_add le_rfl h))⟩
      have := hS _ h' π h1π
      rwa [← hc.apply_sub _ h', sub_sub_cancel] at this
  have hfV : ∀ t, V (t, 0) = frameVel E c t := fun t => by
    simp only [hVdef, hGdef, mul_zero, hH0]
  have hfc : Continuous (frameVel E c) :=
    (hV.comp (f := fun t : ℝ => (t, (0 : ℝ))) (by fun_prop)).congr hfV
  have hfp : Periodic (frameVel E c) (2 * π) :=
    periodic_frameVel (hc.contMDiff.mdifferentiable (by simp)) hc.periodic
  -- the ends
  let nm : ℂ × ℂ → ℝ × ℂ →ₗ[ℝ] ℂ := fun s => (LinearMap.snd ℝ ℝ ℂ).comp
    (EulerVect.spinorRotation (conj s.1, -s.2)).toLinearMap
  let R : Fin n → ℝ → ℂ →ₗ[ℝ] ℂ := fun i t =>
    ((nm (s (T i (t, 0)))).comp (tubeFrame E T i t)).comp (LinearMap.inr ℝ ℝ ℂ)
  have hRe : ∀ i t z, R i t z = normal (s (T i (t, 0))) (tubeFrame E T i t (0, z)) :=
    fun _ _ _ => rfl
  have hR : ∀ i t, T i (t, 0) ∈ S → (T i (t, 0) = c 0 ∨ T i (t, 0) = c π) →
      0 < σ * (conj (R i t 1) * R i t Complex.I).im := fun i t hq he => by
    obtain ⟨a, ha0, ha⟩ := huB i t
    rw [hRe, hRe]
    exact im_conj_normal_pos (hsu _ hq).1 (hsu _ hq).2 ha0 ha (hσ i t he)
  have hN₀ : ∀ τ ∈ Icc 0 π, normal (s (G (0, τ))) (V (0, τ)) =
      R j₀ t₀ (Circle.exp (ε * τ) * k₀) := fun τ _ => by rw [hRe, hV0, hG0]
  have hN₁ : ∀ τ ∈ Icc 0 π, normal (s (G (π, τ))) (V (π, τ)) =
      R j₁ t₁ (Circle.exp (ε * τ) * k₁) := fun τ _ => by rw [hRe, hVπ, hGπ]
  have hR₀ := hR j₀ t₀ (by rw [← hc0]; exact hcS 0) (Or.inl hc0.symm)
  have hR₁ := hR j₁ t₁ (by rw [← hcπ]; exact hcS π) (Or.inr hcπ.symm)
  have hgc : Continuous fun t => normal (s (c t)) (frameVel E c t) :=
    continuous_normal.comp (f := fun t => (s (c t), frameVel E c t))
      ((hs.comp_continuous hc.contMDiff.continuous hcS).prodMk hfc)
  refine winds_zero_of_halfTurns hNc hN0 hσ1 hR₀ hR₁ hε (Complex.ofReal_ne_zero.2 hk₀)
    (Complex.ofReal_ne_zero.2 hk₁) hN₀ hN₁ hgc
    (fun t => by simp only [hc.periodic t, hfp t]) (fun t ht => ?_) fun t ht => ?_
  · have e' : G (t, 0) = c t := by simp only [hGdef, mul_zero, hH0]
    rw [hfV, e']
  · have hev := hc.eventually_apply_sub hε htube ht
    have e : V (t, π) = -frameVel E c (2 * π - t) :=
      (frameVel_congr hev).trans (frameVel_comp_sub (hc.contMDiff.mdifferentiableAt (by simp)))
    have e' : G (t, π) = c (2 * π - t) := hev.self_of_nhds
    rw [e, e', ← neg_one_smul ℝ (frameVel E c (2 * π - t)), normal_smul]
    push_cast
    ring

end IsDoubledArc

end FurtherProofs.ContactClass
