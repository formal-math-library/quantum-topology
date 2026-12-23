/-
Functions and connections which are supported in a strip of a covering.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.LocalGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.FrameMap

/-!
# Coverings with a strip

The product of the plane and a manifold `C` covers a manifold `M`, and the translation of the plane
by `i` together with an element `a` of a group which acts on `C` does not change the image.  A strip
of width one covers `M` once.  So a function on the product which does not change either gives a
function on `M`, and it need only be given where the norm of the imaginary part is less than three
quarters.  This is so if it vanishes where this norm is more than one quarter.

## Main definitions

* `FurtherProofs.PropertyP.IsStripCover`: the coverings.
* `FurtherProofs.PropertyP.IsStripCover.descend`: the function on `M`.

## Main results

* `FurtherProofs.PropertyP.IsStripCover.contMDiff_descend`: it is smooth.
* `FurtherProofs.PropertyP.IsStripCover.curvature_descend`: the curvature of a connection.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold
open Complex (im)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {C : Type*} [TopologicalSpace C] [ChartedSpace H' C]
  {G : Type*} [Group G] [MulAction G M] [MulAction G C] {τ : M → ℝ}
  {e : Fin 4 → (x : M) → TangentSpace I x}
  {e' : Fin 4 → (z : ℂ × C) → TangentSpace (𝓘(ℝ, ℂ).prod J) z} {P : ℂ × C → M}

/-- The map `P` of the product of the plane and the manifold `C` is a covering which carries the
frame `e'` to the frame `e` and the real part to the time, and a strip of width one covers `M`.  The
element `a` of the group belongs to the translation by `i`. -/
structure IsStripCover (a : G) (e' : Fin 4 → (z : ℂ × C) → TangentSpace (𝓘(ℝ, ℂ).prod J) z)
    (e : Fin 4 → (x : M) → TangentSpace I x) (τ : M → ℝ) (P : ℂ × C → M) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod J) I ∞ P
  mfderiv_eq (z : ℂ × C) (i : Fin 4) : mfderiv (𝓘(ℝ, ℂ).prod J) I P z (e' i z) = e i (P z)
  height (z : ℂ × C) : τ (P z) = z.1.re
  smul (g : G) (w : ℂ) (p : C) : P (w, g • p) = g • P (w, p)
  add_I (w : ℂ) (p : C) : P (w + Complex.I, a • p) = P (w, p)
  exists_eq (x : M) : ∃ z, |im z.1| ≤ 1 / 2 ∧ P z = x
  eq_of_lt {z z' : ℂ × C} : P z = P z' → |im z.1 - im z'.1| < 1 → z = z'

/-- The function does not change under the translation by `i` and the element `a` of the group,
where the norms of the imaginary parts are less than three quarters. -/
def IsStripFun (a : G) {V : Type*} (F : ℂ × C → V) : Prop :=
  ∀ w p, -3 / 4 < im w → im w < -1 / 4 → F (w + Complex.I, a • p) = F (w, p)

omit [TopologicalSpace C] in
/-- Functions which vanish outside a strip. -/
theorem isStripFun_of_eq_zero {a : G} {V : Type*} [Zero V] {F : ℂ × C → V}
    (hF : ∀ z, 1 / 4 < |im z.1| → F z = 0) : IsStripFun a F := fun w p h1 h2 => by
  rw [hF, hF]
  · exact lt_abs.2 (Or.inr (by dsimp only; linarith))
  · exact lt_abs.2 (Or.inl (by
      rw [Complex.add_im, Complex.I_im]
      linarith))

omit [TopologicalSpace C] in
theorem eq_add_intCast_mul_I {a : G} {V : Type*} {F : ℂ × C → V}
    (hF : ∀ w p, F (w + Complex.I, a • p) = F (w, p)) (k : ℤ) (w : ℂ) (p : C) :
    F (w + k * Complex.I, a ^ k • p) = F (w, p) := by
  have h1 : ∀ k : ℤ, F (w + (k + 1 : ℤ) * Complex.I, a ^ (k + 1) • p) =
      F (w + k * Complex.I, a ^ k • p) := fun k => by
    rw [← hF (w + k * Complex.I), smul_smul, ← zpow_one_add, add_comm 1 k]
    congr 2
    push_cast
    ring
  induction k with
  | zero => simp
  | succ k ih => rw [h1, ih]
  | pred k ih => rw [← h1, sub_add_cancel, ih]

namespace IsStripCover

variable {a : G} (h : IsStripCover a e' e τ P) {V : Type*}

/-- The function on `M` given by a function on the product. -/
def descend (F : ℂ × C → V) (x : M) : V := F (h.exists_eq x).choose

theorem descend_apply {F : ℂ × C → V} (hF : IsStripFun a F) {z : ℂ × C} (hz : |im z.1| < 3 / 4) :
    h.descend F (P z) = F z := by
  have h0 : ∀ z z' : ℂ × C, |im z.1| < 3 / 4 → |im z'.1| < 3 / 4 → P z = P z' →
      im z.1 + 1 ≤ im z'.1 → F z' = F z := fun z z' hz hz' h1 h2 => by
    rw [abs_lt] at hz hz'
    have h3 : (z.1 + Complex.I, a • z.2) = z' := h.eq_of_lt ((h.add_I _ _).trans h1) (by
      rw [abs_lt, Complex.add_im, Complex.I_im]
      constructor <;> linarith)
    rw [← h3]
    exact hF _ _ (by linarith) (by linarith)
  obtain ⟨h1, h2⟩ := (h.exists_eq (P z)).choose_spec
  rw [descend]
  set z' := (h.exists_eq (P z)).choose
  have h3 : |im z'.1| < 3 / 4 := by linarith
  by_cases h4 : |im z'.1 - im z.1| < 1
  · rw [h.eq_of_lt h2 h4]
  · rw [not_lt, le_abs] at h4
    rcases h4 with h4 | h4
    · exact h0 z z' hz h3 h2.symm (by linarith)
    · exact (h0 z' z h3 hz h2 (by linarith)).symm

theorem eventually_descend {F : ℂ × C → V} (hF : IsStripFun a F) {z : ℂ × C}
    (hz : |im z.1| < 3 / 4) : (fun z => h.descend F (P z)) =ᶠ[𝓝 z] F := by
  filter_upwards [(continuous_abs.comp (Complex.continuous_im.comp
    continuous_fst)).continuousAt.eventually_lt continuousAt_const hz] with z hz
  exact h.descend_apply hF hz

/-- The function on `M`, if the function on the product does not change at all. -/
theorem descend_apply_of_forall {F : ℂ × C → V} (hF : ∀ w p, F (w + Complex.I, a • p) = F (w, p))
    (z : ℂ × C) : h.descend F (P z) = F z := by
  have h1 := (h.exists_eq (P z)).choose_spec.2
  rw [descend]
  set z' := (h.exists_eq (P z)).choose
  have h2 := eq_add_intCast_mul_I h.add_I ⌊im z'.1 - im z.1⌋ z.1 z.2
  rw [← h.eq_of_lt (h2.trans h1.symm) ?_, eq_add_intCast_mul_I hF]
  have h3 := Int.floor_le (im z'.1 - im z.1)
  have h4 := Int.lt_floor_add_one (im z'.1 - im z.1)
  rw [Complex.add_im, Complex.mul_I_im, Complex.intCast_re, abs_lt]
  constructor <;> linarith

include h in
theorem exists_eq_lt (x : M) : ∃ z, |im z.1| < 3 / 4 ∧ P z = x := by
  obtain ⟨z, hz, hx⟩ := h.exists_eq x
  exact ⟨z, by linarith, hx⟩

/-- Smooth functions give smooth functions. -/
theorem contMDiff_descend [NormedAddCommGroup V] [NormedSpace ℝ V] {F : ℂ × C → V}
    (hF : ContMDiff (𝓘(ℝ, ℂ).prod J) 𝓘(ℝ, V) ∞ F) (hF0 : IsStripFun a F) :
    ContMDiff I 𝓘(ℝ, V) ∞ (h.descend F) := fun x => by
  obtain ⟨z, hz, rfl⟩ := h.exists_eq_lt x
  exact contMDiffAt_of_comp_isLocalDiffeomorphAt (h.isLocalDiffeomorph z)
    ((hF z).congr_of_eventuallyEq (h.eventually_descend hF0 hz))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I ∞ M] [IsManifold J ∞ C]
  (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn (𝓘(ℝ, ℂ).prod J) (ℂ × E') ∞ e' univ)

/-- **The curvature** of a connection. -/
theorem curvature_descend {A : Fin 4 → ℂ × C → ℍ[ℝ]}
    (hA : ∀ i, ContMDiff (𝓘(ℝ, ℂ).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hA0 : ∀ i, IsStripFun a (A i))
    (i j : Fin 4) {z : ℂ × C} (hz : |im z.1| < 3 / 4) :
    curvature he (fun i => h.descend (A i)) i j (P z) = curvature he' A i j z := by
  rw [← curvature_eq_of_mfderiv he he' h.isLocalDiffeomorph.contMDiff h.mfderiv_eq fun i =>
    (h.contMDiff_descend (hA i) (hA0 i) _).mdifferentiableAt (by simp)]
  exact curvature_congr _ (fun i => h.eventually_descend (hA0 i) hz) i j

end IsStripCover

end FurtherProofs.PropertyP
