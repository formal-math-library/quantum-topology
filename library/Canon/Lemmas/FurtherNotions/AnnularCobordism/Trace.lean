/-
Isotopic curves are isomorphic in the Bar-Natan category.
-/
import Canon.Lemmas.Manifold.SupportedFamilyFibre
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Category

/-!
# Traces of isotopies

An isotopy of the open set `M` carries a curve along; the surface that it sweeps out, one curve at
each level, is an isomorphism in the Bar-Natan category.  Its inverse is the surface swept out
backwards: the two together are isotopic to the cylinder.

## Main definitions

* `FurtherNotions.AnnularCobordism.DottedSurface.trace`: the surface swept out.

## Main results

* `FurtherNotions.AnnularCobordism.exists_trace`: isotopic curves are isomorphic.
-/

open Set TopologicalSpace Function CategoryTheory Manifold
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

variable {M : Opens ℂ} {C D E : Curve M} {k : Type*} [CommRing k]

/-- The surface whose slice at the level `t` is the preimage of the curve `B` under the stage
`a t` of a supported family. -/
def DottedSurface.trace (B : Curve M) {Θ : ℝ → ℂ → ℂ} (hΘ : IsSupportedFamily M Θ) {a : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a)
    (h : ∃ ε : ℝ, 0 < ε ∧ ∀ (z : ℂ) (t : ℝ),
      (t < ε → (Θ (a t) z ∈ B.carrier ↔ z ∈ C.carrier)) ∧
        (1 - ε < t → (Θ (a t) z ∈ B.carrier ↔ z ∈ D.carrier))) : DottedSurface C D where
  carrier := {q | Θ (a q.2) q.1 ∈ B.carrier}
  dots := ∅
  isClosed := B.isCompact.isClosed.preimage
    (hΘ.1.continuous.comp ((ha.continuous.comp continuous_snd).prodMk continuous_fst))
  isSurfaceAt p hp := by
    obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
    have hsm : ∀ {F : ℝ → ℂ → ℂ}, IsSupportedFamily M F →
        ContDiff ℝ ∞ fun q : ℂ × ℝ => (F (a q.2) q.1, q.2) := fun hF =>
      (hF.1.comp ((ha.comp contDiff_snd).prodMk contDiff_fst)).prodMk contDiff_snd
    have h1 : (fderiv ℝ (fun q : ℂ × ℝ => (Θ (a q.2) q.1, q.2)) p).comp
        (fderiv ℝ (fun q : ℂ × ℝ => (Θ' (a q.2) q.1, q.2)) (Θ (a p.2) p.1, p.2)) =
          ContinuousLinearMap.id ℝ (ℂ × ℝ) := by
      have h2 := fderiv_comp (g := fun q : ℂ × ℝ => (Θ (a q.2) q.1, q.2))
        (f := fun q : ℂ × ℝ => (Θ' (a q.2) q.1, q.2)) (Θ (a p.2) p.1, p.2)
        ((hsm hΘ).differentiable (by simp) _) ((hsm hΘ').differentiable (by simp) _)
      rw [show (fun q : ℂ × ℝ => (Θ (a q.2) q.1, q.2)) ∘ (fun q => (Θ' (a q.2) q.1, q.2)) = id from
        funext fun q => Prod.ext (hinv _ _).2 rfl, fderiv_id] at h2
      rw [h2]
      simp only [(hinv _ _).1]
    have h2 := (isSurfaceAt_prod_univ (p := (Θ (a p.2) p.1, p.2)) (B.isCurveAt _ hp)).preimage
      (φ := fun q : ℂ × ℝ => (Θ (a q.2) q.1, q.2)) isOpen_univ (mem_univ p) (hsm hΘ).contDiffOn
      fun v => ⟨_, DFunLike.congr_fun h1 v⟩
    exact h2.congr isOpen_univ (mem_univ p) fun q _ => by simp
  exists_isCompact := by
    obtain ⟨-, -, -, K, hK, hKM, hid⟩ := hΘ
    refine ⟨K ∪ B.carrier, hK.union B.isCompact, union_subset hKM B.subset,
      fun q hq => ⟨?_, mem_univ _⟩⟩
    by_cases hqK : q.1 ∈ K
    · exact Or.inl hqK
    · exact Or.inr (by simpa [hid _ _ hqK] using hq)
  exists_collar := h
  finite_dots := finite_empty
  dots_subset := empty_subset _

/-- A surface swept out by a curve that moves and comes back is isotopic to the cylinder. -/
theorem relation_of_trace {Θ : ℝ → ℂ → ℂ} (hΘ : IsSupportedFamily M Θ) {a : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) {L : Set ℝ} (hL : IsCompact L) (hL1 : L ⊆ Ioo 0 1)
    (ha0 : ∀ t ∉ L, a t = 0) {W : DottedSurface C C}
    (hW : ∀ z t, (z, t) ∈ W.carrier ↔ Θ (a t) z ∈ C.carrier) (hP : W.dots = ∅) :
    Relation k (.single W 1 - .single (DottedSurface.cylinder C) 1) := by
  have hΞ := hΘ.fibre_fst ha hL hL1 ha0
  refine .isotopy W (DottedSurface.cylinder C) _ hΞ ?_ (by simp [hP, DottedSurface.cylinder])
  ext q
  obtain ⟨p, rfl⟩ := (hΞ.bijective 1).2 q
  rw [(hΞ.bijective 1).1.mem_set_image]
  simpa [DottedSurface.cylinder] using hW p.1 p.2

/-- The family backwards in time, from its stage at time `1`. -/
theorem isSupportedFamily_reverse {O : Set ℂ} {Θ Θ' : ℝ → ℂ → ℂ} (hΘ : IsSupportedFamily O Θ)
    (hΘ' : IsSupportedFamily O Θ') (hinv : ∀ t z, Θ' t (Θ t z) = z ∧ Θ t (Θ' t z) = z) :
    IsSupportedFamily O fun t z => Θ' 1 (Θ (1 - t) z) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => 1 - p.1 := contDiff_const.sub contDiff_fst
  obtain ⟨-, -, -, K, hK, hKO, hid⟩ := id hΘ
  have hid' : ∀ t, ∀ z ∉ K, Θ' t z = z := fun t z hz => by simpa [hid t z hz] using (hinv t z).1
  refine ⟨(hΘ'.contDiff 1).comp (hΘ.1.comp (h1.prodMk contDiff_snd)),
    fun z => by simp [(hinv 1 z).1], ⟨fun t z => Θ' (1 - t) (Θ 1 z),
    hΘ'.1.comp (h1.prodMk ((hΘ.contDiff 1).comp contDiff_snd)), fun t z => ?_⟩, K, hK, hKO,
    fun t z hz => by simp only [hid _ z hz, hid' _ z hz]⟩
  simp [(hinv _ _).1, (hinv _ _).2]

/-- A smooth step from `0`, up to the time `1 / 3`, to `1`, from the time `2 / 3` on. -/
def step (t : ℝ) : ℝ := Real.smoothTransition (3 * t - 1)

/-- The step is a smooth function. -/
theorem contDiff_step : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- Up to the time `1 / 3` the step is `0`. -/
theorem step_of_le {t : ℝ} (h : t ≤ 1 / 3) : step t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- From the time `2 / 3` on the step is `1`. -/
theorem step_of_ge {t : ℝ} (h : 2 / 3 ≤ t) : step t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- **Isotopic curves are isomorphic**, by the surfaces that the isotopy sweeps out forwards and
backwards in time. -/
theorem exists_trace {Θ : ℝ → ℂ → ℂ} (hΘ : IsSupportedFamily M Θ)
    (h : Θ 1 '' D.carrier = C.carrier) :
    ∃ (W : DottedSurface C D) (V : DottedSurface D C), W.dots = ∅ ∧ V.dots = ∅ ∧
      (∀ z t, (z, t) ∈ W.carrier ↔ Θ (step t) z ∈ C.carrier) ∧
      (∀ z t, (z, t) ∈ V.carrier ↔ Θ (1 - step t) z ∈ C.carrier) ∧
      Relation k (.single (W.stack V) 1 - .single (DottedSurface.cylinder C) 1) ∧
      Relation k (.single (V.stack W) 1 - .single (DottedSurface.cylinder D) 1) := by
  have hD : ∀ z, Θ 1 z ∈ C.carrier ↔ z ∈ D.carrier := fun z => by
    rw [← h, (hΘ.bijective 1).1.mem_set_image]
  have h0 : ∀ z, Θ 0 z ∈ C.carrier ↔ z ∈ C.carrier := fun z => by rw [hΘ.2.1]
  let W : DottedSurface C D := .trace C hΘ contDiff_step
    ⟨1 / 3, by norm_num, fun z t => ⟨fun ht => by rw [step_of_le ht.le, h0],
      fun ht => by rw [step_of_ge (by linarith), hD]⟩⟩
  let V : DottedSurface D C := .trace C hΘ (contDiff_const.sub contDiff_step)
    ⟨1 / 3, by norm_num, fun z t => ⟨fun ht => by rw [step_of_le ht.le, sub_zero, hD],
      fun ht => by rw [step_of_ge (by linarith), sub_self, h0]⟩⟩
  have hc : ContDiff ℝ ∞ fun t : ℝ => step (2 * t) - step (2 * t - 1) :=
    (contDiff_step.comp (contDiff_const.mul contDiff_id)).sub
      (contDiff_step.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  have hc0 : ∀ t ∉ Icc (1 / 6 : ℝ) (5 / 6), step (2 * t) - step (2 * t - 1) = 0 := fun t ht => by
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · rw [step_of_le (by linarith), step_of_le (by linarith), sub_self]
    · rw [step_of_ge (by linarith), step_of_ge (by linarith), sub_self]
  have hL : Icc (1 / 6 : ℝ) (5 / 6) ⊆ Ioo 0 1 := Icc_subset_Ioo (by norm_num) (by norm_num)
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  refine ⟨W, V, rfl, rfl, fun z t => Iff.rfl, fun z t => Iff.rfl, ?_, ?_⟩
  · refine relation_of_trace hΘ hc isCompact_Icc hL hc0 (fun z t => ?_)
      (by simp [DottedSurface.stack, W, V, DottedSurface.trace])
    rcases le_total t (1 / 2) with ht | ht
    · rw [mem_stack_of_le _ _ ht, step_of_le (t := 2 * t - 1) (by linarith), sub_zero]
      exact Iff.rfl
    · rw [mem_stack_of_ge _ _ ht, step_of_ge (t := 2 * t) (by linarith)]
      exact Iff.rfl
  · refine relation_of_trace (isSupportedFamily_reverse hΘ hΘ' hinv) hc isCompact_Icc hL hc0
      (fun z t => ?_) (by simp [DottedSurface.stack, W, V, DottedSurface.trace])
    have key : ∀ z, Θ' 1 z ∈ D.carrier ↔ z ∈ C.carrier := fun z => by
      rw [← hD, (hinv 1 z).2]
    rw [key]
    rcases le_total t (1 / 2) with ht | ht
    · rw [mem_stack_of_le _ _ ht, step_of_le (t := 2 * t - 1) (by linarith), sub_zero]
      exact Iff.rfl
    · rw [mem_stack_of_ge _ _ ht, step_of_ge (t := 2 * t) (by linarith)]
      rw [show 1 - (1 - step (2 * t - 1)) = step (2 * t - 1) by ring]
      exact Iff.rfl

end FurtherNotions.AnnularCobordism
