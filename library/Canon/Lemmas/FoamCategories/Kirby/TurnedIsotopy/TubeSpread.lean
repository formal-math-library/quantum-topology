/-
Motions of the disc and time coordinates of a tube, spread over space-time.
-/
import Canon.Lemmas.FoamCategories.Kirby.RotatedCurves
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.LocalRightInverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Spreading motions over a tube

A smooth motion of the pairs (disc coordinate, time) of each component of a tubed link, still
outside a compact set, acts on space times time: in the tubes by the motion, leaving the angle
alone, and outside by the identity.

## Main definitions

* `Knot.Tube.spread`: the spread motion.
* `Knot.Tube.spreadDiffeo`: the spread of a motion with an inverse, as diffeomorphisms.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Knot.Tube

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

open Classical in
/-- A motion `f` of disc coordinate and time, spread over space-time by a tube. -/
def spread (T : Tube L) (f : Fin n → ℝ → ℂ × ℝ → ℂ × ℝ) (u : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  if h : ∃ a : Fin n × ℝ × ℂ, T a.1 a.2 = z.1 then
    (T h.choose.1 (h.choose.2.1, (f h.choose.1 u (h.choose.2.2, z.2)).1),
      (f h.choose.1 u (h.choose.2.2, z.2)).2)
  else z

variable (T : Tube L) {f g : Fin n → ℝ → ℂ × ℝ → ℂ × ℝ}

/-- In a tube the spread motion moves disc coordinate and time and keeps the angle. -/
theorem spread_apply (u : ℝ) (i : Fin n) (t : ℝ) (w : ℂ) (τ : ℝ) :
    T.spread f u (T i (t, w), τ) = (T i (t, (f i u (w, τ)).1), (f i u (w, τ)).2) := by
  have h : ∃ a : Fin n × ℝ × ℂ, T a.1 a.2 = T i (t, w) := ⟨(i, t, w), rfl⟩
  rw [spread, dif_pos h]
  obtain ⟨hi, hw, k, hk⟩ := T.injective (s := h.choose.2.1) (w := h.choose.2.2) h.choose_spec
  generalize h.choose = a at hi hw hk ⊢
  obtain ⟨j, s, v⟩ := a
  dsimp only at hi hw hk ⊢
  subst hi hw
  rw [show s = t + k * (2 * Real.pi) from le_antisymm (sub_le_iff_le_add'.1 hk.le)
      (le_sub_iff_add_le'.1 hk.ge), T.apply_add_int_mul]

/-- Off the tubes the spread motion is the identity. -/
theorem spread_of_not_mem (u : ℝ) {z : EuclideanSpace ℝ (Fin 3) × ℝ}
    (h : ¬∃ a : Fin n × ℝ × ℂ, T a.1 a.2 = z.1) : T.spread f u z = z := by
  rw [spread, dif_neg h]

/-- Spreading respects composition. -/
theorem spread_comp (h : ∀ i u p, f i u (g i u p) = p) (u : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × ℝ) : T.spread f u (T.spread g u z) = z := by
  by_cases hz : ∃ a : Fin n × ℝ × ℂ, T a.1 a.2 = z.1
  · obtain ⟨⟨i, t, w⟩, ha⟩ := hz
    obtain ⟨x, τ⟩ := z
    dsimp only at ha
    subst ha
    rw [spread_apply, spread_apply, Prod.mk.eta, h]
  · rw [T.spread_of_not_mem u hz, T.spread_of_not_mem u hz]

/-- The spread motion is smooth, jointly in the parameter and the point, if the motion is smooth
and still outside a compact set. -/
theorem contDiff_spread (hf : ∀ i, ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => f i q.1 q.2)
    {K : Set (ℂ × ℝ)} (hK : IsCompact K) (hfix : ∀ i u, ∀ p ∉ K, f i u p = p) :
    ContDiff ℝ ∞ fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => T.spread f q.1 q.2 := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨u₀, x₀, τ₀⟩
  by_cases hz : ∃ a : Fin n × ℝ × ℂ, T a.1 a.2 = x₀
  · obtain ⟨⟨i, t₀, w₀⟩, ha⟩ := hz
    dsimp only at ha
    have hT : ContDiff ℝ ∞ (T i) := FoamCat.KirbyColour.contDiff_tube T i
    obtain ⟨g, -, hg, hgT⟩ := Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp)
      (hT.contMDiff (t₀, w₀)) (by
        rw [mfderiv_eq_fderiv]
        have hi := FoamCat.KirbyColour.fderiv_tube_injective T i (t₀, w₀)
        exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f := (fderiv ℝ (T i) (t₀, w₀) : (ℝ × ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)))
          (by simp [Complex.finrank_real_complex])).1 hi⟩)
    rw [ha] at hg hgT
    have hg' : ContDiffAt ℝ ∞ g x₀ := contMDiffAt_iff_contDiffAt.1 hg
    have hx : ContDiffAt ℝ ∞ (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => g q.2.1)
        (u₀, x₀, τ₀) := hg'.comp _ (contDiffAt_fst.comp _ contDiffAt_snd)
    have hm : ContDiffAt ℝ ∞ (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) =>
        f i q.1 ((g q.2.1).2, q.2.2)) (u₀, x₀, τ₀) :=
      (hf i).contDiffAt.comp _ (contDiffAt_fst.prodMk
        ((contDiffAt_snd.comp _ hx).prodMk (contDiffAt_snd.comp _ contDiffAt_snd)))
    refine ((hT.contDiffAt.comp _ ((contDiffAt_fst.comp _ hx).prodMk
      (contDiffAt_fst.comp _ hm))).prodMk (contDiffAt_snd.comp _ hm)).congr_of_eventuallyEq ?_
    have hev : ∀ᶠ q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) in 𝓝 (u₀, x₀, τ₀),
        T i (g q.2.1) = q.2.1 :=
      ((continuous_fst.comp continuous_snd).continuousAt
        (x := ((u₀, x₀, τ₀) : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ)))).eventually hgT
    filter_upwards [hev] with q hq
    obtain ⟨u, x, τ⟩ := q
    dsimp only at hq ⊢
    conv_lhs => rw [← hq]
    exact T.spread_apply u i _ _ τ
  · -- near a point off the compact support everything is still
    set C : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := ⋃ i, (fun r : (ℝ × ℂ × ℝ) =>
      ((T i (r.1, r.2.1), r.2.2) : EuclideanSpace ℝ (Fin 3) × ℝ)) ''
        (Icc 0 (2 * Real.pi) ×ˢ K)
    have hC : IsCompact C := isCompact_iUnion fun i => by
      refine (isCompact_Icc.prod hK).image ?_
      exact ((T.continuous i).comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)
    have hz' : ((x₀, τ₀) : EuclideanSpace ℝ (Fin 3) × ℝ) ∉ C := by
      intro h
      obtain ⟨i, r, -, hr⟩ := mem_iUnion.1 h
      exact hz ⟨(i, r.1, r.2.1), congrArg Prod.fst hr⟩
    refine contDiffAt_snd.congr_of_eventuallyEq ?_
    have hev : ∀ᶠ q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) in 𝓝 (u₀, x₀, τ₀), q.2 ∉ C :=
      (continuous_snd.continuousAt
        (x := ((u₀, x₀, τ₀) : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ)))).eventually
          (hC.isClosed.isOpen_compl.mem_nhds hz')
    filter_upwards [hev] with q hq
    obtain ⟨u, x, τ⟩ := q
    by_cases hx : ∃ a : Fin n × ℝ × ℂ, T a.1 a.2 = x
    · obtain ⟨⟨i, t, w⟩, ha⟩ := hx
      dsimp only at ha hq ⊢
      subst ha
      have hw : (w, τ) ∉ K := fun h => by
        have hp : Function.Periodic (fun s => T i (s, w)) (2 * Real.pi) :=
          fun s => T.periodic i s w
        obtain ⟨s, hs, hst⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos t
        exact hq (mem_iUnion.2 ⟨i, (s, w, τ), ⟨⟨hs.1, hs.2.le⟩, h⟩, by
          rw [show T i (t, w) = T i (s, w) from hst]⟩)
      rw [spread_apply, hfix i u _ hw]
    · exact T.spread_of_not_mem u hx

/-- The spread of a motion with a smooth inverse, both still outside a compact set, as
diffeomorphisms of space-time. -/
def spreadDiffeo (hf : ∀ i, ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => f i q.1 q.2)
    (hg : ∀ i, ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => g i q.1 q.2)
    {K : Set (ℂ × ℝ)} (hK : IsCompact K) (hfix : ∀ i u, ∀ p ∉ K, f i u p = p)
    (hfix' : ∀ i u, ∀ p ∉ K, g i u p = p)
    (hfg : ∀ i u p, f i u (g i u p) = p) (hgf : ∀ i u p, g i u (f i u p) = p) (u : ℝ) :
    (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ) where
  toFun := T.spread f u
  invFun := T.spread g u
  left_inv := T.spread_comp hgf u
  right_inv := T.spread_comp hfg u
  contMDiff_toFun := contMDiff_iff_contDiff.2
    ((T.contDiff_spread hf hK hfix).comp (contDiff_const.prodMk contDiff_id))
  contMDiff_invFun := contMDiff_iff_contDiff.2
    ((T.contDiff_spread hg hK hfix').comp (contDiff_const.prodMk contDiff_id))

end Knot.Tube

end
