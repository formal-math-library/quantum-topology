/-
The page turns of two open books with a common piece of a page agree after an isotopy.
-/
import Canon.HeegaardFloer.Contact
import Canon.Lemmas.FurtherProofs.ContactClass.CommonGerm.FlowGerm
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Common germs of page turns

Two open books of a closed three-manifold may have a compact piece `A` of a page in common, with
the same positive side.  Their page turns then cross `A` in different directions.  An isotopy with
support near `A`, which fixes the page near `A`, carries the one page turn to the other near `A`
for small times.

The pages are those of angle `-1`, and the two angles have imaginary parts of the same sign near
`A`: this says that the pages and their positive sides agree there.

## Main results

* `FarFloer.Contact.exists_isotopy_pageTurn_eq`: the isotopy.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Contact

open HeegaardFloer.IsContactDiagram (IsPageTurn)

/-- In the right half plane the argument has the sign of the imaginary part. -/
theorem sign_arg {z : ℂ} (hz : 0 < z.re) : SignType.sign z.arg = SignType.sign z.im := by
  rcases lt_trichotomy z.im 0 with h | h | h
  · rw [sign_neg h, sign_neg (Complex.arg_neg_iff.2 h)]
  · rw [h, Complex.arg_eq_zero_iff.2 ⟨hz.le, h⟩]
  · rw [sign_pos h, sign_pos ((Complex.arg_nonneg_iff.2 h.le).lt_of_ne fun he =>
      h.ne' (Complex.arg_eq_zero_iff.1 he.symm).2)]

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n n' : ℕ} {L : Knot.Link (𝓡 3) M n} {L' : Knot.Link (𝓡 3) M n'} {π π' : M → ℂ}

/-- Near a point of the page of angle `-1` the angle, measured from that page, is the time along
the page turn. -/
theorem eventually_arg_turn {H : ℝ → M ≃ₜ M} (hturn : IsPageTurn L π H) {x : M}
    (hx : x ∉ ⋃ i, range (L i)) (hπ : ContinuousAt π x) (hx1 : π x = -1) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), x), (-π (H p.1 p.2)).arg = (-π p.2).arg + p.1 := by
  have h1 : ContinuousAt (fun p : ℝ × M => -π p.2) (0, x) :=
    (hπ.comp (f := Prod.snd) (x := ((0 : ℝ), x)) continuousAt_snd).neg
  have h2 : ContinuousAt (fun p : ℝ × M => (-π p.2).arg + p.1) (0, x) :=
    (ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (by simp [hx1]))
      h1).add continuousAt_fst
  have h3 : ∀ᶠ p in 𝓝 ((0 : ℝ), x), (-π p.2).arg + p.1 ∈ Ioo (-Real.pi) Real.pi :=
    h2.eventually_mem (isOpen_Ioo.mem_nhds (by simp [hx1, Real.pi_pos]))
  have h4 : ∀ᶠ p in 𝓝 ((0 : ℝ), x), -π p.2 ≠ 0 := h1.eventually_ne (by simp [hx1])
  have hL : IsClosed (⋃ i, range (L i)) := L.isClosed_carrier
  have h5 : ∀ᶠ p : ℝ × M in 𝓝 ((0 : ℝ), x), p.2 ∉ ⋃ i, range (L i) :=
    (continuousAt_snd (p := ((0 : ℝ), x))).eventually_mem (hL.isOpen_compl.mem_nhds hx)
  have h6 : ∀ᶠ p : ℝ × M in 𝓝 ((0 : ℝ), x), p.1 ∈ Ioo (-Real.pi) Real.pi :=
    continuousAt_fst.eventually_mem (isOpen_Ioo.mem_nhds (by simp [Real.pi_pos]))
  filter_upwards [h3, h4, h5, h6] with p h3 h4 h5 h6
  have h7 : (Circle.exp p.1 : ℂ).arg = p.1 := Circle.arg_exp h6.1 h6.2.le
  rw [hturn.2.2.2 p.1 p.2 h5, ← mul_neg, (Complex.arg_mul_eq_add_arg_iff
    (Circle.coe_ne_zero _) h4).2 (by rw [h7, add_comm]; exact ⟨h3.1, h3.2.le⟩), h7, add_comm]

variable [CompactSpace M] [IsManifold (𝓡 3) ∞ M] {H H' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- **Page turns with a common piece of a page agree near it after an isotopy.** -/
theorem exists_isotopy_pageTurn_eq
    (hπ : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x)
    (hπ' : ∀ x ∉ ⋃ i, range (L' i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π' x)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => H p.1 p.2)
    (hH' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => H' p.1 p.2)
    (hadd : ∀ s t x, H' (s + t) x = H' s (H' t x))
    (hturn : IsPageTurn L π fun t => (H t).toHomeomorph)
    (hturn' : IsPageTurn L' π' fun t => (H' t).toHomeomorph)
    {A O : Set M} (hA : IsCompact A) (hO : IsOpen O) (hAO : A ⊆ O)
    (hAL : Disjoint A (⋃ i, range (L i))) (hAL' : Disjoint A (⋃ i, range (L' i)))
    (hAπ : ∀ x ∈ A, π x = -1) (hAπ' : ∀ x ∈ A, π' x = -1)
    (hsign : ∀ᶠ x in 𝓝ˢ A, SignType.sign (π x).im = SignType.sign (π' x).im) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
      (∀ t, ∀ x ∉ O, ψ t x = x) ∧ (∀ᶠ x in 𝓝ˢ A, (π x).im = 0 → ∀ t, ψ t x = x) ∧
      ∀ᶠ p in 𝓝ˢ (({0} : Set ℝ) ×ˢ A), (π p.2).im = 0 → ψ 1 (H' p.1 p.2) = H p.1 p.2 := by
  have hmem : ∀ x ∈ A, x ∉ ⋃ i, range (L i) := fun x hx => disjoint_left.1 hAL hx
  have hmem' : ∀ x ∈ A, x ∉ ⋃ i, range (L' i) := fun x hx => disjoint_left.1 hAL' hx
  have hL' : IsClosed (⋃ i, range (L' i)) := L'.isClosed_carrier
  -- near `A` the angles are close to `-1`
  have hre : ∀ {θ : M → ℂ}, (∀ x ∈ A, ContinuousAt θ x) → (∀ x ∈ A, θ x = -1) →
      ∀ᶠ x in 𝓝ˢ A, 0 < (-θ x).re := fun {θ} h1 h2 => eventually_nhdsSet_iff_forall.2 fun x hx =>
    (Complex.continuous_re.continuousAt.comp (h1 x hx).neg).eventually_const_lt (by simp [h2 x hx])
  have hπre := hre (fun x hx => (hπ x (hmem x hx)).continuousAt) hAπ
  have hπre' := hre (fun x hx => (hπ' x (hmem' x hx)).continuousAt) hAπ'
  let u : M → ℝ := fun x => (-π' x).arg
  let v : M → ℝ := fun x => (-π x).arg
  have hsmooth : ∀ {θ : M → ℂ} {x : M}, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ x → 0 < (-θ x).re →
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => (-θ x).arg) x := fun {θ x} h1 h2 => by
    have h3 : ContDiffAt ℝ ∞ (fun z : ℂ => (Complex.log (-z)).im) (θ x) :=
      Complex.imCLM.contDiff.contDiffAt.comp _ (((Complex.contDiffAt_log (n := ∞)
        (Complex.mem_slitPlane_iff.2 (Or.inl h2))).restrict_scalars ℝ).comp _ contDiffAt_id.neg)
    simpa only [comp_def, Complex.log_im] using h3.contMDiffAt.comp x h1
  have hu : ∀ᶠ x in 𝓝ˢ A, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ u x := by
    filter_upwards [hπre', hL'.isOpen_compl.mem_nhdsSet.2 hmem'] with x h1 h2
      using hsmooth (hπ' x h2) h1
  have hsuv : ∀ᶠ x in 𝓝ˢ A, SignType.sign (u x) = SignType.sign (v x) := by
    filter_upwards [hπre, hπre', hsign] with x h1 h2 h3
    rw [sign_arg h1, sign_arg h2, Complex.neg_im, Complex.neg_im, Left.sign_neg, Left.sign_neg, h3]
  have hu0 : ∀ x ∈ A, u x = 0 := fun x hx => by simp [u, hAπ' x hx]
  have hu' : ∀ᶠ p in 𝓝ˢ (({0} : Set ℝ) ×ˢ A), u (H' p.1 p.2) = u p.2 + p.1 := by
    refine eventually_nhdsSet_iff_forall.2 ?_
    rintro ⟨_, x⟩ ⟨rfl, hx⟩
    exact eventually_arg_turn hturn' (hmem' x hx) (hπ' x (hmem' x hx)).continuousAt (hAπ' x hx)
  obtain ⟨ψ, hψ, hψO, hψu, hψH⟩ := Manifold.exists_isotopy_flow_eq (H := fun t => H t)
    (H' := fun t => H' t) hH hH' hturn.2.1 hturn'.2.1 hadd hA hO hAO hu hu0 hu' fun x hx => by
      have h1 := eventually_arg_turn hturn (hmem x hx) (hπ x (hmem x hx)).continuousAt (hAπ x hx)
      refine Manifold.deriv_pos_of_sign_eq (H' := fun t => H' t) (v := v) hH hH' hturn.2.1
        hturn'.2.1
        ((hu.self_of_nhdsSet x hx).mdifferentiableAt (by simp))
        ((hsmooth (hπ x (hmem x hx)) (hπre.self_of_nhdsSet x hx)).mdifferentiableAt (by simp))
        (hu0 x hx) ?_ (nhds_le_nhdsSet (show ((0 : ℝ), x) ∈ ({0} : Set ℝ) ×ˢ A from ⟨rfl, hx⟩) hu')
        (nhds_le_nhdsSet hx hsuv)
      filter_upwards [((Continuous.prodMk_left x).tendsto (0 : ℝ)).eventually h1] with t ht
      exact ht.trans (by simp [hAπ x hx])
  have hzero : ∀ᶠ x in 𝓝ˢ A, (π x).im = 0 → u x = 0 := by
    filter_upwards [hsign, hπre'] with x h1 h2 h3
    rw [h3, sign_zero, eq_comm, sign_eq_zero_iff] at h1
    exact Complex.arg_eq_zero_iff.2 ⟨h2.le, by rw [Complex.neg_im, h1, neg_zero]⟩
  refine ⟨ψ, hψ, hψO, ?_, ?_⟩
  · filter_upwards [hψu, hzero] with x h1 h2 h3 using h1 (h2 h3)
  · have hsnd : MapsTo Prod.snd (({0} : Set ℝ) ×ˢ A) A := fun p hp => hp.2
    filter_upwards [hψH, (continuous_snd.tendsto_nhdsSet hsnd).eventually hzero] with p h1 h2 h3
      using h1 (h2 h3)

end FarFloer.Contact
