/-
A strip of a page from an edge of a connected part to the binding.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Proofs.DoubleSurface
import Canon.Lemmas.FloerApplications.Contact.StripEnds
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.ArcStrip
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.ConnectedStrip
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.CrossStrips

/-!
# A strip to the binding

A connected part of the page of an open book has an edge in the page and reaches the binding.  In
the double of the page both the edge and the binding are axes of charts whose right half lies in the
part, so a strip runs through the part from the edge to the binding.

## Main results

* `FurtherProofs.ContactClass.exists_pageStrip`: the strip.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open FarFloer.Contact

/-- A map of the plane into a surface that is smooth and immersed after a smooth embedding of the
surface, along which smooth maps lift, is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_lift {M X : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] {ι : X → M}
    (hι : ContMDiff (𝓡 2) (𝓡 3) ∞ ι) {f : ℝ × ℝ → M} {g : ℝ × ℝ → X} {S : Set (ℝ × ℝ)}
    (hS : IsOpen S) (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g S) (hgf : ∀ p ∈ S, ι (g p) = f p)
    (hf : ∀ p ∈ S, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f p)) {p : ℝ × ℝ} (hp : p ∈ S) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g p := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · filter_upwards [hS.mem_nhds hp] with q hq using hg.contMDiffAt (hS.mem_nhds hq)
  have h1 : f =ᶠ[𝓝 p] ι ∘ g := by
    filter_upwards [hS.mem_nhds hp] with q hq using (hgf q hq).symm
  have h2 := hf p hp
  rw [h1.mfderiv_eq, mfderiv_comp p (hι.mdifferentiable (by simp) _)
    ((hg.contMDiffAt (hS.mem_nhds hp)).mdifferentiableAt (by simp))] at h2
  let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g p
  have h3 : Injective D := Injective.of_comp h2
  exact ⟨h3, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
    (by simp)).1 h3⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {π : M → ℂ} {T : Knot.Tube L}

/-- **A strip to the binding**: from an edge of a connected part of the page that reaches the
binding a strip runs through this part to the binding, straight at both ends. -/
theorem exists_pageStrip (o : Manifold.Orientation (𝓡 3) M)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    {U W : Set M} (hW : IsOpen W) (hUW : U = W ∩ openPage L π)
    (hU : IsPreconnected U) {E : ℝ × ℝ → M} {η : ℝ} (hη : 0 < η)
    (hE : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ E (Ioo (-η) η ×ˢ Ioo (-η) η))
    (hEi : InjOn E (Ioo (-η) η ×ˢ Ioo (-η) η))
    (hEd : ∀ p ∈ Ioo (-η) η ×ˢ Ioo (-η) η, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) E p))
    (hEπ : MapsTo E (Ioo (-η) η ×ˢ Ioo (-η) η) (openPage L π))
    (hEU : ∀ p ∈ Ioo (-η) η ×ˢ Ioo (-η) η, 0 < p.1 → E p ∈ U) (hEU' : E 0 ∉ U)
    {j : Fin n} {t₀ : ℝ}
    (hUT : ∀ t r : ℝ, |t - t₀| < η → 0 < r → r < η → T j (t, ((-r : ℝ) : ℂ)) ∈ U) :
    ∃ (J : ℝ × ℝ → M) (ε δ t c k : ℝ), 0 < ε ∧ ε < η ∧ 0 < δ ∧ δ < η ∧ δ ≤ 1 / 4 ∧ c ≠ 0 ∧ 0 < k ∧
      k ≤ 1 / 3 ∧ ContinuousOn J (Icc 0 1 ×ˢ Icc (-1) 1) ∧ InjOn J (Icc 0 1 ×ˢ Icc (-1) 1) ∧
      (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, J p ∈ U) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ J (Ioo 0 1 ×ˢ Ioo (-1) 1) ∧
      (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) J p)) ∧
      (∀ s ∈ Icc 0 δ, ∀ u ∈ Icc (-1 : ℝ) 1, J (s, u) = E (s, ε * u)) ∧
      ∀ s ∈ Icc (1 - δ) 1, ∀ u ∈ Icc (-1 : ℝ) 1,
        J (s, u) = T j (t + c * u, ((-(k * (1 - s)) : ℝ) : ℂ)) := by
  by_contra hG
  obtain ⟨X, _, _, _, _, _, ι, -, -, hι, hιs, hιd, hιr, -, -, -, -, -, hlift⟩ :=
    exists_doubleSurface o hsm hπ
  have h00 : (0 : ℝ × ℝ) ∈ Ioo (-η) η ×ˢ Ioo (-η) η := by simp [hη]
  have hpage : openPage L π ⊆ range ι := fun x hx => hιr.ge (Or.inr (Or.inr hx.1))
  have hUr : U ⊆ range ι := hUW ▸ inter_subset_right.trans hpage
  have : Nonempty X := ⟨(hpage (hEπ h00)).choose⟩
  -- the part of the page in the double surface
  have hUo : IsOpen (ι ⁻¹' U) := by
    have h1 : ContinuousOn (fun y => (π (ι y)).re) (ι ⁻¹' (⋃ i, range (L i)))ᶜ := fun y hy =>
      (Complex.continuous_re.continuousAt.comp ((hsm _ hy).1.continuousAt.comp
        hι.continuous.continuousAt)).continuousWithinAt
    have h2 : ι ⁻¹' U = ((ι ⁻¹' (⋃ i, range (L i)))ᶜ ∩ (fun y => (π (ι y)).re) ⁻¹' Iio 0) ∩
        ι ⁻¹' W := by
      rw [hUW]
      ext y
      refine ⟨fun h => ⟨⟨h.2.2, ?_⟩, h.1⟩, fun h => ⟨h.2, ?_, h.1.1⟩⟩
      · simp only [mem_preimage, mem_Iio, show π (ι y) = -1 from h.2.1]
        norm_num
      · refine ((hιr.le (mem_range_self y)).resolve_left h.1.1).resolve_left fun h1 => ?_
        have h3 : (π (ι y)).re < 0 := h.1.2
        rw [h1] at h3
        norm_num at h3
    rw [h2]
    exact (h1.isOpen_inter_preimage (L.isClosed_carrier.preimage hι.continuous).isOpen_compl
      isOpen_Iio).inter (hW.preimage hι.continuous)
  have hUc : IsPreconnected (ι ⁻¹' U) := by
    rw [← hι.isInducing.isPreconnected_image, image_preimage_eq_of_subset hUr]
    exact hU
  -- the two charts
  obtain ⟨ρ, hρ, hρη, hρ1⟩ : ∃ ρ > 0, ρ ≤ η ∧ ρ ≤ 1 :=
    ⟨min η 1, lt_min hη one_pos, min_le_left _ _, min_le_right _ _⟩
  have hsq : Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ ⊆ Ioo (-η) η ×ˢ Ioo (-η) η :=
    prod_mono (Ioo_subset_Ioo (neg_le_neg hρη) hρη) (Ioo_subset_Ioo (neg_le_neg hρη) hρη)
  have hso : IsOpen (Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ) := isOpen_Ioo.prod isOpen_Ioo
  let P : ℝ × ℝ → X := fun p => invFun ι (E p)
  have hP : ∀ p ∈ Ioo (-η) η ×ˢ Ioo (-η) η, ι (P p) = E p := fun p hp =>
    invFun_eq (hpage (hEπ hp))
  let R₀ : ℝ × ℝ → M := fun p => T j (t₀ + p.2, ((-p.1 : ℝ) : ℂ))
  let R : ℝ × ℝ → X := fun p => invFun ι (R₀ p)
  have hR₀ : ∀ p, R₀ p ∈ ⋃ i, range (L i) ∧ p.1 = 0 ∨
      R₀ p ∉ ⋃ i, range (L i) ∧ (π (R₀ p) = 1 ∧ p.1 < 0 ∨ π (R₀ p) = -1 ∧ 0 < p.1) := by
    intro p
    rcases eq_or_ne p.1 0 with h | h
    · refine Or.inl ⟨mem_iUnion.2 ⟨j, t₀ + p.2, ?_⟩, h⟩
      simp only [R₀, h, neg_zero, Complex.ofReal_zero, T.core]
    · have h1 : ((-p.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (neg_ne_zero.2 h)
      refine Or.inr ⟨notMem_iUnion_range_of_ne_zero T _ _ h1, ?_⟩
      simp only [R₀, hπ j _ _ h1, Complex.norm_real, Real.norm_eq_abs, abs_neg]
      rcases lt_or_gt_of_ne h with h2 | h2
      · refine Or.inl ⟨?_, h2⟩
        rw [abs_of_neg h2, div_self (Complex.ofReal_ne_zero.2 (neg_ne_zero.2 h))]
      · refine Or.inr ⟨?_, h2⟩
        rw [abs_of_pos h2, Complex.ofReal_neg, neg_div, div_self (Complex.ofReal_ne_zero.2 h)]
  have hR : ∀ p, ι (R p) = R₀ p := fun p => invFun_eq <| hιr.ge <| by
    rcases hR₀ p with h | ⟨-, h | h⟩
    exacts [Or.inl h.1, Or.inr (Or.inl h.1), Or.inr (Or.inr h.1)]
  -- the second chart is immersed
  let A : ℝ × ℝ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (-(Complex.ofRealCLM ∘L ContinuousLinearMap.fst ℝ ℝ ℝ))
  have hAp : ∀ p, A p = (p.2, ((-p.1 : ℝ) : ℂ)) := fun p => by simp [A]
  have hA : ∀ p, HasFDerivAt (fun p : ℝ × ℝ => (t₀ + p.2, ((-p.1 : ℝ) : ℂ))) A p := fun p => by
    rw [show (fun p : ℝ × ℝ => (t₀ + p.2, ((-p.1 : ℝ) : ℂ))) = fun p => (t₀, (0 : ℂ)) + A p from
      funext fun q => by simp [hAp]]
    exact A.hasFDerivAt.const_add _
  have hR₀s : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ R₀ :=
    (contMDiff_tube T j).comp ((contDiff_const.add contDiff_snd).prodMk
      (Complex.ofRealCLM.contDiff.comp contDiff_fst.neg)).contMDiff
  have hR₀d : ∀ p, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) R₀ p) := fun p => by
    rw [show R₀ = T j ∘ fun p : ℝ × ℝ => (t₀ + p.2, ((-p.1 : ℝ) : ℂ)) from rfl,
      mfderiv_comp p ((contMDiff_tube T j _).mdifferentiableAt (by simp))
        (hA p).differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, (hA p).fderiv]
    refine (injective_mfderiv_tube_self T j _).comp fun a b h => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (((hAp a).symm.trans h).trans (hAp b))
    exact Prod.ext (neg_injective (Complex.ofReal_injective h2)) h1
  obtain ⟨J, ε, δ, t, c, hε, hεη, hδ, hδη, hδ4, hc, hJi, hJ, hJ₀, hJ₁⟩ :=
    exists_connectedStrip hUo hUc hρ (P := P) (R := R)
      (fun p hp => isLocalDiffeomorphAt_of_lift hιs hso (hlift ((hE.mono hsq).congr fun q hq =>
        hP q (hsq hq))) (fun q hq => hP q (hsq hq)) (fun q hq => hEd q (hsq hq)) hp)
      (fun p hp q hq h => hEi (hsq hp) (hsq hq) (by rw [← hP p (hsq hp), ← hP q (hsq hq), h]))
      (fun p hp h => by rw [mem_preimage, hP p (hsq hp)]; exact hEU p (hsq hp) h)
      (by rwa [mem_preimage, hP 0 h00])
      (fun p hp => isLocalDiffeomorphAt_of_lift hιs hso (hlift (hR₀s.contMDiffOn.congr fun q _ =>
        hR q)) (fun q _ => hR q) (fun q _ => hR₀d q) hp)
      (fun p hp q hq h => by
        have h1 : R₀ p = R₀ q := by rw [← hR p, ← hR q, h]
        obtain ⟨h2, h3⟩ := eq_of_tube_eq h1 (by
          rw [abs_lt]
          constructor <;> linarith [hp.2.1, hp.2.2, hq.2.1, hq.2.2])
        exact Prod.ext (neg_injective (Complex.ofReal_injective h3)) (add_left_cancel h2))
      (fun p hp => by
        rw [mem_preimage, hR p]
        refine ⟨fun h => ?_, fun h => hUT _ _ ?_ h (hp.1.2.trans_le hρη)⟩
        · have h1 := (hUW.le h).2
          rcases hR₀ p with h2 | ⟨-, h2 | h2⟩
          · exact absurd h2.1 h1.2
          · have h3 := h2.1.symm.trans h1.1
            norm_num at h3
          · exact h2.2
        · rw [add_sub_cancel_left, abs_lt]
          exact ⟨(neg_le_neg hρη).trans_lt hp.2.1, hp.2.2.trans_le hρη⟩)
      (fun h => by
        have h1 : E 0 = R₀ 0 := by rw [← hP 0 h00, ← hR 0, h]
        rcases hR₀ 0 with h2 | ⟨-, h2 | h2⟩
        · exact (hEπ h00).2 (h1 ▸ h2.1)
        · exact lt_irrefl _ h2.2
        · exact lt_irrefl _ h2.2)
  have hJs : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (ι ∘ J) p := fun p hp =>
    (hιs _).comp p (hJ p hp).2.contMDiffAt
  have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆ Icc 0 1 ×ˢ Icc (-1) 1 :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  refine hG ⟨ι ∘ J, ε, δ, t₀ + t, c, 1 / 3, hε, hεη.trans_le hρη, hδ, hδη.trans_le hρη, hδ4, hc,
    by norm_num, le_rfl, fun p hp => (hJs p hp).continuousAt.continuousWithinAt,
    hι.injective.comp_injOn hJi, fun p hp => (hJ p ⟨Ioo_subset_Icc_self hp.1, hp.2⟩).1 hp.1,
    fun p hp => (hJs p (hsub hp)).contMDiffWithinAt, fun p hp => ?_, fun s hs u hu => ?_,
    fun s hs u _ => ?_⟩
  · have h1 := (hJ p (hsub hp)).2
    rw [mfderiv_comp p (hιs.mdifferentiable (by simp) _) (h1.mdifferentiableAt (by simp))]
    exact (hιd _).comp (h1.mfderivToContinuousLinearEquiv (by simp)).injective
  · rw [comp_apply, hJ₀ s hs u hu]
    refine hP _ ⟨⟨by linarith [hs.1], hs.2.trans_lt (hδη.trans_le hρη)⟩, ?_⟩
    constructor <;> nlinarith [hu.1, hu.2]
  · rw [comp_apply, hJ₁ s hs u, hR]
    simp only [R₀]
    rw [← add_assoc, show (1 - s) / 3 = 1 / 3 * (1 - s) by ring]

end FurtherProofs.ContactClass

end
