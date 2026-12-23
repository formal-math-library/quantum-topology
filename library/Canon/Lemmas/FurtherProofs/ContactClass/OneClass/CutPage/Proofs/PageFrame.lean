/-
The strips of a page as strips on a surface.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Strips
import Canon.Lemmas.Knot.TubeCurve
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LeftInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.GraphCut
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.CutPage.StripFrame
import Canon.Lemmas.FurtherProofs.ContactClass.PageFunction.Proofs.PageFoot

/-!
# The strips of a page on the double of the page

The binding and the strips of a page, seen on the closed surface of two opposite pages, are circles
with collars and strips that end on them.

## Main definitions

* `FurtherProofs.ContactClass.pageCollar`: the collars of the binding.

## Main results

* `FurtherProofs.ContactClass.IsDoublePage.exists_isStripFrame`: the strips on the surface.
-/

open Set Function Filter FarFloer.Contact
open scoped Topology ContDiff Manifold

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {ι : X → M}

/-- The collar of a circle of the binding on a surface that contains the page. -/
def pageCollar [Nonempty X] (T : Knot.Tube L) (ι : X → M) (j : Fin n) (w : ℂ) : X :=
  invFun ι (T j (w.re, ((-w.im : ℝ) : ℂ)))

/-- A smooth map of the plane with a smooth left inverse is a local diffeomorphism. -/
theorem isLocalDiffeomorph_of_leftInverse {f g : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (h : LeftInverse g f) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f := fun w =>
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall hf.contMDiff) (Manifold.bijective_mfderiv_of_leftInverse
      (hf.contMDiff.mdifferentiable (by simp) w) (hg.contMDiff.mdifferentiable (by simp) _)
      (Eventually.of_forall h) rfl)

namespace IsDoublePage

variable (hι : IsDoublePage L π ι)

include hι

/-- A map to the surface is a local diffeomorphism where it is an immersion in the manifold. -/
theorem isLocalDiffeomorphAt [IsManifold (𝓡 2) ∞ X] {g : ℂ → X} {s : Set ℂ} (hs : IsOpen s)
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (ι ∘ g) s) {z : ℂ} (hz : z ∈ s)
    (hgi : Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (ι ∘ g) z)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ g z := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ g s := hι.lift hg
  have h2 : ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ g y :=
    eventually_of_mem (hs.mem_nhds hz) fun y hy => h1.contMDiffAt (hs.mem_nhds hy)
  rw [mfderiv_comp z (hι.contMDiff.mdifferentiable (by simp) _)
    (h2.self_of_nhds.mdifferentiableAt (by simp))] at hgi
  have h3 : Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) g z) := Injective.of_comp hgi
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint h2 ⟨h3, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℂ) (𝓡 2) g z).toLinearMap)
    (by simp [Complex.finrank_real_complex])).1 h3

variable [Nonempty X] (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))

include hπ

/-- The collar in the manifold. -/
theorem apply_pageCollar (j : Fin n) (w : ℂ) :
    ι (pageCollar T ι j w) = T j (w.re, ((-w.im : ℝ) : ℂ)) := by
  refine invFun_eq (hι.range_eq.superset ?_)
  rcases eq_or_ne w.im 0 with h | h
  · refine Or.inl (mem_iUnion.2 ⟨j, w.re, ?_⟩)
    rw [h, neg_zero, Complex.ofReal_zero, T.core]
  · refine Or.inr ?_
    rw [hπ j _ _ (Complex.ofReal_ne_zero.2 (neg_ne_zero.2 h)), Complex.norm_real,
      Real.norm_eq_abs, abs_neg]
    rcases lt_or_gt_of_ne h with h1 | h1
    · left
      rw [abs_of_neg h1, div_self (Complex.ofReal_ne_zero.2 (neg_ne_zero.2 h))]
    · right
      rw [abs_of_pos h1, Complex.ofReal_neg, neg_div, div_self (Complex.ofReal_ne_zero.2 h)]

/-- The collars are embedded and disjoint. -/
theorem pageCollar_eq_iff {i j : Fin n} {w z : ℂ} : pageCollar T ι i w = pageCollar T ι j z ↔
    i = j ∧ ∃ l : ℤ, w = z + (l * (2 * Real.pi) : ℝ) := by
  rw [← hι.isEmbedding.injective.eq_iff, hι.apply_pageCollar hπ, hι.apply_pageCollar hπ]
  constructor
  · intro h
    obtain ⟨h1, h2, l, h3⟩ := T.injective h
    rw [Complex.ofReal_inj, neg_inj] at h2
    exact ⟨h1, l, Complex.ext (by simpa using (by linarith : w.re = z.re + l * (2 * Real.pi)))
      (by simpa using h2)⟩
  · rintro ⟨rfl, l, rfl⟩
    rw [Complex.add_re, Complex.ofReal_re, T.periodic_int, Complex.add_im, Complex.ofReal_im,
      add_zero]

/-- The collars are local diffeomorphisms. -/
theorem isLocalDiffeomorph_pageCollar [IsManifold (𝓡 2) ∞ X] (j : Fin n) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (pageCollar T ι j) := fun w => by
  have h0 : ι ∘ pageCollar T ι j = fun w : ℂ => T j (w.re, ((-w.im : ℝ) : ℂ)) :=
    funext fun w => hι.apply_pageCollar hπ j w
  let A : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp (-Complex.imCLM)
  have h1 : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞
      fun w : ℂ => (w.re, ((-w.im : ℝ) : ℂ)) :=
    Complex.reCLM.contDiff.contMDiff.prodMk A.contDiff.contMDiff
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (fun w : ℂ => (w.re, ((-w.im : ℝ) : ℂ))) w
      (Complex.reCLM.prod A) :=
    Complex.reCLM.hasFDerivAt.hasMFDerivAt.prodMk A.hasFDerivAt.hasMFDerivAt
  refine hι.isLocalDiffeomorphAt isOpen_univ (by
    rw [h0]
    exact ((T.contMDiff j).comp h1).contMDiffOn) (mem_univ w) ?_
  have h3 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) (fun w : ℂ => T j (w.re, ((-w.im : ℝ) : ℂ))) w _ :=
    ((T.contMDiff j).mdifferentiableAt (by simp)).hasMFDerivAt.comp w h2
  rw [h0, h3.mfderiv]
  refine (T.mfderiv_injective j _).comp fun u v huv => ?_
  obtain ⟨h4, h5⟩ := Prod.mk.inj huv
  exact Complex.ext h4 (neg_injective (Complex.ofReal_injective h5))

/-- **The strips of a page on the surface.** -/
theorem exists_isStripFrame [IsManifold (𝓡 2) ∞ X] {d : ℕ} {F : Fin d → ℝ × ℝ → M} {δ : ℝ}
    (hF : IsStripSystem π T δ F) :
    ∃ (S : Fin d → ℂ → X) (J : Fin d × Bool → Fin n) (m c k : Fin d × Bool → ℝ),
      IsStripFrame (pageCollar T ι) S J m c k ∧
      ∀ i, ∀ w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1, ι (S i w) = F i (w.re, w.im) := by
  have hδ := hF.pos
  have hδ' := hF.le_quarter
  have hends : ∀ p : Fin d × Bool, ∃ (j : Fin n) (m c k : ℝ), 0 < c ∧ 0 < k ∧
      ∀ w : ℂ, w.re ∈ Icc (1 - δ) 1 → w.im ∈ Icc (-1 : ℝ) 1 →
        F p.1 ((stripTurn p.2 w).re, (stripTurn p.2 w).im) =
          T j (m + c * w.im, ((-(k * (1 - w.re)) : ℝ) : ℂ)) := by
    rintro ⟨i, b⟩
    cases b
    · obtain ⟨j, t, c, k, hc, hk, -, h⟩ := hF.exists_end_zero i
      refine ⟨j, t, c, k, hc, hk, fun w hw hw' => ?_⟩
      have h1 := h (1 - w.re) ⟨sub_nonneg.2 hw.2, sub_le_comm.1 hw.1⟩ (-w.im)
        ⟨neg_le_neg hw'.2, neg_le.2 hw'.1⟩
      rw [mul_neg, sub_neg_eq_add] at h1
      simpa [stripTurn] using h1
    · obtain ⟨j, t, c, k, hc, hk, -, h⟩ := hF.exists_end_one i
      exact ⟨j, t, c, k, hc, hk, fun w hw hw' => h w.re hw w.im hw'⟩
  choose J m c k hc hk hend using hends
  let R : Fin d × Bool → ℂ → X := fun p w =>
    pageCollar T ι (J p) ⟨m p + c p * w.im, k p * (1 - w.re)⟩
  let S : Fin d → ℂ → X := fun i w => if w.re < δ / 2 then R (i, false) (1 - w) else
    if 1 - δ / 2 < w.re then R (i, true) w else invFun ι (F i (w.re, w.im))
  have hR : ∀ p w, w.re ∈ Icc (1 - δ) 1 → w.im ∈ Icc (-1 : ℝ) 1 →
      invFun ι (F p.1 ((stripTurn p.2 w).re, (stripTurn p.2 w).im)) = R p w := fun p w hw hw' => by
    rw [hend p w hw hw']
    rfl
  -- near the ends the strips are straight
  have hA : ∀ p w, 1 - δ < w.re → w.im ∈ Icc (-1 : ℝ) 1 → S p.1 (stripTurn p.2 w) = R p w := by
    rintro ⟨i, b⟩ w hw hw'
    cases b
    · show S i (1 - w) = _
      have h1 : (1 - w).re = 1 - w.re := by simp
      simp only [S, h1]
      split_ifs with h2 h3
      · rw [sub_sub_cancel]
      · linarith
      · exact (by simpa [stripTurn] using hR (i, false) w ⟨hw.le, by linarith⟩ hw')
    · show S i w = _
      simp only [S]
      split_ifs with h2 h3
      · linarith
      · rfl
      · exact hR (i, true) w ⟨hw.le, by linarith⟩ hw'
  have hBx : ∀ i, ∀ w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1, ι (S i w) = F i (w.re, w.im) := by
    intro i w hw
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
    simp only [S]
    split_ifs with h5 h6
    · have h7 := hend (i, false) (1 - w) ⟨by simp; linarith, by simpa using h1⟩
        ⟨by simpa using h4, by simp; exact neg_le.2 h3⟩
      simp only [R]
      rw [hι.apply_pageCollar hπ, ← h7]
      simp [stripTurn]
    · simp only [R]
      rw [hι.apply_pageCollar hπ, ← hend (i, true) w
          ⟨(sub_le_sub (by norm_num) (half_le_self hδ.le)).trans h6.le, h2⟩ ⟨h3, h4⟩]
      rfl
    · exact invFun_eq (hι.range_eq.superset (Or.inr (Or.inr
        (hF.mem_page i (w.re, w.im) ⟨⟨by simp only; linarith, by simp only; linarith⟩, h3, h4⟩).1)))
  refine ⟨S, J, m, c, k, ⟨hc, hk, hι.isLocalDiffeomorph_pageCollar hπ, hι.pageCollar_eq_iff hπ,
    fun i w hw => ?_, fun w hw z hz h => ?_, fun p => ?_, fun i w hw j t h => ?_⟩, hBx⟩
  · have hR' : ContDiff ℝ ∞ fun w : ℂ => w.re := Complex.reCLM.contDiff
    have hI : ContDiff ℝ ∞ fun w : ℂ => w.im := Complex.imCLM.contDiff
    have hl : ∀ p, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (R p) := fun p w => by
      have h1 : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
          fun w : ℂ => (⟨m p + c p * w.im, k p * (1 - w.re)⟩ : ℂ) := by
        refine isLocalDiffeomorph_of_leftInverse
          (g := fun z : ℂ => ⟨1 - z.im / k p, (z.re - m p) / c p⟩) ?_ ?_ fun w => ?_
        · exact Complex.equivRealProdCLM.symm.contDiff.comp
            ((contDiff_const.add (contDiff_const.mul hI)).prodMk
              (contDiff_const.mul (contDiff_const.sub hR')))
        · exact Complex.equivRealProdCLM.symm.contDiff.comp
            ((contDiff_const.sub (hI.div_const _)).prodMk ((hR'.sub contDiff_const).div_const _))
        · have h1 := (hc p).ne'
          have h2 := (hk p).ne'
          refine Complex.ext ?_ ?_
          · show 1 - k p * (1 - w.re) / k p = w.re
            field_simp
            exact sub_sub_cancel _ _
          · show (m p + c p * w.im - m p) / c p = w.im
            field_simp
            exact add_sub_cancel_left _ _
      exact (h1 w).comp _ _ (hι.isLocalDiffeomorph_pageCollar hπ (J p) _)
    have him : ∀ᶠ y : ℂ in 𝓝 w, y.im ∈ Icc (-1 : ℝ) 1 :=
      Complex.continuous_im.continuousAt.eventually (Icc_mem_nhds hw.2.1 hw.2.2)
    rcases lt_or_ge (1 - δ) w.re with h1 | h1
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hl (i, true) w) ?_
      filter_upwards [him, Complex.continuous_re.continuousAt.eventually (lt_mem_nhds h1)] with y
        hy hy'
      exact (hA (i, true) y hy' hy).symm
    rcases lt_or_ge w.re δ with h2 | h2
    · have h3 : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun w : ℂ => 1 - w :=
        isLocalDiffeomorph_of_leftInverse (g := fun w => 1 - w) (contDiff_const.sub contDiff_id)
          (contDiff_const.sub contDiff_id) fun w => sub_sub_cancel 1 w
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((h3 w).comp _ _ (hl (i, false) (1 - w))) ?_
      filter_upwards [him, Complex.continuous_re.continuousAt.eventually (gt_mem_nhds h2)] with y
        hy hy'
      have h4 := hA (i, false) (1 - y) (by simpa using hy')
        ⟨by simpa using hy.2, by simp; exact neg_le.2 hy.1⟩
      rw [comp_apply, ← h4]
      simp [stripTurn]
    · let O : Set ℂ := Ioo (0 : ℝ) 1 ×ℂ Ioo (-1 : ℝ) 1
      have hO : IsOpen O := isOpen_Ioo.reProdIm isOpen_Ioo
      have hwO : w ∈ O := ⟨⟨hδ.trans_le h2, h1.trans_lt (sub_lt_self _ hδ)⟩, hw.2⟩
      have h3 : ∀ y ∈ O, (ι ∘ S i) y = (F i ∘ Complex.equivRealProdCLM) y := fun y hy =>
        hBx i y ⟨Ioo_subset_Icc_self hy.1, Ioo_subset_Icc_self hy.2⟩
      refine hι.isLocalDiffeomorphAt hO (((hF.contMDiffOn i).comp
        Complex.equivRealProdCLM.contDiff.contMDiff.contMDiffOn fun y hy => hy).congr h3) hwO ?_
      have h4 : ι ∘ S i =ᶠ[𝓝 w] F i ∘ Complex.equivRealProdCLM :=
        eventually_of_mem (hO.mem_nhds hwO) h3
      have h5 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) (F i ∘ Complex.equivRealProdCLM) w _ :=
        (((hF.contMDiffOn i).contMDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
          (show Complex.equivRealProdCLM w ∈ _ from hwO))).mdifferentiableAt
            (by simp)).hasMFDerivAt.comp w Complex.equivRealProdCLM.hasFDerivAt.hasMFDerivAt
      rw [h4.mfderiv_eq, h5.mfderiv]
      exact (hF.mfderiv_injective i _ hwO).comp Complex.equivRealProdCLM.injective
  · have h1 := congrArg ι h
    rw [hBx _ w hw, hBx _ z hz] at h1
    obtain ⟨h2, h3⟩ := hF.eq_of_apply_eq (p := (w.re, w.im)) (q := (z.re, z.im)) ⟨hw.1, hw.2⟩
      ⟨hz.1, hz.2⟩ h1
    exact ⟨h2, Complex.ext (congrArg Prod.fst h3) (congrArg Prod.snd h3)⟩
  · filter_upwards [lt_mem_nhds (show 1 - δ < (1 : ℝ) from sub_lt_self _ hδ)] with s hs u hu
    exact hA p ⟨s, u⟩ hs hu
  · refine (strip_mem_binding_iff hF i (p := (w.re, w.im)) ⟨hw.1, hw.2⟩).1 ?_
    rw [← hBx i w hw, h, hι.apply_pageCollar hπ, Complex.ofReal_im, neg_zero, Complex.ofReal_zero,
      T.core]
    exact mem_iUnion.2 ⟨j, _, rfl⟩

end IsDoublePage

end FurtherProofs.ContactClass
