/-
Open books have the Heegaard diagrams of their arcs.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.GluedBook
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.GluedCode
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.TurnedFan
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.TurnedPresented
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.TurnedZeros

/-!
# Heegaard diagrams of open books

The open book whose monodromy is the end of an isotopy of the page has the Heegaard diagram of the
arcs of the isotopy, if the open book with trivial monodromy has a framed Heegaard diagram.

## Main results

* `FurtherProofs.KuperbergHennings.TrivialBookDiagram.exists_hasArcDiagram`.
-/

open Set Filter Topology Kuperberg
open scoped Manifold ContDiff Real
open Complex (I)
open FarFloer.Contact (spaceCoord)

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {n m : ℕ} {Ψ : PageIsotopy n} {line image : Fin m → Fin n} {height depth : Fin m → ℝ}
  {lineList imageList : Fin n → List (Fin m)} {number : Fin m → ℤ}

/-- **The Heegaard diagram of an open book**: its circles cross as the arcs of the page do. -/
theorem TrivialBookDiagram.exists_hasArcDiagram (D : TrivialBookDiagram n) (hn : 0 < n)
    (h : IsArcCode Ψ line image height depth lineList imageList number) :
    ∃ X : BordismB.ClosedOrientedManifold 3, IsOrientedBook n (Ψ.toFun 1) X.orientation ∧
      HasArcDiagram line image lineList imageList number X.orientation := by
  obtain ⟨Θ, hΘ⟩ := D.upper_fan
  obtain ⟨ε, U, hε, hε', hU, hsub, hvert⟩ := D.exists_isOpen_vertical hΘ
    ((D.isIndexTwoChart.1.1.continuous.comp (continuous_const.add continuous_id)).continuousAt)
    (D.chart_notMem _)
  obtain ⟨G, N, j₁, j₂, k, F, H⟩ := D.exists_isTurnedGluing Ψ hn hε hε'
  have hL := H.isLevelGluing
  refine ⟨N, D.isOrientedBook Ψ (half_pos hε) hL, ?_⟩
  choose b hb hb' hb₁ hb₀ hbN using h.exists_angle
  choose s₀ s₁ a ϑl ψl ψl₀ ml ml' hl hl₀ hl₁ hlr hlm using H.exists_lower_rotation
  have hup := fun j => H.exists_upper_rotation j (hb j) (hb' j) (hb₁ j) (hb₀ j)
  choose t₀ t₁ y ϑu ψu ψu₀ mu mu' hu hu₀ hu₁ hur hum using hup
  have hheight : ∀ x, 1 / 15 ≤ height x ∧ height x ≤ 1 := fun x => by
    have h1 := abs_of_add_mul_I_mem_movedPart (h.mem_movedPart x).1
    rwa [abs_of_pos (h.height_pos x)] at h1
  have hdepth : ∀ x, 1 / 15 ≤ depth x ∧ depth x ≤ 1 := fun x => by
    have h1 := abs_of_add_mul_I_mem_movedPart (h.mem_movedPart x).2
    rwa [abs_neg, abs_of_pos (h.depth_pos x)] at h1
  have hs : ∀ x, ∃ t ∈ Ioo (s₀ (line x)) (s₁ (line x)), a (line x) t = height x := fun x => by
    have h1 := (abs_lt.1 (hl₁ (line x))).2
    obtain ⟨t, ht, hta⟩ := (hl (line x)).exists_eq ((hheight x).2.trans (hl₀ (line x)).le)
      (h1.le.trans (hheight x).1)
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, hta⟩
    · rintro rfl
      linarith [hl₀ (line x), (hheight x).2]
    · rintro rfl
      linarith [(hheight x).1]
  have ht : ∀ x, ∃ t ∈ Ioo (t₀ (image x)) (t₁ (image x)), y (image x) t = -depth x := fun x => by
    have h1 := (abs_lt.1 (hu₀ (image x))).1
    have h2 := hdepth x
    have h3 := hu₁ (image x)
    obtain ⟨t, ht, hta⟩ := (hu (image x)).exists_eq (s := -depth x) (by linarith) (by linarith)
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, hta⟩
    · rintro rfl
      linarith
    · rintro rfl
      linarith
  choose s hs hsa using hs
  choose t ht hta using ht
  have hst : ∀ x, Ψ.toFun 1 ((image x).val + y (image x) (t x) * I) =
      (line x).val + a (line x) (s x) * I := fun x => by
    rw [hta, hsa, ← h.toFun_eq x]
    push_cast
    rw [neg_mul, sub_eq_add_neg]
  have hmem₁ : ∀ x, ((line x).val + a (line x) (s x) * I : ℂ) ∈ movedPart n := fun x => by
    rw [hsa]
    exact (h.mem_movedPart x).1
  have hmem₂ : ∀ x, ((image x).val + y (image x) (t x) * I : ℂ) ∈ movedPart n := fun x => by
    rw [hta]
    exact (h.mem_movedPart x).2
  have hderiv : ∀ x, (deriv (fun r : ℝ => Ψ.toFun 1 ((image x).val + r * I))
      (y (image x) (t x))).re ≠ 0 ∧ (deriv (fun r : ℝ => Ψ.toFun 1 ((image x).val + r * I))
      (y (image x) (t x))).im = 0 := fun x => by
    have h1 := hb' (image x) (y (image x) (t x))
    have h2 : deriv (fun r : ℝ => Ψ.toFun 1 ((image x).val + r * I)) (y (image x) (t x)) ≠ 0 := by
      exact_mod_cast Ψ.deriv_line_ne_zero (image x).val (y (image x) (t x))
    have h3 : b (image x) (y (image x) (t x)) = -(number x * π) := by
      rw [hta, hbN _ x rfl, mul_comm]
    rw [h3] at h1
    rw [h1, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg, Real.sin_int_mul_pi, neg_zero,
      mul_zero, Real.cos_int_mul_pi]
    exact ⟨mul_ne_zero (norm_ne_zero_iff.2 h2) (zpow_ne_zero _ (by norm_num)), rfl⟩
  have hcross := fun x => H.exists_isHeegaardCrossing (hl (line x)) (hu (image x)) (hs x) (ht x)
    (hst x) (hderiv x).1
  choose σ hσ using hcross
  have hpt : ∀ x, (j₂ ∘ D.upper (image x)) (Circle.exp (t x)) =
      (j₁ ∘ D.lower (line x)) (Circle.exp (s x)) := fun x => by
    rw [H.upper_eq (hu (image x)) (Ioo_subset_Icc_self (ht x)), hst x]
    exact_mod_cast (congrArg j₁ ((hl (line x)).apply_eq _ (Ioo_subset_Icc_self (hs x)))).symm
  have hIoo₁ : ∀ x, s x ∈ Ioo 0 (2 * π) := fun x =>
    Ioo_subset_Ioo (hl (line x)).pos.le (hl (line x)).lt_two_pi.le (hs x)
  have hIoo₂ : ∀ x, t x ∈ Ioo 0 (2 * π) := fun x =>
    Ioo_subset_Ioo (hu (image x)).pos.le (hu (image x)).lt_two_pi.le (ht x)
  have hfan := H.isTurn.isFan H.lt hΘ hU hsub hvert
  refine ⟨F, {q | k q ≤ 0}, {q | 0 ≤ k q}, fun i => j₁ ∘ D.lower i, fun i => j₂ ∘ D.upper i,
    fun x => number x + 2 * (ml (line x) + -mu (image x)),
    fun x => (⌊-(1 / 4 + ml' (line x) : ℝ)⌋ - ⌊-ψl₀ (line x)⌋) +
      -(⌊-(1 / 4 + mu' (image x) : ℝ)⌋ - ⌊-ψu₀ (image x)⌋), ml, fun j => -mu j,
    fun i => ⌊-(1 / 4 + ml' i : ℝ)⌋ - ⌊-ψl₀ i⌋, fun j => -(⌊-(1 / 4 + mu' j : ℝ)⌋ - ⌊-ψu₀ j⌋),
    ⟨H.isFraming, hL.isHeegaardDiagram D.contMDiff_level.continuous (half_pos hε)
      D.isHeegaardDiagram, k, hL.contMDiff, rfl, rfl, fun p hp => H.exists_frameGradient_ne_zero hp,
      ϑl, ψl, ϑu, ψu, ψl₀, ψu₀, fun i => ⟨hlr i, ⟨0, by norm_num⟩, (H.exists_isBaseChart i).1⟩,
      fun j => ⟨hur j, ⟨0, by norm_num⟩, (H.exists_isBaseChart j).2⟩,
      ⟨σ, line, image, s, t, fun x => ⟨⟨_, ⟨hIoo₁ x, rfl⟩, hIoo₂ x, hpt x⟩, hσ x,
        H.inner_frameVelocity (hl _) (hu _) (hs x) (ht x) (hmem₁ x) (hmem₂ x) (hderiv x).2, ?_, ?_,
        ?_⟩, fun x x' hxx => ?_, fun i j z w hzw => ?_, fun i => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩⟩,
      H.exists_isIndexTwoChart⟩, H.isPresented ⟨Θ, hfan⟩, fun x => ⟨rfl, rfl⟩⟩
  · have h1 := (hlm (line x) (s x) (hs x) (by rw [hsa]; exact hheight x)).1
    have h2 := (hum (image x) (t x) (ht x) (by
      rw [hta]
      exact ⟨neg_le_neg (hdepth x).2, neg_le_neg (hdepth x).1⟩)).1
    rw [hta, hbN _ x rfl] at h2
    have := Real.pi_ne_zero
    rw [h1, h2]
    push_cast
    field_simp
    ring
  · intro z hz
    rw [(hlm (line x) (s x) (hs x) (by rw [hsa]; exact hheight x)).2] at hz
    have h1 : (1 : ℝ) = ((4 * (z - ml' (line x)) : ℤ) : ℝ) := by
      push_cast
      linarith
    have h2 : (1 : ℤ) = 4 * (z - ml' (line x)) := by exact_mod_cast h1
    omega
  · rw [(hlm (line x) (s x) (hs x) (by rw [hsa]; exact hheight x)).2,
      (hum (image x) (t x) (ht x) (by
        rw [hta]
        exact ⟨neg_le_neg (hdepth x).2, neg_le_neg (hdepth x).1⟩)).2]
    ring
  · have h1 : ∀ x, (j₁ ∘ D.lower (line x)) (Circle.exp (s x)) =
        (j₁ ∘ D.slabChart) (spaceCoord.symm ((line x).val + height x * I, 0)) := fun x => by
      rw [← hsa x]
      exact_mod_cast congrArg j₁ ((hl (line x)).apply_eq _ (Ioo_subset_Icc_self (hs x)))
    have h2 : ∀ x, spaceCoord.symm ((line x).val + height x * I, (0 : ℝ)) ∈
        slabBox D.region (ε / 2) := fun x =>
      ⟨D.movedPart_subset (h.mem_movedPart x).1, abs_zero.trans_lt (half_pos hε)⟩
    have h3 := congrArg Prod.fst (spaceCoord.symm.injective
      (H.isSlabChart.injOn (h2 x) (h2 x') ((h1 x).symm.trans (hxx.trans (h1 x')))))
    refine h.label_injective x x' (Fin.ext ?_) ?_
    · have h4 := congrArg Complex.re h3
      simpa using h4
    · have h4 := congrArg Complex.im h3
      simpa using h4
  · obtain ⟨s', hs', t', ht', hz, hs'K, ht'K, hst'⟩ := H.exists_of_eq (hl i) (hu j) hzw
    have h1 := (abs_of_add_mul_I_mem_movedPart hs'K).1
    have h2 := (abs_of_add_mul_I_mem_movedPart ht'K).1
    have h3 := (hl i).strictAntiOn.antitoneOn hs' (right_mem_Icc.2 (hl i).lt.le) hs'.2
    have h4 := (hu j).strictAntiOn.antitoneOn (left_mem_Icc.2 (hu j).lt.le) ht' ht'.1
    have h5 : 0 < a i s' := by
      rcases le_abs.1 h1 with h6 | h6 <;> linarith [(abs_lt.1 (hl₁ i)).1]
    have h6 : 0 < -y j t' := by
      rcases le_abs.1 h2 with h7 | h7 <;> linarith [(abs_lt.1 (hu₀ j)).2]
    obtain ⟨x, rfl, hx, -, -⟩ := h.exists_label i j (a i s') (-y j t') h5 h6 (by
      rw [← hst']
      push_cast
      rw [neg_mul, sub_neg_eq_add])
    refine ⟨x, ?_⟩
    rw [← hz, (hl (line x)).strictAntiOn.injOn (Ioo_subset_Icc_self (hs x)) hs' ((hsa x).trans hx)]
  · refine List.pairwise_reverse.2 ((h.pairwise_lineList i).imp_of_mem fun {x x'} hx hx' hlt => ?_)
    obtain rfl := (h.mem_lineList i x).1 hx
    have h1 := (h.mem_lineList _ x').1 hx'
    have h2 := hs x'
    have h3 := hsa x'
    rw [h1] at h2 h3
    exact ((hl (line x)).strictAntiOn.lt_iff_gt (Ioo_subset_Icc_self (hs x))
      (Ioo_subset_Icc_self h2)).1 (by rw [hsa, h3]; exact hlt)
  · exact fun x => List.mem_reverse.trans (h.mem_lineList i x)
  · refine List.pairwise_reverse.2 ((h.pairwise_imageList j).imp_of_mem fun {x x'} hx hx' hlt => ?_)
    obtain rfl := (h.mem_imageList j x).1 hx
    have h1 := (h.mem_imageList _ x').1 hx'
    have h2 := ht x'
    have h3 := hta x'
    rw [h1] at h2 h3
    exact ((hu (image x)).strictAntiOn.lt_iff_gt (Ioo_subset_Icc_self (ht x))
      (Ioo_subset_Icc_self h2)).1 (by rw [hta, h3]; exact neg_lt_neg hlt)
  · exact fun x => List.mem_reverse.trans (h.mem_imageList j x)

end FurtherProofs.KuperbergHennings
