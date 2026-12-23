/-
A sphere with three punctures has a chart by the plane without two points in which given ends are
met by the real axis in two rays.
-/
import Canon.Lemmas.BordismPresentation.Markings.Complete.PunctureEnds
import Canon.Lemmas.FurtherTheory.SeamSystem.Discs
import Canon.Lemmas.MarkedSurface.SphereCharts
import Canon.Lemmas.Surface.PuncturedPlaneSphere

/-!
# Pairs of pants with given ends

Let `W` be a sphere with three punctures, and let finitely many disjoint half-open annuli in `W`
be its ends.  Then `W` is the plane without the points `0`, `1`, and the real axis lies in each
annulus as the two rays over `1` and `-1`.

## Main results

* `FurtherTheory.SeamSystem.exists_pantsChart`
-/

open Set Topology Metric Surface Function
open scoped ComplexConjugate OnePoint

noncomputable section

namespace FurtherTheory.SeamSystem

/-- The discs of radius `1 / 4` round `0` and `1` and the one round infinity, on the sphere. -/
def modelDisc : Fin 3 → ℂ → OnePoint ℂ :=
  ![fun v => ((v / 4 : ℂ) : OnePoint ℂ), fun v => ((1 + v / 4 : ℂ) : OnePoint ℂ),
    fun v => MarkedSurface.sphereInv ((v / 4 : ℂ) : OnePoint ℂ)]

/-- The points of the plane in the model discs, other than the centres. -/
def modelPoint : Fin 3 → ℂ → ℂ := ![fun v => v / 4, fun v => 1 + v / 4, fun v => (v / 4)⁻¹]

/-- The points of the plane in the model discs. -/
theorem modelDisc_eq {v : ℂ} (hv : v ≠ 0) (m : Fin 3) : modelDisc m v = modelPoint m v := by
  have h4 : v / 4 ≠ 0 := div_ne_zero hv (by norm_num)
  fin_cases m
  exacts [rfl, rfl, MarkedSurface.sphereInv_coe h4]

/-- The centres of the model discs. -/
theorem modelDisc_zero :
    modelDisc 0 0 = ((0 : ℂ) : OnePoint ℂ) ∧ modelDisc 1 0 = ((1 : ℂ) : OnePoint ℂ) ∧
      modelDisc 2 0 = ∞ := by
  simp [modelDisc, MarkedSurface.sphereInv_zero]

/-- The points in the model discs are real when their parameters are. -/
theorem modelPoint_im {v : ℂ} (m : Fin 3) : (modelPoint m v).im = 0 ↔ v.im = 0 := by
  have h4 : (v / 4).im = v.im / 4 := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]
  fin_cases m
  · simp [modelPoint, h4]
  · simp [modelPoint, h4]
  · simp only [modelPoint, Fin.reduceFinMk, Matrix.cons_val, Complex.inv_im, h4, div_eq_zero_iff,
      neg_eq_zero, Complex.normSq_eq_zero]
    constructor
    · rintro ((h | h) | h)
      · exact h
      · norm_num at h
      · rw [h.resolve_right (by norm_num), Complex.zero_im]
    · exact fun h => Or.inl (Or.inl h)

/-- The model discs are disjoint discs of the sphere. -/
theorem modelDisc_spec : (∀ m, IsOpenEmbedding (modelDisc m)) ∧
    Pairwise fun l m =>
      Disjoint (modelDisc l '' closedBall 0 1) (modelDisc m '' closedBall 0 1) := by
  have h4 : IsOpenEmbedding fun v : ℂ => v / 4 := by
    simp only [div_eq_mul_inv]
    exact (Homeomorph.mulRight₀ (4 : ℂ)⁻¹ (by norm_num)).isOpenEmbedding
  have hc := OnePoint.isOpenEmbedding_coe (X := ℂ)
  have h0 : ∀ v w : ℂ, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → modelDisc 0 v ≠ modelDisc 1 w := fun v w hv hw h => by
    have h1 : v / 4 = 1 + w / 4 := OnePoint.coe_injective h
    have h2 : ‖v - w‖ ≤ 2 := (norm_sub_le v w).trans (by linarith)
    rw [show v - w = 4 by linear_combination 4 * h1] at h2
    norm_num at h2
  have hfar : ∀ v w : ℂ, ‖v‖ ≤ 5 / 4 → ‖w‖ ≤ 1 → modelDisc 2 w ≠ (v : OnePoint ℂ) :=
    fun v w hv hw h => by
      rcases eq_or_ne w 0 with rfl | hw0
      · rw [modelDisc_zero.2.2] at h
        exact OnePoint.infty_ne_coe v h
      · rw [modelDisc_eq hw0] at h
        have h1 : (w / 4)⁻¹ = v := OnePoint.coe_injective h
        have h2 : ‖v‖ = 4 / ‖w‖ := by rw [← h1, norm_inv, norm_div]; simp
        have h3 := norm_pos_iff.2 hw0
        rw [h2, div_le_iff₀ h3] at hv
        linarith
  have hn : ∀ v : ℂ, ‖v‖ ≤ 1 → ‖v / 4‖ ≤ 5 / 4 ∧ ‖1 + v / 4‖ ≤ 5 / 4 := fun v hv => by
    have h1 : ‖v / 4‖ ≤ 1 / 4 := by rw [norm_div]; norm_num; linarith
    exact ⟨by linarith, (norm_add_le _ _).trans (by rw [norm_one]; linarith)⟩
  refine ⟨fun m => ?_, fun l m hlm => disjoint_left.2 ?_⟩
  · fin_cases m
    · exact hc.comp h4
    · exact hc.comp ((Homeomorph.addLeft (1 : ℂ)).isOpenEmbedding.comp h4)
    · exact MarkedSurface.sphereInv.isOpenEmbedding.comp (hc.comp h4)
  · rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, h⟩
    rw [mem_closedBall_zero_iff] at hv hw
    fin_cases l <;> fin_cases m
    · exact hlm rfl
    · exact h0 v w hv hw h.symm
    · exact hfar _ w (hn v hv).1 hw h
    · exact h0 w v hw hv h
    · exact hlm rfl
    · exact hfar _ w (hn v hv).2 hw h
    · exact hfar _ v (hn w hw).1 hv h.symm
    · exact hfar _ v (hn w hw).2 hv h.symm
    · exact hlm rfl

/-- **Charts of pairs of pants with given ends.** -/
theorem exists_pantsChart {W : Type*} [TopologicalSpace W] (hW : IsOfType W 0 0 3) {J : Type*}
    [Finite J] {k : J → Circle × ℝ → W} (hk : ∀ j, ContinuousOn (k j) (univ ×ˢ Ioo 0 1))
    (hi : ∀ j, InjOn (k j) (univ ×ˢ Ioo 0 1))
    (hd : Pairwise fun i j => Disjoint (k i '' (univ ×ˢ Ioo 0 1)) (k j '' (univ ×ˢ Ioo 0 1)))
    (hleave : ∀ j, ∀ L : Set W, IsCompact L →
      ∃ δ > 0, ∀ z : Circle, ∀ t ∈ Ioo 0 δ, t < 1 → k j (z, t) ∉ L)
    (hcore : ∀ δ ∈ Ioc (0 : ℝ) 1, IsCompact (⋃ j, k j '' (univ ×ˢ Ioo 0 δ))ᶜ) :
    ∃ e : ({0, 1}ᶜ : Set ℂ) ≃ₜ W, ∀ j (z : Circle), ∀ t ∈ Ioo (0 : ℝ) (1 / 2),
      (e.symm (k j (z, t)) : ℂ).im = 0 ↔ (z : ℂ).im = 0 := by
  classical
  obtain ⟨D₀, P, -, -, -, hcard, ⟨e₀⟩⟩ := hW
  have hU : (⋃ j : Fin 0, D₀ j '' ball 0 1) ∪ (P : Set (standard 0)) = (P : Set (standard 0)) := by
    simp
  set e : W ≃ₜ ↥((P : Set (standard 0))ᶜ) :=
    e₀.trans (Homeomorph.setCongr (congrArg compl hU))
  have : CompactSpace (standard 0) := isCompact_iff_compactSpace.1 (isCompact_standard 0)
  have he : Continuous fun x => (e x : standard 0) := continuous_subtype_val.comp e.continuous
  have hei : Injective fun x => (e x : standard 0) := Subtype.val_injective.comp e.injective
  have hM : ∀ x : standard 0, IsPlanarAt x := fun x => StandardModel.exists_chart 0 x
  set f : W → standard 0 := fun x => e x
  -- the ends of the annuli in the sphere
  obtain ⟨E, hE, hE0, hEP, hEk⟩ := BordismPresentation.Markings.exists_endDiscs hM (P := P)
    (c := fun j => f ∘ k j) (fun j => he.comp_continuousOn (hk j)) (fun j => hei.comp_injOn (hi j))
    (fun j q _ => (e (k j q)).2) (fun i j hij => by
      simp only [image_comp]
      exact disjoint_image_of_injective hei (hd hij))
    (fun j L hL hLP => by
      obtain ⟨δ, hδ, h⟩ := hleave j (e.symm '' (Subtype.val ⁻¹' L))
        ((IsInducing.subtypeVal.isCompact_preimage' hL (by
          rw [Subtype.range_coe_subtype]
          exact fun x hx hxP => disjoint_left.1 hLP hx hxP)).image e.symm.continuous)
      exact ⟨δ, hδ, fun z t ht ht1 hL => h z t ht ht1 ⟨_, hL, e.symm_apply_apply _⟩⟩)
    (fun δ hδ => by
      have hf : f '' univ = (P : Set (standard 0))ᶜ := by
        rw [image_univ]
        exact (range_comp Subtype.val e).trans (by rw [e.range_coe, image_univ, Subtype.range_coe])
      simp only [image_comp, ← image_iUnion, ← hf, ← image_sdiff hei, ← compl_eq_univ_sdiff]
      exact (hcore δ hδ).image he)
  have hJ : Nat.card J = 3 := by
    rw [← Nat.card_range_of_injective hE0, hEP]
    simpa using hcard
  obtain ⟨σ⟩ : Nonempty (Fin 3 ≃ J) := ⟨((Finite.equivFin J).trans (finCongr hJ)).symm⟩
  have hEd : Pairwise fun i j => Disjoint (E i '' closedBall 0 1) (E j '' closedBall 0 1) := by
    intro i j hij
    refine disjoint_left.2 ?_
    rintro _ ⟨v, -, rfl⟩ ⟨w, -, h⟩
    have hmem : ∀ i, E i 0 ∈ (P : Set (standard 0)) := fun i => hEP ▸ mem_range_self i
    have hu : ∀ {u : ℂ}, u ≠ 0 → (Jordan.dir u, BordismPresentation.Markings.height u) ∈
        univ ×ˢ Ioo (0 : ℝ) 1 := fun hu => ⟨mem_univ _, BordismPresentation.Markings.height_mem hu⟩
    rcases eq_or_ne v 0 with rfl | hv <;> rcases eq_or_ne w 0 with rfl | hw
    · exact hij (hE0 h.symm)
    · rw [hEk j w hw] at h
      exact (e (k j _)).2 (h ▸ hmem i)
    · rw [hEk i v hv] at h
      exact (e (k i _)).2 (h ▸ hmem j)
    · rw [hEk j w hw, hEk i v hv] at h
      exact disjoint_left.1 (hd hij) (mem_image_of_mem _ (hu hv))
        (hei h ▸ mem_image_of_mem _ (hu hw))
  obtain ⟨F, L, hL, hF⟩ := exists_homeomorph_discs (g := 0) (M := OnePoint ℂ) (N := standard 0)
    (D := modelDisc) (E := fun m => E (σ m))
    ⟨(onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])).trans
      (Homeomorph.setCongr standard_zero_eq_sphere.symm)⟩ ⟨Homeomorph.refl _⟩ modelDisc_spec.1
    (fun m => hE _) modelDisc_spec.2 fun l m hlm => hEd (σ.injective.ne hlm)
  have hF0 : ∀ m, F (modelDisc m 0) = E (σ m) 0 := fun m => by
    rw [hF m 0 (by simp)]
    congr 1
    rcases hL m with h | h <;> simp [h]
  have hFP : ∀ {x}, F x ∈ (P : Set (standard 0)) ↔
      x = ((0 : ℂ) : OnePoint ℂ) ∨ x = ((1 : ℂ) : OnePoint ℂ) ∨ x = ∞ := fun {x} => by
    rw [← hEP, ← modelDisc_zero.1, ← modelDisc_zero.2.1, ← modelDisc_zero.2.2]
    simp only [← F.injective.eq_iff, hF0, mem_range]
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨m, rfl⟩ := σ.surjective j
      fin_cases m
      exacts [Or.inl hj.symm, Or.inr (Or.inl hj.symm), Or.inr (Or.inr hj.symm)]
    · rintro (h | h | h)
      exacts [⟨_, h.symm⟩, ⟨_, h.symm⟩, ⟨_, h.symm⟩]
  have hnot : ∀ z : ({0, 1}ᶜ : Set ℂ), F ((z : ℂ) : OnePoint ℂ) ∈ (P : Set (standard 0))ᶜ := by
    intro z hz
    rcases hFP.1 hz with h | h | h
    · exact z.2 (Or.inl (OnePoint.coe_injective h))
    · exact z.2 (Or.inr (OnePoint.coe_injective h))
    · exact OnePoint.coe_ne_infty _ h
  let G : ({0, 1}ᶜ : Set ℂ) → W := fun z => e.symm ⟨F ((z : ℂ) : OnePoint ℂ), hnot z⟩
  have hG : IsEmbedding G := e.symm.isEmbedding.comp ((F.isEmbedding.comp
    (OnePoint.isOpenEmbedding_coe.isEmbedding.comp IsEmbedding.subtypeVal)).codRestrict _ hnot)
  have hGs : Surjective G := fun x => by
    obtain ⟨y, hy⟩ := F.surjective (e x)
    have hyP : F y ∉ (P : Set (standard 0)) := hy ▸ (e x).2
    rw [hFP, not_or, not_or] at hyP
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hyP.2.2
    refine ⟨⟨z, ?_⟩, ?_⟩
    · rintro (rfl | rfl)
      exacts [hyP.1 rfl, hyP.2.1 rfl]
    · exact e.injective (Subtype.ext (by simpa [G] using hy))
  refine ⟨hG.toHomeomorphOfSurjective hGs, fun j z t ht => ?_⟩
  have ht1 : 0 < 1 - t := by linarith [ht.2]
  have hr : 0 < t / (1 - t) := div_pos ht.1 ht1
  obtain ⟨m, rfl⟩ := σ.surjective j
  set v : ℂ := ((t / (1 - t) : ℝ) : ℂ) * z with hv
  have hv0 : v ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero z)
  have hvn : ‖v‖ = t / (1 - t) := by
    rw [hv, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le]
  obtain ⟨-, hLL, hLn⟩ := conj_or_id (hL m)
  have hw0 : L m v ≠ 0 := fun h => hv0 (norm_eq_zero.1 (by rw [← hLn, h, norm_zero]))
  have hw : F (modelPoint m (L m v) : OnePoint ℂ) = e (k (σ m) (z, t)) := by
    rw [← modelDisc_eq hw0, hF m _ (by rw [hLn, hvn, div_le_one ht1]; linarith [ht.2]), hLL,
      hEk _ v hv0, hv, Jordan.dir_ofReal_mul hr]
    have : BordismPresentation.Markings.height v = t := by
      rw [BordismPresentation.Markings.height, hvn]
      field_simp
      ring
    rw [← hv, this]
    rfl
  have hmem : modelPoint m (L m v) ∈ ({0, 1}ᶜ : Set ℂ) := by
    have h : F (modelPoint m (L m v) : OnePoint ℂ) ∉ (P : Set (standard 0)) := hw ▸ (e _).2
    rw [hFP, not_or, not_or] at h
    rintro (h' | h')
    exacts [h.1 (congrArg _ h'), h.2.1 (congrArg _ h')]
  have hs : (hG.toHomeomorphOfSurjective hGs).symm (k (σ m) (z, t)) = ⟨_, hmem⟩ := by
    rw [Homeomorph.symm_apply_eq]
    exact e.injective (Subtype.ext (by simpa [G] using hw.symm))
  rw [hs, modelPoint_im]
  have hLi : (L m v).im = 0 ↔ v.im = 0 := by
    rcases hL m with h | h <;> simp [h]
  rw [hLi, hv, Complex.im_ofReal_mul, mul_eq_zero, or_iff_right hr.ne']

end FurtherTheory.SeamSystem
