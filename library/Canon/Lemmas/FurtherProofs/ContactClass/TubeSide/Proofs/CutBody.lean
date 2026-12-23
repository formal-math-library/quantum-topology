/-
A weak compression body cut along the slab of a handle cut.
-/
import Canon.Bridge.Proofs.KneserMilnor.PlanarCut
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.Connected
import Canon.Lemmas.FurtherProofs.ContactClass.TubeSide.Proofs.SlabCut

/-!
# Handle cuts of weak compression bodies

Let a side in a three-manifold be a weak compression body in a piece of the manifold.  If it is cut
along a meridian disc whose edge is the first circle, the cut side is a weak compression body with
one circle less.

## Main result

* `FurtherProofs.ContactClass.isWeakCompressionBody_of_isHandleCut`
-/

noncomputable section

open Set Metric Topology BorderedFloer Canon.Chartwise FloerTheory.BorderedUniqueness
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

/-- The line over each point of a space is squeezed into `(-σ, σ)`, with `±1` going to the given
heights `±T`. -/
theorem exists_fibreSqueeze {X : Type*} [TopologicalSpace X] {T : X → ℝ} (hT : Continuous T) {σ : ℝ}
    (hTσ : ∀ x, T x ∈ Ioo 0 σ) : ∃ F : X × ℝ → ℝ, IsOpenEmbedding (fun p => (p.1, F p)) ∧
      (range fun p => (p.1, F p)) = univ ×ˢ Ioo (-σ) σ ∧ (∀ p, |F p| < T p.1 ↔ |p.2| < 1) ∧
      (∀ p, |F p| = T p.1 ↔ |p.2| = 1) ∧ ∀ x, F (x, 0) = 0 := by
  have hD : ∀ (x : X) (t : ℝ), 0 < σ - T x + T x * |t| := fun x t =>
    add_pos_of_pos_of_nonneg (sub_pos.2 (hTσ x).2) (mul_nonneg (hTσ x).1.le (abs_nonneg t))
  let F : X × ℝ → ℝ := fun p => σ * T p.1 * p.2 / (σ - T p.1 + T p.1 * |p.2|)
  let G : X × ℝ → ℝ := fun p => (σ - T p.1) * p.2 / (T p.1 * (σ - |p.2|))
  have hF : ∀ p, |F p| = σ * T p.1 * |p.2| / (σ - T p.1 + T p.1 * |p.2|) := fun p => by
    have h1 := (hTσ p.1).1
    rw [abs_div, abs_mul, abs_of_pos (hD _ _), abs_of_pos (mul_pos (h1.trans (hTσ p.1).2) h1)]
  have hFσ : ∀ p, |F p| < σ := fun p => by
    have h1 := hTσ p.1
    rw [hF, div_lt_iff₀ (hD _ _)]
    nlinarith [h1.1, h1.2]
  let e : OpenPartialHomeomorph (X × ℝ) (X × ℝ) :=
    { toFun := fun p => (p.1, F p)
      invFun := fun p => (p.1, G p)
      source := univ
      target := univ ×ˢ Ioo (-σ) σ
      map_source' := fun p _ => ⟨trivial, abs_lt.1 (hFσ p)⟩
      map_target' := fun _ _ => trivial
      left_inv' := fun p _ => Prod.ext rfl (by
        have h1 := hTσ p.1
        have h2 := hD p.1 p.2
        have h3 : σ - T p.1 ≠ 0 := (sub_pos.2 h1.2).ne'
        have h4 : σ - |F p| = σ * (σ - T p.1) / (σ - T p.1 + T p.1 * |p.2|) := by
          rw [hF]
          field_simp
          ring
        have h5 := (h1.1.trans h1.2).ne'
        have h6 := h1.1.ne'
        show (σ - T p.1) * F p / (T p.1 * (σ - |F p|)) = p.2
        rw [h4]
        simp only [F]
        field_simp)
      right_inv' := fun p hp => Prod.ext rfl (by
        have h1 := hTσ p.1
        have h2 : 0 < σ - |p.2| := sub_pos.2 (abs_lt.2 hp.2)
        have h3 : 0 < σ - T p.1 := sub_pos.2 h1.2
        have h4 : σ - T p.1 + T p.1 * |G p| = σ * (σ - T p.1) / (σ - |p.2|) := by
          have h6 := h1.1.ne'
          simp only [G]
          rw [abs_div, abs_mul, abs_of_pos h3, abs_of_pos (mul_pos h1.1 h2)]
          field_simp
          exact sub_add_cancel _ _
        have h5 := (h1.1.trans h1.2).ne'
        have h6 := h1.1.ne'
        show σ * T p.1 * G p / (σ - T p.1 + T p.1 * |G p|) = p.2
        rw [h4]
        simp only [G]
        field_simp)
      open_source := isOpen_univ
      open_target := isOpen_univ.prod isOpen_Ioo
      continuousOn_toFun := by
        refine (continuous_fst.prodMk (Continuous.div (by fun_prop) (by fun_prop)
          fun p => (hD p.1 p.2).ne')).continuousOn
      continuousOn_invFun := by
        refine continuousOn_fst.prodMk (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_)
        exact (mul_pos (hTσ p.1).1 (sub_pos.2 (abs_lt.2 hp.2))).ne' }
  refine ⟨F, e.isOpenEmbedding rfl, image_univ.symm.trans e.image_source_eq_target, fun p => ?_,
    fun p => ?_, fun x => by simp [F]⟩
  · have h1 := hTσ p.1
    rw [hF, div_lt_iff₀ (hD _ _)]
    constructor <;> intro h <;> nlinarith [h1.1, h1.2, mul_pos h1.1 (sub_pos.2 h1.2)]
  · have h1 := hTσ p.1
    rw [hF, div_eq_iff (hD _ _).ne']
    constructor <;> intro h <;> nlinarith [h1.1, h1.2, mul_pos h1.1 (sub_pos.2 h1.2)]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {h h₁ : M → ℝ}

/-- A handle cut takes from the side the points of the solid cylinder below the handle's height. -/
theorem handleCut_iff {e : OpenPartialHomeomorph (ℂ × ℝ) M} {τ : ℝ} (hcut : IsHandleCut h e τ h₁)
    (he : IsMeridianChart h e) (x : M) :
    (0 ≤ h₁ x ↔ 0 ≤ h x ∧ x ∉ e '' {p | ‖p.1‖ ≤ 1 ∧ |p.2| < handleHeight τ p.1}) ∧
      (h₁ x = 0 ↔ (h x = 0 ∧ x ∉ e '' {p | ‖p.1‖ ≤ 1 ∧ |p.2| < handleHeight τ p.1}) ∨
        x ∈ e '' {p | ‖p.1‖ ≤ 1 ∧ |p.2| = handleHeight τ p.1}) := by
  have hτ := hcut.pos
  have hA : ∀ p : ℂ × ℝ, ‖p.1‖ ≤ 1 → |p.2| ≤ handleHeight τ p.1 → p ∈ slab τ := fun p h1 h2 =>
    ⟨mem_closedBall_zero_iff.2 (le_add_of_le_of_nonneg h1 hτ.le), abs_le.1
        (h2.trans (handleHeight_mem hτ h1).2)⟩
  have hlt : {p : ℂ × ℝ | ‖p.1‖ ≤ 1 ∧ |p.2| < handleHeight τ p.1} ⊆ slab τ := fun p hp =>
    hA p hp.1 hp.2.le
  have heq : {p : ℂ × ℝ | ‖p.1‖ ≤ 1 ∧ |p.2| = handleHeight τ p.1} ⊆ slab τ := fun p hp =>
    hA p hp.1 hp.2.le
  by_cases hx : x ∈ e '' slab τ
  · obtain ⟨p, hp, rfl⟩ := hx
    have hp' := hcut.slab_subset hp
    rw [e.injOn.mem_image_iff (hlt.trans hcut.slab_subset) hp',
      e.injOn.mem_image_iff (heq.trans hcut.slab_subset) hp', KneserMilnor.nonneg_cut_iff hcut hp',
      he.nonneg_iff hp', he.eq_zero_iff p hp', hcut.eq_zero_iff_chart p hp']
    simp only [mem_ofPred_eq]
    by_cases h1 : ‖p.1‖ ≤ 1
    · simp [KneserMilnor.handleModel_eq_zero_iff hτ h1, h1, or_comm]
    · have h2 : handleModel τ p < 0 := (handleModel_le τ p).trans_lt (by nlinarith)
      simp [h1, (not_le.1 h1).ne', h2.ne]
  · have h1 := fun h' => hx (image_mono hlt h')
    have h2 := fun h' => hx (image_mono heq h')
    rw [KneserMilnor.nonneg_iff_of_notMem hcut hx, hcut.eq_zero_iff x hx]
    exact ⟨(and_iff_left h1).symm, ((or_iff_left h2).trans (and_iff_left h1)).symm⟩

/-- **A handle cut of a weak compression body.** If a side is a weak compression body in a piece
`E` of the manifold, its cut along a disc with the first circle as edge is one with the remaining
circles. -/
theorem isWeakCompressionBody_of_isHandleCut [T2Space M] {E : Set M}
    [ChartedSpace (EuclideanHalfSpace 3) E] {φ : ℝ × ℝ → E} (hφ : IsBorderedStructure ((𝓡∂ 3).boundary E) φ)
    {n : ℕ} {a : Fin (n + 1) → Circle → E} {l : Fin 2 → Circle → E}
    (hW : IsWeakCompressionBody ((𝓡∂ 3).boundary E) φ (n + 1) {x | 0 ≤ h x} {x | h x = 0} a l)
    {e : OpenPartialHomeomorph (ℂ × ℝ) M} (he : IsMeridianChart h e) {τ : ℝ}
    (hcut : IsHandleCut h e τ h₁)
    (heE : ∀ x ∈ e.target, ∃ y : E, y = x ∧ y ∉ (𝓡∂ 3).boundary E)
    (hea : (fun z => e (z, 0)) '' sphere 0 1 = range fun u => (a 0 u : M))
    (ha : ∀ (i : Fin n) u, ∀ p ∈ e.source, ‖p.1‖ = 1 → e p ≠ a i.succ u)
    (hl : ∀ s u, ∀ p ∈ e.source, ‖p.1‖ = 1 → e p ≠ l s u) :
    IsWeakCompressionBody ((𝓡∂ 3).boundary E) φ n {x | 0 ≤ h₁ x} {x | h₁ x = 0}
      (fun i => a i.succ) l := by
  have hτ := hcut.pos
  obtain ⟨σ, hτσ, hσ'⟩ := KneserMilnor.exists_larger_slab hcut.slab_subset hτ
  have hσ : band σ ⊆ e.source :=
    (prod_mono_left (closedBall_subset_closedBall
        (le_add_of_nonneg_right (hτ.le.trans hτσ.le)))).trans hσ'
  have hT : ∀ z : closedBall (0 : ℂ) 1, handleHeight τ z ∈ Ioc 0 τ := fun z =>
    handleHeight_mem hτ (mem_closedBall_zero_iff.1 z.2)
  obtain ⟨F, hF, hFr, hF1, hF2, hF0⟩ := exists_fibreSqueeze
    (continuousOn_iff_continuous_domRestrict.1 continuousOn_handleHeight)
    fun z => ⟨(hT z).1, (hT z).2.trans_lt hτσ⟩
  let q : closedBall (0 : ℂ) 1 × ℝ → ℂ × ℝ := fun p => (p.1, F p)
  have hqb : ∀ p, q p ∈ band σ := fun p =>
    ⟨p.1.2, Ioo_subset_Icc_self (hFr.le (mem_range_self p)).2⟩
  have hqs : ∀ p, q p ∈ e.source := fun p => hσ (hqb p)
  have hsurj : ∀ p : ℂ × ℝ, ‖p.1‖ ≤ 1 → p.2 ∈ Ioo (-σ) σ → ∃ r, q r = p := fun p h1 h2 => by
    obtain ⟨r, hr⟩ := hFr.ge (show ((⟨p.1, mem_closedBall_zero_iff.2 h1⟩ : closedBall (0 : ℂ) 1),
      p.2) ∈ _ from ⟨trivial, h2⟩)
    exact ⟨r, congrArg (fun w : closedBall (0 : ℂ) 1 × ℝ => ((w.1 : ℂ), w.2)) hr⟩
  have hqE : ∀ p, e (q p) ∈ E := fun p => by
    obtain ⟨y, hy, -⟩ := heE _ (e.map_source (hqs p))
    exact hy ▸ y.2
  have hq : IsEmbedding fun p => e (q p) := e.isOpenEmbedding_restrict.isEmbedding.comp
    (((IsEmbedding.subtypeVal.prodMap IsEmbedding.id).comp hF.isEmbedding).codRestrict _ hqs)
  let Φ : closedBall (0 : ℂ) 1 × ℝ → ↥{x : E | 0 ≤ h x} := fun p =>
    ⟨⟨e (q p), hqE p⟩, (he.nonneg_iff (hqs p)).2 (mem_closedBall_zero_iff.1 p.1.2)⟩
  have hΦ : IsOpenEmbedding Φ := by
    refine ⟨.of_comp ((hq.continuous.subtype_mk _).subtype_mk _)
      (continuous_subtype_val.comp continuous_subtype_val) hq, ?_⟩
    convert (he.isOpen_preimage_band hσ subset_rfl le_rfl).preimage
      (show Continuous fun x : ↥{x : E | 0 ≤ h x} => (⟨x, x.2⟩ : ↥{x : M | 0 ≤ h x}) by fun_prop)
      using 1
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨q p, ⟨p.1.2, (hFr.le (mem_range_self p)).2⟩, rfl⟩
    · rintro ⟨p, hp, hpx⟩
      obtain ⟨r, rfl⟩ := hsurj p (mem_closedBall_zero_iff.1 hp.1) hp.2
      exact ⟨r, Subtype.ext (Subtype.ext hpx)⟩
  have hΦS : ∀ p, h (e (q p)) = 0 ↔ ‖(p.1 : ℂ)‖ = 1 := fun p => he.eq_zero_iff _ (hqs p)
  have key := hW.cut hφ (hW.isConnected_compl hφ) hΦ (fun p hp => ?_) hΦS ?_ ?_ ?_
  · have himg : ∀ P : ℝ → ℝ → Prop, (∀ p, P |F p| (handleHeight τ p.1) ↔ P |p.2| 1) →
        (∀ x y, P x y → x ≤ y) → ∀ x : E, (∃ w : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1,
          P |(w.2 : ℝ)| 1 ∧ (Φ (w.1, w.2) : E) = x) ↔
        (x : M) ∈ e '' {p | ‖p.1‖ ≤ 1 ∧ P |p.2| (handleHeight τ p.1)} := by
      refine fun P hP hle x => ⟨?_, ?_⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨q (w.1, w.2), ⟨mem_closedBall_zero_iff.1 w.1.2, (hP _).2 hw⟩, rfl⟩
      · rintro ⟨p, ⟨h1, h2⟩, hx⟩
        obtain ⟨r, rfl⟩ := hsurj p h1
          (abs_lt.1 ((hle _ _ h2).trans_lt ((handleHeight_mem hτ h1).2.trans_lt hτσ)))
        have h3 := (hP r).1 h2
        exact ⟨(r.1, ⟨r.2, abs_le.1 (hle _ _ h3)⟩), h3, Subtype.ext hx⟩
    have hlow := fun x => not_congr (himg (· < ·) hF1 (fun _ _ => le_of_lt) x).symm
    convert key using 1
    · exact Set.ext fun x => (handleCut_iff hcut he x).1.trans (and_congr_right' (hlow x))
    · exact Set.ext fun x => (handleCut_iff hcut he x).2.trans
        (or_congr (and_congr_right' (hlow x)) (himg (· = ·) hF2 (fun _ _ => le_of_eq) x).symm)
  · obtain ⟨y, hy, hyb⟩ := heE _ (e.map_source (hqs p))
    exact hyb ((Subtype.ext hy : y = (Φ p : E)) ▸ hp)
  · refine Subtype.val_injective.image_injective ?_
    rw [← range_comp, ← range_comp]
    refine Eq.trans ?_ hea
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u, mem_sphere_zero_iff_norm.2 (Circle.norm_coe u),
        congrArg (fun t => e ((u : ℂ), t)) (hF0 _).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, congrArg (fun t => e (z, t)) (hF0 _)⟩
  · rintro i p ⟨u, hu⟩
    exact ha i u _ (hqs p) ((hΦS p).1 (show (Φ p : E) ∈ {x : E | h x = 0} from
      hu ▸ (hW.curve_isEmbedding.1 i.succ).2 (mem_range_self u)))
      (congrArg Subtype.val hu).symm
  · rintro s p ⟨u, hu⟩
    exact hl s u _ (hqs p) ((hΦS p).1 (show (Φ p : E) ∈ {x : E | h x = 0} from
      hu ▸ (hW.curve_isEmbedding.2 s).2 (mem_range_self u)))
      (congrArg Subtype.val hu).symm

end FurtherProofs.ContactClass

end
