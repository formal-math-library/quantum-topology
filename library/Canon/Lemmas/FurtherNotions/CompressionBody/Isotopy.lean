/-
Isotopic circles have diffeomorphic compression bodies.
-/
import Canon.Lemmas.FurtherNotions.CompressionBody.Basic
import Canon.Lemmas.FurtherNotions.CompressionBody.Push

/-!
# Diffeomorphisms of compression bodies from isotopies of the surface

An isotopy of a surface that carries the tubes of a family of circles, near the circles, to those
of another family, pushed along the upper half of the product, extends over the handles.  It gives
a diffeomorphism of the compression bodies that is the identity of the bottom, and of the product
over the complement of a compact set.

## Main definitions

* `FurtherNotions.CompressionBody.IsEquivalent C C'`: there is a diffeomorphism of this kind.

## Main results

* `FurtherNotions.CompressionBody.isEquivalent_of_isotopy`.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherNotions

/-- Reflections of the tube of a circle come from automorphisms of the handle. -/
theorem exists_handleFlip {c : Circle → Circle} {e : ℝ} (hc : c = id ∨ c = fun u => u⁻¹)
    (he : e = 1 ∨ e = -1) :
    ∃ k : (ℂ × I) ≃ₘ⟮productModel, productModel⟯ (ℂ × I), (∀ p, (k p).1 = 0 ↔ p.1 = 0) ∧
      ∀ p, p.1 ≠ 0 → polarCorner (k p) =
        ((c (polarCorner p).1.1, e * (polarCorner p).1.2), (polarCorner p).2) := by
  obtain ⟨f, hf0, hf⟩ : ∃ f : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ, (∀ w, ‖f w‖ = ‖w‖) ∧
      ∀ w, w ≠ 0 → PlanarDomain.dir (f w) = c (PlanarDomain.dir w) := by
    rcases hc with rfl | rfl
    · exact ⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun _ _ => rfl⟩
    · refine ⟨Complex.conjCLE.toDiffeomorph, fun w => Complex.norm_conj w, fun w hw => ?_⟩
      have h : Complex.conjCLE.toDiffeomorph w = starRingEnd ℂ w := rfl
      refine Circle.ext ?_
      rw [h, PlanarDomain.coe_dir ((map_ne_zero _).2 hw), Circle.coe_inv_eq_conj,
        PlanarDomain.coe_dir hw, map_div₀, Complex.conj_ofReal, Complex.norm_conj]
  obtain ⟨g, hg, hg'⟩ : ∃ g : I ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ I, (∀ s : I, 2 * (g s : ℝ) - 1 = e * (2 * s - 1)) ∧
      ∀ s : I, (g s : ℝ) * (1 - g s) = s * (1 - s) := by
    rcases he with rfl | rfl
    · exact ⟨Diffeomorph.refl _ _ _, fun s => (one_mul _).symm, fun _ => rfl⟩
    · have h : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ unitInterval.symm := contMDiff_iff_comp_subtypeVal_Icc.2
        ⟨unitInterval.continuous_symm,
          (contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_subtypeVal_Icc⟩
      refine ⟨⟨⟨_, _, unitInterval.symm_symm, unitInterval.symm_symm⟩, h, h⟩, fun s => ?_,
        fun s => ?_⟩
      · show 2 * (1 - (s : ℝ)) - 1 = -1 * (2 * s - 1)
        ring
      · show (1 - (s : ℝ)) * (1 - (1 - s)) = s * (1 - s)
        ring
  refine ⟨f.prodCongr g, fun p => ?_, fun p hp => ?_⟩
  · rw [← norm_eq_zero, ← norm_eq_zero (a := p.1), ← hf0 p.1]
    rfl
  · refine Prod.ext (Prod.ext (hf _ hp) ?_) (Subtype.ext ?_)
    · show ‖f p.1‖ * (2 * g p.2 - 1) = e * (‖p.1‖ * (2 * p.2 - 1))
      rw [hf0, hg]
      ring
    · show (1 + ‖f p.1‖ ^ 2 * (g p.2 * (1 - g p.2)))⁻¹ = (1 + ‖p.1‖ ^ 2 * (p.2 * (1 - p.2)))⁻¹
      rw [hf0, hg']

namespace CompressionBody

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι ι' ι'' : Type*}
  {δ : ι → Circle → X} {δ' : ι' → Circle → X} {δ'' : ι'' → Circle → X} {C : CompressionBody δ}
  {C' : CompressionBody δ'} {C'' : CompressionBody δ''}

/-- The compression bodies are *equivalent*: some diffeomorphism between them is the identity of the
bottom of the product, and of the product over the complement of a compact set. -/
def IsEquivalent (C : CompressionBody δ) (C' : CompressionBody δ') : Prop :=
  ∃ (F : C.carrier ≃ₘ⟮productModel, productModel⟯ C'.carrier) (L : Set X), IsCompact L ∧
    ∀ x t, t = 0 ∨ x ∉ L → F (C.product (x, t)) = C'.product (x, t)

/-- The equivalence of compression bodies is symmetric. -/
theorem IsEquivalent.symm (h : C.IsEquivalent C') : C'.IsEquivalent C := by
  obtain ⟨F, L, hL, hF⟩ := h
  exact ⟨F.symm, L, hL, fun x t hxt => by rw [← hF x t hxt, F.symm_apply_apply]⟩

/-- The equivalence of compression bodies is transitive. -/
theorem IsEquivalent.trans (h : C.IsEquivalent C') (h' : C'.IsEquivalent C'') :
    C.IsEquivalent C'' := by
  obtain ⟨F, L, hL, hF⟩ := h
  obtain ⟨F', L', hL', hF'⟩ := h'
  refine ⟨F.trans F', L ∪ L', hL.union hL', fun x t hxt => ?_⟩
  rw [Diffeomorph.coe_trans, comp_apply, hF x t (hxt.imp_right fun h h' => h (Or.inl h')),
    hF' x t (hxt.imp_right fun h h' => h (Or.inr h'))]

/-- **Isotopies of the surface extend over compression bodies** when they carry tubes to tubes. -/
theorem isEquivalent_of_isotopy [Finite ι] (C : CompressionBody δ) (C' : CompressionBody δ')
    (τ : ι ≃ ι') {L : Set X} (hL : IsCompact L) {D : ℝ → X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ X}
    (hD : IsIsotopyOn L D)
    (h : ∀ i, ∃ (c : Circle → Circle) (e r : ℝ), (c = id ∨ c = fun u => u⁻¹) ∧
      (e = 1 ∨ e = -1) ∧ 0 < r ∧
      ∀ u x, |x| < r → D 1 (C.tube i (u, x)) = C'.tube (τ i) (c u, e * x)) :
    C.IsEquivalent C' := by
  have htop : ∀ (x : X) (t : I), 3 / 4 ≤ (t : ℝ) → levelPush hD (x, t) = (D 1 x, t) := fun x t ht =>
    Prod.ext (by show D (pushTime t) x = D 1 x; rw [pushTime_of_ge ht]) rfl
  choose c e r hc he hr hD1 using h
  choose k hk0 hk using fun i => exists_handleFlip (hc i) (he i)
  have hcore : ∀ i, range (δ' (τ i)) = D 1 '' range (δ i) := fun i => by
    have hcs : Surjective (c i) := by
      rcases hc i with h | h <;> rw [h]
      exacts [surjective_id, inv_surjective]
    rw [← C.isTubeFamily.range_core, ← C'.isTubeFamily.range_core, ← range_comp,
      ← hcs.range_comp fun u => C'.tube (τ i) (u, 0)]
    refine congrArg range (funext fun u => ?_)
    have := hD1 i u 0 (by rw [abs_zero]; exact hr i)
    rw [mul_zero] at this
    exact this.symm
  have hK : ∀ p, levelPush hD p ∈ topCircles δ' ↔ p ∈ topCircles δ := by
    rintro ⟨x, t⟩
    refine and_congr_right fun ht => ?_
    obtain rfl : t = 1 := ht
    rw [htop x 1 (by norm_num), τ.surjective.exists]
    simp only [hcore]
    exact exists_congr fun i => (D 1).injective.mem_set_image
  have hK' : levelPush hD '' (topCircles δ)ᶜ = (topCircles δ')ᶜ := by
    rw [show (topCircles δ)ᶜ = levelPush hD ⁻¹' (topCircles δ')ᶜ from
      Set.ext fun p => (not_congr (hK p)).symm]
    exact image_preimage_eq _ (levelPush hD).surjective
  obtain ⟨F, hF⟩ := C.isHandleAttachment.exists_diffeomorph C'.isHandleAttachment
    (fun x _ => (levelPush hD).isLocalDiffeomorph x) (levelPush hD).injective.injOn hK' τ k hk0
    fun i s => by
      have hev : ∀ᶠ p in 𝓝 ((0 : ℂ), s), |‖p.1‖ * (2 * (p.2 : ℝ) - 1)| < r i ∧
          3 / 4 < (cornerLevel p : ℝ) := by
        refine (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_).and
          (continuousAt_const.eventually_lt
            (continuous_subtype_val.comp continuous_cornerLevel).continuousAt ?_)
        · simpa using hr i
        · rw [cornerLevel_zero]
          norm_num
      filter_upwards [hev] with p hp hp0
      show levelPush hD (C.tube i (polarCorner p).1, (polarCorner p).2) =
        (C'.tube (τ i) (polarCorner (k i p)).1, (polarCorner (k i p)).2)
      rw [htop _ (polarCorner p).2 hp.2.le, hk i p hp0]
      exact congrArg (·, (polarCorner p).2) (hD1 i _ _ hp.1)
  have hc : ∀ i, IsCompact (range (δ i)) := fun i => by
    rw [← C.isTubeFamily.range_core]
    exact isCompact_range ((C.isTubeFamily.isLocalDiffeomorph i).contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const))
  refine ⟨F, L ∪ ⋃ i, range (δ i), hL.union (isCompact_iUnion hc), fun x t hxt => ?_⟩
  have hx : (x, t) ∉ topCircles δ := by
    rintro ⟨h1, h2⟩
    rcases hxt with h | h
    · exact zero_ne_one (h.symm.trans h1)
    · exact h (Or.inr (mem_iUnion.2 h2))
  rw [hF _ hx, levelPush_of_notMem hD]
  rintro ⟨h1, h2⟩
  rcases hxt with rfl | h
  · exact absurd h2 (by norm_num)
  · exact h (Or.inl h1)

end CompressionBody

end FurtherNotions

end
