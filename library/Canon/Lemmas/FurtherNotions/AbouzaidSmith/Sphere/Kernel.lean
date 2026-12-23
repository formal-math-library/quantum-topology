/-
The linearised equation along the discs between two spheres in a quadric.
-/
import Canon.Lemmas.FurtherNotions.AbouzaidSmith.Sphere.Slopes
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.HolomorphicVariation
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ComplexStructure

/-!
# Solutions of the linearised equation

Solutions of the linearised equation along a disc over the bigon are holomorphic vectors of the
ambient space that are tangent to the spheres on the edges.  Two functions of them are real on the
edges, so they are constant, and they are determined by the derivative of the slope at the centre.

## Main results

* `FurtherNotions.AbouzaidSmith.Sphere.exists_variation_eq`: the solutions.
* `FurtherNotions.AbouzaidSmith.Sphere.eq_zero_of_form_eq_zero`: the slope determines them.
-/

open Set Metric Filter EmbeddedKahler HeegaardFloer FloerAnalysis
open SymplecticKhovanov (Slice fibre symmetricPoints)
open SeidelSmith (variation rootValue lineCondition)
open SeidelSmith.PointCondition (centre)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.AbouzaidSmith.Sphere

section Embedding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
  {ι : M → E} (hι : IsKahlerEmbedding (d := d) ι) {Tα Tβ : Set M} {x y : M}
  {φ : WhitneyClass Tα Tβ x y} {r : StripRep d M} {u : C(closedBall (0 : ℂ) 1, M)}
  {ξ : ℝ × ℝ → Fin d → ℂ}
include hι

/-- Solutions of the linearised equation are holomorphic in the ambient space. -/
theorem diffContOnCl_variation
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) M) u) (hr : r.IsOver φ)
    (hmap : ∀ q ∈ strip, r.map q = diskExtension u (stripPoint q))
    (hlin : r.IsLinearization (complexStructurePath (d := d) M)) (hξ : ξ ∈ stripSections d)
    (hk : r.operator (complexStructurePath (d := d) M) ξ = 0) :
    DiffContOnCl ℂ (fun w : ℂ => variation ι r ξ (w.re, w.im)) (Complex.re ⁻¹' Ioo 0 1) := by
  have hJ := SeidelSmith.isAlmostComplexPath_complexStructurePath hι
  refine ⟨fun w hw => (SeidelSmith.differentiableAt_variation hJ hu hr hmap hlin isOpen_univ
    hι.1.contMDiff.contMDiffOn (isHolomorphicForOn_embedding hι) hξ hk hw
    (mem_univ _)).differentiableWithinAt, ?_⟩
  rw [Complex.closure_preimage_re, closure_Ioo zero_ne_one]
  exact fun w hw => ContinuousWithinAt.comp (f := fun v : ℂ => (v.re, v.im))
    (SeidelSmith.continuousWithinAt_variation hr isOpen_univ hι.1.contMDiff.contMDiffOn hξ.1
      (q := (w.re, w.im)) ⟨hw, trivial⟩ (mem_univ _))
    (Complex.continuous_re.prodMk Complex.continuous_im).continuousWithinAt fun v hv => ⟨hv, trivial⟩

/-- They are bounded. -/
theorem exists_norm_variation_le (hr : r.IsOver φ) (hξ : ξ ∈ stripSections d) :
    ∃ C, ∀ q ∈ strip, ‖variation ι r ξ q‖ ≤ C := by
  obtain ⟨C₁, R₁, h₁⟩ := SeidelSmith.exists_norm_variation_le isOpen_univ
    hι.1.contMDiff.contMDiffOn hr.2.2.2.2.2.1 (mem_univ x)
  obtain ⟨C₂, R₂, h₂⟩ := SeidelSmith.exists_norm_variation_le isOpen_univ
    hι.1.contMDiff.contMDiffOn hr.2.2.2.2.2.2 (mem_univ y)
  obtain ⟨δ, hδ, C, hC⟩ := hξ.1.2.2 0
  have hb : ∀ q ∈ strip, ‖ξ q‖ ≤ |C| := fun q hq => by
    have h := hC q hq
    rw [norm_iteratedFDerivWithin_zero] at h
    refine h.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_nonneg _)).trans
      (mul_le_of_le_one_right (abs_nonneg C) (Real.exp_le_one_iff.2 ?_)))
    nlinarith [abs_nonneg q.2]
  obtain ⟨C₃, h₃⟩ := ((isCompact_Icc.prod (isCompact_Icc (a := -R₁) (b := R₂))).image_of_continuousOn
    (s := Icc (0 : ℝ) 1 ×ˢ Icc (-R₁) R₂) (f := variation ι r ξ) fun q hq =>
      (SeidelSmith.continuousWithinAt_variation hr isOpen_univ hι.1.contMDiff.contMDiffOn hξ.1
        (q := q) ⟨hq.1, trivial⟩ (mem_univ _)).mono
          (prod_mono subset_rfl (subset_univ _))).isBounded.exists_norm_le
  refine ⟨max (|C₁| * |C|) (max (|C₂| * |C|) C₃), fun q hq => ?_⟩
  have key : ∀ C' : ℝ, ‖variation ι r ξ q‖ ≤ C' * ‖ξ q‖ → ‖variation ι r ξ q‖ ≤ |C'| * |C| :=
    fun C' h => h.trans (mul_le_mul (le_abs_self C') (hb q hq) (norm_nonneg _) (abs_nonneg C'))
  by_cases h4 : R₁ ≤ -q.2
  · exact (key C₁ ((h₁ q hq (by simpa using h4)).2 ξ)).trans (le_max_left _ _)
  by_cases h5 : R₂ ≤ q.2
  · exact (key C₂ ((h₂ q hq (by simpa using h5)).2 ξ)).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h₃ _ ⟨q, ⟨hq.1, by linarith, by linarith⟩, rfl⟩).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end Embedding

section Quadric

open FurtherTheory.SymplecticKhovanov (IsExactPath)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin (2 * 1) → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin (2 * 1) → ℂ) ∞ M] {ι : M → Slice 1}
  (hι : IsKahlerEmbedding (d := 2 * 1) ι)
  (hM : IsExactPath (2 * 1) (fun _ => fibre 1 fun k => (symmetricPoints 1 k : ℂ)) roundSphere motion)
  {x y : M} {φ : WhitneyClass (ι ⁻¹' roundSphere) (ι ⁻¹' bentSphere) x y} {r : StripRep (2 * 1) M}
  {u : C(closedBall (0 : ℂ) 1, M)} {ξ : ℝ × ℝ → Fin (2 * 1) → ℂ} {a : ℝ} {c : Circle}

omit [ChartedSpace (Fin (2 * 1) → ℂ) M] [IsManifold 𝓘(ℝ, Fin (2 * 1) → ℂ) ∞ M] in
/-- The points of the disc on the strip. -/
theorem embedding_map (huc : ∀ z, ι (u z) = translate a (sphereDisc c) z)
    (hmap : ∀ q ∈ strip, r.map q = diskExtension u (stripPoint q)) {q : ℝ × ℝ} (hq : q ∈ strip) :
    ι (r.map q) = bigonPoint c (movedBigon a q) := by
  rw [hmap q hq, Transverse.diskExtension_stripPoint, embedding_stripForm huc hq]

include hι

/-- Solutions of the linearised equation are tangent to the spheres on the edges. -/
theorem variation_mem_tangent (hr : r.IsOver φ) (hξ : ξ ∈ stripSections (2 * 1)) (t : ℝ) :
    (ι (r.map (1, t)) ∈ roundSphere ∧ variation ι r ξ (1, t) ∈ tangent roundSphere (ι (r.map (1, t)))) ∧
      ι (r.map (0, t)) ∈ bentSphere ∧
        variation ι r ξ (0, t) ∈ tangent bentSphere (ι (r.map (0, t))) := by
  obtain ⟨v, hv, -, hm⟩ := hr.1
  obtain ⟨h1, h0⟩ := hr.2.2.2.2.1 t
  refine ⟨⟨?_, SeidelSmith.differentialAt_mem_tangent hι (h1 ▸ mem_image_of_mem _ (hξ.2 t).2)⟩, ?_,
    SeidelSmith.differentialAt_mem_tangent hι (h0 ▸ mem_image_of_mem _ (hξ.2 t).1)⟩
  · rw [hm (1, t) ⟨by simp, trivial⟩, Transverse.diskExtension_stripPoint]
    exact StripDisc.stripForm_mem_of_one hv t
  · rw [hm (0, t) ⟨by simp, trivial⟩, Transverse.diskExtension_stripPoint]
    exact StripDisc.stripForm_mem_of_zero hv t

include hM

/-- **The solutions of the linearised equation** along a disc over the bigon are given by two real
numbers. -/
theorem exists_variation_eq (huc : ∀ z, ι (u z) = translate a (sphereDisc c) z)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin (2 * 1) → ℂ) (complexStructurePath (d := 2 * 1) M) u)
    (hr : r.IsOver φ) (hmap : ∀ q ∈ strip, r.map q = diskExtension u (stripPoint q))
    (hlin : r.IsLinearization (complexStructurePath (d := 2 * 1) M)) (hξ : ξ ∈ stripSections (2 * 1))
    (hk : r.operator (complexStructurePath (d := 2 * 1) M) ξ = 0) :
    ∃ k l : ℝ, ∀ q ∈ strip, (entries (variation ι r ξ q)).2.2 = k * sideEntry (movedBigon a q) ^ 2 ∧
      Complex.I * ((c⁻¹ : Circle) * (entries (variation ι r ξ q)).1 -
        c * (entries (variation ι r ξ q)).2.1) = l * sideEntry (movedBigon a q) := by
  have hcl : closure (Complex.re ⁻¹' Ioo (0 : ℝ) 1) = Complex.re ⁻¹' Icc 0 1 := by
    rw [Complex.closure_preimage_re, closure_Ioo zero_ne_one]
  let G : ℂ → ℂ × ℂ × ℂ := fun w => entries (variation ι r ξ (w.re, w.im))
  let S : ℂ → ℂ := fun w => sideEntry (movedBigon a (w.re, w.im))
  have hG : DiffContOnCl ℂ G (Complex.re ⁻¹' Ioo 0 1) :=
    entries.differentiable.comp_diffContOnCl (diffContOnCl_variation hι hu hr hmap hlin hξ hk)
  have hS0 : ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → S w ≠ 0 := fun w hw =>
    sideEntry_movedBigon_ne_zero a (q := (w.re, w.im)) ⟨hw, trivial⟩
  have hSi := (diffContOnCl_sideEntry a).inv fun w hw => hS0 w (by rwa [hcl] at hw)
  obtain ⟨C, hC⟩ : ∃ C, ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → ‖G w‖ ≤ C := by
    obtain ⟨C, hC⟩ := exists_norm_variation_le hι hr hξ
    obtain ⟨K, hK, hK'⟩ := (entries : Slice 1 →L[ℂ] ℂ × ℂ × ℂ).bound
    exact ⟨K * C, fun w hw => (hK' _).trans
      (mul_le_mul_of_nonneg_left (hC (w.re, w.im) ⟨hw, trivial⟩) hK.le)⟩
  -- the two functions are real on the edges
  have hreal : ∀ w : ℂ, w.re = 0 ∨ w.re = 1 → ((S w)⁻¹ * ((S w)⁻¹ * (G w).2.2)).im = 0 ∧
      ((S w)⁻¹ * (Complex.I * ((c⁻¹ : Circle) * (G w).1 - c * (G w).2.1))).im = 0 := fun w hw => by
    have hw1 : w.re ∈ Icc (0 : ℝ) 1 := by rcases hw with h | h <;> simp [h]
    have hQ := embedding_map huc hmap (q := (w.re, w.im)) ⟨hw1, trivial⟩
    have h1 : ((G w).2.2 / ((entries (ι (r.map (w.re, w.im)))).1 *
          (entries (ι (r.map (w.re, w.im)))).2.1)).im = 0 ∧
        (Complex.I * ((G w).1 / (entries (ι (r.map (w.re, w.im)))).1 -
          (G w).2.1 / (entries (ι (r.map (w.re, w.im)))).2.1)).im = 0 := by
      obtain ⟨h2, h3⟩ := variation_mem_tangent hι hr hξ w.im
      show ((entries (variation ι r ξ (w.re, w.im))).2.2 / _).im = 0 ∧
        (Complex.I * ((entries (variation ι r ξ (w.re, w.im))).1 / _ -
          (entries (variation ι r ξ (w.re, w.im))).2.1 / _)).im = 0
      rcases hw with h | h <;> rw [h]
      exacts [im_eq_zero_of_mem_tangent_bent hM h3.1 h3.2, im_eq_zero_of_mem_tangent_round h2.1 h2.2]
    have hS := hS0 w hw1
    have hc : (c : ℂ) ≠ 0 := c.coe_ne_zero
    rw [hQ, entries_bigonPoint, Circle.coe_inv] at h1
    change ((G w).2.2 / (c * S w * ((c : ℂ)⁻¹ * S w))).im = 0 ∧
      (Complex.I * ((G w).1 / (c * S w) - (G w).2.1 / ((c : ℂ)⁻¹ * S w))).im = 0 at h1
    rw [Circle.coe_inv]
    refine ⟨(congrArg Complex.im ?_).trans h1.1, (congrArg Complex.im ?_).trans h1.2⟩
    · field_simp
    · field_simp
  have hb : ∀ w : ℂ, w.re ∈ Ioo (0 : ℝ) 1 → ∀ p b : ℂ, ‖p‖ ≤
      Real.exp (Real.pi / 2 * |a|) * Real.exp (Real.pi / 2 * |w.im|) → ‖b‖ ≤ 2 * C →
        ‖p * b‖ ≤ Real.exp (Real.pi / 2 * |a|) * (2 * C) * Real.exp (Real.pi / 2 * |w.im|) :=
    fun w hw p b hp hb => by
      rw [norm_mul, mul_right_comm]
      exact mul_le_mul hp hb (norm_nonneg _) (by positivity)
  have hi : Real.pi / 2 < Real.pi := half_lt_self Real.pi_pos
  obtain ⟨k, hk⟩ := exists_eq_of_im_eq_zero_on_edges
    (g := fun w => (S w)⁻¹ * ((S w)⁻¹ * (G w).2.2)) (hSi.smul (hSi.smul ⟨hG.1.snd.snd, hG.2.snd.snd⟩))
    hi (fun w hw => by
      rw [← mul_assoc, ← mul_inv, ← sq]
      refine hb w hw _ _ (norm_inv_sideEntry_le a (q := (w.re, w.im))
        ⟨Ioo_subset_Icc_self hw, trivial⟩).1 ?_
      have h1 := hC w (Ioo_subset_Icc_self hw)
      linarith [(norm_snd_le (G w).2).trans (norm_snd_le (G w)), norm_nonneg (G w)])
    fun w hw => (hreal w hw).1
  obtain ⟨l, hl⟩ := exists_eq_of_im_eq_zero_on_edges
    (g := fun w => (S w)⁻¹ * (Complex.I * ((c⁻¹ : Circle) * (G w).1 - c * (G w).2.1)))
    (hSi.smul (DiffContOnCl.const_smul (DiffContOnCl.sub
      (DiffContOnCl.const_smul (⟨hG.1.fst, hG.2.fst⟩ : DiffContOnCl ℂ (fun w => (G w).1) _)
        ((c⁻¹ : Circle) : ℂ))
      (DiffContOnCl.const_smul (⟨hG.1.snd.fst, hG.2.snd.fst⟩ : DiffContOnCl ℂ (fun w => (G w).2.1) _)
        (c : ℂ))) Complex.I))
    hi (fun w hw => by
      refine hb w hw _ _ (norm_inv_sideEntry_le a (q := (w.re, w.im))
        ⟨Ioo_subset_Icc_self hw, trivial⟩).2 ?_
      have h1 := hC w (Ioo_subset_Icc_self hw)
      rw [norm_mul, Complex.norm_I, one_mul]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul, one_mul]
      linarith [norm_fst_le (G w), (norm_fst_le (G w).2).trans (norm_snd_le (G w))])
    fun w hw => (hreal w hw).2
  refine ⟨k, l, fun q hq => ?_⟩
  have h1 := hS0 ⟨q.1, q.2⟩ hq.1
  have h2 := hk ⟨q.1, q.2⟩ hq.1
  have h3 := hl ⟨q.1, q.2⟩ hq.1
  change _ = k * S ⟨q.1, q.2⟩ ^ 2 ∧ _ = l * S ⟨q.1, q.2⟩
  rw [← h2, ← h3]
  constructor
  · field_simp
    rfl
  · field_simp
    rfl

/-- **The derivative of the slope determines the solutions.** -/
theorem eq_zero_of_form_eq_zero (hrange : range ι = fibre 1 fun k => (symmetricPoints 1 k : ℂ))
    (huc : ∀ z, ι (u z) = translate a (sphereDisc c) z)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin (2 * 1) → ℂ) (complexStructurePath (d := 2 * 1) M) u)
    (hr : r.IsOver φ) (hmap : ∀ q ∈ strip, r.map q = diskExtension u (stripPoint q))
    (hlin : r.IsLinearization (complexStructurePath (d := 2 * 1) M)) (hξ : ξ ∈ stripSections (2 * 1))
    (hk : r.operator (complexStructurePath (d := 2 * 1) M) ξ = 0)
    (hv : ∀ i j, ContMDiff 𝓘(ℝ, Fin (2 * 1) → ℂ) 𝓘(ℝ, ℂ) ∞ fun x =>
      rootValue (fun k => (symmetricPoints 1 k : ℂ)) (ι x) 0 i j)
    (h0 : (lineCondition (fun x => rootValue (fun k => (symmetricPoints 1 k : ℂ)) (ι x) 0) hv).form
      (r.map centre) (r.frame centre (ξ centre)) = 0) : ξ = 0 := by
  obtain ⟨k, l, hkl⟩ := exists_variation_eq hι hM huc hu hr hmap hlin hξ hk
  have hc : (c : ℂ) ≠ 0 := c.coe_ne_zero
  -- the other combination of the entries
  have h1 : ∀ q ∈ strip, (c⁻¹ : Circle) * (entries (variation ι r ξ q)).1 +
      c * (entries (variation ι r ξ q)).2.1 =
        -2 * k * movedBigon a q * sideEntry (movedBigon a q) := fun q hq => by
    have h2 := tangent_quadric hι hrange (r.map q) (r.frame q (ξ q))
    have h3 : differentialAt ι (r.map q) (r.frame q (ξ q)) = variation ι r ξ q := rfl
    rw [h3, embedding_map huc hmap hq, entries_bigonPoint, (hkl q hq).1] at h2
    refine mul_left_cancel₀ (sideEntry_movedBigon_ne_zero a hq) ?_
    linear_combination h2
  have hkl0 : k = 0 ∧ l = 0 := by
    have hv0 := one_add_movedBigon_ne_zero a centre_mem_strip
    have hS := sideEntry_movedBigon_ne_zero a centre_mem_strip
    have hS2 := sideEntry_sq (movedBigon a centre)
    have hQ := embedding_map huc hmap centre_mem_strip
    have h2 := h1 centre centre_mem_strip
    obtain ⟨h3, h4⟩ := hkl centre centre_mem_strip
    rw [form_lineCondition hι hrange _ _ hv (by rwa [hQ, entries_bigonPoint]), hQ,
      entries_bigonPoint, div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hv0)] at h0
    change (entries (variation ι r ξ centre)).2.1 * (1 + movedBigon a centre) -
      (c⁻¹ : Circle) * sideEntry (movedBigon a centre) * (entries (variation ι r ξ centre)).2.2 = 0
        at h0
    generalize entries (variation ι r ξ centre) = V at *
    generalize movedBigon a centre = v at *
    generalize sideEntry v = S at *
    have hcc : (c : ℂ) * (c⁻¹ : Circle) = 1 := by
      rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
    have h5 : 2 * (c * V.2.1) = -2 * k * v * S + Complex.I * l * S := by
      linear_combination h2 + Complex.I * h4 -
        ((c⁻¹ : Circle) * V.1 - c * V.2.1) * Complex.I_mul_I
    have h6 : S * (1 + v) * (-2 * k + Complex.I * l) = 0 := by
      linear_combination 2 * c * h0 - (1 + v) * h5 + 2 * S * V.2.2 * hcc + 2 * S * h3 + 2 * k * S * hS2
    have h7 := (mul_eq_zero.1 h6).resolve_left (mul_ne_zero hS hv0)
    have h8 := congrArg Complex.re h7
    have h9 := congrArg Complex.im h7
    simp at h8 h9
    exact ⟨h8, h9⟩
  obtain ⟨rfl, rfl⟩ := hkl0
  funext q
  by_cases hq : q ∈ strip
  · have h2 := h1 q hq
    obtain ⟨h3, h4⟩ := hkl q hq
    simp only [Complex.ofReal_zero, zero_mul, mul_zero] at h2 h3 h4
    have h5 := (mul_eq_zero.1 h4).resolve_left Complex.I_ne_zero
    have h6 : (entries (variation ι r ξ q)).1 = 0 :=
      (mul_eq_zero.1 (show ((c⁻¹ : Circle) : ℂ) * (entries (variation ι r ξ q)).1 = 0 by
        linear_combination (h2 + h5) / 2)).resolve_left (c⁻¹).coe_ne_zero
    have h7 : (entries (variation ι r ξ q)).2.1 = 0 :=
      (mul_eq_zero.1 (show (c : ℂ) * (entries (variation ι r ξ q)).2.1 = 0 by
        linear_combination (h2 - h5) / 2)).resolve_left hc
    have h8 : variation ι r ξ q = 0 :=
      entries.injective ((Prod.ext h6 (Prod.ext h7 h3)).trans (map_zero entries).symm)
    have h9 : r.frame q (ξ q) = 0 := SeidelSmith.injective_mfderiv_of_isKahlerEmbedding hι (r.map q)
      (h8.trans (map_zero (differentialAt ι (r.map q))).symm)
    have h10 := congrArg (r.coframe q) h9
    rw [map_zero] at h10
    exact (congrArg (fun L : (Fin (2 * 1) → ℂ) →L[ℝ] Fin (2 * 1) → ℂ => L (ξ q))
      (hr.2.1 q hq).2).symm.trans h10
  · exact hξ.1.1 q hq

end Quadric

end FurtherNotions.AbouzaidSmith.Sphere
