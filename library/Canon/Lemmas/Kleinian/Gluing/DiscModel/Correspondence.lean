/-
The boundary correspondence of the two sides of a Jordan disc and its symmetries.
-/
import Canon.Lemmas.Kleinian.Gluing.DiscModel.Bound
import Canon.Lemmas.Kleinian.Gluing.DiscModel.GluedMap
import Canon.Lemmas.Kleinian.Gluing.DiscModel.Orientation
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The boundary correspondence

The boundary values of half-plane maps of the two sides differ by a decreasing bijection `-φ` of
the line.  An isometry preserving both sides is in each map a real Möbius transformation, after
`z ↦ -conj z` if it reverses the orientation, so `φ` and with it the glued map are equivariant.

## Main definitions and results

* `Kleinian.Gluing.symmetryOf`: the identity or the reflection in the imaginary axis.
* `Kleinian.Gluing.exists_boundaryMap`: the correspondence.
* `Kleinian.Gluing.exists_smul_eq_sphereMap`: isometries in a half-plane map.
* `Kleinian.Gluing.exists_intertwines_of_smul`: the equivariance of the correspondence.
* `Kleinian.Gluing.exists_realMoebius_gluedMap`: the equivariance of the glued map.
-/

open Set Filter Topology Hyperbolic Complex MeasureTheory BarycentricExtension
open Kleinian.FiniteArea (det_eq_one)
open scoped MatrixGroups OnePoint UpperHalfPlane ComplexConjugate

noncomputable section

namespace Kleinian.Gluing

open Classical in
/-- The symmetry of the half-plane that goes with the parity of an isometry: the identity, or the
reflection in the imaginary axis for a reversing one. -/
def symmetryOf (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (z : ℂ) : ℂ :=
  if g ∈ orientationPreserving then z else -conj z

variable {R R₁ R₂ : ℂ → ℂ} {W W₁ W₂ : Set ℂ} {U V : Set (OnePoint ℂ)} {φ : ℝ ≃o ℝ}
  {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}

/-- The symmetry keeps the height. -/
theorem im_symmetryOf (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (z : ℂ) :
    (symmetryOf g z).im = z.im := by
  unfold symmetryOf
  split_ifs <;> simp

/-- The symmetry is an involution. -/
theorem symmetryOf_symmetryOf (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (z : ℂ) :
    symmetryOf g (symmetryOf g z) = z := by
  unfold symmetryOf
  split_ifs <;> simp

/-- The symmetry commutes with complex conjugation. -/
theorem conj_symmetryOf (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (z : ℂ) :
    conj (symmetryOf g z) = symmetryOf g (conj z) := by
  unfold symmetryOf
  split_ifs <;> simp

/-- The symmetry commutes with `z ↦ -conj z`. -/
theorem neg_conj_symmetryOf (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (z : ℂ) :
    -conj (symmetryOf g z) = symmetryOf g (-conj z) := by
  unfold symmetryOf
  split_ifs <;> simp

/-- The symmetry is continuous. -/
theorem continuous_symmetryOf (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    Continuous (symmetryOf g) := by
  unfold symmetryOf
  split_ifs <;> fun_prop

/-- A real number goes to a real number. -/
theorem symmetryOf_ofReal (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (t : ℝ) :
    symmetryOf g t = ((symmetryOf g t).re : ℂ) :=
  Complex.ext rfl (by simp [im_symmetryOf])

/-- Half-plane maps of two sides with common frontier differ on the line by an increasing
bijection and a change of sign. -/
theorem exists_boundaryMap (h₁ : IsHalfPlaneMap R₁ W₁) (h₂ : IsHalfPlaneMap R₂ W₂)
    (hd : Disjoint W₁ W₂) (hfr : frontier W₂ = frontier W₁) :
    ∃ φ : ℝ ≃o ℝ, ∀ t : ℝ, R₂ ((-φ t : ℝ) : ℂ) = R₁ t := by
  have hr₁ := h₁.image_line
  have hr₂ := h₂.image_line
  choose b hb using fun t : ℝ =>
    show R₁ t ∈ range (fun s : ℝ => R₂ s) by rw [hr₂, hfr, ← hr₁]; exact ⟨t, rfl⟩
  have hc₂ : Continuous fun s : ℝ => R₂ s :=
    h₂.continuousOn.comp_continuous continuous_ofReal ofReal_mem_closedHalfPlane
  have hi₂ : Function.Injective fun s : ℝ => R₂ s := fun s t e => ofReal_injective
    (h₂.injOn (ofReal_mem_closedHalfPlane s) (ofReal_mem_closedHalfPlane t) e)
  have hproper : IsProperMap fun s : ℝ => R₂ s := isProperMap_iff_tendsto_cocompact.2 ⟨hc₂,
    h₂.tendsto.comp (tendsto_inf.2 ⟨Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact,
      tendsto_principal.2 (Eventually.of_forall ofReal_mem_closedHalfPlane)⟩)⟩
  have hbc : Continuous b := by
    rw [(IsClosedEmbedding.of_continuous_injective_isClosedMap hc₂ hi₂
      hproper.isClosedMap).isInducing.continuous_iff, show (fun s : ℝ => R₂ s) ∘ b = fun t : ℝ => R₁ t
        from funext hb]
    exact h₁.continuousOn.comp_continuous continuous_ofReal ofReal_mem_closedHalfPlane
  have hbs : Function.Surjective b := fun s => by
    obtain ⟨t, ht⟩ : R₂ s ∈ range (fun t : ℝ => R₁ t) := by rw [hr₁, ← hfr, ← hr₂]; exact ⟨s, rfl⟩
    exact ⟨t, hi₂ ((hb t).trans ht)⟩
  have hanti := strictAnti_boundaryMap h₁ h₂ hd hbc hbs hb
  refine ⟨StrictMono.orderIsoOfSurjective (fun t => -b t) hanti.neg
    fun s => (hbs (-s)).imp fun t ht => show -b t = s by rw [ht, neg_neg], fun t => ?_⟩
  show R₂ ((-(-b t) : ℝ) : ℂ) = R₁ t
  simpa using hb t

/-- **An isometry preserving the disc in a half-plane map.** -/
theorem exists_smul_eq_sphereMap (hR : IsHalfPlaneMap R W) (hW : (↑) '' W = U)
    (hg : sphereMap g '' U = U) :
    ∃ x : SL(2, ℝ), ∀ z : ℍ,
      (R ↑(x • z) : OnePoint ℂ) = sphereMap g (R (symmetryOf g z) : OnePoint ℂ) := by
  have hH : ((↑) '' (R '' {z | 0 < z.im}) : Set (OnePoint ℂ)) = U := by rw [hR.image_upper, hW]
  have hi : InjOn R {z : ℂ | 0 < z.im} := hR.injOn.mono fun _ hz => mem_closedHalfPlane_of_pos hz
  by_cases hop : g ∈ orientationPreserving
  · obtain ⟨M, rfl⟩ := hop
    obtain ⟨x, hx⟩ := exists_smul_eq_of_image_eq hR.differentiableOn hi hR.differentiableOn hi
      (M := M) (by rwa [hH, ← show sphereMap (moebius M) = moebiusAtInfinity M from
        funext (sphereMap_moebius M)])
    have hop' : moebius M ∈ orientationPreserving := ⟨M, rfl⟩
    exact ⟨x, fun z => by
      rw [hx, sphereMap_moebius]
      simp only [symmetryOf, if_pos hop']⟩
  obtain ⟨M, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection g
  · exact absurd ⟨M, rfl⟩ hop
  have hval : ∀ w : ℂ, sphereMap (moebius M * reflection) (w : OnePoint ℂ) =
      moebiusAtInfinity M ((conj w : ℂ) : OnePoint ℂ) := fun w => by
    rw [sphereMap_mul, sphereMap_moebius, sphereMap_eq_of_tendsto (tendsto_reflection_idealNhds _),
      OnePoint.map_some]
  set f : ℂ → ℂ := fun z => conj (R (-conj z))
  have hfd : DifferentiableOn ℂ f {z | 0 < z.im} := fun z (hz : 0 < z.im) => by
    have h1 : DifferentiableAt ℂ (fun u => R (-u)) (conj z) :=
      (hR.differentiableOn.differentiableAt ((isOpen_lt continuous_const continuous_im).mem_nhds
        (show 0 < (-conj z).im by simpa using hz))).comp _ differentiableAt_id.neg
    have h2 := h1.conj_conj
    rw [conj_conj] at h2
    exact h2.differentiableWithinAt
  have hfi : InjOn f {z | 0 < z.im} := fun u (hu : 0 < u.im) v (hv : 0 < v.im) e =>
    (starRingEnd ℂ).injective (neg_injective (hi (show 0 < (-conj u).im by simpa using hu)
      (show 0 < (-conj v).im by simpa using hv) ((starRingEnd ℂ).injective e)))
  have himg : f '' {z | 0 < z.im} = conj '' (R '' {z | 0 < z.im}) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact mem_image_of_mem _ (mem_image_of_mem R
        (show 0 < (-conj z).im by simpa using (hz : 0 < z.im)))
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨-conj z, show 0 < (-conj z).im by simpa using (hz : 0 < z.im), by simp [f]⟩
  obtain ⟨x, hx⟩ := exists_smul_eq_of_image_eq hR.differentiableOn hi hfd hfi (M := M) (by
    rw [himg, image_image, image_image, hH]
    conv_rhs => rw [← hg, ← hH, image_image]
    exact image_congr fun w _ => (hval w).symm)
  exact ⟨x, fun z => by rw [hx, symmetryOf, if_neg hop, hval]⟩

/-- Functions on the closed half-plane that agree above agree at a real point. -/
theorem eq_on_line {F G : ℂ → OnePoint ℂ} {t : ℝ}
    (hF : ContinuousWithinAt F {z | 0 < z.im} (t : ℂ))
    (hG : ContinuousWithinAt G {z | 0 < z.im} (t : ℂ))
    (h : ∀ z : ℂ, 0 < z.im → F z = G z) : F t = G t := by
  have : (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_setOfPred_lt_im]; simp)
  exact tendsto_nhds_unique hF (hG.congr' (eventually_nhdsWithin_of_forall fun z hz => (h z hz).symm))

/-- The equation of an isometry in a half-plane map holds on the line off the pole. -/
theorem boundary_eq (hR : IsHalfPlaneMap R W) {x : SL(2, ℝ)}
    (hx : ∀ z : ℍ, (R ↑(x • z) : OnePoint ℂ) = sphereMap g (R (symmetryOf g z) : OnePoint ℂ))
    {t : ℝ} (ht : x 1 0 * t + x 1 1 ≠ 0) :
    (R (((x 0 0 * t + x 0 1) / (x 1 0 * t + x 1 1) : ℝ) : ℂ) : OnePoint ℂ) =
      sphereMap g (R ((symmetryOf g t).re : ℂ) : OnePoint ℂ) := by
  rw [ofReal_moebius, ← symmetryOf_ofReal]
  refine eq_on_line (F := fun z => (R (realMoebius (x 0 0) (x 0 1) (x 1 0) (x 1 1) z) : OnePoint ℂ))
    (G := fun z => sphereMap g (R (symmetryOf g z) : OnePoint ℂ)) ?_ ?_ fun z hz => ?_
  · have hden : (x 1 0 : ℂ) * t + x 1 1 ≠ 0 := by exact_mod_cast ht
    have hc : ContinuousAt (realMoebius (x 0 0) (x 0 1) (x 1 0) (x 1 1)) (t : ℂ) :=
      ((continuousAt_const.mul continuousAt_id).add continuousAt_const).div
        ((continuousAt_const.mul continuousAt_id).add continuousAt_const) hden
    refine OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt
      ((hR.continuousOn _ ?_).comp hc.continuousWithinAt fun z hz =>
        mem_closedHalfPlane_of_pos (im_realMoebius_pos (det_entries_pos x) hz))
    rw [← ofReal_moebius]
    exact ofReal_mem_closedHalfPlane _
  · refine (continuous_sphereMap g).continuousAt.comp_continuousWithinAt
      (OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt
        ((hR.continuousOn _ ?_).comp (continuous_symmetryOf g).continuousWithinAt fun z hz =>
          mem_closedHalfPlane_of_pos ((im_symmetryOf g z).symm ▸ hz)))
    rw [symmetryOf_ofReal]
    exact ofReal_mem_closedHalfPlane _
  · have := hx ⟨z, hz⟩
    rw [coe_smul_eq_realMoebius] at this
    exact this

/-- The zero of a linear function is one point. -/
theorem countable_setOf_pole (x : SL(2, ℝ)) : {t : ℝ | x 1 0 * t + x 1 1 = 0}.Countable :=
  Set.Subsingleton.countable fun s hs t ht => by
    simp only [mem_ofPred_eq] at hs ht
    by_cases hc : x 1 0 = 0
    · exact absurd (det_eq_one x) (by simp [hc, (show x 1 1 = 0 by simpa [hc] using hs)])
    · exact mul_left_cancel₀ hc (by linarith)

/-- The map of the line seen through the symmetry. -/
theorem exists_reflected (φ : ℝ ≃o ℝ) (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    ∃ ψ : ℝ ≃o ℝ, (∀ t : ℝ, (symmetryOf g ((-ψ t : ℝ) : ℂ)).re = -φ (symmetryOf g t).re) ∧
      ∀ z : ℂ, 0 < z.im → extension ψ (symmetryOf g z) = symmetryOf g (extension φ z) := by
  by_cases hop : g ∈ orientationPreserving
  · exact ⟨φ, fun t => by simp [symmetryOf, hop], fun z _ => by simp [symmetryOf, hop]⟩
  set ψ : ℝ ≃o ℝ := StrictMono.orderIsoOfRightInverse (fun t => -φ (-t))
    (fun s t h => neg_lt_neg (φ.strictMono (neg_lt_neg h))) (fun w => -φ.symm (-w))
    (fun w => by simp)
  have hψ : ∀ t, ψ t = -φ (-t) := fun t => rfl
  refine ⟨ψ, fun t => by simp [symmetryOf, hop, hψ], fun z hz => ?_⟩
  simp only [symmetryOf, if_neg hop]
  exact extension_reflect φ ψ (ae_of_all _ fun t => by simp [hψ]) hz

/-- **The correspondence is equivariant**: with a real matrix that is the isometry in the first
map comes one that is it in the second, and their conjugate intertwines the correspondence. -/
theorem exists_intertwines_of_smul (h₁ : IsHalfPlaneMap R₁ W₁) (h₂ : IsHalfPlaneMap R₂ W₂)
    (hW₂ : (↑) '' W₂ = V) (hg : sphereMap g '' V = V)
    (heq : ∀ t : ℝ, R₂ ((-φ t : ℝ) : ℂ) = R₁ t) {x : SL(2, ℝ)}
    (hx : ∀ z : ℍ, (R₁ ↑(x • z) : OnePoint ℂ) = sphereMap g (R₁ (symmetryOf g z) : OnePoint ℂ)) :
    ∃ (ψ : ℝ ≃o ℝ) (x' y : SL(2, ℝ)),
      (∀ z : ℍ, (R₂ ↑(x' • z) : OnePoint ℂ) = sphereMap g (R₂ (symmetryOf g z) : OnePoint ℂ)) ∧
      (∀ z : ℂ, 0 < z.im → extension ψ (symmetryOf g z) = symmetryOf g (extension φ z)) ∧
      Intertwines φ ψ x y ∧
      (g ∈ orientationPreserving → ψ = φ) ∧
      ∀ w : ℂ, realMoebius (x' 0 0) (x' 0 1) (x' 1 0) (x' 1 1) (-conj w) =
        -conj (realMoebius (y 0 0) (y 0 1) (y 1 0) (y 1 1) w) := by
  obtain ⟨x', hx'⟩ := exists_smul_eq_sphereMap h₂ hW₂ hg
  obtain ⟨ψ, hψ, hψE⟩ := exists_reflected φ g
  let y : SL(2, ℝ) := ⟨!![x' 0 0, -x' 0 1; -x' 1 0, x' 1 1], by
    have := det_eq_one x'
    simp [Matrix.det_fin_two]
    linarith⟩
  refine ⟨ψ, x', y, hx', hψE, ?_, fun hop => ?_, fun w => ?_⟩
  · have h1 := ((countable_setOf_pole x).ae_notMem volume)
    have h2 := (((countable_setOf_pole x').preimage
      (neg_injective.comp ψ.injective)).ae_notMem volume)
    filter_upwards [h1, h2] with t ht ht'
    have e := boundary_eq h₁ hx ht
    rw [← heq, ← heq, ← hψ] at e
    rw [← boundary_eq h₂ hx' (show x' 1 0 * -ψ t + x' 1 1 ≠ 0 from ht')] at e
    have e' := ofReal_injective (h₂.injOn (ofReal_mem_closedHalfPlane _)
      (ofReal_mem_closedHalfPlane _) (OnePoint.coe_injective e))
    simp only [y, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      Matrix.cons_val_fin_one]
    rw [show -x' 1 0 * ψ t + x' 1 1 = x' 1 0 * -ψ t + x' 1 1 by ring,
      show x' 0 0 * ψ t + -x' 0 1 = -(x' 0 0 * -ψ t + x' 0 1) by ring, neg_div, ← e', neg_neg]
  · refine DFunLike.ext _ _ fun t => ?_
    have := hψ t
    simpa [symmetryOf, hop] using this
  · simp [realMoebius, y]
    rw [← neg_div]
    ring

/-- **The glued map is equivariant.** -/
theorem exists_realMoebius_gluedMap (h₁ : IsHalfPlaneMap R₁ W₁) (h₂ : IsHalfPlaneMap R₂ W₂)
    (hW₁ : (↑) '' W₁ = U) (hW₂ : (↑) '' W₂ = V) (hgU : sphereMap g '' U = U)
    (hgV : sphereMap g '' V = V) (heq : ∀ t : ℝ, R₂ ((-φ t : ℝ) : ℂ) = R₁ t) :
    ∃ x : SL(2, ℝ), ∀ z : ℂ, z.im ≠ 0 →
      sphereMap g (gluedMap R₁ R₂ φ z : OnePoint ℂ) =
        (gluedMap R₁ R₂ φ (realMoebius (x 0 0) (x 0 1) (x 1 0) (x 1 1) (symmetryOf g z)) :
          OnePoint ℂ) := by
  obtain ⟨x, hx⟩ := exists_smul_eq_sphereMap h₁ hW₁ hgU
  obtain ⟨ψ, x', y, hx', hψE, hint, -, hy⟩ := exists_intertwines_of_smul h₁ h₂ hW₂ hgV heq hx
  refine ⟨x, fun z hz => ?_⟩
  have hdet := det_entries_pos x
  have hs := im_symmetryOf g z
  rcases hz.lt_or_gt with hz' | hz'
  swap
  · rw [gluedMap_of_nonneg hz'.le, gluedMap_of_nonneg (im_realMoebius_pos hdet (hs.symm ▸ hz')).le]
    have := hx ⟨symmetryOf g z, hs.symm ▸ hz'⟩
    rw [coe_smul_eq_realMoebius] at this
    simpa [symmetryOf_symmetryOf] using this.symm
  have hu : 0 < (conj z).im := by simpa using hz'
  have hus : 0 < (symmetryOf g (conj z)).im := by rwa [im_symmetryOf]
  have him : (realMoebius (x 0 0) (x 0 1) (x 1 0) (x 1 1) (symmetryOf g z)).im < 0 := by
    rw [im_realMoebius, hs]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hdet hz')
      (normSq_pos.2 (BarycentricExtension.denom_ne_zero hdet (hs.symm ▸ hz'.ne)))
  have hconj : conj (realMoebius (x 0 0) (x 0 1) (x 1 0) (x 1 1) (symmetryOf g z)) =
      ↑(x • (⟨symmetryOf g (conj z), hus⟩ : ℍ)) := by
    rw [coe_smul_eq_realMoebius]
    show _ = realMoebius _ _ _ _ (symmetryOf g (conj z))
    rw [← conj_symmetryOf]
    simp [realMoebius]
  rw [gluedMap_of_neg hz', gluedMap_of_neg him, hconj, hint.extension_smul, coe_smul_eq_realMoebius,
    ← hy]
  show _ = ((R₂ (realMoebius _ _ _ _ (-conj (extension ψ (symmetryOf g (conj z)))))) : OnePoint ℂ)
  rw [hψE _ hu, neg_conj_symmetryOf]
  set w := -conj (extension φ (conj z))
  have hw : 0 < (symmetryOf g w).im := by
    rw [im_symmetryOf]
    exact im_reflectedExtension_pos φ hz'
  have := hx' ⟨symmetryOf g w, hw⟩
  rw [coe_smul_eq_realMoebius] at this
  simpa [symmetryOf_symmetryOf] using this.symm

end Kleinian.Gluing
