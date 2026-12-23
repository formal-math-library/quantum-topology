import Canon.Lemmas.Manifold.SubmersionChart
import Canon.Lemmas.Surface.CapOff.Double
import Canon.Lemmas.TopManifold.AmbientChart
import Canon.Lemmas.TopManifold.DoubleOrientationExists
import Canon.TopManifold.Double

/-!
# The double of a regular sublevel set

Let `h` be a smooth function on a Riemann surface `S` and `c` a regular value of `h`.  The sublevel
set `h ≤ c` is a surface whose boundary is the level `h = c`.  The pairs `(p, t)` with
`t² = c - h p`, the space `Surface.CapOff.Double h c` of the proofs, are its double in the official
sense `TopManifold.IsDouble`: the sheets `t ≥ 0` and `t ≤ 0` are the two copies, and every
orientation of the interior of the sublevel set extends to exactly one orientation of the double.

## Main results

* `Published2.Links.CapOffDouble.mem_boundary_iff`: the boundary of the sublevel set.
* `Published2.Links.CapOffDouble.isGluedDouble`: the double, without orientations.
* `Published2.Links.CapOffDouble.existsUnique_isDouble`: the double, with its orientation.
-/

open Set Topology TopManifold Surface.CapOff Module
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.CapOffDouble

variable {S : Type} [TopologicalSpace S] {h : S → ℝ} {c : ℝ}

/-- The copy of the sublevel set in the sheet `t ≥ 0`. -/
def upper (p : h ⁻¹' Iic c) : Double h c :=
  ⟨(p, √(c - h p)), Real.sq_sqrt (sub_nonneg.2 p.2)⟩

/-- The copy of the sublevel set in the sheet `t ≤ 0`. -/
def lower (p : h ⁻¹' Iic c) : Double h c :=
  ⟨(p, -√(c - h p)), (neg_sq _).trans (Real.sq_sqrt (sub_nonneg.2 p.2))⟩

variable [ChartedSpace ℂ S] [RiemannSurface S]

/-- Near a point of a regular level the function is a coordinate. -/
theorem exists_chart (hh : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ h) {p : S} (hp : IsRegularPoint h p) :
    ∃ Θ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), p ∈ Θ.source ∧
      ∀ x ∈ Θ.source, Θ x 0 = c - h x := by
  have hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ fun x => c - h x := contMDiff_const.sub hh
  have hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun x => c - h x) p =
      -fderiv ℝ (h ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) := by
    rw [(hf.mdifferentiableAt (by simp)).mfderiv, modelWithCornersSelf_coe, range_id,
      fderivWithin_univ]
    exact fderiv_const_sub c
  have hs : Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun x => c - h x) p) := by
    rw [hd]
    exact LinearMap.surjective (f := (-fderiv ℝ (h ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) :
      ℂ →L[ℝ] ℝ).toLinearMap) fun h0 => hp (neg_eq_zero.1 (ContinuousLinearMap.coe_injective h0))
  obtain ⟨P, e, hpe, -, -, hev, -, -⟩ := Manifold.exists_submersionChart hf hs
  have hk : finrank ℝ ℂ - finrank ℝ ℝ = 1 := by simp
  revert P e
  rw [hk]
  intro P e hpe hev
  refine ⟨e.trans (consCoord 1).toOpenPartialHomeomorph, by simpa using hpe, fun x hx => ?_⟩
  have hx' : x ∈ e.source := by simpa using hx
  exact (consCoord_apply_zero 1 (e x)).trans (congrArg Prod.snd (hev x hx'))

/-- The sublevel set of a regular value has half-space charts, which send the points of the level
to the bounding line. -/
theorem exists_halfSpace_chart (hh : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ h)
    (hreg : ∀ p, h p = c → IsRegularPoint h p) (x : h ⁻¹' Iic c) :
    ∃ Φ : OpenPartialHomeomorph (h ⁻¹' Iic c) (EuclideanHalfSpace 2),
      x ∈ Φ.source ∧ ((Φ x).1 0 = 0 ↔ h x = c) := by
  rcases (show h x ≤ c from x.2).lt_or_eq with hx | hx
  · let L : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toHomeomorph
    let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 - L (chartAt ℂ x.1 x.1) 0)
    let Θ₀ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)) :=
      (chartAt ℂ x.1).trans (L.trans (Homeomorph.addRight b)).toOpenPartialHomeomorph
    have h1 : Θ₀ x.1 0 = 1 := by simp [Θ₀, b]
    have hx₀ : x.1 ∈ Θ₀.source := by simp [Θ₀]
    let W : Set S := (Θ₀.source ∩ Θ₀ ⁻¹' {v | 0 < v 0}) ∩ h ⁻¹' Iio c
    have hW : IsOpen W := (Θ₀.isOpen_inter_preimage (isOpen_lt continuous_const
      (PiLp.continuous_apply 2 _ 0))).inter (isOpen_Iio.preimage hh.continuous)
    obtain ⟨Φ, hΦ, h0⟩ := exists_halfSpace_chart_of_ambient (Θ₀.restrOpen W hW) (h ⁻¹' Iic c)
      (fun z hz => iff_of_true (show h z ≤ c from le_of_lt hz.2.2) (le_of_lt hz.2.1.2)) x
      ⟨hx₀, ⟨hx₀, by rw [mem_preimage, mem_ofPred_eq, h1]; exact one_pos⟩, hx⟩
    refine ⟨Φ, hΦ, iff_of_false ?_ hx.ne⟩
    rw [h0]
    exact h1.trans_ne one_ne_zero
  · obtain ⟨Θ, hxΘ, hΘ⟩ := exists_chart (c := c) hh (hreg x hx)
    obtain ⟨Φ, hΦ, h0⟩ := exists_halfSpace_chart_of_ambient Θ (h ⁻¹' Iic c)
      (fun z hz => by rw [hΘ z hz, sub_nonneg]; rfl) x hxΘ
    exact ⟨Φ, hΦ, by rw [h0, hΘ _ hxΘ, sub_eq_zero, eq_comm]⟩

/-- **The boundary of the sublevel set** of a regular value is the level. -/
theorem mem_boundary_iff (hh : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ h)
    (hreg : ∀ p, h p = c → IsRegularPoint h p) (x : h ⁻¹' Iic c) :
    x ∈ boundary 2 (h ⁻¹' Iic c) ↔ h x = c := by
  obtain ⟨Φ, hΦ, h0⟩ := exists_halfSpace_chart hh hreg x
  rw [mem_boundary_iff_of_mem_source Φ hΦ, h0]

/-- The double of the proofs is two copies of the sublevel set, glued along its boundary. -/
theorem isGluedDouble (hh : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ h)
    (hreg : ∀ p, h p = c → IsRegularPoint h p) :
    IsGluedDouble 2 (upper : h ⁻¹' Iic c → Double h c) lower := by
  have hp : Continuous fun x : Double h c =>
      (⟨x.1.1, sub_nonneg.1 (x.2 ▸ sq_nonneg x.1.2)⟩ : h ⁻¹' Iic c) := by fun_prop
  have hr : Continuous fun p : h ⁻¹' Iic c => √(c - h p) :=
    (continuous_const.sub (hh.continuous.comp continuous_subtype_val)).sqrt
  refine ⟨Function.LeftInverse.isClosedEmbedding (fun _ => rfl) hp
      ((continuous_subtype_val.prodMk hr).subtype_mk _),
    Function.LeftInverse.isClosedEmbedding (fun _ => rfl) hp
      ((continuous_subtype_val.prodMk hr.neg).subtype_mk _),
    eq_univ_of_forall fun x => ?_, fun x y => ?_⟩
  · have hx : √(c - h x.1.1) = |x.1.2| := by rw [← x.2, Real.sqrt_sq_eq_abs]
    have hxc : h x.1.1 ≤ c := sub_nonneg.1 (x.2 ▸ sq_nonneg x.1.2)
    rcases le_total 0 x.1.2 with h0 | h0
    · exact Or.inl ⟨⟨x.1.1, hxc⟩, Subtype.ext (Prod.ext rfl (hx.trans (abs_of_nonneg h0)))⟩
    · exact Or.inr ⟨⟨x.1.1, hxc⟩, Subtype.ext (Prod.ext rfl
        ((congrArg Neg.neg (hx.trans (abs_of_nonpos h0))).trans (neg_neg _)))⟩
  · rw [mem_boundary_iff hh hreg]
    constructor
    · intro hxy
      have h1 : x = y := Subtype.ext (congrArg (fun z : Double h c => z.1.1) hxy)
      subst h1
      have h2 : √(c - h x) = -√(c - h x) := congrArg (fun z : Double h c => z.1.2) hxy
      have h3 : √(c - h x) = 0 := by linarith
      exact ⟨rfl, le_antisymm x.2 (sub_nonpos.1 (Real.sqrt_eq_zero'.1 h3))⟩
    · rintro ⟨rfl, hx⟩
      exact Subtype.ext (Prod.ext rfl (by simp [upper, lower, hx]))

/-- **The double of the proofs is the official double**: for every orientation `μ` of the interior
of the sublevel set, the space `t² = c - h p` has an orientation `ν`, and only one, for which it
is the double of the sublevel set. -/
theorem existsUnique_isDouble {R : Type} [CommRing R] (hh : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ h)
    (hreg : ∀ p, h p = c → IsRegularPoint h p) (μ : ROrientation R 2 ↥(boundary 2 (h ⁻¹' Iic c))ᶜ) :
    ∃! ν : ROrientation R 2 (Double h c), IsDouble μ ν upper lower := by
  have hM : ∀ x : h ⁻¹' Iic c,
      ∃ Φ : OpenPartialHomeomorph (h ⁻¹' Iic c) (EuclideanHalfSpace 2), x ∈ Φ.source :=
    fun x => (exists_halfSpace_chart hh hreg x).imp fun _ => And.left
  have hg := isGluedDouble hh hreg
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  obtain ⟨ν, h₁, h₂⟩ := ROrientation.exists_of_glued hM hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
    (hg.1.continuous.comp continuous_subtype_val) (hg.1.injective.comp Subtype.val_injective)
    (hg.2.1.continuous.comp continuous_subtype_val) (hg.2.1.injective.comp Subtype.val_injective) μ
  refine ⟨ν, ⟨hg, h₁, h₂⟩, fun ν' h' => ?_⟩
  have hv := ROrientation.val_eq_of_glued hM hg.1 hg.2.1 hg.2.2.1 hg.2.2.2 ν' ν
    (fun x hx => (h'.map_left ⟨x, hx⟩).symm.trans (h₁ ⟨x, hx⟩))
    (fun x hx => neg_injective ((h'.map_right ⟨x, hx⟩).symm.trans (h₂ ⟨x, hx⟩)))
  have hf : ν'.toFun = ν.toFun := funext fun p => by
    have := hv p
    cases hp : ν'.toFun p
    cases hq : ν.toFun p
    simp_all
  cases ν
  cases ν'
  cases hf
  rfl

end Published2.Links.CapOffDouble
