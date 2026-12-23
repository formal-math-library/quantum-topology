/-
The resolutions of the crossing of two simple closed curves of the torus.
-/
import Canon.Lemmas.FurtherTheorems.TorusSkein.Presentation
import Canon.Lemmas.Skein.HeightMirror
import Canon.Lemmas.Skein.LinkingSign
import Canon.Lemmas.Skein.TorusThreaded
import Canon.FurtherTheorems.TorusSkein

/-!
# The resolutions of a crossing of two curves of the torus

Let the simple closed curves `K₁` and `K₂` of the torus cross once.  The vertical framed link over a
simple closed curve of the torus depends, up to isotopy, only on the slope of the curve up to sign,
and the skein relation for two straight curves which cross once is known.  Hence the two resolutions
of the crossing are the curves whose slopes are the sum and the difference of the slopes of `K₁` and
`K₂`, the two curves which cross `K₁` and `K₂` once.

## Main results

* `FurtherTheorems.TorusSkein.IsResolutionPair.curveClass_mul`: the product of the classes of two
  curves, for every oriented surface.
* `FurtherTheorems.TorusSkein.isResolutionPair_neg_iff`: reversing the orientation of the surface
  exchanges the two resolutions.
* `FurtherTheorems.TorusSkein.isResolutionPair_of_hasSlope`: the resolutions in terms of slopes.
* `FurtherTheorems.TorusSkein.isResolutionPair_or_of_crossOnce`: two curves which cross `K₁` and `K₂`
  once and are not isotopic are the resolutions of the crossing.
-/

open scoped Manifold ContDiff
open Set Skein Skein.Punctured Skein.TorusProductToSum

noncomputable section

namespace FurtherTheorems.TorusSkein

section General

variable {E H F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  [T2Space F]

/-- On a surface without boundary, the vertical framed link over a simple closed curve is the
product of the curve with the heights between `-1` and `1`. -/
theorem coe_verticalLink [BoundarylessManifold I F] (K : Knot.Link I F 1) :
    (verticalLink K : Set (F × ℝ)) = K.carrier ×ˢ Icc (-1 : ℝ) 1 := by
  rw [verticalLink, inwardCopy_of_boundaryless]
  exact FramedLink.coe_ofSet (exists_isBandFamily_carrier_prod_Icc K
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (by norm_num))

variable [FiniteDimensional ℝ E] {o : Manifold.Orientation I F} {K₁ K₂ K₃ K₄ : Knot.Link I F 1}

/-- **The product of two curves which cross once.**  In the skein algebra of an oriented surface,
the product of the classes of two simple closed curves which cross once is `A` times the class of
the first resolution of the crossing plus `A⁻¹` times the class of the second one. -/
theorem IsResolutionPair.curveClass_mul (h : IsResolutionPair o K₁ K₂ K₃ K₄) (R : Type*)
    [CommRing R] (A : Rˣ) :
    curveClass o R A K₁.carrier * curveClass o R A K₂.carrier =
      (A : R) • curveClass o R A K₃.carrier + ((A⁻¹ : Rˣ) : R) • curveClass o R A K₄.carrier := by
  obtain ⟨-, Lp, L0, Li, ht, hp, h0, hi⟩ := h
  exact (SkeinAlgebra.mk_mul_mk o R A (verticalLink K₁) (verticalLink K₂)).trans
    (SkeinModule.mk_eq_of_isotopicB_skeinTriple _ R A ht hp h0 hi)

/-- Reversing the orientation of the surface exchanges the two resolutions. -/
theorem isResolutionPair_neg_iff :
    IsResolutionPair (-o) K₁ K₂ K₃ K₄ ↔ IsResolutionPair o K₁ K₂ K₄ K₃ := by
  have h : thickenedOrientation (-o) = -thickenedOrientation o := Manifold.Orientation.neg_prod _ _
  simp only [IsResolutionPair, h, isSkeinTriple_neg_iff]
  constructor <;> exact fun ⟨hc, Lp, L0, Li, ht, hp, h0, hi⟩ => ⟨hc, Lp, Li, L0, ht, hp, hi, h0⟩

/-- Exchanging the two curves exchanges the two resolutions of their crossing. -/
theorem IsResolutionPair.swap (h : IsResolutionPair o K₁ K₂ K₃ K₄) :
    IsResolutionPair o K₂ K₁ K₄ K₃ := by
  obtain ⟨hc, Lp, L0, Li, ht, hp, h0, hi⟩ := h
  -- the reflection in the height does not move the vertical links and reverses the orientation
  have hV (K : Knot.Link I F 1) : (verticalLink K).map heightMirror = verticalLink K := by
    refine FramedLink.ext ((SkeinAlgebra.coe_map_heightMirror o _).trans ?_)
    unfold verticalLink FramedLink.ofSet
    split_ifs with h
    · show Prod.map id (Neg.neg : ℝ → ℝ) '' (inwardCopy I K.carrier ×ˢ Icc (-1 : ℝ) 1) =
        inwardCopy I K.carrier ×ˢ Icc (-1 : ℝ) 1
      rw [prodMap_image_prod, image_id, image_neg_eq_neg]
      simp
    · simp
  have hm {L L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} (h : L.IsotopicB L') :
      (L.map heightMirror : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)).IsotopicB (L'.map heightMirror) :=
    h.map contMDiff_heightMirror injective_heightMirror (preserves_heightMirror o)
  refine ⟨hc.symm, _, _, _, isSkeinTriple_neg_iff.1
    (ht.map contMDiff_heightMirror injective_heightMirror (preserves_heightMirror o)), ?_, ?_, ?_⟩
  · simpa only [SkeinAlgebra.map_heightMirror_stack o, hV] using hm hp
  · simpa only [hV] using hm hi
  · simpa only [hV] using hm h0

end General

variable {p : Circle × Circle} {K : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1}
  {w : ℤ × ℤ}

/-- The vertical framed link over a simple closed curve of the torus of slope `±u`, other than zero,
is isotopic to the vertical framed link over the curve of slope `u` through the unit of the
torus. -/
theorem HasSlope.isotopicB_verticalLink (h : HasSlope p K w) (hw : w ≠ 0) {u : ℤ × ℤ}
    (hu : w = u ∨ w = -u)
    {L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    (hL : (L : Set ((Circle × Circle) × ℝ)) = torusCurve u.1 u.2 ×ˢ Icc (-1 : ℝ) 1) :
    (verticalLink K).IsotopicB L := by
  replace hL : (L : Set ((Circle × Circle) × ℝ)) = torusCurve w.1 w.2 ×ˢ Icc (-1 : ℝ) 1 := by
    rcases hu with rfl | rfl
    · exact hL
    · rw [hL, Prod.fst_neg, Prod.snd_neg, torusCurve_neg_neg]
  obtain ⟨c, hc, hK⟩ := h
  obtain ⟨hco, G, hG, hG0, hG1⟩ := hc.exists_family_slopeLoop hw
  obtain ⟨L₀, -, hL₀⟩ := hc.exists_link
  obtain ⟨α, β, hαβ⟩ := exists_range_pexp_slopeLoop w
  obtain ⟨a, ha⟩ := Circle.exp_surjective (p.1 * Circle.exp α)⁻¹
  obtain ⟨b, hb⟩ := Circle.exp_surjective (p.2 * Circle.exp β)⁻¹
  let e : ℝ → Circle × Circle := fun u => (Circle.exp (u * a), Circle.exp (u * b)) * p
  let Θ : ℝ → (Circle × Circle) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle) :=
    fun u => ⟨Equiv.mulLeft (e u), contMDiff_mul_left, contMDiff_mul_left⟩
  let Φ : ℝ → Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1 := fun u =>
    ((L₀.mapDiffeo (G u)).map Subtype.val contMDiff_subtype_val Subtype.val_injective fun x => by
      rw [Manifold.mfderiv_opens_subtype_val]
      exact fun _ _ h => h).mapDiffeo (Θ u)
  have hΦ (u : ℝ) : (Φ u).carrier = (fun x => e u * x) '' (Subtype.val '' (G u '' pSet ![c])) := by
    rw [Knot.Link.carrier_mapDiffeo, Knot.Link.carrier_map, Knot.Link.carrier_mapDiffeo, hL₀]
    rfl
  have hΦ0 : (Φ 0).carrier = K.carrier := by
    have h0 : (G 0 : Surface.puncturedTorus → Surface.puncturedTorus) = id := funext hG0
    have h1 : e 0 = p := by simp [e]
    rw [hΦ, h0, image_id, h1, hK]
    rfl
  have hΦ1 : (Φ 1).carrier = torusCurve w.1 w.2 := by
    rw [hΦ, hG1, image_val_pSet_single (isPLoop_slopeLoop hco).2.2.2.1, hαβ, image_image]
    have h1 : (fun x : Circle × Circle => e 1 * (Circle.exp α * x.1, Circle.exp β * x.2)) = id := by
      funext x
      refine Prod.ext ?_ ?_
      · show Circle.exp (1 * a) * p.1 * (Circle.exp α * x.1) = x.1
        rw [one_mul, ha]
        group
      · show Circle.exp (1 * b) * p.2 * (Circle.exp β * x.2) = x.2
        rw [one_mul, hb]
        group
    rw [h1, image_id]
  refine (FramedLink.bandIsotopic_of_link_family (Φ := Φ) (fun i => ?_)
    (fun _ _ _ _ => BoundarylessManifold.isInteriorPoint) (a := -1) (b := 1) (by norm_num)
    (by rw [coe_verticalLink, hΦ0]) (by rw [hL, hΦ1])).isotopic
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡 1)) ∞ fun q : ℝ × ℝ =>
      ((G q.1 (L₀ i q.2) : Surface.puncturedTorus) : Circle × Circle) :=
    contMDiff_subtype_val.comp
      (hG.comp (contMDiff_fst.prodMk ((L₀.contMDiff i).comp contMDiff_snd)))
  have h2 (a : ℝ) : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 1) ∞ fun q : ℝ × ℝ =>
      Circle.exp (q.1 * a) :=
    contMDiff_circleExp.comp ((contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst)
  exact (((h2 a).prodMk (h2 b)).mul contMDiff_const).mul h1

/-- **The resolutions of a crossing of the torus, in terms of slopes.**  Let the simple closed
curves `K₁` and `K₂` of the torus cross once, and let `±u` and `±v` be their slopes, with
`det (u, v) = 1`.  For the standard orientation of the torus, the curves `K₃` of slope `±(u + v)`
and `K₄` of slope `±(u - v)` are the two resolutions of the crossing. -/
theorem isResolutionPair_of_hasSlope
    {K₁ K₂ K₃ K₄ : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1}
    {w₁ w₂ w₃ w₄ u v : ℤ × ℤ} (h₁ : HasSlope p K₁ w₁) (h₂ : HasSlope p K₂ w₂)
    (h₃ : HasSlope p K₃ w₃) (h₄ : HasSlope p K₄ w₄) (e₁ : w₁ = u ∨ w₁ = -u) (e₂ : w₂ = v ∨ w₂ = -v)
    (e₃ : w₃ = u + v ∨ w₃ = -(u + v)) (e₄ : w₄ = u - v ∨ w₄ = -(u - v))
    (hd : u.1 * v.2 - u.2 * v.1 = 1) (hc : Surface.CrossOnce K₁.carrier K₂.carrier) :
    IsResolutionPair Surface.torusOrientation K₁ K₂ K₃ K₄ := by
  have hI : (-1 : ℝ) < 1 := by norm_num
  have key {K : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1} {w x : ℤ × ℤ}
      (h : HasSlope p K w) (hx : w = x ∨ w = -x) (hco : IsCoprime x.1 x.2) :
      ∃ L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
        (L : Set ((Circle × Circle) × ℝ)) = torusCurve x.1 x.2 ×ˢ Icc (-1 : ℝ) 1 ∧
          (verticalLink K).IsotopicB L := by
    have hx0 : x ≠ 0 := fun h0 => not_isCoprime_zero_zero (R := ℤ) (by rwa [h0] at hco)
    have hL := coe_ofSet_torusCurve_prod_Icc hco hI
    refine ⟨_, hL, h.isotopicB_verticalLink ?_ hx hL⟩
    rcases hx with rfl | rfl
    · exact hx0
    · exact neg_ne_zero.2 hx0
  obtain ⟨L₁, hL₁, i₁⟩ := key h₁ e₁ ⟨v.2, -v.1, by linarith⟩
  obtain ⟨L₂, hL₂, i₂⟩ := key h₂ e₂ ⟨-u.2, u.1, by linarith⟩
  obtain ⟨L₃, hL₃, i₃⟩ := key h₃ e₃ ⟨v.2, -v.1, by
    rw [Prod.fst_add, Prod.snd_add]
    linarith⟩
  obtain ⟨L₄, hL₄, i₄⟩ := key h₄ e₄ ⟨v.2, -v.1, by
    rw [Prod.fst_sub, Prod.snd_sub]
    linarith⟩
  obtain ⟨Kp, K0, Ki, ht, hp, h0, hi⟩ := exists_isSkeinTriple_torusCurve hd (L := L₁.stack L₂)
    (a := Real.exp (-1)) (b := Real.exp 1) (c := -Real.exp (- -1)) (d := -Real.exp (-1))
    (Real.exp_lt_exp.2 hI) (neg_lt_neg (Real.exp_lt_exp.2 (by norm_num)))
    (by linarith [Real.exp_pos (-1 : ℝ)]) hI hI
    (by rw [FramedLink.coe_stack, hL₁, hL₂, prodMap_image_prod, prodMap_image_prod, image_id,
      image_id, Height.image_up_Icc, Height.image_down_Icc]) hL₃ hL₄
  exact ⟨hc, Kp, K0, Ki, ht, .trans _ _ _ (FramedLink.stack_isotopic_left _ i₁)
    (.trans _ _ _ (FramedLink.stack_isotopic_right _ i₂) hp), .trans _ _ _ i₃ h0,
    .trans _ _ _ i₄ hi⟩

/-- **The two curves which cross a pair of curves once are the resolutions.**  Let the simple closed
curves `K₁`, `K₂` of the torus cross once, and let `K₃`, `K₄` not be isotopic and cross each of
them once.  Then `K₃` and `K₄` are the two resolutions of the crossing of `K₁` with `K₂`, in one of
the two orders. -/
theorem isResolutionPair_or_of_crossOnce
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    {K₁ K₂ K₃ K₄ : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1}
    (h₁₂ : Surface.CrossOnce K₁.carrier K₂.carrier)
    (h₃₁ : Surface.CrossOnce K₃.carrier K₁.carrier) (h₃₂ : Surface.CrossOnce K₃.carrier K₂.carrier)
    (h₄₁ : Surface.CrossOnce K₄.carrier K₁.carrier) (h₄₂ : Surface.CrossOnce K₄.carrier K₂.carrier)
    (h₃₄ : ¬ Surface.IsotopicB K₃.carrier K₄.carrier) :
    IsResolutionPair o K₁ K₂ K₃ K₄ ∨ IsResolutionPair o K₁ K₂ K₄ K₃ := by
  have key : IsResolutionPair Surface.torusOrientation K₁ K₂ K₃ K₄ ∨
      IsResolutionPair Surface.torusOrientation K₁ K₂ K₄ K₃ := by
    obtain ⟨p, w, hw⟩ := exists_hasSlope ![K₁, K₂, K₃, K₄]
    -- the slope of `K₂` or its negative has determinant `1` with the slope of `K₁`
    obtain ⟨v, hv, hd, hv'⟩ : ∃ v : ℤ × ℤ, (w 1 = v ∨ w 1 = -v) ∧
        (w 0).1 * v.2 - (w 0).2 * v.1 = 1 ∧
        (w 0 + v = w 0 + w 1 ∧ w 0 - v = w 0 - w 1 ∨
          w 0 + v = w 0 - w 1 ∧ w 0 - v = w 0 + w 1) := by
      rcases (hw 0).det_eq (hw 1) h₁₂ with hd | hd
      · exact ⟨w 1, Or.inl rfl, hd, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨-w 1, Or.inr (neg_neg _).symm, by rw [Prod.fst_neg, Prod.snd_neg]; linarith,
          Or.inr ⟨(sub_eq_add_neg _ _).symm, sub_neg_eq_add _ _⟩⟩
    have h₃ := fun e₃ e₄ => isResolutionPair_of_hasSlope (hw 0) (hw 1) (hw 2) (hw 3) (Or.inl rfl) hv
      e₃ e₄ hd h₁₂
    have h₄ := fun e₄ e₃ => isResolutionPair_of_hasSlope (hw 0) (hw 1) (hw 3) (hw 2) (Or.inl rfl) hv
      e₄ e₃ hd h₁₂
    rcases (hw 0).eq_or_eq_of_not_isotopicB (hw 1) (hw 2) (hw 3) h₁₂ h₃₁ h₃₂ h₄₁ h₄₂ h₃₄ with
      ⟨e₃, e₄⟩ | ⟨e₃, e₄⟩ <;> rcases hv' with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] at h₃ h₄
    · exact Or.inl (h₃ e₃ e₄)
    · exact Or.inr (h₄ e₄ e₃)
    · exact Or.inr (h₄ e₄ e₃)
    · exact Or.inl (h₃ e₃ e₄)
  rcases Manifold.Orientation.eq_or_eq_neg o Surface.torusOrientation with rfl | rfl
  · exact key
  · rw [isResolutionPair_neg_iff, isResolutionPair_neg_iff]
    exact key.symm

end FurtherTheorems.TorusSkein
