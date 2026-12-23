/-
Skein triples of simple closed curves of the torus, read from the slopes of the curves.
-/
import Canon.Lemmas.FurtherTheorems.TorusSkein.Presentation
import Canon.Lemmas.Skein.LinkingSign
import Canon.FurtherTheorems.TorusSkein

/-!
# Skein triples of curves of the torus

A simple closed curve of the torus with a slope other than zero is carried by a smooth isotopy of
the torus onto the curve `z ↦ (z ^ p, z ^ q)` of the same slope `(p, q)`, and the isotopy carries
the vertical bands with it.  Two of these curves whose slopes have determinant `±1` cross once, and
smoothing the crossing gives the curves whose slopes are the sum and the difference.  Hence the two
resolutions of the crossing of two curves of the torus can be read from the slopes.

## Main results

* `FurtherTheorems.TorusSkein.HasSlope.isotopicB_slopeLink`: the vertical band over a curve of given
  slope.
* `FurtherTheorems.TorusSkein.exists_sign_isSkeinTriple`: the skein triples of the curves
  `z ↦ (z ^ p, z ^ q)`, for every orientation of the torus.
* `FurtherTheorems.TorusSkein.isResolutionPair_cases`: the two curves which cross both of two
  curves crossing once are the resolutions of the crossing.
* `FurtherTheorems.TorusSkein.IsResolutionPair.mul_eq`: the product of the classes of two curves in
  terms of the resolutions of their crossing.
-/

open scoped Manifold ContDiff
open Set Skein Skein.Punctured

noncomputable section

namespace FurtherTheorems.TorusSkein

/-! ### Straightening a curve -/

/-- The curve `z ↦ (z ^ p, z ^ q)` of the torus, for `u = (p, q)`, with its vertical framing. -/
def slopeLink (u : ℤ × ℤ) :
    FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ) :=
  FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (torusCurve u.1 u.2 ×ˢ Icc (-1 : ℝ) 1)

/-- The underlying set of `slopeLink u`, for `u` with coprime coordinates. -/
theorem coe_slopeLink {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) :
    (slopeLink u : Set ((Circle × Circle) × ℝ)) = torusCurve u.1 u.2 ×ˢ Icc (-1 : ℝ) 1 :=
  coe_ofSet_torusCurve_prod_Icc hu (by norm_num)

/-- Opposite vectors give the same framed link. -/
theorem slopeLink_neg (u : ℤ × ℤ) : slopeLink (-u) = slopeLink u := by
  unfold slopeLink
  rw [Prod.fst_neg, Prod.snd_neg, torusCurve_neg_neg]

/-- The underlying set of a simple closed curve of the torus with its vertical framing. -/
theorem coe_verticalLink_eq_prod (K : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1) :
    (verticalLink K : Set ((Circle × Circle) × ℝ)) = K.carrier ×ˢ Icc (-1 : ℝ) 1 := by
  unfold verticalLink
  rw [inwardCopy_of_boundaryless]
  exact FramedLink.coe_ofSet (exists_isBandFamily_carrier_prod_Icc K
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (by norm_num))

/-- **Straightening a curve.**  A simple closed curve of the torus with a slope `w` other than zero
is isotopic, with its vertical framing, to the curve `z ↦ (z ^ p, z ^ q)` for `w = (p, q)`. -/
theorem HasSlope.isotopicB_slopeLink {p : Circle × Circle}
    {K : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1} {w : ℤ × ℤ} (h : HasSlope p K w)
    (hw : w ≠ 0) : (verticalLink K).IsotopicB (slopeLink w) := by
  obtain ⟨c, hc, hK⟩ := h
  obtain ⟨hco, G, hG, hG0, hG1⟩ := hc.exists_family_slopeLoop hw
  obtain ⟨L, -, hL⟩ := hc.exists_link
  obtain ⟨α, β, hαβ⟩ := exists_range_pexp_slopeLoop w
  obtain ⟨a, ha⟩ := Circle.exp_surjective (p.1 * Circle.exp α)⁻¹
  obtain ⟨b, hb⟩ := Circle.exp_surjective (p.2 * Circle.exp β)⁻¹
  -- the isotopy of the punctured torus, followed by a translation which moves with it
  let q : ℝ → Circle × Circle := fun u => (Circle.exp (u * a), Circle.exp (u * b)) * p
  let Θ : Circle × Circle → (Circle × Circle) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯
    (Circle × Circle) := fun g => ⟨Equiv.mulLeft g, contMDiff_mul_left, contMDiff_mul_left⟩
  let Φ : ℝ → Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1 := fun u =>
    ((L.mapDiffeo (G u)).map Subtype.val contMDiff_subtype_val Subtype.val_injective fun x => by
      rw [Manifold.mfderiv_opens_subtype_val]
      exact fun _ _ h => h).mapDiffeo (Θ (q u))
  have hΦ : ∀ u, (Φ u).carrier = (q u * ·) '' (Subtype.val '' (G u '' pSet ![c])) := fun u => by
    rw [Knot.Link.carrier_mapDiffeo, Knot.Link.carrier_map, Knot.Link.carrier_mapDiffeo, hL]
    rfl
  refine (FramedLink.bandIsotopic_of_link_family (Φ := Φ) (fun i => ?_)
    (fun _ _ _ _ => BoundarylessManifold.isInteriorPoint) (by norm_num : (-1 : ℝ) < 1) ?_
    ?_).isotopic
  · have hq : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ q :=
      ((contMDiff_circleExp.comp (contDiff_id.mul contDiff_const).contMDiff).prodMk
        (contMDiff_circleExp.comp (contDiff_id.mul contDiff_const).contMDiff)).mul contMDiff_const
    exact (hq.comp contMDiff_fst).mul (contMDiff_subtype_val.comp
      (hG.comp (contMDiff_fst.prodMk ((L.contMDiff i).comp contMDiff_snd))))
  · have hq : q 0 = p := by simp [q]
    have hid : (G 0 : Surface.puncturedTorus → Surface.puncturedTorus) = id := funext hG0
    rw [coe_verticalLink_eq_prod, hΦ, hK, hq, hid, image_id]
    rfl
  · have hq : ∀ x : Circle × Circle, q 1 * (Circle.exp α * x.1, Circle.exp β * x.2) = x := by
      intro x
      simp only [q, one_mul, ha, hb]
      ext <;> simp
    rw [coe_slopeLink hco, hΦ, hG1, image_val_pSet_single (isPLoop_slopeLoop hco).2.2.2.1, hαβ,
      image_image]
    simp only [hq, image_id']

/-- Let the simple closed curves `K₁`, `K₂` of the torus cross once, and let `K₃`, `K₄` be curves
which are not isotopic and cross each of them once.  There are vectors `u`, `v` of determinant `±1`
such that the four curves are isotopic, with their vertical framings, to the curves of the slopes
`u`, `v`, `u + v` and `u - v`. -/
theorem exists_isotopicB_slopeLink {K₁ K₂ K₃ K₄ : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1}
    (h₁₂ : Surface.CrossOnce K₁.carrier K₂.carrier)
    (h₃₁ : Surface.CrossOnce K₃.carrier K₁.carrier) (h₃₂ : Surface.CrossOnce K₃.carrier K₂.carrier)
    (h₄₁ : Surface.CrossOnce K₄.carrier K₁.carrier) (h₄₂ : Surface.CrossOnce K₄.carrier K₂.carrier)
    (h₃₄ : ¬ Surface.IsotopicB K₃.carrier K₄.carrier) :
    ∃ u v : ℤ × ℤ, (u.1 * v.2 - u.2 * v.1 = 1 ∨ u.1 * v.2 - u.2 * v.1 = -1) ∧
      (verticalLink K₁).IsotopicB (slopeLink u) ∧ (verticalLink K₂).IsotopicB (slopeLink v) ∧
      (verticalLink K₃).IsotopicB (slopeLink (u + v)) ∧
      (verticalLink K₄).IsotopicB (slopeLink (u - v)) := by
  obtain ⟨p, w, hw⟩ := exists_hasSlope ![K₁, K₂, K₃, K₄]
  have d := (hw 0).det_eq (hw 1) h₁₂
  have i₀ := (hw 0).isotopicB_slopeLink (ne_zero_of_det d).1
  have i₁ := (hw 1).isotopicB_slopeLink (ne_zero_of_det d).2
  have i₂ := (hw 2).isotopicB_slopeLink (ne_zero_of_det ((hw 2).det_eq (hw 0) h₃₁)).1
  have i₃ := (hw 3).isotopicB_slopeLink (ne_zero_of_det ((hw 3).det_eq (hw 0) h₄₁)).1
  -- the sign of a slope does not matter
  have sgn : ∀ {a b : ℤ × ℤ}, a = b ∨ a = -b → slopeLink a = slopeLink b := by
    rintro a b (rfl | rfl)
    exacts [rfl, slopeLink_neg b]
  rcases (hw 0).eq_or_eq_of_not_isotopicB (hw 1) (hw 2) (hw 3) h₁₂ h₃₁ h₃₂ h₄₁ h₄₂ h₃₄ with
    ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact ⟨w 0, w 1, d, i₀, i₁, sgn h3 ▸ i₂, sgn h4 ▸ i₃⟩
  · refine ⟨w 0, -w 1, ?_, i₀, (slopeLink_neg (w 1)).symm ▸ i₁, ?_, ?_⟩
    · rw [Prod.fst_neg, Prod.snd_neg]
      rcases d with d | d
      exacts [Or.inr (by linarith), Or.inl (by linarith)]
    · rw [← sub_eq_add_neg, ← sgn h3]
      exact i₂
    · rw [sub_neg_eq_add, ← sgn h4]
      exact i₃

/-! ### The skein triples of the curves `z ↦ (z ^ p, z ^ q)` -/

/-- **Skein triples of straight curves.**  Every orientation of the torus has a sign `ε` such that
for all vectors `u`, `v` of determinant `ε` the skein relation replaces the link which consists of
the curve of slope `u` and, below it, the curve of slope `v` by `A` times the curve of slope `u + v`
plus `A⁻¹` times the curve of slope `u - v`. -/
theorem exists_sign_isSkeinTriple
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ u v : ℤ × ℤ, u.1 * v.2 - u.2 * v.1 = ε →
      ∃ Lp L0 Li : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
        IsSkeinTriple (thickenedOrientation o) Lp L0 Li ∧
        ((slopeLink u).stack (slopeLink v)).IsotopicB Lp ∧
        (slopeLink (u + v)).IsotopicB L0 ∧ (slopeLink (u - v)).IsotopicB Li := by
  -- vectors of determinant `±1` have coprime coordinates, and so have their sum and difference
  have cop : ∀ {u v : ℤ × ℤ}, u.1 * v.2 - u.2 * v.1 = 1 → IsCoprime u.1 u.2 ∧ IsCoprime v.1 v.2 ∧
      IsCoprime (u + v).1 (u + v).2 ∧ IsCoprime (u - v).1 (u - v).2 := fun {u v} h => by
    refine ⟨⟨v.2, -v.1, by linear_combination h⟩, ⟨-u.2, u.1, by linear_combination h⟩,
      ⟨v.2, -v.1, ?_⟩, ⟨v.2, -v.1, ?_⟩⟩
    · rw [Prod.fst_add, Prod.snd_add]
      linear_combination h
    · rw [Prod.fst_sub, Prod.snd_sub]
      linear_combination h
  -- the standard orientation
  have std : ∀ u v : ℤ × ℤ, u.1 * v.2 - u.2 * v.1 = 1 →
      ∃ Lp L0 Li : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
        IsSkeinTriple (thickenedOrientation Surface.torusOrientation) Lp L0 Li ∧
        ((slopeLink u).stack (slopeLink v)).IsotopicB Lp ∧
        (slopeLink (u + v)).IsotopicB L0 ∧ (slopeLink (u - v)).IsotopicB Li := by
    intro u v h
    obtain ⟨hu, hv, hs, hd⟩ := cop h
    refine exists_isSkeinTriple_torusCurve h (a := Real.exp (-1)) (b := Real.exp 1)
      (c := -Real.exp (- -1)) (d := -Real.exp (-1)) (by simp) (by simp) ?_ (by norm_num)
      (by norm_num) ?_ (coe_slopeLink hs) (coe_slopeLink hd)
    · linarith [Real.exp_pos (-1)]
    · rw [FramedLink.coe_stack, coe_slopeLink hu, coe_slopeLink hv, prodMap_image_prod,
        prodMap_image_prod, image_id, image_id, Height.image_up_Icc, Height.image_down_Icc]
  rcases Manifold.Orientation.eq_or_eq_neg o Surface.torusOrientation with rfl | rfl
  · exact ⟨1, Or.inl rfl, std⟩
  · -- the exchange of the two factors carries the standard orientation to the other one
    refine ⟨-1, Or.inr rfl, fun u v h => ?_⟩
    have h' : u.swap.1 * v.swap.2 - u.swap.2 * v.swap.1 = 1 := by
      simp only [Prod.fst_swap, Prod.snd_swap]
      linarith
    have hs : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞
        (Prod.swap : Circle × Circle → Circle × Circle) := contMDiff_snd.prodMk contMDiff_fst
    have hi : Function.Injective (Prod.swap : Circle × Circle → Circle × Circle) :=
      Prod.swap_injective
    have ho : Surface.torusOrientation.Preserves (-Surface.torusOrientation)
        (Prod.swap : Circle × Circle → Circle × Circle) := Surface.reverses_torusOrientation_swap
    have hs' := contMDiff_prodMap_id hs
    have hi' := hi.prodMap (Function.injective_id (α := ℝ))
    have ho' := preserves_prodMap_id_of_contMDiff hs ho
    have hmap : ∀ w : ℤ × ℤ, IsCoprime w.swap.1 w.swap.2 →
        (slopeLink w.swap).map (Prod.map Prod.swap id) = slopeLink w := fun w hw => by
      refine FramedLink.ext ?_
      rw [FramedLink.coe_map_prodMap_id hs hi ho, coe_slopeLink hw, coe_slopeLink hw.symm,
        prodMap_image_prod, image_id]
      unfold torusCurve
      rw [← range_comp]
      rfl
    obtain ⟨hu, hv, hp, hm⟩ := cop h'
    obtain ⟨Lp, L0, Li, ht, ep, e0, ei⟩ := std _ _ h'
    refine ⟨Lp.map (Prod.map Prod.swap id), L0.map (Prod.map Prod.swap id),
      Li.map (Prod.map Prod.swap id), ht.map hs' hi' ho', ?_, ?_, ?_⟩
    · rw [← hmap u hu, ← hmap v hv, ← FramedLink.map_prodMap_id_stack hs hi ho]
      exact ep.map hs' hi' ho'
    · rw [← hmap (u + v) hp]
      exact e0.map hs' hi' ho'
    · rw [← hmap (u - v) hm]
      exact ei.map hs' hi' ho'

/-! ### The resolutions of a crossing -/

/-- **The two resolutions of a crossing on the torus.**  Let the simple closed curves `K₁`, `K₂` of
the torus cross once, and let `K₃`, `K₄` be curves which are not isotopic and cross each of them
once.  Then `K₃` and `K₄` are the two resolutions of the crossing of `K₁` with `K₂`, in this order
or in the other one, and in the opposite order those of the crossing of `K₂` with `K₁`. -/
theorem isResolutionPair_cases
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    {K₁ K₂ K₃ K₄ : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1}
    (h₁₂ : Surface.CrossOnce K₁.carrier K₂.carrier)
    (h₃₁ : Surface.CrossOnce K₃.carrier K₁.carrier) (h₃₂ : Surface.CrossOnce K₃.carrier K₂.carrier)
    (h₄₁ : Surface.CrossOnce K₄.carrier K₁.carrier) (h₄₂ : Surface.CrossOnce K₄.carrier K₂.carrier)
    (h₃₄ : ¬ Surface.IsotopicB K₃.carrier K₄.carrier) :
    IsResolutionPair o K₁ K₂ K₃ K₄ ∧ IsResolutionPair o K₂ K₁ K₄ K₃ ∨
      IsResolutionPair o K₁ K₂ K₄ K₃ ∧ IsResolutionPair o K₂ K₁ K₃ K₄ := by
  obtain ⟨ε, hε, H⟩ := exists_sign_isSkeinTriple o
  obtain ⟨u, v, hd, i₁, i₂, i₃, i₄⟩ := exists_isotopicB_slopeLink h₁₂ h₃₁ h₃₂ h₄₁ h₄₂ h₃₄
  have key : ∀ {J₁ J₂ J₃ J₄ : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1} (a b : ℤ × ℤ),
      Surface.CrossOnce J₁.carrier J₂.carrier → a.1 * b.2 - a.2 * b.1 = ε →
      (verticalLink J₁).IsotopicB (slopeLink a) → (verticalLink J₂).IsotopicB (slopeLink b) →
      (verticalLink J₃).IsotopicB (slopeLink (a + b)) →
      (verticalLink J₄).IsotopicB (slopeLink (a - b)) → IsResolutionPair o J₁ J₂ J₃ J₄ := by
    intro J₁ J₂ J₃ J₄ a b hc hab j₁ j₂ j₃ j₄
    obtain ⟨Lp, L0, Li, ht, hp, h0, hi⟩ := H a b hab
    exact ⟨hc, Lp, L0, Li, ht, ((FramedLink.stack_isotopic_left _ j₁).trans _ _ _
      (FramedLink.stack_isotopic_right _ j₂)).trans _ _ _ hp, j₃.trans _ _ _ h0,
      j₄.trans _ _ _ hi⟩
  have i₁' : (verticalLink K₁).IsotopicB (slopeLink (-u)) := (slopeLink_neg u).symm ▸ i₁
  have i₂' : (verticalLink K₂).IsotopicB (slopeLink (-v)) := (slopeLink_neg v).symm ▸ i₂
  have i₄' : (verticalLink K₄).IsotopicB (slopeLink (v - u)) := by
    rwa [← neg_sub u v, slopeLink_neg]
  rcases (by omega : u.1 * v.2 - u.2 * v.1 = ε ∨ u.1 * v.2 - u.2 * v.1 = -ε) with h | h
  · refine Or.inl ⟨key u v h₁₂ h i₁ i₂ i₃ i₄, key v (-u) h₁₂.symm ?_ i₂ i₁' ?_ ?_⟩
    · rw [Prod.fst_neg, Prod.snd_neg]
      linarith
    · rwa [← sub_eq_add_neg]
    · rwa [sub_neg_eq_add, add_comm]
  · refine Or.inr ⟨key u (-v) h₁₂ ?_ i₁ i₂' ?_ ?_, key v u h₁₂.symm (by linarith) i₂ i₁ ?_ i₄'⟩
    · rw [Prod.fst_neg, Prod.snd_neg]
      linarith
    · rwa [← sub_eq_add_neg]
    · rwa [sub_neg_eq_add]
    · rwa [add_comm]

/-- **The product of the classes of two curves which cross once.**  If `K₃` and `K₄` are the two
resolutions of the crossing of `K₁` with `K₂`, then in the skein algebra of the surface the product
of the classes of `K₁` and `K₂` is `A` times the class of `K₃` plus `A⁻¹` times the class of
`K₄`. -/
theorem IsResolutionPair.mul_eq {E H F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace F]
    [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F] {o : Manifold.Orientation I F}
    {K₁ K₂ K₃ K₄ : Knot.Link I F 1} (h : IsResolutionPair o K₁ K₂ K₃ K₄) (R : Type*) [CommRing R]
    (A : Rˣ) :
    curveClass o R A K₁.carrier * curveClass o R A K₂.carrier =
      (A : R) • curveClass o R A K₃.carrier + ((A⁻¹ : Rˣ) : R) • curveClass o R A K₄.carrier := by
  obtain ⟨-, Lp, L0, Li, ht, hp, h0, hi⟩ := h
  have e : ∀ K : Knot.Link I F 1,
      curveClass o R A K.carrier = SkeinModule.mk (thickenedOrientation o) R A (verticalLink K) :=
    fun _ => rfl
  rw [e, e, e, e, SkeinAlgebra.mk_mul_mk, SkeinModule.mk_eq_of_isotopic _ R A hp,
    SkeinModule.mk_eq_of_isotopic _ R A h0, SkeinModule.mk_eq_of_isotopic _ R A hi,
    SkeinModule.mk_skeinTriple _ R A ht]

end FurtherTheorems.TorusSkein
