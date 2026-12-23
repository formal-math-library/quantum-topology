/-
The curves into which the crossing of two curves of the torus is resolved are determined.
-/
import Canon.Lemmas.FurtherTheorems.TorusSkein.Resolution
import Canon.Lemmas.Skein.TorusGenerators

/-!
# The smoothings of the crossing of two curves of the torus

Let the simple closed curves `K₁`, `K₂` of the torus cross once, and let the link of `K₁` above `K₂`
be the first link of a skein triple whose smoothings are curves `K₃`, `K₄`, with vertical framing.
The classes of the curves of the torus form a part of a basis of the skein algebra, so the skein
relation determines the slopes of `K₃` and `K₄`: they are the two curves which cross both `K₁` and
`K₂` once.

## Main results

* `FurtherTheorems.TorusSkein.exists_coord_curveClass`: the coordinates along the class of a curve.
* `FurtherTheorems.TorusSkein.HasSlope.eq_or_eq_of_isSkeinTriple`: the slopes of the smoothings.
* `FurtherTheorems.TorusSkein.HasSlope.eq_or_eq_neg_of_isotopicB`: isotopic curves have the same slope.
* `FurtherTheorems.TorusSkein.exists_isSkeinTriple_iff`: the smoothings are the curves which cross both
  curves once.
-/

open scoped Manifold ContDiff
open Set Skein Skein.Punctured Skein.TorusProductToSum

noncomputable section

namespace FurtherTheorems.TorusSkein

variable {p : Circle × Circle} {K : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1} {w : ℤ × ℤ}
  {K₁ K₂ K₃ K₄ : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1}

section Classes

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The class of a curve of slope other than zero is the threaded element of the slope. -/
theorem HasSlope.curveClass_eq_torusThreaded (h : HasSlope p K w) (hw : w ≠ 0) :
    curveClass Surface.torusOrientation R A K.carrier = torusThreaded R A w := by
  have hco : IsCoprime w.1 w.2 := by
    obtain ⟨c, hc, -⟩ := h
    exact hc.isCoprime_of_ne_zero hw
  refine Eq.trans ?_ (torusThreaded_of_isCoprime R A hco).symm
  refine SkeinModule.mk_eq_of_isotopic _ _ _ (h.isotopicB_verticalLink hw (Or.inl rfl) ?_)
  rw [inwardCopy_of_boundaryless]
  exact coe_ofSet_torusCurve_prod_Icc hco (by norm_num)

/-- A curve of slope zero bounds a disc of the torus, so its class is a scalar. -/
theorem HasSlope.exists_curveClass_eq_smul_one (h : HasSlope p K 0) :
    ∃ r : R, curveClass Surface.torusOrientation R A K.carrier = r • 1 := by
  obtain ⟨c, hc, hK⟩ := h
  let o' := Surface.torusOrientation.restrictOpens Surface.puncturedTorus
  have ho : o'.Preserves Surface.torusOrientation
      (Subtype.val : Surface.puncturedTorus → Circle × Circle) :=
    Surface.torusOrientation.restrictOpens_preserves _
  obtain ⟨α, hα⟩ := Circle.exp_surjective p⁻¹.1
  obtain ⟨β, hβ⟩ := Circle.exp_surjective p⁻¹.2
  have hp : (fun q : Circle × Circle => (Circle.exp α * q.1, Circle.exp β * q.2)) =
      Homeomorph.mulLeft p⁻¹ := by
    rw [hα, hβ]
    rfl
  have key : curveClass Surface.torusOrientation R A K.carrier =
      SkeinAlgebra.mapAlgHom (R := R) (A := A) contMDiff_subtype_val Subtype.val_injective ho
        (pClass o' R A ![c]) := by
    unfold pClass
    rw [mapAlgHom_val_curveClass o' R A ho (exists_framedLink_pSet (isPMulti_single hc)),
      ← curveClass_torus_translate R A _ (exists_framedLink_carrier_prod_Icc K
        (fun _ _ => BoundarylessManifold.isInteriorPoint) (by norm_num)) α β, hp, hK, image_image]
    simp
  rw [key]
  obtain ⟨r, h | h | ⟨h, -⟩⟩ := isStdLoop_pClass o' R A hc
  · exact ⟨r, by rw [h, map_smul, map_one]⟩
  · exact ⟨-(r * ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))), by
      rw [h, map_smul, mapAlgHom_val_punctureClass, smul_neg, smul_smul, neg_smul]⟩
  · exact (not_isCoprime_zero_zero h).elim

/-- **Coordinates along curves.**  For every vector `u` other than zero there is a linear functional
on the skein algebra of the torus which takes the value `1` at the classes of the curves of slope
`u` or `-u` and the value `0` at the classes of all other curves. -/
theorem exists_coord_curveClass {u : ℤ × ℤ} (hu : u ≠ 0) :
    ∃ f : SkeinAlgebra Surface.torusOrientation R A →ₗ[R] R,
      ∀ {p : Circle × Circle} {K : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1} {w : ℤ × ℤ},
        HasSlope p K w → f (curveClass Surface.torusOrientation R A K.carrier) =
          if w = u ∨ w = -u then 1 else 0 := by
  obtain ⟨c, hc1, hc⟩ := exists_coord_torusThreaded R A
  obtain ⟨u', hu', hrep⟩ : ∃ u' : ℤ × ℤ, (u' = u ∨ u' = -u) ∧ IsRep u' := by
    rcases eq_zero_or_isRep_or_isRep_neg u with h | h | h
    · exact absurd h hu
    · exact ⟨u, Or.inl rfl, h⟩
    · exact ⟨-u, Or.inr rfl, h⟩
  refine ⟨c u', fun {p K w} h => ?_⟩
  rcases eq_zero_or_isRep_or_isRep_neg w with rfl | hw | hw
  · obtain ⟨r, hr⟩ := h.exists_curveClass_eq_smul_one R A
    rw [hr, map_smul, hc1, smul_zero, if_neg]
    rintro (h0 | h0)
    · exact hu h0.symm
    · exact hu (neg_eq_zero.1 h0.symm)
  · have h0 : w ≠ 0 := fun h0 => not_isRep_zero (h0 ▸ hw)
    rw [h.curveClass_eq_torusThreaded R A h0, hc u' w hrep hw]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro rfl
      exact hu'
    · intro h1
      rcases hu' with rfl | rfl <;> rcases h1 with rfl | rfl
      · rfl
      · exact absurd hw (not_isRep_neg hrep)
      · exact absurd hrep (not_isRep_neg hw)
      · rfl
  · have h0 : w ≠ 0 := fun h0 => not_isRep_zero (by simpa [h0] using hw)
    rw [h.curveClass_eq_torusThreaded R A h0, ← torusThreaded_neg, hc u' (-w) hrep hw]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro rfl
      rcases hu' with h1 | h1
      · exact Or.inr (by rw [← h1, neg_neg])
      · exact Or.inl (neg_injective h1)
    · intro h1
      rcases hu' with rfl | rfl <;> rcases h1 with rfl | rfl
      · exact absurd hw (not_isRep_neg hrep)
      · exact (neg_neg _).symm
      · rfl
      · rw [neg_neg] at hw
        exact absurd hrep (not_isRep_neg hw)

end Classes

/-- **Coordinates of the product of two curves which cross once.**  Let the curves `K₁`, `K₂` of the
torus cross once, and let `R = ℚ` and `A = 2`.  The sum and the difference of their slopes can be
named `s` and `d` in such a way that the product of the two classes has the coordinate `2` along the
curves of slope `±s` and the coordinate `1/2` along the curves of slope `±d`. -/
theorem HasSlope.exists_coord_mul {w₁ w₂ : ℤ × ℤ} (hw₁ : HasSlope p K₁ w₁) (hw₂ : HasSlope p K₂ w₂)
    (h₁₂ : Surface.CrossOnce K₁.carrier K₂.carrier) :
    ∃ (s d : ℤ × ℤ)
      (f g : SkeinAlgebra Surface.torusOrientation ℚ (Units.mk0 2 two_ne_zero) →ₗ[ℚ] ℚ),
      (s = w₁ + w₂ ∧ d = w₁ - w₂ ∨ s = w₁ - w₂ ∧ d = w₁ + w₂) ∧
      f (curveClass _ ℚ _ K₁.carrier * curveClass _ ℚ _ K₂.carrier) = 2 ∧
      g (curveClass _ ℚ _ K₁.carrier * curveClass _ ℚ _ K₂.carrier) = 2⁻¹ ∧
      ∀ {K : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1} {w : ℤ × ℤ}, HasSlope p K w →
        f (curveClass _ ℚ _ K.carrier) = (if w = s ∨ w = -s then 1 else 0) ∧
          g (curveClass _ ℚ _ K.carrier) = if w = d ∨ w = -d then 1 else 0 := by
  let A : ℚˣ := Units.mk0 2 two_ne_zero
  have d₁₂ : det w₁ w₂ = 1 ∨ det w₁ w₂ = -1 := hw₁.det_eq hw₂ h₁₂
  obtain ⟨Kp, hKp, -⟩ := hw₁.exists_crossOnce hw₂ h₁₂ (Or.inl rfl)
  obtain ⟨Km, hKm, -⟩ := hw₁.exists_crossOnce hw₂ h₁₂ (Or.inr rfl)
  rw [one_smul] at hKp
  rw [neg_one_smul, ← sub_eq_add_neg] at hKm
  have dp : det (w₁ + w₂) w₂ = 1 ∨ det (w₁ + w₂) w₂ = -1 := by
    rwa [det_add_left, det_self, add_zero]
  have dm : det (w₁ - w₂) w₂ = 1 ∨ det (w₁ - w₂) w₂ = -1 := by
    rwa [det_sub_left, det_self, sub_zero]
  have np := (ne_zero_of_det dp).1
  have nm := (ne_zero_of_det dm).1
  have hpm : ¬ (w₁ - w₂ = w₁ + w₂ ∨ w₁ - w₂ = -(w₁ + w₂)) := by
    have h0 : det (w₁ + w₂) (w₁ - w₂) = -2 * det w₁ w₂ := by
      simp only [det, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
      ring
    have h1 : det (w₁ + w₂) (w₁ - w₂) ≠ 0 := by
      rw [h0]
      rcases d₁₂ with d | d <;> rw [d] <;> norm_num
    rintro (h | h) <;> rw [h] at h1
    · exact h1 (det_self _)
    · exact h1 (by rw [det_neg_right, det_self, neg_zero])
  have hmp : ¬ (w₁ + w₂ = w₁ - w₂ ∨ w₁ + w₂ = -(w₁ - w₂)) := fun h =>
    hpm (h.imp Eq.symm fun h => by rw [h, neg_neg])
  have hx := (torusThreaded_isThreadedFamily ℚ A).2.2 w₁ w₂
  rw [← hw₁.curveClass_eq_torusThreaded ℚ A (ne_zero_of_det d₁₂).1,
    ← hw₂.curveClass_eq_torusThreaded ℚ A (ne_zero_of_det d₁₂).2,
    ← hKp.curveClass_eq_torusThreaded ℚ A np, ← hKm.curveClass_eq_torusThreaded ℚ A nm] at hx
  obtain ⟨f, hf⟩ := exists_coord_curveClass ℚ A np
  obtain ⟨g, hg⟩ := exists_coord_curveClass ℚ A nm
  have hfx := congrArg f hx
  have hgx := congrArg g hx
  simp only [map_add, map_smul, hf hKp, hf hKm, hg hKp, hg hKm, true_or, if_true, if_neg hpm,
    if_neg hmp, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hfx hgx
  rcases d₁₂ with d | d <;> rw [d] at hfx hgx
  · exact ⟨_, _, f, g, Or.inl ⟨rfl, rfl⟩, hfx.trans (by simp [zp, A]), hgx.trans (by simp [zp, A]),
      fun h => ⟨hf h, hg h⟩⟩
  · exact ⟨_, _, g, f, Or.inr ⟨rfl, rfl⟩, hgx.trans (by simp [zp, A]), hfx.trans (by simp [zp, A]),
      fun h => ⟨hg h, hf h⟩⟩

/-- The skein relation in the skein algebra of the torus, for a skein triple of the thickened torus
with either orientation. -/
theorem mk_eq_or_mk_eq_of_isSkeinTriple
    {o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)}
    {L L₀ Li : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    (hL : IsSkeinTriple (thickenedOrientation o) L L₀ Li) (R : Type*) [CommRing R] (A : Rˣ) :
    SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L =
        (A : R) • SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L₀ +
          ((A⁻¹ : Rˣ) : R) • SkeinModule.mk _ R A Li ∨
      SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L =
        (A : R) • SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A Li +
          ((A⁻¹ : Rˣ) : R) • SkeinModule.mk _ R A L₀ := by
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  rcases Manifold.Orientation.eq_or_eq_neg o Surface.torusOrientation with rfl | rfl
  · exact Or.inl (SkeinModule.mk_skeinTriple _ _ _ hL)
  · rw [thickenedOrientation, Manifold.Orientation.neg_prod] at hL
    exact Or.inr (SkeinModule.mk_skeinTriple _ _ _ (isSkeinTriple_neg_iff.1 hL))

/-- **The smoothings are determined.**  Let the curves `K₁`, `K₂` of the torus cross once, and let
the link of `K₁` above `K₂` be the first link of a skein triple whose smoothings are isotopic to
`K₃` and `K₄`.  Then the slopes of `K₃` and `K₄` are the sum and the difference of those of `K₁` and
`K₂`, up to sign and in one of the two orders. -/
theorem HasSlope.eq_or_eq_of_isSkeinTriple {w₁ w₂ w₃ w₄ : ℤ × ℤ}
    (hw₁ : HasSlope p K₁ w₁) (hw₂ : HasSlope p K₂ w₂) (hw₃ : HasSlope p K₃ w₃)
    (hw₄ : HasSlope p K₄ w₄) (h₁₂ : Surface.CrossOnce K₁.carrier K₂.carrier)
    {o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)}
    {L L₀ Li : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    (hL : IsSkeinTriple (thickenedOrientation o) L L₀ Li)
    (e : L.IsotopicB ((verticalLink K₁).stack (verticalLink K₂)))
    (e₀ : L₀.IsotopicB (verticalLink K₃))
    (e₁ : Li.IsotopicB (verticalLink K₄)) :
    (w₃ = w₁ + w₂ ∨ w₃ = -(w₁ + w₂)) ∧ (w₄ = w₁ - w₂ ∨ w₄ = -(w₁ - w₂)) ∨
      (w₃ = w₁ - w₂ ∨ w₃ = -(w₁ - w₂)) ∧ (w₄ = w₁ + w₂ ∨ w₄ = -(w₁ + w₂)) := by
  obtain ⟨s, d, f, g, hsd, hf, hg, hfg⟩ := hw₁.exists_coord_mul hw₂ h₁₂
  have hx := mk_eq_or_mk_eq_of_isSkeinTriple hL ℚ (Units.mk0 2 two_ne_zero)
  have hc (K : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1) :
      curveClass Surface.torusOrientation ℚ (Units.mk0 2 two_ne_zero) K.carrier =
        SkeinModule.mk (thickenedOrientation Surface.torusOrientation) ℚ
          (Units.mk0 2 two_ne_zero) (verticalLink K) := rfl
  rw [SkeinModule.mk_eq_of_isotopic _ _ _ e, SkeinModule.mk_eq_of_isotopic _ _ _ e₀,
    SkeinModule.mk_eq_of_isotopic _ _ _ e₁, ← SkeinAlgebra.mk_mul_mk, ← hc K₁, ← hc K₂, ← hc K₃,
    ← hc K₄] at hx
  have h2 {a b : Prop} [Decidable a] [Decidable b]
      (h : (2 : ℚ) * (if a then 1 else 0) + 2⁻¹ * (if b then 1 else 0) = 2) : a := by
    by_contra ha
    rw [if_neg ha] at h
    split_ifs at h <;> norm_num at h
  have h2' {a b : Prop} [Decidable a] [Decidable b]
      (h : (2 : ℚ) * (if a then 1 else 0) + 2⁻¹ * (if b then 1 else 0) = 2⁻¹) : b := by
    by_contra hb
    rw [if_neg hb] at h
    split_ifs at h <;> norm_num at h
  have key : (w₃ = s ∨ w₃ = -s) ∧ (w₄ = d ∨ w₄ = -d) ∨ (w₃ = d ∨ w₃ = -d) ∧ (w₄ = s ∨ w₄ = -s) := by
    rcases hx with hx | hx <;>
      rw [hx, map_add, map_smul, map_smul, (hfg hw₃).1, (hfg hw₄).1] at hf <;>
      rw [hx, map_add, map_smul, map_smul, (hfg hw₃).2, (hfg hw₄).2] at hg
    · exact Or.inl ⟨h2 hf, h2' hg⟩
    · exact Or.inr ⟨h2' hg, h2 hf⟩
  rcases hsd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key
  · exact key.symm

/-- Isotopic curves of the torus have the same slope up to sign. -/
theorem HasSlope.eq_or_eq_neg_of_isotopicB {K' : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1}
    {w' : ℤ × ℤ} (h : HasSlope p K w) (h' : HasSlope p K' w')
    (hiso : Surface.IsotopicB K.carrier K'.carrier) : w' = w ∨ w' = -w := by
  have he := (isOpenEmbedding_mulLeft_val p).isEmbedding
  -- a character has closed lifts over a curve exactly when it vanishes on the slope
  have key {K : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1} {w : ℤ × ℤ}
      (h : HasSlope p K w) (v : ℤ × ℤ) :
      Surface.HasClosedLifts (fun x : Circle × Circle => (p⁻¹ * x).1 ^ v.1 * (p⁻¹ * x).2 ^ v.2)
        K.carrier ↔ v.1 * w.1 + v.2 * w.2 = 0 := by
    obtain ⟨c, hc, hK⟩ := h
    have hχ : ((fun x : Circle × Circle => (p⁻¹ * x).1 ^ v.1 * (p⁻¹ * x).2 ^ v.2) ∘
        fun x : Surface.puncturedTorus => Homeomorph.mulLeft p (x : Circle × Circle)) =
          pchar v := by
      funext x
      simp [pchar]
    rw [hK, image_image, hasClosedLifts_image_iff he, hχ, pSet_single]
    exact hasClosedLifts_pchar_iff hc v
  have hiff (v : ℤ × ℤ) : v.1 * w.1 + v.2 * w.2 = 0 ↔ v.1 * w'.1 + v.2 * w'.2 = 0 := by
    let χ : C(Circle × Circle, Circle) :=
      ⟨fun x => (p⁻¹ * x).1 ^ v.1 * (p⁻¹ * x).2 ^ v.2, by fun_prop⟩
    rw [← key h, ← key h']
    exact ⟨fun h0 => Surface.HasClosedLifts.of_isotopic (χ := χ) hiso.symm h0,
      fun h0 => Surface.HasClosedLifts.of_isotopic (χ := χ) hiso h0⟩
  have hzero {w w' : ℤ × ℤ} (h0 : ∀ v : ℤ × ℤ, v.1 * w.1 + v.2 * w.2 = 0 ↔
      v.1 * w'.1 + v.2 * w'.2 = 0) (hw : w = 0) : w' = 0 := by
    subst hw
    exact Prod.ext (by simpa using (h0 (1, 0)).1 (by simp)) (by simpa using (h0 (0, 1)).1 (by simp))
  by_cases hw : w = 0
  · exact Or.inl ((hzero hiff hw).trans hw.symm)
  have hw' : w' ≠ 0 := fun h0 => hw (hzero (fun v => (hiff v).symm) h0)
  have hco {K : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1} {w : ℤ × ℤ}
      (h : HasSlope p K w) (hw : w ≠ 0) : IsCoprime w.1 w.2 := by
    obtain ⟨c, hc, -⟩ := h
    exact hc.isCoprime_of_ne_zero hw
  refine eq_or_eq_neg_of_det_eq_zero (hco h' hw') (hco h hw) ?_
  have h1 := (hiff (w.2, -w.1)).1 (by ring)
  linarith

/-- **The smoothings are the two curves which cross both curves once.**  Let the curves `K₁`, `K₂`
of the torus cross once.  The curves `K₃` and `K₄` are, up to isotopy, the two smoothings of the
crossing of `K₁` above `K₂` exactly when they are not isotopic and each of them is isotopic to a
curve which crosses `K₁` once and `K₂` once. -/
theorem exists_isSkeinTriple_iff (h₁₂ : Surface.CrossOnce K₁.carrier K₂.carrier) :
    (∃ (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
      (L L₀ Li : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)),
      IsSkeinTriple (thickenedOrientation o) L L₀ Li ∧
      L.IsotopicB ((verticalLink K₁).stack (verticalLink K₂)) ∧
      L₀.IsotopicB (verticalLink K₃) ∧
      Li.IsotopicB (verticalLink K₄)) ↔
    ¬ Surface.IsotopicB K₃.carrier K₄.carrier ∧
      ∀ K ∈ ({K₃, K₄} : Set (Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1)),
        ∃ K' : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1,
          Surface.IsotopicB K.carrier K'.carrier ∧
          Surface.CrossOnce K'.carrier K₁.carrier ∧ Surface.CrossOnce K'.carrier K₂.carrier := by
  constructor
  · rintro ⟨o, L, L₀, Li, hL, e, e₀, e₁⟩
    obtain ⟨p, w, hw⟩ := exists_hasSlope ![K₁, K₂, K₃, K₄]
    have d₁₂ : det (w 0) (w 1) = 1 ∨ det (w 0) (w 1) = -1 := (hw 0).det_eq (hw 1) h₁₂
    have hs := (hw 0).eq_or_eq_of_isSkeinTriple (hw 1) (hw 2) (hw 3) h₁₂ hL e e₀ e₁
    have hne : det (w 2) (w 3) ≠ 0 := by
      have h0 : det (w 0 + w 1) (w 0 - w 1) = -2 * det (w 0) (w 1) := by
        simp only [det, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
        ring
      have h1 : det (w 0 + w 1) (w 0 - w 1) ≠ 0 := by
        rw [h0]
        rcases d₁₂ with d | d <;> rw [d] <;> norm_num
      have h2 : ∀ u v : ℤ × ℤ, det (-u) v = -det u v := fun u v => by
        simp only [det, Prod.fst_neg, Prod.snd_neg]
        ring
      rcases hs with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;>
        rw [h3, h4] <;>
        simpa only [h2, det_neg_right, neg_neg, ne_eq, neg_eq_zero, det_swap (w 0 + w 1)] using h1
    refine ⟨(hw 2).not_isotopicB (hw 3) hne, ?_⟩
    have key {J : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1} {v : ℤ × ℤ} (h : HasSlope p J v)
        (hv : (v = w 0 + w 1 ∨ v = -(w 0 + w 1)) ∨ (v = w 0 - w 1 ∨ v = -(w 0 - w 1))) :
        ∃ K' : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1,
          Surface.IsotopicB J.carrier K'.carrier ∧
          Surface.CrossOnce K'.carrier K₁.carrier ∧ Surface.CrossOnce K'.carrier K₂.carrier := by
      obtain ⟨η, hη, hv⟩ : ∃ η : ℤ, (η = 1 ∨ η = -1) ∧
          (w 0 + η • w 1 = v ∨ w 0 + η • w 1 = -v) := by
        rcases hv with hv | hv
        · refine ⟨1, Or.inl rfl, ?_⟩
          rcases hv with rfl | rfl <;> simp
        · refine ⟨-1, Or.inr rfl, ?_⟩
          rcases hv with rfl | rfl <;> simp [sub_eq_add_neg]
      obtain ⟨K', hK', h1, h2⟩ := (hw 0).exists_crossOnce (hw 1) h₁₂ hη
      have hK0 := (ne_zero_of_det (hK'.det_eq (hw 0) h1)).1
      exact ⟨K', (hK'.isotopicB h hK0 (by rcases hv with h | h <;> rw [h] <;> simp)).symm, h1, h2⟩
    rintro K (rfl | rfl)
    · exact key (hw 2) (hs.imp And.left And.left)
    · exact key (hw 3) (hs.symm.imp And.right And.right)
  · rintro ⟨h₃₄, h⟩
    obtain ⟨K, i₃, h₃₁, h₃₂⟩ := h K₃ (Or.inl rfl)
    obtain ⟨K', i₄, h₄₁, h₄₂⟩ := h K₄ (Or.inr rfl)
    obtain ⟨p, w, hw⟩ := exists_hasSlope ![K₁, K₃, K₄, K, K']
    have key {J J' : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1} {v v' : ℤ × ℤ}
        (h : HasSlope p J v) (h' : HasSlope p J' v') (hv : v' ≠ 0)
        (hJ : Surface.IsotopicB J.carrier J'.carrier) :
        (verticalLink J').IsotopicB (verticalLink J) := by
      have h0 := h.eq_or_eq_neg_of_isotopicB h' hJ
      have hco : IsCoprime v'.1 v'.2 := by
        obtain ⟨c, hc, -⟩ := h'
        exact hc.isCoprime_of_ne_zero hv
      have hL := coe_ofSet_torusCurve_prod_Icc hco (show (-1 : ℝ) < 1 by norm_num)
      refine (h'.isotopicB_verticalLink hv (Or.inl rfl) hL).trans _ _ _
        (h.isotopicB_verticalLink (u := v') ?_ ?_ hL).symm
      · rintro rfl
        exact hv (by simpa using h0)
      · rcases h0 with h0 | h0 <;> rw [h0] <;> simp
    obtain ⟨o, -, L, L₀, Li, hL, e, e₀, e₁⟩ : ∃ o, IsResolutionPair o K₁ K₂ K K' :=
      (isResolutionPair_or_of_crossOnce Surface.torusOrientation h₁₂ h₃₁ h₃₂ h₄₁ h₄₂
        fun h0 => h₃₄ ((i₃.trans h0).trans i₄.symm)).elim (fun h => ⟨_, h⟩)
        fun h => ⟨_, isResolutionPair_neg_iff.2 h⟩
    exact ⟨o, L, L₀, Li, hL, e.symm,
      e₀.symm.trans _ _ _ (key (hw 1) (hw 3) (ne_zero_of_det ((hw 3).det_eq (hw 0) h₃₁)).1 i₃),
      e₁.symm.trans _ _ _ (key (hw 2) (hw 4) (ne_zero_of_det ((hw 4).det_eq (hw 0) h₄₁)).1 i₄)⟩

end FurtherTheorems.TorusSkein
