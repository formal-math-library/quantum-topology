/-
A Riemann surface with hyperelliptic coordinates is the hyperelliptic curve.
-/
import Canon.Geometry.Manifold.RiemannSurface.Basic
import Canon.Lemmas.RiemannSurface.InverseHolomorphic
import Canon.Lemmas.RiemannSurface.OpenMapping
import Canon.Published2.Hyperelliptic.Model
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Models of hyperelliptic curves

The curve `Curve E` has its affine coordinates as a model, and every Riemann surface with a model of
the equation `E` is isomorphic to it.

## Main results

* `Published2.Hyperelliptic.exists_isModel_curve`: the affine coordinates of the curve are a model.
* `Published2.Hyperelliptic.IsModel.exists_biholomorph`: a surface with a model is isomorphic to the
  curve, by an isomorphism that preserves the coordinates.
-/

open Polynomial Set Filter Topology Manifold

namespace Published2.Hyperelliptic

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}

/-- The value of a polynomial in one of the two variables. -/
theorem eval_aeval_X (p : ℂ[X]) (w : Fin 2 → ℂ) (i : Fin 2) :
    (aeval (MvPolynomial.X i) p).eval w = p.eval (w i) := by
  rw [← MvPolynomial.coe_aeval_eq_eval]
  simpa using (aeval_algHom_apply (MvPolynomial.aeval w) (.X i) p).symm

/-- The values of the polynomial `Y ^ 2 - p(X)`. -/
theorem eval_curvePolynomial (p : ℂ[X]) (w : Fin 2 → ℂ) :
    (curvePolynomial p).eval w = w 1 ^ 2 - p.eval (w 0) := by
  simp [curvePolynomial, eval_aeval_X]

/-- The derivative of the polynomial `Y ^ 2 - p(X)` in the second variable. -/
theorem eval_pderiv_curvePolynomial (p : ℂ[X]) (w : Fin 2 → ℂ) :
    ((curvePolynomial p).pderiv 1).eval w = 2 * w 1 := by
  simp [curvePolynomial, Derivation.map_aeval]

/-- The curve `y ^ 2 = p(x)` is nonsingular if and only if `p` has no multiple roots. -/
theorem nonsingular_curvePolynomial_iff {p : ℂ[X]} : (∀ w : Fin 2 → ℂ,
    (curvePolynomial p).eval w = 0 → ∃ i, ((curvePolynomial p).pderiv i).eval w ≠ 0) ↔
      p.Separable := by
  have h0 (w : Fin 2 → ℂ) : ((curvePolynomial p).pderiv 0).eval w = -p.derivative.eval (w 0) := by
    simp [curvePolynomial, Derivation.map_aeval, eval_aeval_X]
  simp only [separable_iff, eval_curvePolynomial, Fin.exists_fin_two, h0,
    eval_pderiv_curvePolynomial]
  refine ⟨fun h a => or_iff_not_imp_left.2 fun ha => ?_, fun h w hw => ?_⟩
  · simpa using h ![a, 0] (by simpa using ha)
  · by_cases h' : w 1 = 0
    · exact .inl (neg_ne_zero.2 ((h (w 0)).resolve_left fun h0 => h0 (by simpa [h'] using hw)))
    · exact .inr (mul_ne_zero two_ne_zero h')

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The zeros of the polynomial `Y ^ 2 - p(X)` are the points of the affine curve. -/
theorem bijOn_curvePolynomial_iff {p : ℂ[X]} {U : Set S} {x y : S → ℂ} :
    BijOn (fun z => ![x z, y z]) U {w | (curvePolynomial p).eval w = 0} ↔
      BijOn (fun z => (x z, y z)) U (affineCurve p) := by
  have h : BijOn (finTwoArrowEquiv ℂ) {w | (curvePolynomial p).eval w = 0} (affineCurve p) :=
    (finTwoArrowEquiv ℂ).bijOn fun w => by simp [affineCurve, eval_curvePolynomial, sub_eq_zero]
  have h' : BijOn (finTwoArrowEquiv ℂ).symm (affineCurve p) {w | (curvePolynomial p).eval w = 0} :=
    (finTwoArrowEquiv ℂ).symm.bijOn fun w => by
      simp [affineCurve, eval_curvePolynomial, sub_eq_zero]
  exact ⟨h.comp, h'.comp⟩

/-- The affine pieces with the equation `y ^ 2 = p(x)`. -/
theorem isAffinePiece_curvePolynomial_iff {p : ℂ[X]} {U : Set S} {x y : S → ℂ} :
    IsAffinePiece (curvePolynomial p) U x y ↔ p.Separable ∧ IsOpen U ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) x U ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) y U ∧
        BijOn (fun z => (x z, y z)) U (affineCurve p) :=
  ⟨fun h => ⟨nonsingular_curvePolynomial_iff.1 h.nonsingular, h.isOpen, h.mdifferentiableOn_x,
      h.mdifferentiableOn_y, bijOn_curvePolynomial_iff.1 h.bijOn_curve⟩,
    fun ⟨hp, hU, hx, hy, hb⟩ => ⟨nonsingular_curvePolynomial_iff.2 hp, hU, hx, hy,
      bijOn_curvePolynomial_iff.2 hb⟩⟩

namespace IsAffinePiece

variable {p : ℂ[X]} {U : Set S} {x y : S → ℂ} (h : IsAffinePiece (curvePolynomial p) U x y)

include h

/-- The polynomial of an affine piece has no multiple roots. -/
theorem separable : p.Separable :=
  (isAffinePiece_curvePolynomial_iff.1 h).1

/-- The coordinates of an affine piece are a bijection to the affine curve. -/
theorem bijOn : BijOn (fun z => (x z, y z)) U (affineCurve p) :=
  bijOn_curvePolynomial_iff.1 h.bijOn_curve

/-- The coordinates of an affine piece satisfy the equation of the curve. -/
theorem mem (z : S) (hz : z ∈ U) : (x z, y z) ∈ affineCurve p :=
  h.bijOn.mapsTo hz

end IsAffinePiece

/-- A function is holomorphic at a point if it is a holomorphic function of a chart there. -/
theorem mdifferentiableAt_of_mem_atlas {f : S → ℂ}
    {e : OpenPartialHomeomorph S ℂ} (he : e ∈ atlas ℂ S) {z : S} (hz : z ∈ e.source)
    (h : DifferentiableAt ℂ (f ∘ e.symm) (e z)) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z := by
  have h₁ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ((f ∘ e.symm) ∘ e) z :=
    (mdifferentiableAt_iff_differentiableAt.2 h).comp z (mdifferentiableAt_atlas he hz)
  refine h₁.congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hz] with w hw
  rw [Function.comp_apply, Function.comp_apply, e.left_inv hw]

/-- A coordinate of an affine curve is holomorphic on a surface glued from such curves. -/
theorem mdifferentiableOn_extend {p : ℂ[X]} (hp : p.Separable)
    {i : affineCurve p → S} (hi : IsOpenEmbedding i)
    (h : ∀ e ∈ coordinates p, e.lift_openEmbedding hi ∈ atlas ℂ S) {G : ℂ × ℂ → ℂ}
    (hG : Differentiable ℂ G) {f : S → ℂ} (hf : ∀ z, f (i z) = G z.1) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (range i) := by
  rintro _ ⟨z, rfl⟩
  obtain ⟨e, he, hz⟩ := exists_mem_coordinates hp z
  refine (mdifferentiableAt_of_mem_atlas (h e he) ⟨z, hz, rfl⟩ ?_).mdifferentiableWithinAt
  have h₁ : f ∘ (e.lift_openEmbedding hi).symm = fun t => G (e.symm t).1 :=
    funext fun t => hf _
  rw [h₁, e.lift_openEmbedding_apply]
  exact (hG _).comp _ ((differentiableOn_symm he).differentiableAt
    (e.open_target.mem_nhds (e.map_source hz)))

/-- The affine coordinates of the hyperelliptic curve are a model of it. -/
theorem exists_isModel_curve (E : Equation g) : ∃ x y u v : Curve E → ℂ,
    IsModel E (range (Curve.ofAffine E)) (range (Curve.ofInfinity E)) x y u v ∧
      (∀ z, (x (Curve.ofAffine E z), y (Curve.ofAffine E z)) = z.1) ∧
      ∀ w, (u (Curve.ofInfinity E w), v (Curve.ofInfinity E w)) = w.1 := by
  have hi := Curve.isOpenEmbedding_ofAffine E
  have hj := Curve.isOpenEmbedding_ofInfinity E
  obtain ⟨c, hc⟩ : ∃ c : Curve E → ℂ × ℂ, ∀ z, c (Curve.ofAffine E z) = z.1 :=
    ⟨Function.extend (Curve.ofAffine E) Subtype.val 0, hi.injective.extend_apply _ _⟩
  obtain ⟨d, -, hd⟩ := Curve.exists_coord E
  have hp {G : ℂ × ℂ → ℂ} (hG : Differentiable ℂ G) := mdifferentiableOn_extend E.2.1 hi
    (fun e he => Or.inl ⟨e, he, rfl⟩) hG (f := fun z => G (c z)) fun z => congrArg G (hc z)
  have hq {G : ℂ × ℂ → ℂ} (hG : Differentiable ℂ G) := mdifferentiableOn_extend
    E.atInfinity.2.1 hj (fun e he => Or.inr ⟨e, he, rfl⟩) hG (f := fun w => G (d w))
    fun w => congrArg G (hd w)
  refine ⟨fun z => (c z).1, fun z => (c z).2, fun w => (d w).1, fun w => (d w).2,
    ⟨isAffinePiece_curvePolynomial_iff.2 ⟨E.2.1, hi.isOpen_range, hp differentiable_fst,
        hp differentiable_snd, ?_, ?_, ?_⟩,
      isAffinePiece_curvePolynomial_iff.2 ⟨E.atInfinity.2.1, hj.isOpen_range,
        hq differentiable_fst, hq differentiable_snd, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, hc, hd⟩
  · rintro _ ⟨z, rfl⟩
    exact mem_of_eq_of_mem (hc z) z.2
  · rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩ h
    exact congrArg _ (Subtype.ext ((hc z).symm.trans (h.trans (hc z'))))
  · exact fun z hz => ⟨_, ⟨⟨z, hz⟩, rfl⟩, hc _⟩
  · rintro _ ⟨w, rfl⟩
    exact mem_of_eq_of_mem (hd w) w.2
  · rintro _ ⟨w, rfl⟩ _ ⟨w', rfl⟩ h
    exact congrArg _ (Subtype.ext ((hd w).symm.trans (h.trans (hd w'))))
  · exact fun w hw => ⟨_, ⟨⟨w, hw⟩, rfl⟩, hd _⟩
  · exact eq_univ_of_forall (Curve.ofAffine_or_ofInfinity E)
  · rintro _ ⟨z, rfl⟩
    rw [hc]
    constructor
    · rintro ⟨w, hw⟩
      exact ((Curve.ofAffine_eq_ofInfinity_iff E z w).1 hw.symm).1
    · exact fun h => ⟨⟨_, change_mem E z.2 h⟩,
        ((Curve.ofAffine_eq_ofInfinity_iff E z _).2 ⟨h, rfl⟩).symm⟩
  · rintro _ ⟨⟨z, rfl⟩, w, hw⟩
    obtain ⟨h₁, h₂⟩ := (Curve.ofAffine_eq_ofInfinity_iff E z w).1 hw.symm
    rw [hc, ← hw, hd, h₂]
    refine ⟨rfl, ?_⟩
    change z.1.2 / z.1.1 ^ (g + 1) = z.1.2 * z.1.1⁻¹ ^ (g + 1)
    rw [inv_pow, div_eq_mul_inv]

omit [RiemannSurface S] in
/-- A map to a surface glued from affine curves is holomorphic if the coordinates of its values
are. -/
theorem mdifferentiableOn_of_coord {p : ℂ[X]} {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] (hp : p.Separable) {i : affineCurve p → X} (hi : IsOpenEmbedding i)
    (h : ∀ e ∈ coordinates p, e.lift_openEmbedding hi ∈ atlas ℂ X) {U : Set S} (hU : IsOpen U)
    {x y : S → ℂ} (hx : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) x U) (hy : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) y U)
    {F : S → X} (hF : ∀ z ∈ U, ∃ w : affineCurve p, i w = F z ∧ w.1 = (x z, y z)) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F U := by
  intro z hz
  have hx' := (hx z hz).mdifferentiableAt (hU.mem_nhds hz)
  have hy' := (hy z hz).mdifferentiableAt (hU.mem_nhds hz)
  obtain ⟨w, hw, hwz⟩ := hF z hz
  obtain ⟨e, he, hwe⟩ := exists_mem_coordinates hp w
  have hc : Tendsto F (𝓝 z) (𝓝 (i w)) := by
    intro N hN
    rw [← hi.map_nhds_eq, mem_map, nhds_subtype] at hN
    obtain ⟨V, hV, hVN⟩ := hN
    rw [hwz] at hV
    have hV' : ∀ᶠ z' in 𝓝 z, (x z', y z') ∈ V := (hx'.continuousAt.prodMk hy'.continuousAt) hV
    rw [mem_map]
    filter_upwards [hU.mem_nhds hz, hV'] with z' h₁ h₂
    obtain ⟨w', hw', hwz'⟩ := hF z' h₁
    have h₃ : w'.1 ∈ V := mem_of_eq_of_mem hwz' h₂
    have h₄ : i w' ∈ N := hVN h₃
    rwa [hw'] at h₄
  have hs : i w ∈ (e.lift_openEmbedding hi).source := ⟨w, hwe, rfl⟩
  have hs' := (hU.eventually_mem hz).and (hc ((e.lift_openEmbedding hi).open_source.mem_nhds hs))
  have h₁ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e.lift_openEmbedding hi ∘ F) z := by
    rcases he with he | he
    · refine hx'.congr_of_eventuallyEq ?_
      filter_upwards [hs'] with z' ⟨hz', w', hwe', hwF⟩
      obtain ⟨w₁, hw₁, hwz₁⟩ := hF z' hz'
      rw [Function.comp_apply, ← hwF, e.lift_openEmbedding_apply, (he w' hwe').1,
        hi.injective (hwF.trans hw₁.symm), hwz₁]
    · refine hy'.congr_of_eventuallyEq ?_
      filter_upwards [hs'] with z' ⟨hz', w', hwe', hwF⟩
      obtain ⟨w₁, hw₁, hwz₁⟩ := hF z' hz'
      rw [Function.comp_apply, ← hwF, e.lift_openEmbedding_apply, (he w' hwe').1,
        hi.injective (hwF.trans hw₁.symm), hwz₁]
  refine MDifferentiableAt.mdifferentiableWithinAt (((mdifferentiableAt_atlas_symm (h e he)
    ?_).comp z h₁).congr_of_eventuallyEq ?_)
  · rw [Function.comp_apply, ← hw]
    exact (e.lift_openEmbedding hi).map_source hs
  · filter_upwards [hs'] with z' hz'
    exact ((e.lift_openEmbedding hi).left_inv hz'.2).symm

variable {E : Equation g} {U V : Set S} {x y u v : S → ℂ}

/-- The signs of `y` and `v` may be changed. -/
theorem IsModel.neg (h : IsModel E U V x y u v) : IsModel E U V x (-y) u (-v) := by
  have hb {p : ℂ[X]} {N : Set S} {a b : S → ℂ}
      (hb : BijOn (fun z => (a z, b z)) N (affineCurve p)) :
      BijOn (fun z => (a z, (-b) z)) N (affineCurve p) := by
    refine ⟨fun z hz => (neg_sq _).trans (hb.mapsTo hz), fun z hz z' hz' h => hb.injOn hz hz' ?_,
      fun w hw => ?_⟩
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      exact Prod.ext h₁ (neg_injective h₂)
    · obtain ⟨z, hz, hzw⟩ := hb.surjOn (show (w.1, -w.2) ∈ affineCurve p from (neg_sq _).trans hw)
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hzw
      exact ⟨z, hz, Prod.ext h₁ (neg_eq_iff_eq_neg.2 h₂)⟩
  exact ⟨isAffinePiece_curvePolynomial_iff.2 ⟨h.affine.separable, h.affine.isOpen,
      h.affine.mdifferentiableOn_x, h.affine.mdifferentiableOn_y.neg, hb h.affine.bijOn⟩,
    isAffinePiece_curvePolynomial_iff.2 ⟨h.infinity.separable, h.infinity.isOpen,
      h.infinity.mdifferentiableOn_x, h.infinity.mdifferentiableOn_y.neg, hb h.infinity.bijOn⟩,
    h.union_eq, h.mem_iff,
    fun z hz => ⟨(h.eq_change z hz).1, by simp [(h.eq_change z hz).2]⟩⟩

section Comp

variable {T : Type*} [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]

/-- The preimage of an affine piece under a holomorphic bijection. -/
theorem IsAffinePiece.comp {f : MvPolynomial (Fin 2) ℂ} (h : IsAffinePiece f U x y) {F : T ≃ S}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) : IsAffinePiece f (F ⁻¹' U) (x ∘ F) (y ∘ F) where
  nonsingular := h.nonsingular
  isOpen := h.isOpen.preimage hF.continuous
  mdifferentiableOn_x := h.mdifferentiableOn_x.comp hF.mdifferentiableOn (mapsTo_preimage F U)
  mdifferentiableOn_y := h.mdifferentiableOn_y.comp hF.mdifferentiableOn (mapsTo_preimage F U)
  bijOn_curve := h.bijOn_curve.comp (F.bijOn fun _ => Iff.rfl)

/-- A surface that is isomorphic to one with hyperelliptic coordinates has such coordinates. -/
theorem IsModel.comp (h : IsModel E U V x y u v)
    (e : RiemannSurface.Biholomorph T S) : IsModel E (e.toEquiv ⁻¹' U) (e.toEquiv ⁻¹' V)
      (x ∘ e.toEquiv) (y ∘ e.toEquiv) (u ∘ e.toEquiv) (v ∘ e.toEquiv) where
  affine := h.affine.comp e.mdifferentiable_toFun
  infinity := h.infinity.comp e.mdifferentiable_toFun
  union_eq := by rw [← preimage_union, h.union_eq, preimage_univ]
  mem_iff z := h.mem_iff (e.toEquiv z)
  eq_change z := h.eq_change (e.toEquiv z)

end Comp

/-- A Riemann surface with hyperelliptic coordinates is isomorphic to the hyperelliptic curve, by an
isomorphism that preserves the coordinates. -/
theorem IsModel.exists_biholomorph (h : IsModel E U V x y u v) :
    ∃ e : RiemannSurface.Biholomorph S (Curve E),
      (∀ z (hz : z ∈ U), e.toEquiv z = Curve.ofAffine E ⟨(x z, y z), h.affine.mem z hz⟩) ∧
      ∀ z (hz : z ∈ V), e.toEquiv z = Curve.ofInfinity E ⟨(u z, v z), h.infinity.mem z hz⟩ := by
  classical
  have hV (z) (hz : z ∉ U) : z ∈ V := (h.union_eq.ge (mem_univ z)).resolve_left hz
  let F (z : S) : Curve E :=
    if hz : z ∈ U then Curve.ofAffine E ⟨(x z, y z), h.affine.mem z hz⟩
    else Curve.ofInfinity E ⟨(u z, v z), h.infinity.mem z (hV z hz)⟩
  have hFU (z) (hz : z ∈ U) : F z = Curve.ofAffine E ⟨(x z, y z), h.affine.mem z hz⟩ := dif_pos hz
  have hFV (z) (hz : z ∈ V) : F z = Curve.ofInfinity E ⟨(u z, v z), h.infinity.mem z hz⟩ := by
    by_cases hz' : z ∈ U
    · rw [hFU z hz', Curve.ofAffine_eq_ofInfinity_iff]
      obtain ⟨h₁, h₂⟩ := h.eq_change z ⟨hz', hz⟩
      refine ⟨(h.mem_iff z hz').1 hz, Prod.ext h₁ ?_⟩
      change v z = y z / x z ^ (g + 1)
      rw [h₂, h₁, inv_pow, div_eq_mul_inv]
    · exact dif_neg hz'
  have hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F := by
    have h₁ := mdifferentiableOn_of_coord E.2.1 (Curve.isOpenEmbedding_ofAffine E)
      (fun e he => Or.inl ⟨e, he, rfl⟩) h.affine.isOpen h.affine.mdifferentiableOn_x
      h.affine.mdifferentiableOn_y (F := F) fun z hz => ⟨_, (hFU z hz).symm, rfl⟩
    have h₂ := mdifferentiableOn_of_coord E.atInfinity.2.1
      (Curve.isOpenEmbedding_ofInfinity E) (fun e he => Or.inr ⟨e, he, rfl⟩) h.infinity.isOpen
      h.infinity.mdifferentiableOn_x h.infinity.mdifferentiableOn_y (F := F)
      fun z hz => ⟨_, (hFV z hz).symm, rfl⟩
    intro z
    by_cases hz : z ∈ U
    · exact (h₁ z hz).mdifferentiableAt (h.affine.isOpen.mem_nhds hz)
    · exact (h₂ z (hV z hz)).mdifferentiableAt (h.infinity.isOpen.mem_nhds (hV z hz))
  have hVV (z) (hz : z ∈ V) (z') (hz' : z' ∈ V) (hF : F z = F z') : z = z' := by
    rw [hFV z hz, hFV z' hz'] at hF
    exact h.infinity.bijOn.injOn hz hz' (congrArg Subtype.val (Curve.ofInfinity_injective E hF))
  have hUV (z) (hz : z ∈ U) (z') (hz' : z' ∈ V) (hF : F z = F z') : z = z' := by
    refine hVV z ((h.mem_iff z hz).2 ?_) z' hz' hF
    rw [hFU z hz, hFV z' hz'] at hF
    exact ((Curve.ofAffine_eq_ofInfinity_iff E _ _).1 hF).1
  have hb : Function.Bijective F := by
    refine ⟨fun z z' hF => ?_, fun c => ?_⟩
    · by_cases hz : z ∈ U <;> by_cases hz' : z' ∈ U
      · rw [hFU z hz, hFU z' hz'] at hF
        exact h.affine.bijOn.injOn hz hz' (congrArg Subtype.val (Curve.ofAffine_injective E hF))
      · exact hUV z hz z' (hV z' hz') hF
      · exact (hUV z' hz' z (hV z hz) hF.symm).symm
      · exact hVV z (hV z hz) z' (hV z' hz') hF
    · rcases Curve.ofAffine_or_ofInfinity E c with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · obtain ⟨z, hz, hw⟩ := h.affine.bijOn.surjOn w.2
        exact ⟨z, (hFU z hz).trans (congrArg _ (Subtype.ext hw))⟩
      · obtain ⟨z, hz, hw⟩ := h.infinity.bijOn.surjOn w.2
        exact ⟨z, (hFV z hz).trans (congrArg _ (Subtype.ext hw))⟩
  have ho : IsOpenMap F := fun N hN =>
    RiemannSurfaceOpenMapping.isOpen_image_of_mdifferentiableOn_of_injOn hN hd.mdifferentiableOn
      hb.1.injOn
  have hc : Continuous (Equiv.ofBijective F hb).symm := continuous_def.2 fun N hN => by
    rw [← Equiv.image_eq_preimage_symm]
    exact ho N hN
  refine ⟨⟨Equiv.ofBijective F hb, hd, mdifferentiableOn_univ.1 ?_⟩, hFU, hFV⟩
  exact RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn isOpen_univ isOpen_univ
    hd.mdifferentiableOn (bijOn_univ.2 hb) ⟨fun z _ => (Equiv.ofBijective F hb).symm_apply_apply z,
      fun c _ => (Equiv.ofBijective F hb).apply_symm_apply c⟩ hc.continuousOn

end Published2.Hyperelliptic
