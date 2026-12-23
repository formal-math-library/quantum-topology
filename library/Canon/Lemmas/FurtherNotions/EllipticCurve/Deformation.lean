import Canon.Lemmas.FurtherNotions.EllipticCurve.DeuringCharts
import Canon.Lemmas.FurtherNotions.EllipticCurve.ThickenedCharts
import Canon.Lemmas.FurtherNotions.EllipticCurve.Weierstrass

/-!
# Square-zero deformations of the curve `y² + 3bxy + y = x³`

A flat family over `A` that restricts to a curve `y² + 3bxy + y = x³` over a quotient of `A` by an
ideal of square zero is a curve of the same form.

## Main results

* `FurtherNotions.WeierstrassScheme.Deuring.exists_lift`: the coordinates on the two charts lift.
* `FurtherNotions.WeierstrassScheme.Deuring.exists_hom`: the family is a pullback of the universal
  curve.
-/

open CategoryTheory hiding Projective
open Limits AlgebraicGeometry
open WeierstrassCurve (Projective)
open scoped WeierstrassCurve.Projective

universe u v

namespace FurtherNotions.WeierstrassScheme.Deuring

variable {A : Type v} {B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  (hφ : Function.Surjective (algebraMap A B)) (hI : RingHom.ker (algebraMap A B) ^ 2 = ⊥)
  {V : Projective B} {b : B} (hV : IsDeuring V b) (hb : IsUnit (3 * (b ^ 3 - 1)))
  {S₀ S₁ S : Type*} [CommRing S₀] [CommRing S₁] [CommRing S] [Algebra A S₀] [Algebra A S₁]
  [Algebra A S] (r₀ : S₀ →ₐ[A] S) (r₁ : S₁ →ₐ[A] S) (ρ₀ : S₀ →ₐ[A] ChartRing V 1)
  (ρ₁ : S₁ →ₐ[A] ChartRing V 2) (ρ : S →ₐ[A] OverlapRing V 2 1)

include hφ hI hV hb in
/-- The coordinates on the two charts of the curve lift to an extension by an ideal of square zero,
so that they agree on the overlap and satisfy the equation with a new parameter. -/
theorem exists_lift (h₀ : Function.Surjective ρ₀) (h₁ : Function.Surjective ρ₁)
    (hk₀ : RingHom.ker ρ₀ = (RingHom.ker (algebraMap A B)).map (algebraMap A S₀))
    (hk₁ : RingHom.ker ρ₁ = (RingHom.ker (algebraMap A B)).map (algebraMap A S₁))
    (hk : RingHom.ker ρ = (RingHom.ker (algebraMap A B)).map (algebraMap A S))
    (hr₀ : ∀ s, ρ (r₀ s) = restrictOne V (ρ₀ s)) (hr₁ : ∀ s, ρ (r₁ s) = restrictTwo V (ρ₁ s))
    (e : S₀ →ₐ[A] A) (he₀ : ∀ s, ρ₀ s = chartCoord V 1 0 → algebraMap A B (e s) = 0)
    (he₂ : ∀ s, ρ₀ s = chartCoord V 1 2 → algebraMap A B (e s) = 0) :
    ∃ (b' : A) (x y : S₁) (t w : S₀), algebraMap A B b' = b ∧ ρ₁ x = chartCoord V 2 0 ∧
      ρ₁ y = chartCoord V 2 1 ∧ ρ₀ t = chartCoord V 1 0 ∧ ρ₀ w = chartCoord V 1 2 ∧
      IsPoint (algebraMap A S₁ b') x y ∧ IsPoint (algebraMap A S₀ b') t w ∧
      r₀ w * r₁ y = 1 ∧ r₁ x = r₀ t * r₁ y ∧ e t = 0 ∧ e w = 0 := by
  obtain ⟨b₀, rfl⟩ := hφ b
  have hb₀ : IsUnit (3 * (b₀ ^ 3 - 1)) := by
    refine isUnit_of_isUnit_map hφ hI ?_
    rwa [map_mul, map_ofNat, map_sub, map_pow, map_one]
  have hJ₀ := mul_eq_zero_of_sq_eq_bot (I := (RingHom.ker (algebraMap A B)).map (algebraMap A S₀))
    (by rw [← Ideal.map_pow, hI, Ideal.map_bot])
  have hJ₁ := mul_eq_zero_of_sq_eq_bot (I := (RingHom.ker (algebraMap A B)).map (algebraMap A S₁))
    (by rw [← Ideal.map_pow, hI, Ideal.map_bot])
  have hm₀ {s s' : S₀} (h : s - s' ∈ (RingHom.ker (algebraMap A B)).map (algebraMap A S₀)) :
      ρ₀ s = ρ₀ s' := by
    rwa [← hk₀, RingHom.mem_ker, map_sub, sub_eq_zero] at h
  have hm₁ {s s' : S₁} (h : s - s' ∈ (RingHom.ker (algebraMap A B)).map (algebraMap A S₁)) :
      ρ₁ s = ρ₁ s' := by
    rwa [← hk₁, RingHom.mem_ker, map_sub, sub_eq_zero] at h
  obtain ⟨x₀, hx₀⟩ := h₁ (chartCoord V 2 0)
  obtain ⟨y₀, hy₀⟩ := h₁ (chartCoord V 2 1)
  obtain ⟨t₀, ht₀⟩ := h₀ (chartCoord V 1 0)
  obtain ⟨w₀, hw₀⟩ := h₀ (chartCoord V 1 2)
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_isPoint hJ₁ (isUnit_map (algebraMap A S₁) hb₀)
    (x := x₀) (y := y₀) (by
      have := hV.isPoint_two
      rw [IsPoint, ← sub_eq_zero, ← IsScalarTower.algebraMap_apply] at this
      rw [← hk₁, RingHom.mem_ker]
      simpa only [map_sub, map_add, map_mul, map_pow, map_ofNat, AlgHom.commutes, hx₀, hy₀] using
        this)
  obtain ⟨t, w, ht, hw, htw⟩ := exists_isPoint hJ₀ (isUnit_map (algebraMap A S₀) hb₀)
    (x := t₀) (y := w₀) (by
      have := hV.isPoint_one
      rw [IsPoint, ← sub_eq_zero, ← IsScalarTower.algebraMap_apply] at this
      rw [← hk₀, RingHom.mem_ker]
      simpa only [map_sub, map_add, map_mul, map_pow, map_ofNat, AlgHom.commutes, ht₀, hw₀] using
        this)
  have hx' := (hm₁ hx).trans hx₀
  have hy' := (hm₁ hy).trans hy₀
  have ht' := (hm₀ ht).trans ht₀
  have hw' := (hm₀ hw).trans hw₀
  obtain ⟨c, hc, d₀, hd₀, d₁, hd₁, h1, h2, h3, h4⟩ := exists_glued r₀ r₁ hI hb₀ hxy htw
    (by rw [← hk, RingHom.mem_ker, map_sub, map_mul, map_one, hr₀, hr₁, hw', hy',
      restrictOne_mul_restrictTwo, sub_self])
    (by rw [← hk, RingHom.mem_ker, map_sub, map_mul, hr₀, hr₁, hr₁, hx', ht', hy',
      mul_comm, restrictTwo_mul_restrictOne, sub_self])
    (fun s => by
      obtain ⟨s₀, s₁, a, hs⟩ := hV.exists_eq_add (ρ s)
      obtain ⟨s₀, rfl⟩ := h₀ s₀
      obtain ⟨s₁, rfl⟩ := h₁ s₁
      obtain ⟨a, rfl⟩ := hφ a
      refine ⟨s₀, s₁, a, ?_⟩
      rw [← hk, RingHom.mem_ker, map_sub, map_add, map_add, map_mul, map_mul, map_pow, hr₀, hr₁,
        hr₀, hr₁, hx', hw', AlgHom.commutes, hs, ← IsScalarTower.algebraMap_apply, sub_self])
    e (he₀ _ ht') (he₂ _ hw')
  have hc₀ := Ideal.mem_map_of_mem (algebraMap A S₀) hc
  have hc₁ := Ideal.mem_map_of_mem (algebraMap A S₁) hc
  refine ⟨b₀ + c * (b₀ ^ 3 - 1), _, _, _, _, ?_, (hm₁ ?_).trans hx', (hm₁ ?_).trans hy',
    (hm₀ ?_).trans ht', (hm₀ ?_).trans hw', ?_, ?_, h1, h2, h3, h4⟩
  · rw [map_add, map_mul, RingHom.mem_ker.1 hc, zero_mul, add_zero]
  · exact moveX_sub_mem hc₁ hd₁
  · exact moveY_sub_mem hc₁ hd₁
  · exact moveX_sub_mem hc₀ hd₀
  · exact moveY_sub_mem hc₀ hd₀
  · have := isPoint_move hJ₁ hxy hc₁ hd₁
    rwa [← map_one (algebraMap A S₁), ← map_pow, ← map_sub, ← map_mul, ← map_add] at this
  · have := isPoint_move hJ₀ htw hc₀ hd₀
    rwa [← map_one (algebraMap A S₀), ← map_pow, ← map_sub, ← map_mul, ← map_add] at this

section Opens

variable {B : Type u} [CommRing B] (V : Projective B)

/-- The overlap of the two charts of a Weierstrass curve. -/
theorem opensRange_inf : (chart V 0).opensRange ⊓ (chart V 1).opensRange =
    (overlapInl V ≫ chart V 1).opensRange := by
  ext z
  constructor
  · rintro ⟨⟨y, rfl⟩, x, hx⟩
    obtain ⟨w, rfl, -⟩ := (inl_eq_inr_iff _ _).1 hx
    exact ⟨w, hx⟩
  · rintro ⟨w, rfl⟩
    refine ⟨⟨overlapInr V w, ?_⟩, ⟨overlapInl V w, rfl⟩⟩
    exact congrArg (fun f => f w) (pushout.condition (f := overlapInl V) (g := overlapInr V)).symm

/-- The overlap in the chart `Z ≠ 0`. -/
theorem specMap_restrictTwo : Spec.map (CommRingCat.ofHom (restrictTwo V).toRingHom) ≫ chart V 1 =
    overlapInl V ≫ chart V 1 := rfl

/-- The inclusion of the overlap in the chart `Y ≠ 0`. -/
theorem overlapInr_eq :
    overlapInr V = Spec.map (CommRingCat.ofHom (restrictOne V).toRingHom) :=
  (Spec.map_comp _ _).symm

/-- The overlap in the chart `Y ≠ 0`. -/
theorem specMap_restrictOne : Spec.map (CommRingCat.ofHom (restrictOne V).toRingHom) ≫ chart V 0 =
    overlapInl V ≫ chart V 1 := by
  rw [← overlapInr_eq]
  exact (pushout.condition (f := overlapInl V) (g := overlapInr V)).symm

variable {V} {A : CommRingCat.{u}} {φ : A ⟶ .of B} {X : Scheme.{u}} {f : X ⟶ Spec A}
  {ι : scheme V ⟶ X} (h : IsPullback ι (structureMap V) f (Spec.map φ))

include h in
/-- The charts of a Weierstrass curve extend to affine opens of its square-zero thickenings. -/
theorem exists_opens (hφ : Function.Surjective φ.hom) (hk : RingHom.ker φ.hom ^ 2 = ⊥) :
    ∃ U : Fin 2 → X.Opens, (∀ i, ι ⁻¹ᵁ U i = (chart V i).opensRange) ∧
      (∀ i, IsAffineOpen (U i)) ∧ IsAffineOpen (U 0 ⊓ U 1) ∧ ⨆ i, U i = ⊤ := by
  have := Thickening.surjective h hφ hk
  choose U hU hU' using fun i => Thickening.exists_isAffineOpen h hφ hk
    (isAffineOpen_opensRange (chart V i))
  refine ⟨U, hU, hU', ?_, ?_⟩
  · obtain ⟨U', h1, h2⟩ := Thickening.exists_isAffineOpen h hφ hk
      (isAffineOpen_opensRange (overlapInl V ≫ chart V 1))
    convert h2
    refine AlgebraicGeometry.Thickening.preimage_injective ι (Eq.trans ?_ h1.symm)
    rw [← opensRange_inf, ← hU, ← hU]
    rfl
  · refine top_le_iff.1 fun z _ => ?_
    obtain ⟨z, rfl⟩ := ι.surjective z
    obtain ⟨i, y, hy⟩ := exists_chart_eq V z
    have : z ∈ ι ⁻¹ᵁ U i := (hU i).symm ▸ ⟨y, hy⟩
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, this⟩

end Opens

/-- Functions on a chart of a Weierstrass curve over `A`, restricted to the curve over a quotient of
`A`. -/
theorem surjective_of_chartCoord {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (hφ : Function.Surjective (algebraMap A B)) {V : Projective A} {V' : Projective B}
    (hV : V⁄B = V') {j : Fin 3} (χ : ChartRing V j →+* ChartRing V' j)
    (hA : ∀ a, χ (algebraMap A _ a) = algebraMap B _ (algebraMap A B a))
    (hχ : ∀ k, χ (chartCoord V j k) = chartCoord V' j k) : Function.Surjective χ ∧
      RingHom.ker χ = (RingHom.ker (algebraMap A B)).map (algebraMap A (ChartRing V j)) := by
  subst hV
  have : (⟨χ, hA⟩ : ChartRing V j →ₐ[A] ChartRing (V⁄B) j) = chartBaseChange V B j :=
    chart_algHom_ext fun k => by
      rw [chartBaseChange_chartCoord]
      exact hχ k
  have h1 : χ = (chartBaseChange V B j).toRingHom := congrArg AlgHom.toRingHom this
  rw [h1]
  exact Thickening.surjective_of_isPushout (isPushout_chartBaseChange V B j) hφ

/-- A flat algebra is the ring of functions on a chart if it is so modulo an ideal of square
zero. -/
theorem isPushout_of_flat {R A B S : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing S]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] [Algebra A S] [Algebra R S]
    [IsScalarTower R A S] [Module.Flat A S] (hφ : Function.Surjective (algebraMap A B))
    (hk : RingHom.ker (algebraMap A B) ^ 2 = ⊥) {W : Projective R} {j : Fin 3} {P : Fin 3 → S}
    (hP : (W⁄S).Equation P) (hj : P j = 1) (ρ : S →ₐ[A] ChartRing (W⁄B) j)
    (hρk : RingHom.ker ρ = (RingHom.ker (algebraMap A B)).map (algebraMap A S))
    (hρ : ∀ k, ρ (P k) = chartCoord (W⁄B) j k) :
    IsPushout (CommRingCat.ofHom (algebraMap R (ChartRing W j)))
      (CommRingCat.ofHom (algebraMap R A)) (CommRingCat.ofHom (chartLift P hP hj).toRingHom)
      (CommRingCat.ofHom (algebraMap A S)) := by
  let Φ : ChartRing (W⁄A) j →ₐ[A] S := chartLift P ((equation_baseChange_iff W A P).2 hP) hj
  have hΦ (k : Fin 3) : Φ (chartCoord (W⁄A) j k) = P k := chartLift_chartCoord _ _ _ k
  have hWB : ((W⁄A)⁄B : Projective B) = W⁄B := by
    refine (WeierstrassCurve.map_map W (algebraMap R A) (algebraMap A B)).trans ?_
    rw [← IsScalarTower.algebraMap_eq]
    rfl
  let χ : ChartRing (W⁄A) j →+* ChartRing (W⁄B) j :=
    (ρ : S →+* ChartRing (W⁄B) j).comp (Φ : ChartRing (W⁄A) j →+* S)
  obtain ⟨h1, h2⟩ := surjective_of_chartCoord hφ hWB χ
    (fun a => (congrArg ρ (Φ.commutes a)).trans ((ρ.commutes a).trans
      (IsScalarTower.algebraMap_apply A B _ a))) (fun k => (congrArg ρ (hΦ k)).trans (hρ k))
  have h3 := Thickening.bijective_of_flat (mul_eq_zero_of_sq_eq_bot hk) Φ
    (ρ : S →+* ChartRing (W⁄B) j) hρk h1 h2
  let e : CommRingCat.of (ChartRing (W⁄A) j) ≅ CommRingCat.of S :=
    (AlgEquiv.ofBijective Φ h3).toRingEquiv.toCommRingCatIso
  refine (isPushout_chartBaseChange W A j).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ?_ ?_
  · refine Eq.trans ?_ (Category.id_comp _).symm
    have : (Φ.restrictScalars R).comp (chartBaseChange W A j) = chartLift P hP hj :=
      chart_algHom_ext fun k => by
        rw [chartLift_chartCoord, AlgHom.comp_apply, chartBaseChange_chartCoord]
        exact hΦ k
    exact CommRingCat.hom_ext (congrArg AlgHom.toRingHom this)
  · exact (CommRingCat.hom_ext Φ.comp_algebraMap).trans (Category.id_comp _).symm

/-- The charts of a base change are the preimages of the charts. -/
theorem preimage_opensRange_chart {R : Type u} [CommRing R] (W : Projective R) (B : Type u)
    [CommRing B] [Algebra R B] (i : Fin 2) :
    baseChangeMap W B ⁻¹ᵁ (chart W i).opensRange = (chart (W⁄B) i).opensRange := by
  have h := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback (isPullback_chart W B i)
    ⊤
  rw [Scheme.Hom.preimage_top, Scheme.Hom.image_top_eq_opensRange,
    Scheme.Hom.image_top_eq_opensRange] at h
  exact h.symm

section Existence

variable {R : Type u} [CommRing R] {W : Projective R} {b : R} (hW : IsDeuring W b)
  {B : Type u} [CommRing B] [Algebra R B] {A : CommRingCat.{u}} {φ : A ⟶ .of B} {X : Scheme.{u}}
  {f : X ⟶ Spec A} {ι : scheme (W⁄B) ⟶ X} {e : Spec A ⟶ X}

include hW in
/-- A flat family over `A` that restricts to a base change of the curve `W` over a quotient of `A`
by an ideal of square zero is a base change of `W`, if `W` is the universal curve
`y² + 3bxy + y = x³`. -/
theorem exists_hom (hb : IsUnit (3 * (b ^ 3 - 1)))
    (hR : ∀ {A : Type u} [CommRing A] (a : A), IsUnit (3 * (a ^ 3 - 1)) →
      ∃ φ : R →+* A, φ b = a)
    (hR' : ∀ {A : Type u} [CommRing A] {φ ψ : R →+* A}, φ b = ψ b → φ = ψ)
    (h : IsPullback ι (structureMap (W⁄B)) f (Spec.map φ)) (hφ : Function.Surjective φ.hom)
    (hk : RingHom.ker φ.hom ^ 2 = ⊥) (he : e ≫ f = 𝟙 _)
    (hιe : (zeroSection (W⁄B)).left ≫ ι = Spec.map φ ≫ e) [Flat f] :
    ∃ (σ : .of R ⟶ A) (g : X ⟶ scheme W), IsPullback g f (structureMap W) (Spec.map σ) ∧
      e ≫ g = Spec.map σ ≫ (zeroSection W).left ∧ σ ≫ φ = CommRingCat.ofHom (algebraMap R B) ∧
      ι ≫ g = baseChangeMap W B := by
  have hV : IsDeuring (W⁄B) (algebraMap R B b) := hW.baseChange B
  obtain ⟨U, hUι, hU, hU₀₁, hUt⟩ := exists_opens h hφ hk
  let res₀ : Γ(X, U 0) ⟶ Γ(X, U 0 ⊓ U 1) := X.presheaf.map (homOfLE inf_le_left).op
  let res₁ : Γ(X, U 1) ⟶ Γ(X, U 0 ⊓ U 1) := X.presheaf.map (homOfLE inf_le_right).op
  have hres₀ : Spec.map res₀ ≫ (hU 0).fromSpec = hU₀₁.fromSpec := (hU 0).map_fromSpec hU₀₁ _
  have hres₁ : Spec.map res₁ ≫ (hU 1).fromSpec = hU₀₁.fromSpec := (hU 1).map_fromSpec hU₀₁ _
  choose α hα using fun i => Spec.map_surjective ((hU i).fromSpec ≫ f)
  obtain ⟨α₀₁, hα₀₁⟩ := Spec.map_surjective (hU₀₁.fromSpec ≫ f)
  choose ρ hρ hρs hρk using fun i => Thickening.exists_ringHom h hφ (hU i) (chart (W⁄B) i) (hUι i)
    (hα i)
  obtain ⟨ρ₀₁, hρ₀₁, -, hρk₀₁⟩ := Thickening.exists_ringHom h hφ hU₀₁
    (overlapInl (W⁄B) ≫ chart (W⁄B) 1) (by
      rw [← opensRange_inf, ← hUι, ← hUι]
      rfl) hα₀₁
  have hα₀ : α 0 ≫ res₀ = α₀₁ := Spec.map_injective (by
    rw [Spec.map_comp, hα, hα₀₁, ← hres₀, Category.assoc])
  have hα₁ : α 1 ≫ res₁ = α₀₁ := Spec.map_injective (by
    rw [Spec.map_comp, hα, hα₀₁, ← hres₁, Category.assoc])
  have hρA (i : Fin 2) :
      α i ≫ ρ i = φ ≫ CommRingCat.ofHom (algebraMap B (ChartRing (W⁄B) i.succ)) :=
    Spec.map_injective (by
      rw [Spec.map_comp, hα, ← Category.assoc, hρ, Category.assoc, h.w, ← Category.assoc,
        chart_structureMap, Spec.map_comp])
  have hρA₀₁ : α₀₁ ≫ ρ₀₁ = φ ≫ CommRingCat.ofHom (algebraMap B (OverlapRing (W⁄B) 2 1)) :=
    Spec.map_injective (by
      rw [Spec.map_comp, hα₀₁, ← Category.assoc, hρ₀₁, Category.assoc, h.w, Category.assoc,
        ← Category.assoc (chart (W⁄B) 1), chart_structureMap, Spec.map_comp, ← Category.assoc]
      exact congrArg (· ≫ Spec.map φ) (Spec.map_comp _ _).symm)
  have hr₀ : res₀ ≫ ρ₀₁ = ρ 0 ≫ CommRingCat.ofHom (restrictOne (W⁄B)).toRingHom :=
    Spec.map_injective ((cancel_mono (hU 0).fromSpec).1 (by
      rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, hres₀, hρ, hρ₀₁,
        ← Category.assoc, specMap_restrictOne]))
  have hr₁ : res₁ ≫ ρ₀₁ = ρ 1 ≫ CommRingCat.ofHom (restrictTwo (W⁄B)).toRingHom :=
    Spec.map_injective ((cancel_mono (hU 1).fromSpec).1 (by
      rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, hres₁, hρ, hρ₀₁,
        ← Category.assoc, specMap_restrictTwo]))
  -- the zero section lies in the first open
  obtain ⟨z, hz, hz'⟩ := (hasCoord_zeroSection (W⁄B)).exists_algHom (i := 0) isUnit_one
  have her : Set.range e ⊆ Set.range (hU 0).fromSpec := by
    have := Thickening.surjective_specMap hφ hk
    rintro _ ⟨p, rfl⟩
    obtain ⟨p, rfl⟩ := (Spec.map φ).surjective p
    have h1 : e (Spec.map φ p) =
        ι (chart (W⁄B) 0 (Spec.map (CommRingCat.ofHom z.toRingHom) p)) := by
      have := congrArg (fun g => g p) hιe
      rw [← hz'] at this
      exact this.symm
    rw [(hU 0).range_fromSpec, h1]
    have h2 : chart (W⁄B) 0 (Spec.map (CommRingCat.ofHom z.toRingHom) p) ∈ ι ⁻¹ᵁ U 0 :=
      (hUι 0).symm ▸ ⟨_, rfl⟩
    exact h2
  obtain ⟨ε, hε⟩ := Spec.map_surjective (IsOpenImmersion.lift (hU 0).fromSpec e her)
  have hε' : Spec.map ε ≫ (hU 0).fromSpec = e := by rw [hε, IsOpenImmersion.lift_fac]
  have hαε : α 0 ≫ ε = 𝟙 A := Spec.map_injective (by
    rw [Spec.map_comp, hα, ← Category.assoc, hε', he, Spec.map_id])
  have hεφ : ε ≫ φ = ρ 0 ≫ CommRingCat.ofHom z.toRingHom :=
    Spec.map_injective ((cancel_mono (hU 0).fromSpec).1 (by
      rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, hε', hρ, ← hιe, ← hz',
        Category.assoc]))
  have hz₀ (k : Fin 3) (hk : ![(0 : B), 1, 0] k = 0) : z (chartCoord (W⁄B) 1 k) = 0 :=
    (one_mul _).symm.trans ((hz k).trans hk)
  let : Algebra A B := φ.hom.toAlgebra
  let : Algebra A Γ(X, U 0) := (α 0).hom.toAlgebra
  let : Algebra A Γ(X, U 1) := (α 1).hom.toAlgebra
  let : Algebra A Γ(X, U 0 ⊓ U 1) := α₀₁.hom.toAlgebra
  obtain ⟨b', x, y, t, w, hb', hx, hy, ht, hw, hxy, htw, hwy, hxty, hεt, hεw⟩ :=
    exists_lift (A := A) (B := B) hφ hk hV (isUnit_map _ hb)
      (⟨res₀.hom, fun a => congrArg (fun g => g.hom a) hα₀⟩ : Γ(X, U 0) →ₐ[A] Γ(X, U 0 ⊓ U 1))
      (⟨res₁.hom, fun a => congrArg (fun g => g.hom a) hα₁⟩ : Γ(X, U 1) →ₐ[A] Γ(X, U 0 ⊓ U 1))
      ⟨(ρ 0).hom, fun a => congrArg (fun g => g.hom a) (hρA 0)⟩
      ⟨(ρ 1).hom, fun a => congrArg (fun g => g.hom a) (hρA 1)⟩
      ⟨ρ₀₁.hom, fun a => congrArg (fun g => g.hom a) hρA₀₁⟩ (hρs 0) (hρs 1) (hρk 0) (hρk 1) hρk₀₁
      (fun s => congrArg (fun g => g.hom s) hr₀) (fun s => congrArg (fun g => g.hom s) hr₁)
      ⟨ε.hom, fun a => congrArg (fun g => g.hom a) hαε⟩
      (fun s hs => (congrArg (fun g => g.hom s) hεφ).trans ((congrArg z hs).trans (hz₀ 0 rfl)))
      (fun s hs => (congrArg (fun g => g.hom s) hεφ).trans ((congrArg z hs).trans (hz₀ 2 rfl)))
  obtain ⟨σ, hσ⟩ := hR b' (isUnit_of_isUnit_map hφ hk (by
    have := isUnit_map (algebraMap R B) hb
    rw [← hb'] at this
    rwa [map_mul, map_ofNat, map_sub, map_pow, map_one]))
  have hσφ : φ.hom.comp σ = algebraMap R B := hR' ((congrArg φ.hom hσ).trans hb')
  let : Algebra R A := σ.toAlgebra
  let : Algebra R Γ(X, U 0) := ((α 0).hom.comp σ).toAlgebra
  let : Algebra R Γ(X, U 1) := ((α 1).hom.comp σ).toAlgebra
  let : Algebra R Γ(X, U 0 ⊓ U 1) := (α₀₁.hom.comp σ).toAlgebra
  have hP₀ : (W⁄Γ(X, U 0)).Equation ![t, 1, w] := by
    have h1 : algebraMap R Γ(X, U 0) b = algebraMap A Γ(X, U 0) b' := congrArg (α 0).hom hσ
    rw [hW.equation_iff, h1]
    unfold IsPoint at htw
    simp only [WeierstrassCurve.Projective.fin3_def_ext]
    linear_combination htw
  have hP₁ : (W⁄Γ(X, U 1)).Equation ![x, y, 1] := by
    have h1 : algebraMap R Γ(X, U 1) b = algebraMap A Γ(X, U 1) b' := congrArg (α 1).hom hσ
    rw [hW.equation_iff, h1]
    unfold IsPoint at hxy
    simp only [WeierstrassCurve.Projective.fin3_def_ext]
    linear_combination hxy
  let ψ₀ : ChartRing W 1 →ₐ[R] Γ(X, U 0) := chartLift ![t, 1, w] hP₀ rfl
  let ψ₁ : ChartRing W 2 →ₐ[R] Γ(X, U 1) := chartLift ![x, y, 1] hP₁ rfl
  have hψ₀ (k : Fin 3) : ψ₀ (chartCoord W 1 k) = ![t, 1, w] k := chartLift_chartCoord _ _ _ k
  have hψ₁ (k : Fin 3) : ψ₁ (chartCoord W 2 k) = ![x, y, 1] k := chartLift_chartCoord _ _ _ k
  let p : ∀ i, Spec Γ(X, U i) ⟶ scheme W
    | 0 => Spec.map (CommRingCat.ofHom ψ₀.toRingHom) ≫ chart W 0
    | 1 => Spec.map (CommRingCat.ofHom ψ₁.toRingHom) ≫ chart W 1
  let r₀ : Γ(X, U 0) →ₐ[R] Γ(X, U 0 ⊓ U 1) :=
    ⟨res₀.hom, fun r => congrArg (fun g => g.hom (σ r)) hα₀⟩
  let r₁ : Γ(X, U 1) →ₐ[R] Γ(X, U 0 ⊓ U 1) :=
    ⟨res₁.hom, fun r => congrArg (fun g => g.hom (σ r)) hα₁⟩
  obtain ⟨g, hg⟩ := Thickening.exists_glue hU hUt hU₀₁ p (by
    have := map_chart_zero_eq (r₀.comp ψ₀) (r₁.comp ψ₁) fun k => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, hψ₁, hψ₀, hψ₁]
      fin_cases k
      · exact (mul_comm _ _).trans hxty.symm
      · exact (congrArg (r₁ y * ·) (map_one r₀)).trans (mul_one _)
      · exact (mul_comm _ _).trans (hwy.trans (map_one r₁).symm)
    change Spec.map res₀ ≫ Spec.map (CommRingCat.ofHom ψ₀.toRingHom) ≫ chart W 0 =
      Spec.map res₁ ≫ Spec.map (CommRingCat.ofHom ψ₁.toRingHom) ≫ chart W 1
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    exact this)
  have hρR (i : Fin 2) (r : R) : ρ i (α i (σ r)) = algebraMap R (ChartRing (W⁄B) i.succ) r := by
    rw [IsScalarTower.algebraMap_apply R B, ← hσφ]
    exact congrArg (fun g => g.hom (σ r)) (hρA i)
  have hχ₀ : CommRingCat.ofHom ψ₀.toRingHom ≫ ρ 0 =
      CommRingCat.ofHom (chartBaseChange W B 1).toRingHom := by
    let χ : ChartRing W 1 →ₐ[R] ChartRing (W⁄B) 1 :=
      ⟨(ρ 0).hom.comp ψ₀.toRingHom, fun r => (congrArg (ρ 0) (ψ₀.commutes r)).trans (hρR 0 r)⟩
    have : χ = chartBaseChange W B 1 := chart_algHom_ext fun k => by
      refine (congrArg (ρ 0) (hψ₀ k)).trans ?_
      rw [chartBaseChange_chartCoord]
      fin_cases k
      · exact ht
      · exact (map_one (ρ 0).hom).trans (chartCoord_self _ _).symm
      · exact hw
    exact CommRingCat.hom_ext (congrArg AlgHom.toRingHom this)
  have hχ₁ : CommRingCat.ofHom ψ₁.toRingHom ≫ ρ 1 =
      CommRingCat.ofHom (chartBaseChange W B 2).toRingHom := by
    let χ : ChartRing W 2 →ₐ[R] ChartRing (W⁄B) 2 :=
      ⟨(ρ 1).hom.comp ψ₁.toRingHom, fun r => (congrArg (ρ 1) (ψ₁.commutes r)).trans (hρR 1 r)⟩
    have : χ = chartBaseChange W B 2 := chart_algHom_ext fun k => by
      refine (congrArg (ρ 1) (hψ₁ k)).trans ?_
      rw [chartBaseChange_chartCoord]
      fin_cases k
      · exact hx
      · exact hy
      · exact (map_one (ρ 1).hom).trans (chartCoord_self _ _).symm
    exact CommRingCat.hom_ext (congrArg AlgHom.toRingHom this)
  have hιg : ι ≫ g = baseChangeMap W B := by
    refine (chartCover (W⁄B)).hom_ext _ _ (fun i : Fin 2 => ?_ : ∀ i : Fin 2,
      chart (W⁄B) i ≫ ι ≫ g = chart (W⁄B) i ≫ baseChangeMap W B)
    rw [chart_baseChangeMap, ← Category.assoc, ← hρ, Category.assoc, hg]
    match i with
    | 0 =>
      change Spec.map (ρ 0) ≫ Spec.map (CommRingCat.ofHom ψ₀.toRingHom) ≫ chart W 0 = _
      rw [← Category.assoc, ← Spec.map_comp, hχ₀]
      rfl
    | 1 =>
      change Spec.map (ρ 1) ≫ Spec.map (CommRingCat.ofHom ψ₁.toRingHom) ≫ chart W 1 = _
      rw [← Category.assoc, ← Spec.map_comp, hχ₁]
      rfl
  have heg : e ≫ g = Spec.map (CommRingCat.ofHom σ) ≫ (zeroSection W).left := by
    have h1 : HasCoord W (Spec.map (CommRingCat.ofHom ψ₀.toRingHom) ≫ chart W 0) ![t, 1, w] :=
      ⟨0, ψ₀, isUnit_one, fun k => (one_mul _).trans (hψ₀ k), rfl⟩
    have h2 := (h1.map (⟨ε.hom, fun r => congrArg (fun g => g.hom (σ r)) hαε⟩ :
      Γ(X, U 0) →ₐ[R] A)).congr_coord (Q := ![0, 1, 0]) (by
        ext k
        fin_cases k
        · exact hεt
        · exact map_one ε.hom
        · exact hεw)
    have h3 := ((hasCoord_zeroSection W).map (Algebra.ofId R A)).congr_coord (Q := ![0, 1, 0]) (by
        rw [WeierstrassCurve.Projective.comp_fin3, map_zero, map_one])
    rw [← hε', Category.assoc, hg]
    exact h2.unique h3
  have hgU (i : Fin 2) : g ⁻¹ᵁ (chart W i).opensRange = U i := by
    have := Thickening.surjective h hφ hk
    refine AlgebraicGeometry.Thickening.preimage_injective ι ?_
    rw [hUι, ← Scheme.Hom.comp_preimage, hιg]
    exact preimage_opensRange_chart W B i
  have hflat (i : Fin 2) : (α i).hom.Flat := by
    have : Flat (Spec.map (α i)) := by
      rw [hα]
      infer_instance
    exact Flat.SpecMap_iff.1 this
  have : IsScalarTower R A B := .of_algebraMap_eq' hσφ.symm
  have : IsScalarTower R A Γ(X, U 0) := .of_algebraMap_eq' rfl
  have : IsScalarTower R A Γ(X, U 1) := .of_algebraMap_eq' rfl
  have : Module.Flat A Γ(X, U 0) := hflat 0
  have : Module.Flat A Γ(X, U 1) := hflat 1
  have hp (i : Fin 2) : ∃ (ψ : ChartRing W i.succ →+* Γ(X, U i)),
      p i = Spec.map (CommRingCat.ofHom ψ) ≫ chart W i ∧
      IsPushout (CommRingCat.ofHom (algebraMap R (ChartRing W i.succ))) (CommRingCat.ofHom σ)
        (CommRingCat.ofHom ψ) (α i) := by
    match i with
    | 0 =>
      refine ⟨ψ₀.toRingHom, rfl, isPushout_of_flat hφ hk hP₀ rfl
        ⟨(ρ 0).hom, fun a => congrArg (fun g => g.hom a) (hρA 0)⟩ (hρk 0) fun k => ?_⟩
      fin_cases k
      · exact ht
      · exact (map_one (ρ 0).hom).trans (chartCoord_self _ _).symm
      · exact hw
    | 1 =>
      refine ⟨ψ₁.toRingHom, rfl, isPushout_of_flat hφ hk hP₁ rfl
        ⟨(ρ 1).hom, fun a => congrArg (fun g => g.hom a) (hρA 1)⟩ (hρk 1) fun k => ?_⟩
      fin_cases k
      · exact hx
      · exact hy
      · exact (map_one (ρ 1).hom).trans (chartCoord_self _ _).symm
  choose ψ hψ hpo using hp
  have h4 (i : Fin 2) : IsPullback (Spec.map (CommRingCat.ofHom (ψ i))) (hU i).fromSpec (chart W i)
      g :=
    IsOpenImmersion.isPullback _ _ _ _ ((hg i).trans (hψ i))
      (by rw [hgU, (hU i).opensRange_fromSpec])
  refine ⟨CommRingCat.ofHom σ, g, ?_, heg, CommRingCat.hom_ext hσφ, hιg⟩
  refine Scheme.isPullback_of_openCover _ _ _ _ (chartCover W) fun i => ?_
  refine (isPullback_SpecMap_of_isPushout _ _ _ _ (hpo i)).of_iso
    (h4 i).flip.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (h4 i).flip.isoPullback_hom_snd.symm
  · exact (Category.comp_id _).trans ((hα i).trans ((h4 i).flip.isoPullback_hom_fst_assoc _).symm)
  · exact (Category.comp_id _).trans ((chart_structureMap W i).symm.trans (Category.id_comp _).symm)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

end Existence

end FurtherNotions.WeierstrassScheme.Deuring
