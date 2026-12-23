/-
The localized skein module of a knot complement in the proofs and the official one.
-/
import Canon.Bridge.Proofs.Skein.LocalizedSkein
import Canon.Published2.LocalizedSkein

/-!
# The localized skein module of a knot complement

In the proofs the localized skein module of a knot is the extension to the local ring `D̄` of the
skein module of the complement, divided by the relations that make the addition of a meridian the
multiplication by `-(M + M⁻¹)`.  Officially it is the extension to `D̄` of the module over the
polynomials in one variable which acts by adding a meridian of the boundary torus.  The two modules
are isomorphic, over the isomorphism `Skein.OtherBridge.coefficientRingEquiv` of the two copies of
`D̄`, and the classes of framed links correspond.

## Main results

* `Published2.Links.LocalizedSkein.exists_localizedEquiv`: the isomorphism for two knots with the
  same image, or more generally for knots that an orientation preserving diffeomorphism of the
  sphere carries onto each other.
* `Published2.Links.LocalizedSkein.exists_localizedEquiv_of_isotopicB`: the isomorphism for a knot
  of the sphere that is isotopic to the image of a knot of `ℝ³`.
* `Published2.Links.LocalizedSkein.exists_knot_localizedEquiv`: so every official localized skein
  module is one of the proofs.
-/

-- Needed to find the ring structure of a localisation below a tensor product.
set_option maxSynthPendingDepth 3

open Set Function LaurentPolynomial
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace Published2.Links.LocalizedSkein

open _root_.Skein _root_.Skein.OtherBridge Published2.LocalizedSkein

/-- The ring of polynomials in the meridian acts on `D̄` by `meridianHom`. -/
local instance (priority := high) : Algebra (Polynomial ℂ[T;T⁻¹]) LocalCoefficientRing :=
  meridianHom.toAlgebra

/-- The module structure of that algebra. -/
local instance (priority := high) : Module (Polynomial ℂ[T;T⁻¹]) LocalCoefficientRing :=
  meridianHom.toAlgebra.toModule

section Algebra

variable {S N Q : Type*} [AddCommGroup S] [Module ℂ[T;T⁻¹] S] [AddCommGroup N] [Module ℂ[T;T⁻¹] N]
  [AddCommGroup Q] [Module Canon.LocalizedMeridianRing Q]

/-- Let `Q` be a quotient of `D̄ ⊗ S` whose relations hold in the extension of scalars of the module
given by an operator `μ`.  A map from this extension to `Q` which is the identity on `S` is
bijective. -/
theorem bijective_of_relations {μ : Module.End ℂ[T;T⁻¹] N} (Ψ : S ≃ₗ[ℂ[T;T⁻¹]] N)
    {π : Canon.LocalizedMeridianRing ⊗[ℂ[T;T⁻¹]] S →ₗ[Canon.LocalizedMeridianRing] Q}
    (hπ : Surjective π)
    (hker : ∀ w, π w = 0 → baseChangeMap μ (Ψ.toLinearMap.lTensor _ w) = 0)
    {G : LocalCoefficientRing ⊗[Polynomial ℂ[T;T⁻¹]] Module.AEval' μ →ₛₗ[coefficientRingInvHom] Q}
    (hG : ∀ s, G (1 ⊗ₜ Module.AEval'.of μ (Ψ s)) = π (1 ⊗ₜ s)) : Bijective G := by
  have key : ∀ w, G (baseChangeMap μ (Ψ.toLinearMap.lTensor _ w)) = π w := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul a s =>
      have h1 : (coefficientRingHom a ⊗ₜ Module.AEval'.of μ (Ψ s) :
          LocalCoefficientRing ⊗[Polynomial ℂ[T;T⁻¹]] Module.AEval' μ) =
            coefficientRingHom a • (1 ⊗ₜ Module.AEval'.of μ (Ψ s)) := by
        rw [smul_tmul_eq_mul_tmul, mul_one]
      have h2 : coefficientRingInvHom (coefficientRingHom a) = a :=
        coefficientRingEquiv.symm_apply_apply a
      rw [LinearMap.lTensor_tmul, baseChangeMap_tmul]
      refine (congrArg G h1).trans ((map_smulₛₗ G _ _).trans ?_)
      rw [h2, hG, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hsurj : ∀ z, ∃ w, baseChangeMap μ (Ψ.toLinearMap.lTensor _ w) = z := fun z => by
    obtain ⟨w, rfl⟩ := surjective_baseChangeMap μ z
    obtain ⟨w, rfl⟩ := LinearMap.lTensor_surjective Canon.LocalizedMeridianRing
      (g := Ψ.toLinearMap) Ψ.surjective w
    exact ⟨w, rfl⟩
  refine ⟨(injective_iff_map_eq_zero G).2 fun z hz => ?_, fun q => ?_⟩
  · obtain ⟨w, rfl⟩ := hsurj z
    exact hker w ((key w).symm.trans hz)
  · obtain ⟨w, rfl⟩ := hπ q
    exact ⟨_, key w⟩

/-- Let `X` and `μ` be operators that correspond under `Ψ`.  A quotient of `D̄ ⊗ S` in which `X` is
the multiplication by the value of the meridian, and whose relations hold in the extension of
scalars of the module given by `μ`, is this extension. -/
theorem exists_equiv_of_relations {X : Module.End ℂ[T;T⁻¹] S} {μ : Module.End ℂ[T;T⁻¹] N}
    (Ψ : S ≃ₗ[ℂ[T;T⁻¹]] N) (hΨ : ∀ s, Ψ (X s) = μ (Ψ s))
    {π : Canon.LocalizedMeridianRing ⊗[ℂ[T;T⁻¹]] S →ₗ[Canon.LocalizedMeridianRing] Q}
    (hπ : Surjective π)
    (hker : ∀ w, π w = 0 → baseChangeMap μ (Ψ.toLinearMap.lTensor _ w) = 0)
    (hX : ∀ (q : Polynomial ℂ[T;T⁻¹]) s, π (1 ⊗ₜ Polynomial.aeval X q s) =
      Polynomial.aeval Canon.meridianValue q • π (1 ⊗ₜ s)) :
    ∃ e : Q ≃+ LocalCoefficientRing ⊗[Polynomial ℂ[T;T⁻¹]] Module.AEval' μ,
      (∀ a z, e (a • z) = coefficientRingEquiv a • e z) ∧
        ∀ s, e (π (1 ⊗ₜ s)) = 1 ⊗ₜ Module.AEval'.of μ (Ψ s) := by
  let G₀ : N →+ Q := (π.toAddMonoidHom.comp
    (TensorProduct.mk ℂ[T;T⁻¹] Canon.LocalizedMeridianRing S 1).toAddMonoidHom).comp
      Ψ.symm.toLinearMap.toAddMonoidHom
  have hG₀ : ∀ n, G₀ n = π (1 ⊗ₜ Ψ.symm n) := fun n => rfl
  have hsymm : ∀ n, Ψ.symm (μ n) = X (Ψ.symm n) := fun n => by
    rw [LinearEquiv.symm_apply_eq, hΨ, Ψ.apply_symm_apply]
  obtain ⟨G, hG⟩ := exists_inverseMap μ G₀ fun q n => by
    have h1 := Ψ.symm.toLinearMap.map_aeval_apply_of_semiconj hsymm q n
    rw [Polynomial.map_id] at h1
    rw [hG₀, hG₀, ← hX]
    exact congrArg (fun s => π (1 ⊗ₜ s)) h1
  have hG' : ∀ s, G (1 ⊗ₜ Module.AEval'.of μ (Ψ s)) = π (1 ⊗ₜ s) := fun s => by
    rw [hG, hG₀, Ψ.symm_apply_apply]
  have hb := bijective_of_relations Ψ hπ hker hG'
  let e := AddEquiv.ofBijective G hb
  refine ⟨e.symm, fun a z => ?_, fun s => ?_⟩
  · rw [AddEquiv.symm_apply_eq]
    refine Eq.symm ((map_smulₛₗ G _ _).trans ?_)
    exact congrArg₂ (· • ·) (coefficientRingEquiv.symm_apply_apply a) (e.apply_symm_apply z)
  · rw [AddEquiv.symm_apply_eq]
    exact (hG' s).symm

end Algebra

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {K' : Canon.Knot}
  (g : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  (hgo : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
  (hg : g '' K.carrier = K'.1.sphereImage)

include hgo hg

/-- **The skein modules of the two complements.**  Let `g` be an orientation preserving
diffeomorphism of the sphere that carries the official knot `K` onto the knot `K'` of the proofs.
Then the skein modules of the complements are isomorphic: framed links that correspond under `g`
have corresponding classes, and an endomorphism that adds a meridian to `K'` corresponds to the
official action of the meridian of `K`. -/
theorem exists_skeinEquiv {R : Type*} [CommRing R] (A : Rˣ) :
    ∃ Ψ : Canon.SkeinModule K'.complementOrientation R A ≃ₗ[R]
        SkeinModule ((Manifold.sphereOrientation 3).restrictOpens K.complement) R A,
      (∀ (L : Canon.FramedLink (𝓡 3) K'.sphereComplement)
          (U : FramedLink (𝓡 3) K'.sphereComplement) (V : FramedLink (𝓡 3) K.complement),
        linkClass L = Quotient.mk (FramedLink.isotopySetoid (𝓡 3) K'.sphereComplement) U →
        g '' (Subtype.val '' (V : Set K.complement)) =
            Subtype.val '' (U : Set K'.sphereComplement) →
          Ψ (Canon.SkeinModule.mk _ R A L) = SkeinModule.mk _ R A V) ∧
      ∀ X : Module.End R (Canon.SkeinModule K'.complementOrientation R A),
        (∀ L U, K'.IsMeridianExtension L U →
          X (Canon.SkeinModule.mk _ R A L) = Canon.SkeinModule.mk _ R A U) →
        ∀ z, Ψ (X z) = meridianOperator K _ R A (Ψ z) := by
  obtain ⟨φ, hφ⟩ := exists_complementDiffeo g hg
  set o := (Manifold.sphereOrientation 3).restrictOpens K.complement
  set o' := (Manifold.sphereOrientation 3).restrictOpens K'.sphereComplement
  have ho : o.Preserves o' φ := preserves_complementDiffeo g hgo φ hφ
  obtain ⟨Φ, hΦ⟩ := exists_complementSkeinEquiv K' A
  have hval : ∀ S : Set K.complement, Subtype.val '' (φ '' S) = g '' (Subtype.val '' S) :=
    fun S => by
      rw [image_image, image_image]
      exact image_congr fun x _ => hφ x
  have hΨ : ∀ (L : Canon.FramedLink (𝓡 3) K'.sphereComplement)
      (U : FramedLink (𝓡 3) K'.sphereComplement) (V : FramedLink (𝓡 3) K.complement),
      linkClass L = Quotient.mk (FramedLink.isotopySetoid (𝓡 3) K'.sphereComplement) U →
      g '' (Subtype.val '' (V : Set K.complement)) = Subtype.val '' (U : Set K'.sphereComplement) →
      (Φ.trans (SkeinModule.mapEquiv φ ho).symm) (Canon.SkeinModule.mk _ R A L) =
        SkeinModule.mk o R A V := fun L U V h hV => by
    rw [LinearEquiv.trans_apply, hΦ L U h, LinearEquiv.symm_apply_eq]
    exact (SkeinModule.map_mk_of_coe_eq φ.contMDiff φ.injective ho
      (Subtype.val_injective.image_injective ((hval _).trans hV)).symm).symm
  refine ⟨_, hΨ, fun X hX z => ?_⟩
  induction z using Canon.SkeinModule.induction_on with
  | h0 => simp only [map_zero]
  | hadd u v hu hv => simp only [map_add, hu, hv]
  | hmk r L =>
    obtain ⟨U, T, δ, L₁, L₂, hext, hδ, hδπ, hL₁, hL₂, hdis, himg⟩ :=
      exists_meridianExtension_linkClass g hg L
    have hcoe : ∀ V : FramedLink (𝓡 3) K'.sphereComplement,
        g '' (Subtype.val '' ((V.map φ.symm : FramedLink (𝓡 3) K.complement) : Set K.complement)) =
          Subtype.val '' (V : Set K'.sphereComplement) := fun V => by
      rw [FramedLink.coe_map φ.symm.contMDiff φ.symm.injective ho.diffeomorph_symm, ← hval]
      exact congrArg _ (φ.toEquiv.image_symm_image _)
    have hcoe' : ∀ V : FramedLink (𝓡 3) K'.sphereComplement,
        Subtype.val '' ((V.map φ.symm : FramedLink (𝓡 3) K.complement) : Set K.complement) =
          g.symm '' (Subtype.val '' (V : Set K'.sphereComplement)) := fun V => by
      rw [← hcoe]
      exact (g.toEquiv.symm_image_image _).symm
    simp only [map_smul, hX L U hext, hΨ L L₁ _ hL₁ (hcoe L₁), hΨ U L₂ _ hL₂ (hcoe L₂)]
    refine congrArg (r • ·) (isMeridianOperator_iff.2 rfl T δ _ _ hδ hδπ ?_ ?_).symm
    · rwa [hcoe']
    · rw [hcoe', hcoe', himg]

omit hgo hg in
/-- The relations by which the proofs divide hold in the extension of scalars of the module given by
an operator that adds a meridian. -/
theorem baseChangeMap_eq_zero {N : Type*} [AddCommGroup N] [Module ℂ[T;T⁻¹] N]
    {μ : Module.End ℂ[T;T⁻¹] N}
    (Ψ : Canon.SkeinModule K'.complementOrientation ℂ[T;T⁻¹] (isUnit_T (R := ℂ) 1).unit
      ≃ₗ[ℂ[T;T⁻¹]] N)
    (hΨ : ∀ L U, K'.IsMeridianExtension L U →
      Ψ (Canon.SkeinModule.mk _ _ _ U) = μ (Ψ (Canon.SkeinModule.mk _ _ _ L)))
    {w : Canon.LocalizedMeridianRing ⊗[ℂ[T;T⁻¹]]
      Canon.SkeinModule K'.complementOrientation ℂ[T;T⁻¹] (isUnit_T (R := ℂ) 1).unit}
    (hw : w ∈ K'.meridianRelations) : baseChangeMap μ (Ψ.toLinearMap.lTensor _ w) = 0 := by
  rw [Canon.Knot.meridianRelations] at hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L, U, hLU, rfl⟩ := hx
    have h1 := baseChangeMap_tmul_apply μ (Ψ (Canon.SkeinModule.mk _ _ _ L))
    rw [← hΨ L U hLU] at h1
    rw [map_sub, map_sub, sub_eq_zero]
    refine h1.trans ?_
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', LinearMap.lTensor_tmul]
    rfl
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy, add_zero]
  | smul a x _ hx =>
    have h1 : Ψ.toLinearMap.lTensor Canon.LocalizedMeridianRing (a • x) =
        a • Ψ.toLinearMap.lTensor Canon.LocalizedMeridianRing x := by
      exact map_smul (Ψ.toLinearMap.baseChange Canon.LocalizedMeridianRing) a x
    rw [h1, map_smulₛₗ, hx, smul_zero]

omit hgo hg in
variable (K) in
/-- The official localized skein module receives the skein module of the complement. -/
def toLocalized : SkeinModule ((Manifold.sphereOrientation 3).restrictOpens K.complement) ℂ[T;T⁻¹]
    (isUnit_T (R := ℂ) 1).unit →+ LocalizedSkeinModule K :=
  ((TensorProduct.mk (Polynomial ℂ[T;T⁻¹]) LocalCoefficientRing (Module.AEval'
    (meridianOperator K _ ℂ[T;T⁻¹] (isUnit_T (R := ℂ) 1).unit)) 1).toAddMonoidHom).comp
    (Module.AEval'.of (meridianOperator K _ ℂ[T;T⁻¹] (isUnit_T (R := ℂ) 1).unit)).toAddMonoidHom

/-- **The localized skein modules agree.**  Let `g` be an orientation preserving diffeomorphism of
the sphere that carries the official knot `K` onto the knot `K'` of the proofs; if the knots have
the same image, `g` is the identity.  Then the localized skein module of `K'` is isomorphic to the
official one of `K`, and framed links that correspond under `g` have corresponding classes. -/
theorem exists_localizedEquiv :
    ∃ e : K'.LocalizedSkeinModule ≃+ LocalizedSkeinModule K,
      (∀ a z, e (a • z) = coefficientRingEquiv a • e z) ∧
      ∀ (L : Canon.FramedLink (𝓡 3) K'.sphereComplement)
        (U : FramedLink (𝓡 3) K'.sphereComplement) (V : FramedLink (𝓡 3) K.complement),
        linkClass L = Quotient.mk (FramedLink.isotopySetoid (𝓡 3) K'.sphereComplement) U →
        g '' (Subtype.val '' (V : Set K.complement)) =
            Subtype.val '' (U : Set K'.sphereComplement) →
          e (K'.localizedClass L) = toLocalized K (SkeinModule.mk _ _ _ V) := by
  obtain ⟨Ψ, hΨ, hμ⟩ := exists_skeinEquiv g hgo hg (isUnit_T (R := ℂ) 1).unit
  obtain ⟨X, hX⟩ := Canon.Knot.exists_meridianAction K' (isUnit_T (R := ℂ) 1).unit
  obtain ⟨e, he, he'⟩ := exists_equiv_of_relations (Q := K'.LocalizedSkeinModule) Ψ (hμ X hX)
    (π := K'.meridianRelations.mkQ) (Submodule.mkQ_surjective _)
    (fun w hw => baseChangeMap_eq_zero Ψ
      (fun L U h => by rw [← hμ X hX, hX L U h]) ((Submodule.Quotient.mk_eq_zero _).1 hw))
    (Canon.Knot.toLocalized_aeval X hX)
  exact ⟨e, he, fun L U V h hV => (he' _).trans (congrArg (toLocalized K) (hΨ L U V h hV))⟩

omit hgo hg

/-- If a knot `K` of the sphere is isotopic to the image of a knot `K₀` of `ℝ³`, the official
localized skein module of `K` is isomorphic to the one that the proofs use for `K₀`. -/
theorem exists_localizedEquiv_of_isotopicB {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsotopicB K₀.toSphere) :
    ∃ e : K₀.toPeriodOneKnot.LocalizedSkeinModule ≃+ LocalizedSkeinModule K,
      ∀ a z, e (a • z) = coefficientRingEquiv a • e z := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := h.exists_diffeomorph_family_sphere
  obtain ⟨e, he, -⟩ := exists_localizedEquiv (K := K) (K' := K₀.toPeriodOneKnot) (ψ 1)
    (preserves_sphereOrientation_of_family ψ hψ hψ0 1) (by
      rw [← Knot.Link.carrier_mapDiffeo, show K.mapDiffeo (ψ 1) = K₀.toSphere from
        Knot.Link.ext hψ1]
      exact (Knot.Link.sphereImage_toPeriodOne K₀).symm)
  exact ⟨e, he⟩

variable (K) in
/-- **Every official localized skein module is one of the proofs**, for a suitable knot of `ℝ³`. -/
theorem exists_knot_localizedEquiv :
    ∃ (K' : Canon.Knot) (e : K'.LocalizedSkeinModule ≃+ LocalizedSkeinModule K),
      ∀ a z, e (a • z) = coefficientRingEquiv a • e z :=
  let ⟨K₀, h⟩ := K.exists_isotopic_toSphere
  ⟨K₀.toPeriodOneKnot, exists_localizedEquiv_of_isotopicB h⟩

end Published2.Links.LocalizedSkein

end
