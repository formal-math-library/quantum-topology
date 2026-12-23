import Canon.Lemmas.ClassicalLanglands.CurveBridge.AffineOpen
import Canon.Lemmas.ClassicalLanglands.GroupDifferentials.Chart
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.GermDifferential
import Canon.Lemmas.LanglandsStatement.RankOne.DegreeClass.Square
import Canon.Lemmas.LanglandsStatement.RankOne.TopDeRhamCover

/-!
# The degree class of the de Rham space of a curve does not vanish

On the points of finite type of the de Rham space of a smooth projective curve the obstruction
cocycle of the line of a rational function with one pole is not a coboundary: a bounding cochain
would write the logarithmic differential of the function as a form regular off the pole, one
regular at it and an exact one, and its residue at the pole is the order of the pole.

## Main results

* `CurveField.placeResidue_inv_smul_D_eq_ord`
* `RankOne.exists_cocycle_not_coboundary`
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite
open KaehlerDifferential (D)
open AlgebraicSet (functionFieldAlgebra)
open ClassicalLanglands (germAlgHom germDifferential germDifferential_mem_regularForms)
open DerivedGeometry (restrictSections restrictSections_self sectionsAlgebra)

noncomputable section

namespace CurveField

open AlgebraicSet

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]

/-- **The residue of a logarithmic differential is the order.** -/
theorem placeResidue_inv_smul_D_eq_ord (x : Place k K) {h : K} (hh : h ≠ 0) :
    placeResidue x (h⁻¹ • D k K h) = (ord x h : k) := by
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
  let u := h * π ^ (-ord x h)
  have hu0 : u ≠ 0 := mul_ne_zero hh (zpow_ne_zero _ hπ0)
  have hord : ord x u = 0 := by
    rw [ord_mul x hh (zpow_ne_zero _ hπ0), ord_zpow, hπ]
    ring
  have hreg : u⁻¹ • D k K u ∈ regularForms x :=
    smul_mem_regularForms (mem_ring_of_ord_nonneg x (by rw [ord_inv, hord, neg_zero]))
      (D_mem_regularForms (mem_ring_of_ord_nonneg x hord.ge))
  have hD : u⁻¹ • D k K u =
      h⁻¹ • D k K h - (ord x h : k) • (π⁻¹ • D k K π) := by
    rw [Derivation.leibniz, Derivation.leibniz_zpow, smul_add, smul_smul, smul_smul,
      ← algebraMap_smul K (ord x h : k), ← Int.cast_smul_eq_zsmul K, smul_smul, smul_smul,
      smul_smul, map_intCast]
    have e₁ : u⁻¹ * h * ((-ord x h : ℤ) : K) * π ^ (-ord x h - 1) =
        -((ord x h : K) * π⁻¹) := by
      rw [zpow_sub₀ hπ0, zpow_one]
      simp only [u]
      push_cast
      field_simp
    have e₂ : u⁻¹ * π ^ (-ord x h) = h⁻¹ := by
      simp only [u]
      field_simp
    rw [e₁, e₂, neg_smul, add_comm, sub_eq_add_neg]
  have h0 := placeResidue_eq_zero hreg
  rwa [hD, map_sub, LinearMap.map_smul, placeResidue_inv_smul_D x hπ, smul_eq_mul, mul_one,
    sub_eq_zero] at h0

end CurveField

namespace RankOne

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

open ClassicalLanglands CurveField in
/-- **The degree class is not zero**: the points of finite type of the de Rham space of a curve
have a two-cocycle with values in their algebras that is not a coboundary. -/
theorem exists_cocycle_not_coboundary :
    ∃ c : ∀ {x y z : CurvePoints X}, (x ⟶ y) → (y ⟶ z) → (pointAlgebras X).obj z,
      (∀ {x y z w : CurvePoints X} (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ w),
        ((pointAlgebras X).map h).hom (c f g) - c f (g ≫ h) + c (f ≫ g) h - c g h = 0) ∧
      ¬∃ t : ∀ {x y : CurvePoints X}, (x ⟶ y) → (pointAlgebras X).obj y,
        ∀ {x y z : CurvePoints X} (f : x ⟶ y) (g : y ⟶ z),
          c f g = ((pointAlgebras X).map g).hom (t f) - t (f ≫ g) + t g := by
  have := CurveBridge.isIntegral X.hom
  let := functionFieldAlgebra X.hom
  have := CurveBridge.isCurveField X.hom
  let algQ : Algebra ℚ k := DivisionRing.toRatAlgebra
  -- a function with one pole
  obtain ⟨x₀, hx₀⟩ := CurveBridge.exists_isClosed_singleton X.hom
  let P := CurveBridge.toPlace X.hom ⟨x₀, hx₀⟩
  obtain ⟨t, ht, htP, htx⟩ := exists_pole_eq P
  have ht0 : t ≠ 0 := fun h => htP (h ▸ zero_mem _)
  have ht' : Transcendental k t⁻¹ := fun h => ht (by simpa using h.inv)
  obtain ⟨U₁, hne₁, hU₁⟩ := CurveBridge.exists_opens_regular_iff X.hom t
  obtain ⟨U₂, hne₂, hU₂⟩ := CurveBridge.exists_opens_regular_iff X.hom t⁻¹
  have hA₁ := CurveBridge.isAffineOpen_of_regular_iff X.hom ht hU₁
  have hA₂ := CurveBridge.isAffineOpen_of_regular_iff X.hom ht' hU₂
  have hgen : ∀ (W : X.left.Opens) [Nonempty W], genericPoint X.left ∈ W := fun W hW =>
    ((genericPoint_spec X.left).mem_open_set_iff W.2).2
      (by simpa using hW.elim fun w => ⟨w.1, w.2⟩)
  have hinv : t⁻¹ ∈ P.ring := mem_ring_of_ord_nonneg P (by
    have := ord_neg_of_notMem P htP
    rw [ord_inv]
    omega)
  have hW : U₁ ⊔ U₂ = ⊤ := eq_top_iff.2 fun x _ => by
    rcases CurveBridge.eq_genericPoint_or_isClosed X.hom x with rfl | hcl
    · exact Or.inl (hgen U₁)
    · by_cases h : CurveBridge.toPlace X.hom ⟨x, hcl⟩ = P
      · exact Or.inr ((hU₂ ⟨x, hcl⟩).2 (h ▸ hinv))
      · exact Or.inl ((hU₁ ⟨x, hcl⟩).2 (htx _ h))
  have hsec : ∀ (W : X.left.Opens) [Nonempty W] (v : X.left.functionField),
      (∀ x : _root_.closedPoints X.left, x.1 ∈ W → v ∈ (CurveBridge.toPlace X.hom x).ring) →
      ∃ s : Γ(X.left, W), germAlgHom W s = v := by
    intro W _ v hv
    refine CurveBridge.exists_germToFunctionField_eq v fun x hx => ?_
    rcases CurveBridge.eq_genericPoint_or_isClosed X.hom x with rfl | hcl
    · exact ⟨v, congrArg (fun e => (e : X.left.presheaf.stalk _ ⟶ _) v)
        (X.left.presheaf.stalkSpecializes_refl (genericPoint X.left))⟩
    · exact (CurveBridge.mem_toPlace_ring_iff X.hom ⟨x, hcl⟩ v).1 (hv ⟨x, hcl⟩ hx)
  obtain ⟨a, ha⟩ := hsec U₁ t fun x hx => (hU₁ x).1 hx
  obtain ⟨b, hb⟩ := hsec U₂ t⁻¹ fun x hx => (hU₂ x).1 hx
  have hne₁₂ : Nonempty ↑(U₁ ⊓ U₂) := ⟨⟨_, hgen U₁, hgen U₂⟩⟩
  have hgres : ∀ {W W' : X.left.Opens} [Nonempty W] [Nonempty W'] (h : W' ≤ W) (s : Γ(X.left, W)),
      germAlgHom W' (restrictSections X h s) = germAlgHom W s := fun h s =>
    TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE h) _ _ s
  have hab : restrictSections X (inf_le_left : U₁ ⊓ U₂ ≤ U₁) a *
      restrictSections X (inf_le_right : U₁ ⊓ U₂ ≤ U₂) b = 1 := by
    refine X.left.germToFunctionField_injective (U₁ ⊓ U₂) ?_
    change germAlgHom (U₁ ⊓ U₂) _ = germAlgHom (U₁ ⊓ U₂) _
    rw [map_mul, hgres, hgres, ha, hb, map_one, mul_inv_cancel₀ ht0]
  obtain ⟨V, hV, hVle, -, hVne⟩ :=
    CurveBridge.exists_isAffineOpen_le X.hom (U₁ ⊓ U₂) ∅ Set.finite_empty (fun _ h => h.elim)
      (Set.empty_subset _)
  have hV₁ : V ≤ U₁ := hVle.trans inf_le_left
  have hV₂ : V ≤ U₂ := hVle.trans inf_le_right
  -- the cocycle
  obtain ⟨c, hc, hcc⟩ := exists_obstruction_projected (a := a) (b := b) hW
  choose e he using exists_isPointProjection (a := a) (b := b) hW hab
  let s : CurvePoints X ⥤ ProjectedPoints a b :=
    { obj := fun z => ⟨z, e z, he z⟩
      map := fun f => InducedCategory.homMk f }
  refine ⟨fun f g => c (s.map f) (s.map g), fun {x y z w} f g h => ?_, ?_⟩
  · have := hcc (s.map f) (s.map g) (s.map h)
    rw [← s.map_comp, ← s.map_comp] at this
    exact this
  rintro ⟨t₀, ht₀⟩
  let S : ProjectedPoints a b ⥤ ProjectedPoints a b := inducedFunctor _ ⋙ s
  let η : S ⟶ 𝟭 (ProjectedPoints a b) :=
    { app := fun x => InducedCategory.homMk (𝟙 x.1)
      naturality := fun x y f => InducedCategory.hom_ext (by
        change f.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.hom
        rw [Category.comp_id, Category.id_comp]) }
  let u : ∀ {x y : ProjectedPoints a b}, (x ⟶ y) → (projectedAlgebras a b).obj y :=
    fun {x y} f => t₀ f.hom
  let w : ∀ {x y : ProjectedPoints a b}, (x ⟶ y) → (projectedAlgebras a b).obj y :=
    fun {x y} f => c (S.map f) (η.app y)
  let v : ∀ {x y : ProjectedPoints a b}, (x ⟶ y) → (projectedAlgebras a b).obj y :=
    fun {x y} f => c (η.app x) f
  let t' : ∀ {x y : ProjectedPoints a b}, (x ⟶ y) → (projectedAlgebras a b).obj y :=
    fun {x y} f => u f + (v f - w f)
  have ht' : ∀ {x y z : ProjectedPoints a b} (f : x ⟶ y) (g : y ⟶ z),
      c f g = ((projectedAlgebras a b).map g).hom (t' f) - t' (f ≫ g) + t' g := by
    intro x y z f g
    have h₁ := cocycle_comp_natTrans (B := projectedAlgebras a b) hcc η f g
    let q : (projectedAlgebras a b).obj z :=
      ((projectedAlgebras a b).map (η.app z)).hom (c (S.map f) (S.map g))
    have h₂ : q = ((projectedAlgebras a b).map g).hom (u f) - u (f ≫ g) + u g :=
      ht₀ f.hom g.hom
    replace h₁ : c f g - q =
        ((projectedAlgebras a b).map g).hom (v f - w f) - (v (f ≫ g) - w (f ≫ g)) +
          (v g - w g) := h₁
    rw [h₂] at h₁
    simp only [t', map_add, map_sub] at h₁ ⊢
    linear_combination h₁
  have hft : ∀ {U : X.left.Opens}, IsAffineOpen U → Algebra.FiniteType k Γ(X.left, U) :=
    fun {U} hU => RingHom.finiteType_algebraMap.1
      ((LocallyOfFiniteType.finiteType_appLE X.hom (isAffineOpen_top _) hU
        (le_top.trans_eq X.hom.preimage_top.symm)).comp (RingHom.FiniteType.of_surjective _
          (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2))
  have := hft hA₁
  have := hft hA₂
  have := hft hV
  let A₁ : CommAlgCat.{u} k := CommAlgCat.of k Γ(X.left, U₁)
  let A₂ : CommAlgCat.{u} k := CommAlgCat.of k Γ(X.left, U₂)
  let A₃ : CommAlgCat.{u} k := CommAlgCat.of k Γ(X.left, V)
  let r₁ : A₁ ⟶ A₃ := CommAlgCat.ofHom (restrictSections X hV₁)
  let r₂ : A₂ ⟶ A₃ := CommAlgCat.ofHom (restrictSections X hV₂)
  have hM₁ := isLineProjection_fromSpec hab hA₁ le_rfl
  rw [show (X.left.presheaf.map (homOfLE (le_refl U₁)).op).hom a = a from
    restrictSections_self X U₁ a] at hM₁
  have hM₂ := isLineProjection_fromSpec' hab hA₂ le_rfl
  rw [show (X.left.presheaf.map (homOfLE (le_refl U₂)).op).hom b = b from
    restrictSections_self X U₂ b] at hM₂
  obtain ⟨ω₁, ω₂, g, hω⟩ := exists_logDifferential_eq (A₁ := A₁) (A₂ := A₂) (A₃ := A₃)
    (p₁ := affineChart hA₁) (p₂ := affineChart hA₂) (p₃ := affineChart hV) (r₁ := r₁)
    (Over.OverMorphism.ext (hA₁.map_fromSpec hV (homOfLE hV₁).op)) (r₂ := r₂)
    (Over.OverMorphism.ext (hA₂.map_fromSpec hV (homOfLE hV₂).op)) (α := a) (β := b)
    (X.left.germToFunctionField_injective V (by
      change germAlgHom V (restrictSections X hV₁ a * restrictSections X hV₂ b) = germAlgHom V 1
      rw [map_mul, hgres, hgres, ha, hb, map_one, mul_inv_cancel₀ ht0]))
    hM₁ hM₂ (isLineProjection_fromSpec hab hV hV₁) hc ht'
  -- push to the function field and take the residue at the pole
  have hgerm := congrArg (differentialMap (germAlgHom V)) hω
  rw [differentialMap_smul, differentialMap_D, map_add, map_sub, differentialMap_comp,
    differentialMap_comp, differentialMap_D] at hgerm
  have e₁ : (germAlgHom V).comp r₁.hom = germAlgHom U₁ := AlgHom.ext (hgres hV₁)
  have e₂ : (germAlgHom V).comp r₂.hom = germAlgHom U₂ := AlgHom.ext (hgres hV₂)
  rw [e₁, e₂, show germAlgHom V (r₁.hom a) = t from (hgres hV₁ a).trans ha,
    show germAlgHom V (r₂.hom b) = t⁻¹ from (hgres hV₂ b).trans hb] at hgerm
  have hres₂ : placeResidue P (differentialMap (germAlgHom U₂) ω₂) = 0 :=
    placeResidue_eq_zero (germDifferential_mem_regularForms U₂ ω₂
      ((hU₂ ⟨x₀, hx₀⟩).2 hinv))
  have hres₁ : placeResidue P (differentialMap (germAlgHom U₁) ω₁) = 0 := by
    have h : differentialMap (germAlgHom U₁) ω₁ ∈ formsOff {P} := mem_formsOff.2 fun Q hQ => by
      obtain ⟨x, rfl⟩ := CurveBridge.toPlace_surjective X.hom Q
      exact germDifferential_mem_regularForms U₁ ω₁
        ((hU₁ x).2 (htx _ (by simpa using hQ)))
    simpa using sum_placeResidue_eq_zero_of_mem_formsOff h
  have hlog := placeResidue_inv_smul_D_eq_ord P (inv_ne_zero ht0)
  rw [inv_inv, hgerm, map_add, map_sub, hres₁, hres₂, placeResidue_D, sub_zero, zero_add,
    ord_inv, Int.cast_neg, eq_comm, neg_eq_zero, Int.cast_eq_zero] at hlog
  have := ord_neg_of_notMem P htP
  omega

end RankOne

end
