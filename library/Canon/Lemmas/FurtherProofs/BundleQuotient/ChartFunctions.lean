/-
Functions on open parts of the quotient of a stack by charts modulo a group.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.Charts
import Canon.Lemmas.FurtherProofs.BundleQuotient.Coequalizer
import Canon.Lemmas.FurtherProofs.BundleQuotient.Quotient
import Mathlib.AlgebraicGeometry.AffineSpace

/-!
# Functions on the quotient of a chart

Let a stack be covered by charts modulo an affine group with a normalised integral. On a part of the
quotient that lies in one chart, the functions are the functions on the family of the chart that
have the same inverse images under all maps from another family.

## Main results

* `BundleQuotient.IsAveraging.existsUnique_appTop`: the universal property of an affine quotient,
  for functions.
* `AlgebraicGeometry.QuotientCharts.Quotient.existsUnique_app`: functions on a part of the quotient.
-/

noncomputable section

universe u v w

open CategoryTheory Limits RightComodule TensorProduct

namespace BundleQuotient.IsAveraging

open AlgebraicGeometry

variable {S A E : Type u} [CommRing S] [CommRing A] [CommRing E] [Algebra S A] [Algebra S E]
  {s t : A →ₐ[S] E} {ρ : E →ₗ[S] A} {r : A →ₗ[S] S}

/-- A function that has the same value at two points which come from one point of the spectrum of
`E` comes from exactly one function on the quotient. -/
theorem existsUnique_appTop (h : IsAveraging s t ρ r) {W X : Scheme.{u}} {q : X ⟶ W}
    {p : X ⟶ Spec (.of A)} {w : W ⟶ Spec (.of S)}
    (H : IsPullback q p w (Spec.map (CommRingCat.ofHom (algebraMap S A)))) (f : Γ(X, ⊤))
    (hf : ∀ (R : CommRingCat.{u}) (a b : Spec R ⟶ X) (e : Spec R ⟶ Spec (.of E)),
      a ≫ p = e ≫ Spec.map (CommRingCat.ofHom s.toRingHom) →
      b ≫ p = e ≫ Spec.map (CommRingCat.ofHom t.toRingHom) → a.appTop f = b.appTop f) :
    ∃! g : Γ(W, ⊤), q.appTop g = f := by
  let c {V : Scheme.{u}} := AffineSpace.toSpecMvPolyIntEquiv PUnit.{u + 1} (X := V)
  obtain ⟨g, hg, hg'⟩ := h.existsUnique_desc H (c.symm fun _ ↦ f) fun V a b e ha hb _ ↦
    V.affineCover.hom_ext _ _ fun i ↦ c.injective <| funext fun j ↦ by
      rw [← Category.assoc, ← Category.assoc, AffineSpace.toSpecMvPolyIntEquiv_comp,
        AffineSpace.toSpecMvPolyIntEquiv_comp, c.apply_symm_apply]
      exact hf _ _ _ (V.affineCover.f i ≫ e)
        ((Category.assoc _ _ _).trans ((congrArg _ ha).trans (Category.assoc _ _ _).symm))
        ((Category.assoc _ _ _).trans ((congrArg _ hb).trans (Category.assoc _ _ _).symm))
  refine ⟨c g ⟨⟩, ?_, fun g' h' ↦ ?_⟩
  · change q.appTop (c g ⟨⟩) = f
    rw [← AffineSpace.toSpecMvPolyIntEquiv_comp, hg, c.apply_symm_apply]
  · rw [← hg' (c.symm fun _ ↦ g') (c.injective (funext fun j ↦ ?_)), c.apply_symm_apply]
    rw [AffineSpace.toSpecMvPolyIntEquiv_comp, c.apply_symm_apply, c.apply_symm_apply]
    exact h'

end BundleQuotient.IsAveraging

namespace AlgebraicGeometry

/-- A function on an open set as a function on the open subscheme. -/
theorem Scheme.Opens.ι_appLE_top {X : Scheme.{u}} (U : X.Opens) (h : ⊤ ≤ U.ι ⁻¹ᵁ U) :
    U.ι.appLE U ⊤ h = U.topIso.inv := by
  rw [Scheme.Opens.ι_appLE]
  rfl

/-- A function on an open set pulled back along a map to the open subscheme. -/
theorem Scheme.Opens.topIso_inv_comp_appTop {T X : Scheme.{u}} {U : X.Opens} (a : T ⟶ U.toScheme)
    {g : T ⟶ X} (hg : a ≫ U.ι = g) (h : ⊤ ≤ g ⁻¹ᵁ U) :
    U.topIso.inv ≫ a.appTop = g.appLE U ⊤ h := by
  subst hg
  refine Eq.trans ?_ (Scheme.Hom.appLE_comp_appLE a U.ι U ⊤ ⊤ (by simp) le_rfl)
  rw [Scheme.Opens.ι_appLE_top]
  congr 1
  exact (Scheme.Hom.appLE_eq_app ..).symm

/-- Functions on an open set pulled back to its inverse image. -/
theorem morphismRestrict_appTop_eq {X Y : Scheme.{u}} (p : X ⟶ Y) (V : Y.Opens) :
    V.topIso.inv ≫ (p ∣_ V).appTop = p.app V ≫ (p ⁻¹ᵁ V).topIso.inv := by
  have h : ⊤ ≤ ((p ⁻¹ᵁ V).ι ≫ p) ⁻¹ᵁ V := fun x _ ↦ x.2
  rw [Scheme.Opens.topIso_inv_comp_appTop _ (morphismRestrict_ι p V) h, Scheme.Hom.comp_appLE]
  exact congrArg (p.app V ≫ ·) (Scheme.Opens.ι_appLE_top _ _)

namespace QuotientCharts

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {Y : Type w}
  [Category.{v} Y] {π : Y ⥤ Over (Spec (CommRingCat.of k))} {ι : Type u}
  {A : QuotientCharts H π ι} {μ : H →ₗ[k] k} (Q : A.Quotient)

/-- The base of the family of a chart. -/
abbrev toBase (A : QuotientCharts H π ι) (i : ι) : (π.obj (A.obj i)).left ⟶ Spec (.of (A.B i)) :=
  (A.base i).hom.left

/-- The base of the family of a chart is the spectrum of its ring. -/
instance isIso_toBase (i : ι) : IsIso (A.toBase i) :=
  inferInstanceAs (IsIso ((Over.forget _).mapIso (A.base i)).hom)

variable (A) in
/-- The ratio as a function on the base of the family of the chart. -/
def ratioFunction (i j : ι) : Γ((π.obj (A.obj i)).left, ⊤) :=
  (A.toBase i).appTop ((Scheme.ΓSpecIso (.of (A.B i))).inv (A.ratio i j))

/-- Two points of a chart that come from one point of the product with the group are given by one
family. -/
theorem IsAtlas.exists_hom_hom (hA : A.IsAtlas) {i : ι} {R : CommRingCat.{u}}
    {a b : Spec R ⟶ (π.obj (A.obj i)).left} {e : Spec R ⟶ Spec (.of (A.B i ⊗[k] H))}
    (ha : a ≫ A.toBase i = e ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeft : A.B i →ₐ[k] A.B i ⊗[k] H).toRingHom))
    (hb : b ≫ A.toBase i = e ≫ Spec.map (CommRingCat.ofHom
      (A.isAlgebraCoaction i).algHom.toRingHom)) :
    ∃ (z : Y) (η : (π.obj z).left ⟶ Spec R) (_ : IsIso η) (f f' : z ⟶ A.obj i),
      η ≫ a = (π.map f).left ∧ η ≫ b = (π.map f').left := by
  let ε : A.B i ⊗[k] H →+* R := (Spec.preimage e).hom
  let _ : Algebra k R := (ε.comp (algebraMap k _)).toAlgebra
  let ε' : A.B i ⊗[k] H →ₐ[k] R := { ε with commutes' := fun _ ↦ rfl }
  obtain ⟨z, e', f, f', hf, hf'⟩ := hA.exists_hom_translate
    (ε'.comp Algebra.TensorProduct.includeLeft) (ε'.comp Algebra.TensorProduct.includeRight)
  have he : e = Spec.map (CommRingCat.ofHom ε) := (Spec.map_preimage e).symm
  let η : (π.obj z).left ⟶ Spec R := e'.hom.left
  have h1 : Algebra.TensorProduct.lift (ε'.comp Algebra.TensorProduct.includeLeft)
      (ε'.comp Algebra.TensorProduct.includeRight) (fun _ _ ↦ Commute.all _ _) = ε' :=
    Algebra.TensorProduct.ext (by ext; simp) (by ext; simp)
  rw [IsAlgebraCoaction.translate, h1] at hf'
  refine ⟨z, η, inferInstanceAs (IsIso ((Over.forget _).mapIso e').hom), f, f', ?_, ?_⟩
  · rw [← cancel_mono (A.toBase i), Category.assoc, ha, he]
    exact ((congrArg (·.left) hf).trans (congrArg (η ≫ ·) (Spec.map_comp _ _))).symm
  · rw [← cancel_mono (A.toBase i), Category.assoc, hb, he]
    exact ((congrArg (·.left) hf').trans (congrArg (η ≫ ·) (Spec.map_comp _ _))).symm

namespace Quotient

/-- The part of the family of a chart over an open part of its quotient. -/
theorem exists_isPullback {i : ι} {V : Q.pt.left.Opens}
    (hV : (V : Set Q.pt.left) ⊆ Set.range (Q.chart i).left) :
    ∃ w : V.toScheme ⟶ Spec (.of (A.invariants i)), IsPullback ((Q.q.app (A.obj i)).left ∣_ V)
      (((Q.q.app (A.obj i)).left ⁻¹ᵁ V).ι ≫ A.toBase i) w
        (Spec.map (CommRingCat.ofHom (algebraMap (A.invariants i) (A.B i)))) := by
  let p := (Q.q.app (A.obj i)).left
  let c : Spec (.of (A.invariants i)) ⟶ Q.pt.left := (Q.chart i).left
  let β := A.toBase i
  have : IsOpenImmersion c := Q.isOpenImmersion i
  let w : V.toScheme ⟶ Spec (.of (A.invariants i)) :=
    IsOpenImmersion.lift c V.ι (by rw [Scheme.Opens.range_ι]; exact hV)
  have hw : w ≫ c = V.ι := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion w := .of_comp w c
  have hp : p = β ≫ Spec.map (CommRingCat.ofHom (algebraMap (A.invariants i) (A.B i))) ≫ c :=
    congrArg (·.left) (Q.q_obj i)
  refine ⟨w, IsOpenImmersion.isPullback _ _ _ _ ?_ ?_⟩
  · rw [← cancel_mono c, Category.assoc, Category.assoc, Category.assoc, hw, ← hp]
    exact (morphismRestrict_ι p V).symm
  · ext x
    obtain ⟨t, rfl⟩ := β.surjective x
    have h1 : c (Spec.map (CommRingCat.ofHom (algebraMap (A.invariants i) (A.B i))) (β t)) = p t :=
      congr($(hp.symm) t)
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨⟨t, ?_⟩, rfl⟩
      change p t ∈ V
      rw [← h1, ← hv]
      exact (congr($hw v) : c (w v) = v.1) ▸ v.2
    · rintro ⟨t', ht'⟩
      have h2 : t'.1 = t := β.isOpenEmbedding.injective ht'
      subst h2
      let v : V.toScheme := ⟨p t'.1, t'.2⟩
      exact ⟨v, c.isOpenEmbedding.injective ((congr($hw v) : c (w v) = p t'.1).trans h1.symm)⟩

/-- **Functions on a part of the quotient** inside one chart are the functions on the family of the
chart that have one value on each family. -/
theorem existsUnique_app (hA : A.IsAtlas) (hμ : IsNormalizedIntegral μ) {i : ι}
    {V : Q.pt.left.Opens} (hV : (V : Set Q.pt.left) ⊆ Set.range (Q.chart i).left)
    (φ : Γ((π.obj (A.obj i)).left, (Q.q.app (A.obj i)).left ⁻¹ᵁ V))
    (hφ : ∀ (z : Y) (f f' : z ⟶ A.obj i) (h : ⊤ ≤ (π.map f).left ⁻¹ᵁ (Q.q.app (A.obj i)).left ⁻¹ᵁ V)
      (h' : ⊤ ≤ (π.map f').left ⁻¹ᵁ (Q.q.app (A.obj i)).left ⁻¹ᵁ V),
      (π.map f).left.appLE _ ⊤ h φ = (π.map f').left.appLE _ ⊤ h' φ) :
    ∃! g : Γ(Q.pt.left, V), (Q.q.app (A.obj i)).left.app V g = φ := by
  obtain ⟨w, hw⟩ := Q.exists_isPullback hV
  let p := (Q.q.app (A.obj i)).left
  obtain ⟨g, hg, hg'⟩ := ((A.isAlgebraCoaction i).isAveraging hμ).existsUnique_appTop hw
    ((p ⁻¹ᵁ V).topIso.inv φ) fun R a b e ha hb ↦ by
      obtain ⟨z, η, _, f, f', hf, hf'⟩ := hA.exists_hom_hom ((Category.assoc _ _ _).trans ha)
        ((Category.assoc _ _ _).trans hb)
      have key : ∀ {a : Spec R ⟶ (p ⁻¹ᵁ V).toScheme} {g : (π.obj z).left ⟶ (π.obj (A.obj i)).left}
          (hg : η ≫ a ≫ (p ⁻¹ᵁ V).ι = g), ∃ h : ⊤ ≤ g ⁻¹ᵁ p ⁻¹ᵁ V,
          η.appTop (a.appTop ((p ⁻¹ᵁ V).topIso.inv φ)) = g.appLE _ ⊤ h φ := by
        rintro a g rfl
        refine ⟨fun x _ ↦ (a (η x)).2, ?_⟩
        exact congr($(Scheme.Opens.topIso_inv_comp_appTop (η ≫ a) (Category.assoc _ _ _) _) φ)
      obtain ⟨h1, h2⟩ := key hf
      obtain ⟨h3, h4⟩ := key hf'
      have : IsIso η.appTop := inferInstanceAs (IsIso (η.app ⊤))
      exact (ConcreteCategory.bijective_of_isIso η.appTop).1
        (h2.trans ((hφ z f f' h1 h3).trans h4.symm))
  have h1 := morphismRestrict_appTop_eq p V
  refine ⟨V.topIso.hom g, ?_, fun g' h' ↦ ?_⟩
  · apply (ConcreteCategory.bijective_of_isIso (p ⁻¹ᵁ V).topIso.inv).1
    refine congr($(h1.symm) (V.topIso.hom g)).trans (Eq.trans ?_ hg)
    exact congrArg (p ∣_ V).appTop congr($(V.topIso.hom_inv_id) g)
  · rw [← hg' (V.topIso.inv g') (congr($h1 g').trans (congrArg (p ⁻¹ᵁ V).topIso.inv h'))]
    exact congr($(V.topIso.inv_hom_id) g').symm

end Quotient

end QuotientCharts

end AlgebraicGeometry
