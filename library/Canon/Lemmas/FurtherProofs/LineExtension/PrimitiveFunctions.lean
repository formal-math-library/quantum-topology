/-
Functions on a scheme without common divisors.
-/
import Canon.Lemmas.FurtherProofs.LineExtension.Primitive
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Primitive families of functions

Finitely many functions on a scheme are primitive if they form a primitive vector in every stalk.

## Main definitions

* `LineExtension.IsPrimitiveFamily`

## Main results

* `LineExtension.IsPrimitiveFamily.appTop`: inverse images along flat maps.
* `LineExtension.IsPrimitiveFamily.isPrimitive`: they form a primitive vector.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace LineExtension

variable {X X' : Scheme.{u}} {ι : Type*} [Finite ι] {b : ι → Γ(X, ⊤)}

/-- The functions `b` on a scheme are **primitive** if they form a primitive vector in each
stalk. -/
def IsPrimitiveFamily (b : ι → Γ(X, ⊤)) : Prop :=
  ∀ x : X, IsPrimitive fun i ↦ X.presheaf.germ ⊤ x trivial (b i)

/-- Primitive vectors stay primitive along flat ring homomorphisms. -/
theorem IsPrimitive.map_flat {R S : Type*} [CommRing R] [CommRing S] {b : ι → R}
    (hb : IsPrimitive b) {φ : R →+* S} (hφ : φ.Flat) : IsPrimitive fun i ↦ φ (b i) := by
  algebraize [φ]
  exact hb.map

/-- A vector that is primitive after the inversion of a function is so over flat algebras where the
function is invertible. -/
theorem IsPrimitive.of_away {R S ι : Type*} [CommRing R] [CommRing S] [Finite ι] {b : ι → R} {f : R}
    (hb : IsPrimitive fun i ↦ algebraMap R (Localization.Away f) (b i)) {φ : R →+* S}
    (hφ : φ.Flat) (hf : IsUnit (φ f)) : IsPrimitive fun i ↦ φ (b i) := by
  let ψ : Localization.Away f →+* S := IsLocalization.Away.lift f hf
  have hψ : ψ.comp (algebraMap R _) = φ := IsLocalization.Away.lift_comp f hf
  algebraize [φ, ψ]
  have : IsScalarTower R (Localization.Away f) S := .of_algebraMap_eq' hψ.symm
  have := (Module.flat_iff_of_isLocalization (Localization.Away f) (Submonoid.powers f) S).2 hφ
  exact (congrArg IsPrimitive (funext fun i ↦ congr($hψ (b i)))).mp (hb.map (S := S))

/-- **Primitive functions stay primitive along flat maps.** -/
theorem IsPrimitiveFamily.appTop (hb : IsPrimitiveFamily b) (g : X' ⟶ X) [Flat g] :
    IsPrimitiveFamily fun i ↦ g.appTop (b i) := fun x ↦ by
  have h := (hb (g x)).map_flat (Flat.stalkMap g x)
  exact (congrArg IsPrimitive (funext fun i ↦
    (Scheme.Hom.germ_stalkMap_apply g ⊤ x trivial (b i)))).mp h

/-- On an affine scheme a primitive vector of functions is primitive in each stalk. -/
theorem isPrimitiveFamily_of_isAffine [IsAffine X] (hb : IsPrimitive b) : IsPrimitiveFamily b :=
  fun x ↦ by
  let := X.presheaf.algebra_section_stalk (U := ⊤) ⟨x, trivial⟩
  have := (isAffineOpen_top X).isLocalization_stalk ⟨x, trivial⟩
  have := IsLocalization.flat (R := Γ(X, ⊤)) (X.presheaf.stalk x)
    ((isAffineOpen_top X).primeIdealOf ⟨x, trivial⟩).asIdeal.primeCompl
  exact hb.map_flat (RingHom.flat_algebraMap_iff.2 this)

/-- Functions are primitive if they are so near each point. -/
theorem isPrimitiveFamily_of_exists (h : ∀ x : X, ∃ (U : Scheme.{u}) (g : U ⟶ X),
    IsOpenImmersion g ∧ x ∈ Set.range g ∧ IsPrimitiveFamily fun i ↦ g.appTop (b i)) :
    IsPrimitiveFamily b := fun x ↦ by
  obtain ⟨U, g, hg, ⟨y, rfl⟩, h⟩ := h x
  have h1 := (h y).map_flat (φ := (inv (g.stalkMap y)).hom)
    (.of_bijective (ConcreteCategory.bijective_of_isIso (inv (g.stalkMap y))))
  refine (congrArg IsPrimitive (funext fun i ↦ ?_)).mp h1
  refine (congrArg (inv (g.stalkMap y)).hom
    (Scheme.Hom.germ_stalkMap_apply g ⊤ y trivial (b i)).symm).trans ?_
  exact congr($(IsIso.hom_inv_id (g.stalkMap y)) (X.presheaf.germ ⊤ (g y) trivial (b i)))

/-- **Primitive functions form a primitive vector.** -/
theorem IsPrimitiveFamily.isPrimitive (hb : IsPrimitiveFamily b) : IsPrimitive b := by
  intro x hx
  let res (U : X.Opens) (s : Γ(X, ⊤)) : Γ(X, U) := X.presheaf.map (homOfLE le_top).op s
  have hgerm (y : X) {U : X.Opens} (hy : y ∈ U) (s : Γ(X, ⊤)) :
      X.presheaf.germ U y hy (res U s) = X.presheaf.germ ⊤ y trivial s :=
    TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have hx' (y : X) := hb y (fun i ↦ X.presheaf.germ ⊤ y trivial (x i)) fun i j ↦ by
    rw [← map_mul, ← map_mul, hx]
  have key (y : X) : ∃ (U : X.Opens) (_ : y ∈ U) (s : Γ(X, U)), ∀ i,
      s * res U (b i) = res U (x i) := by
    obtain ⟨c, hc, -⟩ := hx' y
    obtain ⟨U, hyU, s, rfl⟩ := X.presheaf.exists_germ_eq c
    have h (i : ι) := X.presheaf.germ_eq y hyU hyU (s * res U (b i)) (res U (x i)) (by
      rw [map_mul, hgerm, hgerm, hc])
    choose V hyV hVU hVU' hV using h
    let W := U ⊓ iInf V
    have hW (i : ι) : W ≤ V i := inf_le_right.trans (iInf_le V i)
    refine ⟨W, ⟨hyU, (Opens.coe_iInf V).ge (Set.mem_iInter.2 hyV)⟩,
      X.presheaf.map (homOfLE inf_le_left).op s, fun i ↦ ?_⟩
    have h := congrArg (X.presheaf.map (homOfLE (hW i)).op) (hV i)
    have hres {A B D : X.Opens} (i : A ⟶ B) (j : B ⟶ D) (l : A ⟶ D) (r : Γ(X, D)) :
        X.presheaf.map i.op (X.presheaf.map j.op r) = X.presheaf.map l.op r :=
      ConcreteCategory.congr_hom (X.presheaf.map_comp j.op i.op).symm r
    rw [map_mul, map_mul, hres _ _ (homOfLE inf_le_left), hres _ _ (homOfLE inf_le_left),
      hres _ _ (homOfLE inf_le_left), hres _ _ (homOfLE le_top), hres _ _ (homOfLE le_top)] at h
    exact h
  choose U hU s hs using key
  have hs' (y z : X) (hz : z ∈ U y) : ∀ i, X.presheaf.germ (U y) z hz (s y) *
      X.presheaf.germ ⊤ z trivial (b i) = X.presheaf.germ ⊤ z trivial (x i) := fun i ↦ by
    rw [← hgerm z hz, ← map_mul, hs, hgerm]
  obtain ⟨c, hc, -⟩ := X.sheaf.existsUnique_gluing' U ⊤ (fun y ↦ homOfLE le_top)
    (fun y _ ↦ Opens.mem_iSup.2 ⟨y, hU y⟩) s fun y z ↦
      TopCat.Presheaf.section_ext X.sheaf _ _ _ fun t ht ↦ by
        refine (hx' t).unique (fun i ↦ ?_) fun i ↦ ?_
        · exact (congrArg (· * _) (TopCat.Presheaf.germ_res_apply X.presheaf _ t ht (s y))).trans
            (hs' y t ht.1 i)
        · exact (congrArg (· * _) (TopCat.Presheaf.germ_res_apply X.presheaf _ t ht (s z))).trans
            (hs' z t ht.2 i)
  refine ⟨c, fun i ↦ ?_, fun c' hc' ↦ ?_⟩
  · refine TopCat.Presheaf.section_ext X.sheaf ⊤ _ _ fun y _ ↦ ?_
    have h := hs' y y (hU y) i
    rw [← hc y] at h
    exact (map_mul (X.presheaf.germ ⊤ y trivial).hom c (b i)).trans
      ((congrArg (· * _) (TopCat.Presheaf.germ_res_apply X.presheaf _ y (hU y) c).symm).trans h)
  · refine TopCat.Presheaf.section_ext X.sheaf ⊤ _ _ fun y _ ↦
      (hx' y).unique (fun i ↦ ?_) fun i ↦ ?_
    · exact (map_mul (X.presheaf.germ ⊤ y trivial).hom c' (b i)).symm.trans
        (congrArg (X.presheaf.germ ⊤ y trivial) (hc' i))
    · have h := hs' y y (hU y) i
      rw [← hc y] at h
      exact (congrArg (· * _) (TopCat.Presheaf.germ_res_apply X.presheaf _ y (hU y) c).symm).trans h

end LineExtension
