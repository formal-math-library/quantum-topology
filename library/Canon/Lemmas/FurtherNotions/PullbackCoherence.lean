import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Coherence of inverse images of modules

The comparison maps between the inverse images of one module along maps to a fixed scheme compose,
and isomorphisms that compose are canonical at identities.

## Main definitions and results

* `FurtherNotions.PullbackCoherence.ComparisonMapsCompose`.
* `FurtherNotions.PullbackCoherence.map_comparison_comp`.
* `FurtherNotions.PullbackCoherence.eq_pullbackId`.
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace FurtherNotions.PullbackCoherence

/-- The comparison maps between the inverse images of `M` along `p`, `q` and `r` compose.  A regular
definition, so that the proofs in it are compared before any map is unfolded. -/
def ComparisonMapsCompose {B S T U : Scheme.{u}} (M : B.Modules) {p : S ⟶ B} {q : T ⟶ B}
    {r : U ⟶ B} {φ : S ⟶ T} {ψ : T ⟶ U} {χ : S ⟶ U} (hp : φ ≫ q = p) (hq : ψ ≫ r = q)
    (hχ : φ ≫ ψ = χ) (w : χ ≫ r = p) : Prop :=
  (pullback φ).map ((pullbackComp ψ r).hom.app M ≫ (pullbackCongr hq).hom.app M) ≫
      (pullbackComp φ q).hom.app M ≫ (pullbackCongr hp).hom.app M =
    (pullbackComp φ ψ).hom.app ((pullback r).obj M) ≫
      (pullbackCongr hχ).hom.app ((pullback r).obj M) ≫
        (pullbackComp χ r).hom.app M ≫ (pullbackCongr w).hom.app M

/-- The comparison maps between the inverse images of a module along maps to one scheme compose. -/
theorem map_comparison_comp {B S T U : Scheme.{u}} (M : B.Modules) {p : S ⟶ B} {q : T ⟶ B}
    {r : U ⟶ B} {φ : S ⟶ T} {ψ : T ⟶ U} {χ : S ⟶ U} (hp : φ ≫ q = p) (hq : ψ ≫ r = q)
    (hχ : φ ≫ ψ = χ) (w : χ ≫ r = p) : ComparisonMapsCompose M hp hq hχ w := by
  subst hp hq hχ
  rw [ComparisonMapsCompose]
  have h := congr_arg (fun t => NatTrans.app t M) (pseudofunctor_associativity φ ψ r)
  simp -implicitDefEqProofs only [NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Category.id_comp, eqToHom_app] at h
  simp -implicitDefEqProofs [pullbackCongr] at h ⊢
  rw [← cancel_epi ((pullbackComp φ (ψ ≫ r)).inv.app M ≫
    (pullback φ).map ((pullbackComp ψ r).inv.app M))]
  simp -implicitDefEqProofs only [Category.assoc]
  rw [reassoc_of% h]
  simp -implicitDefEqProofs [← Functor.map_comp_assoc]

/-- An isomorphism `φ^* N ⟶ N` along an identity `φ` that composes with itself to itself is the
canonical one. -/
theorem eq_pullbackId {S : Scheme.{u}} {φ : S ⟶ S} (hφ : φ = 𝟙 S) {N : S.Modules}
    (e : (pullback φ).obj N ⟶ N) [IsIso e] (w : φ ≫ φ = φ)
    (h : (pullback φ).map e ≫ e =
      (pullbackComp φ φ).hom.app N ≫ (pullbackCongr w).hom.app N ≫ e) :
    e = (pullbackCongr hφ).hom.app N ≫ (pullbackId S).hom.app N := by
  revert hφ
  suffices ∀ w' : φ = 𝟙 S, ∀ w'' : φ = 𝟙 S,
      e = (pullbackCongr w'').hom.app N ≫ (pullbackId S).hom.app N from fun w' => this w' w'
  rintro rfl w''
  have u := congr_arg (fun t => NatTrans.app t N) (pseudofunctor_right_unitality (𝟙 S))
  simp -implicitDefEqProofs only [NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.rightUnitor_hom_app] at u
  simp -implicitDefEqProofs [pullbackCongr] at u h ⊢
  rw [← cancel_epi ((pullback (𝟙 S)).map e), h, NatTrans.naturality, ← reassoc_of% u]
  simp

/-- Maps out of inverse images that compose, with the identification of the inverse images on the
other side. -/
theorem map_comp_of_eq {X Y Z : Scheme.{u}} {φ : X ⟶ Y} {ψ : Y ⟶ Z} {χ : X ⟶ Z} (e : φ ≫ ψ = χ)
    {L : Z.Modules} {L' : Y.Modules} {L'' : X.Modules} {b : (pullback ψ).obj L ⟶ L'}
    {a : (pullback φ).obj L' ⟶ L''} {c : (pullback χ).obj L ⟶ L''}
    (h : c = (pullbackCongr e.symm).hom.app L ≫ (pullbackComp φ ψ).inv.app L ≫
      (pullback φ).map b ≫ a) :
    (pullback φ).map b ≫ a =
      (pullbackComp φ ψ).hom.app L ≫ (pullbackCongr e).hom.app L ≫ c := by
  subst e
  rw [h]
  simp -implicitDefEqProofs [pullbackCongr]

end FurtherNotions.PullbackCoherence
