/-
Lemmas only: complexes of free modules over another ring and their homology.
-/
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.FreeComplex
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom

/-!
# Extension of the ring of a free complex

Maps between two complexes that are inverse up to homotopy stay so after an extension of the ring.
So two complexes of free modules of finite rank over a principal ideal domain that have isomorphic
homology have isomorphic homology with coefficients in every algebra.

## Main definitions

* `FurtherNotions.SignedKnotFloer.Extension`: a complex over an algebra that comes from one below.

## Main results

* `FurtherNotions.SignedKnotFloer.Equivalence.extend`: maps inverse up to homotopy over the algebra.
-/

open Function Grid

noncomputable section

namespace FurtherNotions.SignedKnotFloer

variable {ι k R V V' W W' : Type*} [AddCommGroup ι] [CommRing k] [CommRing R] [Algebra k R]
  [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
  [AddCommGroup W] [Module k W] [Module R W] [IsScalarTower k R W]
  [AddCommGroup W'] [Module k W'] [Module R W'] [IsScalarTower k R W']

/-- The pieces `B` with the endomorphism `δ` are the complex of the pieces `A` with the endomorphism
`d`, with coefficients extended to `R`. -/
structure Extension (d : V →ₗ[k] V) (A : ι → Submodule k V) (δ : W →ₗ[R] W)
    (B : ι → Submodule R W) (e : ι) where
  isComplex : IsComplex δ B e
  toMap : ∀ m, A m →ₗ[k] B m
  isBaseChange : ∀ m, IsBaseChange R (toMap m)
  comm : ∀ m m', m = m' + e → ∀ (v : A m) (u : A m'), (u : V) = d v →
    (toMap m' u : W) = δ (toMap m v)

variable {d : V →ₗ[k] V} {A : ι → Submodule k V} {d' : V' →ₗ[k] V'} {A' : ι → Submodule k V'}
  {δ : W →ₗ[R] W} {B : ι → Submodule R W} {δ' : W' →ₗ[R] W'} {B' : ι → Submodule R W'} {e : ι}

namespace Extension

variable (ε : Extension d A δ B e) (ε' : Extension d' A' δ' B' e)

/-- A map of one piece over the algebra. -/
def map {m n : ι} (f : A m →ₗ[k] A' n) : B m →ₗ[R] B' n :=
  (ε.isBaseChange m).linearMapLeftRightHom (ε'.toMap n) f

theorem map_apply {m n : ι} (f : A m →ₗ[k] A' n) (v : A m) :
    ε.map ε' f (ε.toMap m v) = ε'.toMap n (f v) :=
  IsBaseChange.linearMapLeftRightHom_comp_apply _ _ f v

/-- The endomorphism as a map from one piece to the next. -/
def differential {m m' : ι} (hm : m = m' + e) : B m →ₗ[R] B m' :=
  LinearMap.codRestrict _ (δ ∘ₗ (B m).subtype) fun v => ε.isComplex.map_mem m m' hm v v.2

end Extension

/-- A relation between maps of the pieces holds over the algebra when it holds below. -/
theorem Extension.comm_of (hd : IsComplex d A e) (ε : Extension d A δ B e)
    (ε' : Extension d' A' δ' B' e) (f : ∀ m, A m →ₗ[k] A' m)
    (hf : ∀ m m', m = m' + e → ∀ (v : A m) (u : A m'), (u : V) = d v →
      (f m' u : V') = d' (f m v)) (m m' : ι) (hm : m = m' + e) (v : B m) (u : B m')
    (hu : (u : W) = δ v) : (ε.map ε' (f m') u : W') = δ' (ε.map ε' (f m) v) := by
  have h : ε.map ε' (f m') ∘ₗ ε.differential hm = ε'.differential hm ∘ₗ ε.map ε' (f m) :=
    (ε.isBaseChange m).algHom_ext _ _ fun w => Subtype.ext <| by
      have hw : ε.differential hm (ε.toMap m w) =
          ε.toMap m' ⟨d w, hd.map_mem m m' hm w w.2⟩ :=
        Subtype.ext (ε.comm m m' hm w ⟨d w, _⟩ rfl).symm
      change (ε.map ε' (f m') (ε.differential hm (ε.toMap m w)) : W') =
        δ' (ε.map ε' (f m) (ε.toMap m w))
      rw [hw, ε.map_apply, ε.map_apply]
      exact ε'.comm m m' hm _ _ (hf m m' hm w _ rfl)
  have hv := congrArg Subtype.val (LinearMap.congr_fun h v)
  rw [show u = ε.differential hm v from Subtype.ext hu]
  exact hv

/-- A homotopy over the algebra. -/
theorem Extension.sub_eq_of (hd : IsComplex d A e) (ε : Extension d A δ B e)
    (ε' : Extension d' A' δ' B' e) (f : ∀ m, A m →ₗ[k] A' m) (g : ∀ m, A' m →ₗ[k] A m)
    (h : ∀ m, A m →ₗ[k] A (m + e))
    (hf : ∀ m m', m = m' + e → ∀ (v : A m) (u : A m'), (u : V) = d v →
      (v : V) - g m (f m v) = d (h m v) + h m' u) (m m' : ι) (hm : m = m' + e) (v : B m) (u : B m')
    (hu : (u : W) = δ v) : (v : W) - ε'.map ε (g m) (ε.map ε' (f m) v) =
      δ (ε.map ε (h m) v) + ε.map ε (h m') u := by
  subst hm
  have key : LinearMap.id - ε'.map ε (g (m' + e)) ∘ₗ ε.map ε' (f (m' + e)) =
      ε.differential rfl ∘ₗ ε.map ε (h (m' + e)) + ε.map ε (h m') ∘ₗ ε.differential rfl :=
    (ε.isBaseChange (m' + e)).algHom_ext _ _ fun w => Subtype.ext <| by
      have hw : ε.differential rfl (ε.toMap (m' + e) w) =
          ε.toMap m' ⟨d w, hd.map_mem _ m' rfl w w.2⟩ :=
        Subtype.ext (ε.comm _ m' rfl w ⟨d w, _⟩ rfl).symm
      change (ε.toMap _ w - ε'.map ε (g _) (ε.map ε' (f _) (ε.toMap _ w)) : W) =
        δ (ε.map ε (h _) (ε.toMap _ w)) + ε.map ε (h m') (ε.differential rfl (ε.toMap _ w))
      rw [hw, ε.map_apply, ε'.map_apply, ε.map_apply, ε.map_apply]
      have h₁ := hf _ m' rfl w ⟨d w, hd.map_mem _ m' rfl w w.2⟩ rfl
      have h₂ : w - g _ (f _ w) = ⟨d (h _ w), hd.map_mem _ _ rfl _ (h _ w).2⟩ +
          h m' ⟨d w, hd.map_mem _ m' rfl w w.2⟩ := Subtype.ext h₁
      have h₃ := congrArg (fun x => (ε.toMap _ x : W)) h₂
      simp only [map_sub, map_add, Submodule.coe_sub, Submodule.coe_add] at h₃
      rw [h₃, ε.comm _ _ rfl (h _ w) ⟨d (h _ w), _⟩ rfl]
  have hv := congrArg Subtype.val (LinearMap.congr_fun key v)
  rw [show u = ε.differential rfl v from Subtype.ext hu]
  exact hv

/-- **Maps that are inverse up to homotopy** stay so with coefficients in an algebra. -/
def Equivalence.extend (E : Equivalence d A d' A' e) (hd : IsComplex d A e)
    (hd' : IsComplex d' A' e) (ε : Extension d A δ B e) (ε' : Extension d' A' δ' B' e) :
    Equivalence δ B δ' B' e where
  toMap m := ε.map ε' (E.toMap m)
  invMap m := ε'.map ε (E.invMap m)
  htpy m := ε.map ε (E.htpy m)
  htpy' m := ε'.map ε' (E.htpy' m)
  comm := ε.comm_of hd ε' E.toMap E.comm
  comm' := ε'.comm_of hd' ε E.invMap E.comm'
  sub_eq := ε.sub_eq_of hd ε' E.toMap E.invMap E.htpy E.sub_eq
  sub_eq' := ε'.sub_eq_of hd' ε E.invMap E.toMap E.htpy' E.sub_eq'

end FurtherNotions.SignedKnotFloer

end
