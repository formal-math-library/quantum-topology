/-
Open parts of the image of a torsor.
-/
import Canon.Lemmas.FockGoncharov.ModuliStack.GeometricPoints
import Canon.Lemmas.FockGoncharov.ModuliStack.TorsorDensity
import Canon.Skein.Teichmuller.FockGoncharov.LocalSystem.Algebraic

/-!
# The image of an open part of a torsor

An isomorphism of `Spec B` with a dense open part of a quotient stack `[X/G]` stays one when an
element `d ≠ 0` of the domain `B` is made invertible.

## Main definitions and statements

* `AlgebraicGeometry.Prestack.QuotientStack.imageAway`: the image in `X` of the part `d ≠ 0`.
* `AlgebraicGeometry.Prestack.QuotientStack.exists_forall_mem_imageAway`: it is open.
* `AlgebraicGeometry.Prestack.QuotientStack.dense_imageAway`: it is dense.
-/

open CategoryTheory AlgebraicGeometry.FunctorOfPoints ComplementaryLemmas ComplementaryLemmas.GeometricSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Prestack.QuotientStack

section

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  {X : CommAlgCat.{u} k ⥤ Type u} [∀ R, MulAction (G.obj R) (X.obj R)] {B : CommAlgCat.{u} k}
  (a : QuotientStack G X B) (d : B)

/-- The image in `X` of the part of a torsor above `d ≠ 0`. -/
def imageAway : Subfunctor X where
  obj R := {x | ∃ e : a.tot.obj R, a.map.app R e = x ∧ IsUnit ((a.proj.app R e).hom d)}
  map {R S} f := by
    rintro _ ⟨e, rfl, he⟩
    refine ⟨a.tot.map f e, NatTrans.naturality_apply a.map f e, ?_⟩
    rw [NatTrans.naturality_apply]
    exact he.map f.hom

variable {a d}

theorem smul_mem_imageAway {R : CommAlgCat.{u} k} (b : G.obj R) {x : X.obj R}
    (hx : x ∈ (a.imageAway d).obj R) : b • x ∈ (a.imageAway d).obj R := by
  obtain ⟨e, rfl, he⟩ := hx
  have := a.isTorsor
  exact ⟨b • e, a.map_smul R b e, (IsTorsor.app_smul (π := a.proj) b e).symm ▸ he⟩

/-- When the map from the torsor to `X` is injective and its image is open, the image of the part
above `d ≠ 0` contains with a point over a field all points near it. -/
theorem exists_forall_mem_imageAway {A : CommAlgCat.{u} k} {ξ : X.obj A} {J : Ideal A}
    (hinj : ∀ R, Function.Injective (a.map.app R))
    (hJ : ∀ (R : CommAlgCat.{u} k) (f : A ⟶ R), X.map f ξ ∈ Set.range (a.map.app R) ↔
      J.map f.hom = ⊤) {K : CommAlgCat.{u} k} (hK : IsField K) {f : A ⟶ K}
    (hf : X.map f ξ ∈ (a.imageAway d).obj K) :
    ∃ j : A, f.hom j ≠ 0 ∧ ∀ (L : CommAlgCat.{u} k) (w : A ⟶ L), IsUnit (w.hom j) →
      X.map w ξ ∈ (a.imageAway d).obj L := by
  obtain ⟨e, he, hd⟩ := hf
  let _ := hK.toField
  obtain ⟨q, hqJ, hq⟩ : ∃ q ∈ J, f.hom q ≠ 0 := by
    by_contra! h0
    exact bot_ne_top ((Ideal.map_eq_bot_iff_le_ker f.hom).2 h0 ▸ (hJ K f).1 ⟨e, he⟩)
  obtain ⟨e₁, he₁⟩ := (hJ _ (toAway q)).2
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hqJ) (isUnit_toAway q))
  obtain ⟨N, c, hc⟩ := IsLocalization.Away.surj q ((a.proj.app _ e₁).hom d)
  have key : ∀ (L : CommAlgCat.{u} k) (w : A ⟶ L) (hw : IsUnit (w.hom q)),
      a.map.app L (a.tot.map (awayLift w hw) e₁) = X.map w ξ ∧
      (a.proj.app L (a.tot.map (awayLift w hw) e₁)).hom d * w.hom q ^ N = w.hom c := by
    intro L w hw
    constructor
    · rw [NatTrans.naturality_apply, he₁, ← comp_apply, ← X.map_comp, toAway_awayLift]
    · have h := congrArg (awayLift w hw).hom hc
      have h' : ∀ x : A, (awayLift w hw).hom (algebraMap A _ x) = w.hom x := fun x =>
        DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (toAway_awayLift w hw)) x
      rw [map_mul, map_pow, h', h'] at h
      rw [NatTrans.naturality_apply]
      exact h
  refine ⟨q * c, ?_, fun L w hw => ?_⟩
  · obtain ⟨h1, h2⟩ := key K f hq.isUnit
    rw [hinj K (h1.trans he.symm)] at h2
    rw [map_mul, ← h2]
    exact mul_ne_zero hq (mul_ne_zero hd.ne_zero (pow_ne_zero N hq))
  · rw [map_mul, IsUnit.mul_iff] at hw
    obtain ⟨h1, h2⟩ := key L w hw.1
    exact ⟨_, h1, isUnit_of_mul_isUnit_left (h2 ▸ hw.2)⟩

end

/-- When the image of a torsor over a domain is dense, so is that of its part above `d ≠ 0`. -/
theorem dense_imageAway {k : Type u} [Field k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    {X : CommAlgCat.{u} k ⥤ Type u} [∀ R, MulAction (G.obj R) (X.obj R)] {B : CommAlgCat.{u} k}
    [IsDomain B] {a : QuotientStack G X B} (h : Dense (geometricSet (Subfunctor.range a.map)))
    {d : B} (hd : d ≠ 0) : Dense (geometricSet (a.imageAway d)) := by
  rw [dense_geometricSet_iff] at h ⊢
  intro U hU hq
  obtain ⟨q, hqU, e, he⟩ := h U hU hq
  obtain ⟨L, hL, e', he', hd'⟩ := a.exists_proj_ne_zero hU hd q.1.2 (he ▸ hqU)
  let _ := hL.toField
  exact ⟨⟨⟨L, hL⟩, _⟩, he', e', rfl, isUnit_iff_ne_zero.2 hd'⟩

end AlgebraicGeometry.Prestack.QuotientStack
