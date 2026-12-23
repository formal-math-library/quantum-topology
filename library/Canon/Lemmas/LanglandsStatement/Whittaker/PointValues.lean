import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Functions
import Canon.Lemmas.LanglandsStatement.Whittaker.CharacterLifts

/-!
# Values of functions on a torsor at points

A function on a torsor of an affine group scheme over an open has a value at every point over it
with values in an algebra. A function `f` with `ξ (g) f (p g) + a (g) = f (p)` satisfies this at
points.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.valueAt`: the values.

## Main results

* `AlgebraicGeometry.SchemeTorsor.IsCrossed.valueAt_act`: values at translated points.
-/

noncomputable section

universe u

open CategoryTheory Limits CartesianMonoidalCategory
open ClassicalLanglands BunUnipotent.Cospan

namespace ClassicalLanglands.BunG

open AlgebraicGeometry

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] {Z Z' : Scheme.{u}}
  {z : Z ⟶ Spec (.of k)} {z' : Z' ⟶ Spec (.of k)} {g g' : Spec (.of A) ⟶ Z}
  {hg : g ≫ z = Spec.map (CommRingCat.ofHom (algebraMap k A))} {W : Z.Opens}
  {e : ⊤ ≤ g ⁻¹ᵁ W}

/-- Pullbacks along equal maps are equal. -/
theorem specPullback_congr {hg' : g' ≫ z = Spec.map (CommRingCat.ofHom (algebraMap k A))}
    {e' : ⊤ ≤ g' ⁻¹ᵁ W} (h : g = g') (x : overSections z W) :
    specPullback g hg e x = specPullback g' hg' e' x := by
  subst h
  rfl

end ClassicalLanglands.BunG

namespace AlgebraicGeometry.SchemeTorsor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y : Over (Spec (CommRingCat.of k))} {E : SchemeTorsor
    ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
  {R S : CommAlgCat.{u} k} {U V : Y.left.Opens}

/-- The value of a function on a torsor at a point with values in an algebra. -/
def valueAt (x : affineBase R ⟶ E.tot) (hx : ⊤ ≤ (x ≫ E.proj).left ⁻¹ᵁ U) :
    totalSections Y.hom E.proj.left U →ₐ[k] R :=
  BunG.specPullback (z := E.proj.left ≫ Y.hom) x.left (by rw [Over.w E.proj]; exact Over.w x) hx

variable {x : affineBase R ⟶ E.tot} {hx : ⊤ ≤ (x ≫ E.proj).left ⁻¹ᵁ U}

/-- Values at equal points. -/
theorem valueAt_congr {x' : affineBase R ⟶ E.tot} (h : x = x')
    (hx' : ⊤ ≤ (x' ≫ E.proj).left ⁻¹ᵁ U) (f : totalSections Y.hom E.proj.left U) :
    valueAt x hx f = valueAt x' hx' f := by
  subst h
  rfl

/-- Values restrict. -/
theorem valueAt_totalRes (h : V ≤ U) (hx' : ⊤ ≤ (x ≫ E.proj).left ⁻¹ᵁ V)
    (f : totalSections Y.hom E.proj.left U) :
    valueAt x hx' (totalRes Y.hom E.proj.left h f) = valueAt x hx f :=
  (BunG.specPullback_overMap f).trans (BunG.specPullback_congr (Category.comp_id _) f)

/-- Values are natural in the point. -/
theorem valueAt_comp (φ : R ⟶ S) (hx' : ⊤ ≤ ((affineMap φ ≫ x) ≫ E.proj).left ⁻¹ᵁ U)
    (f : totalSections Y.hom E.proj.left U) :
    valueAt (affineMap φ ≫ x) hx' f = φ (valueAt x hx f) :=
  BunG.specPullback_comp φ.hom rfl f

/-- **Crossed functions at translated points.** -/
theorem IsCrossed.valueAt_act {ξ a : H} {f : totalSections Y.hom E.proj.left U}
    (hf : E.IsCrossed ξ a U f) (β : H →ₐ[k] R)
    (hx' : ⊤ ≤ ((lift x (algHomEquivSpec β) ≫ E.act) ≫ E.proj).left ⁻¹ᵁ U) :
    valueAt (lift x (algHomEquivSpec β) ≫ E.act) hx' f * β ξ + β a = valueAt x hx f := by
  let D : affineBase R ⟶ E.groupProdOver :=
    Over.homMk (pullback.lift x.left (algHomEquivSpec β).left (by
      rw [Over.w E.proj, Over.w x]; exact (Over.w (algHomEquivSpec β)).symm)) (by
      change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ E.proj.left ≫ Y.hom = _
      refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
      rw [Over.w E.proj]
      exact Over.w x)
  have h₁ : D ≫ E.groupProdFst = x := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have h₂ : D ≫ E.groupProdSnd = algHomEquivSpec β :=
    Over.OverMorphism.ext (pullback.lift_snd _ _ _)
  have h₃ : D ≫ E.groupProdAct = lift x (algHomEquivSpec β) ≫ E.act := by
    rw [E.groupProdAct_eq, comp_lift_assoc, h₁, h₂]
  have hD : ⊤ ≤ D.left ⁻¹ᵁ (E.groupProdFst.left ⁻¹ᵁ (E.proj.left ⁻¹ᵁ U)) := by
    rw [← h₁] at hx
    exact hx
  let T := BunG.specPullback (z := E.groupProdOver.hom) D.left (Over.w D) hD
  have hsnd : D.left ≫ pullback.snd (E.proj.left ≫ Y.hom)
      (Spec.map (CommRingCat.ofHom (algebraMap k H))) =
        Spec.map (CommRingCat.ofHom β.toRingHom) := pullback.lift_snd _ _ _
  have hG (b : H) : T (groupMap Y.hom E.proj.left U b) = β b :=
    (BunG.specPullback_overMap (hh := pullback.condition.symm) (toSpecSections H b)).trans
      (BunG.specPullback_toSpecSections β hsnd b)
  have hP := congrArg T hf
  refine Eq.trans ?_ (hP.trans ((BunG.specPullback_overMap f).trans
    (BunG.specPullback_congr (congrArg CommaMorphism.left h₁) f)))
  refine Eq.symm (((map_add T _ _).trans (congrArg (· + _) (map_mul T _ _))).trans ?_)
  refine congrArg₂ (· + ·) (congrArg₂ (· * ·) ?_ (hG ξ)) (hG a)
  exact (BunG.specPullback_overMap f).trans
    (BunG.specPullback_congr (congrArg CommaMorphism.left h₃) f)

end AlgebraicGeometry.SchemeTorsor
