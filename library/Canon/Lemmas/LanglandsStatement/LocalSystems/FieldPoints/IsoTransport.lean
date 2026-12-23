import Canon.ClassicalLanglands.ConnectionFamily

/-!
# Transport of points along an identification of two inverse images

An isomorphism between the inverse images of a torsor along two maps carries a point over the
first to a point over the second.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.pointAlong`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y N T T' : Over B} {P : SchemeTorsor G Y}
  {q₂ q₁ : N ⟶ Y} (e : P.pullback q₂ ≅ P.pullback q₁) (c : T ⟶ N) (p : T ⟶ P.tot)
  (hp : p ≫ P.proj = c ≫ q₂)

/-- The point over `c ≫ q₁` carried from `p` over `c ≫ q₂`. -/
def pointAlong : T ⟶ P.tot :=
  (P.isPullback_pullbackFst q₂).lift p c hp ≫ e.hom.hom ≫ P.pullbackFst q₁

/-- It lies over the other map. -/
theorem pointAlong_proj : pointAlong e c p hp ≫ P.proj = c ≫ q₁ := by
  simp only [pointAlong, Category.assoc, pullbackFst_proj, Hom.hom_proj_assoc]
  rw [← Category.assoc, IsPullback.lift_snd]

/-- It commutes with change of the test scheme. -/
theorem comp_pointAlong (f : T' ⟶ T) :
    f ≫ pointAlong e c p hp =
      pointAlong e (f ≫ c) (f ≫ p) (by rw [Category.assoc, hp, Category.assoc]) := by
  simp only [pointAlong, ← Category.assoc f]
  congr 1
  apply (P.isPullback_pullbackFst q₂).hom_ext <;> simp

/-- It depends only on the points. -/
theorem pointAlong_congr {c' : T ⟶ N} {p' : T ⟶ P.tot} (hc : c = c') (h : p = p') :
    pointAlong e c p hp = pointAlong e c' p' (by rw [← hc, ← h, hp]) := by
  subst hc h; rfl

/-- On a section on which the identification is the identity nothing moves. -/
theorem pointAlong_section {d : Y ⟶ N} {h₂ : d ≫ q₂ = 𝟙 Y} {h₁ : d ≫ q₁ = 𝟙 Y}
    (he : P.IsIdOnSection d q₂ q₁ h₂ h₁ e) {a : T ⟶ Y} (hc : c = a ≫ d) :
    pointAlong e c p hp = p := by
  have hpa : p ≫ P.proj = a := by rw [hp, hc, Category.assoc, h₂, Category.comp_id]
  have hlift : (P.isPullback_pullbackFst q₂).lift p c hp = p ≫ P.sectionLift d q₂ h₂ := by
    apply (P.isPullback_pullbackFst q₂).hom_ext
    · simp
    · rw [IsPullback.lift_snd, Category.assoc, sectionLift_proj, ← Category.assoc, hpa, hc]
  rw [pointAlong, hlift, Category.assoc, ← Category.assoc _ e.hom.hom, he, sectionLift_fst,
    Category.comp_id]

/-- It commutes with the action. -/
theorem pointAlong_act (g : T ⟶ G) :
    pointAlong e c (lift p g ≫ P.act)
        (by rw [Category.assoc, P.act_proj, lift_fst_assoc, hp]) =
      lift (pointAlong e c p hp) g ≫ P.act := by
  have hlift : (P.isPullback_pullbackFst q₂).lift (lift p g ≫ P.act) c
      (by rw [Category.assoc, P.act_proj, lift_fst_assoc, hp]) =
      lift ((P.isPullback_pullbackFst q₂).lift p c hp) g ≫ (P.pullback q₂).act := by
    apply (P.isPullback_pullbackFst q₂).hom_ext
    · simp [act_pullbackFst, comp_lift_assoc]
    · simp [(P.pullback q₂).act_proj]
  rw [pointAlong, pointAlong, hlift, Category.assoc, ← Category.assoc _ e.hom.hom,
    e.hom.act_hom]
  simp [act_pullbackFst, comp_lift_assoc]

/-- A map of torsors commuting with identifications commutes with carrying points along them. -/
theorem pointAlong_mapOver {Y' N' : Over B} {Q : SchemeTorsor G Y'} {f : Y' ⟶ Y}
    (m : MapOver f Q P) {r₂ r₁ : N' ⟶ Y'} {e' : Q.pullback r₂ ≅ Q.pullback r₁} {g : N' ⟶ N}
    {w₂ : g ≫ q₂ = r₂ ≫ f} {w₁ : g ≫ q₁ = r₁ ≫ f} (hm : m.Commutes g w₂ w₁ e' e)
    (c' : T ⟶ N') (p' : T ⟶ Q.tot) (hp' : p' ≫ Q.proj = c' ≫ r₂) :
    pointAlong e' c' p' hp' ≫ m.hom = pointAlong e (c' ≫ g) (p' ≫ m.hom)
      (by rw [Category.assoc, m.isPullback.w, reassoc_of% hp', Category.assoc, w₂]) := by
  have hl : (Q.isPullback_pullbackFst r₂).lift p' c' hp' ≫ (m.pulledBack r₂ q₂ g w₂).hom =
      (P.isPullback_pullbackFst q₂).lift (p' ≫ m.hom) (c' ≫ g)
        (by rw [Category.assoc, m.isPullback.w, reassoc_of% hp', Category.assoc, w₂]) := by
    apply (P.isPullback_pullbackFst q₂).hom_ext
    · simp
    · simp
  simp only [pointAlong, Category.assoc, ← hl]
  rw [← MapOver.pulledBack_fst m r₁ q₁ g w₁, reassoc_of% hm]

end AlgebraicGeometry.SchemeTorsor
