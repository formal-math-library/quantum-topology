/-
Absorbing a cylinder glued to a collar is a collaring diffeomorphism.
-/
import Canon.Lemmas.Links2.Proofs.Manifold.CollarGluing
import Canon.Other.Proofs.Lemmas.Manifold.Cylinder.Shrink
import Canon.Published2.CollarGluing.Collaring

/-!
# Absorbing a cylinder

The proofs absorb a cylinder `Y × [0, 1]`, glued along its bottom to a collar of a manifold `W`,
within any height `δ` of the collar, by a diffeomorphism from `W` to the glued manifold.  The
inverse is an official collaring diffeomorphism: it is the identity off the collar and keeps the
fibres of the bicollar made of the collar and the cylinder.

## Main results

* `Published2.Links.CollarGluing.collaring`: the collaring diffeomorphism.
* `Published2.Links.CollarGluing.collaring_absorbInl`: it is the inverse of the absorption.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.CollarGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  [IsManifold J ∞ Y]
  {W : Type*} [TopologicalSpace W] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ W]
  (G : Canon.Manifold.CollarGluing J Y W (Y × Icc (0 : ℝ) 1))

/-- The fibre over a point of the bicollar made of the collar and the cylinder. -/
def bicollarFibre (y : Y) : Set G.Space :=
  range (fun t => G.inl (G.collar₁ (y, t))) ∪ range fun s => G.inr (y, s)

variable {G} (hG : G.collar₂ = Canon.Manifold.cylinderCollarBot Y)
include hG

/-- A point of `W` lies in a fibre of the bicollar only if it lies in this fibre of the collar. -/
theorem exists_collar_eq {w : W} {y : Y} (h : G.inl w ∈ bicollarFibre G y) :
    ∃ t, G.collar₁ (y, t) = w := by
  rcases h with ⟨t, ht⟩ | ⟨s, hs⟩
  · exact ⟨t, G.inl_injective ht⟩
  · obtain ⟨z, rfl, h⟩ := G.inl_eq_inr_iff.1 hs.symm
    rw [hG] at h
    obtain rfl : y = z := congrArg Prod.fst h
    exact ⟨0, rfl⟩

/-- Different fibres of the bicollar are disjoint. -/
theorem eq_of_mem_bicollarFibre {p : G.Space} {y z : Y} (h : p ∈ bicollarFibre G y)
    (h' : p ∈ bicollarFibre G z) : y = z := by
  have key : ∀ {y z : Y} {t}, G.inl (G.collar₁ (y, t)) ∈ bicollarFibre G z → y = z := fun h => by
    obtain ⟨t', ht⟩ := exists_collar_eq hG h
    exact (congrArg Prod.fst (G.injective₁ ht)).symm
  rcases h with ⟨t, rfl⟩ | ⟨s, rfl⟩
  · exact key h'
  · rcases h' with ⟨t, ht⟩ | ⟨s', hs⟩
    · exact (key (t := t) (.inr ⟨s, ht.symm⟩)).symm
    · exact (congrArg Prod.fst (G.inr_injective hs)).symm

variable [CompactSpace Y] [T2Space W] {δ : ℝ} (hδ : 0 < δ)

/-- The absorption keeps the points off the short piece of the collar. -/
theorem absorbInl_of_notMem {w : W} (hw : w ∉ range (G.shrink₁ hδ).collar₁) :
    G.absorbInl hG hδ w = G.inl w := by
  have h : Canon.Manifold.absorbMap (G.shrink₁ hδ).collar₁ (G.shrink₁ hδ).inl (G.shrink₁ hδ).seam
      (G.shrink₁ hδ).inr w = (G.shrink₁ hδ).inl w := Function.extend_apply' _ _ _ hw
  exact congrArg (G.shrink₁Diffeomorph hδ) h

/-- The absorption maps the fibres of the collar to the fibres of the bicollar. -/
theorem absorbInl_collar_mem (y : Y) (t : EuclideanHalfSpace 1) :
    G.absorbInl hG hδ (G.collar₁ (y, t)) ∈ bicollarFibre G y := by
  by_cases h : ∃ p, (G.shrink₁ hδ).collar₁ p = G.collar₁ (y, t)
  · obtain ⟨⟨z, s⟩, hs⟩ := h
    obtain ⟨rfl, -⟩ := Prod.ext_iff.1 (G.injective₁ hs)
    have hmap : G.absorbInl hG hδ ((G.shrink₁ hδ).collar₁ (z, s)) = G.shrink₁Diffeomorph hδ
        (Canon.Manifold.absorbCollar (G.shrink₁ hδ).seam (G.shrink₁ hδ).inr (z, s)) :=
      congrArg (G.shrink₁Diffeomorph hδ)
        (((G.shrink₁ hδ).isCylinderGluing_inl hG).absorbMap_collar (z, s))
    rw [← hs, hmap, Canon.Manifold.absorbCollar]
    split_ifs
    · rcases le_total (Canon.Manifold.absorbCoord (Canon.Manifold.halfLineCoord s)) 0 with h | h
      · rw [(G.shrink₁ hδ).seam_of_nonpos h]
        exact .inl ⟨_, rfl⟩
      · rw [(G.shrink₁ hδ).seam_of_nonneg h]
        change G.inr (G.collar₂ _) ∈ _
        rw [hG]
        exact .inr ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
  · exact .inl ⟨t, (absorbInl_of_notMem hG hδ h).symm⟩

/-- **Absorbing a cylinder is a collaring diffeomorphism**: for every manifold `W` with a collar of
a compact manifold `Y`, every cylinder glued to it along its bottom, and every height `δ`, the
inverse of the absorption within `δ` is an official collaring diffeomorphism. -/
def collaring : Published2.CollarGluing.Collaring (equiv G) where
  cylinder := Diffeomorph.prodComm (𝓡∂ 1) J (Icc (0 : ℝ) 1) Y ∞
  exists_right_eq t y := ⟨(Canon.Manifold.cylinderCollarBot Y (y, t)).2, by
    change G.collar₂ (y, t) = _
    rw [hG]
    rfl, by
    rintro rfl
    exact congrArg Prod.snd (Canon.Manifold.cylinderCollarBot_zero y)⟩
  toDiffeomorph := ((G.absorbInl hG hδ).trans (diffeomorph G)).symm
  apply_inl w hw := by
    refine (Equiv.symm_apply_eq _).2 (congrArg (diffeomorph G) (absorbInl_of_notMem hG hδ ?_)).symm
    rintro ⟨⟨y, t⟩, rfl⟩
    exact hw ⟨(_, y), rfl⟩
  mapsTo_fibre y := by
    have key : ∀ p ∈ bicollarFibre G y, ∃ t, G.collar₁ (y, t) = (G.absorbInl hG hδ).symm p := by
      intro p hp
      obtain ⟨w, rfl⟩ : ∃ w, G.absorbInl hG hδ w = p := (G.absorbInl hG hδ).surjective p
      rw [Diffeomorph.symm_apply_apply]
      by_cases hw : w ∈ range (G.shrink₁ hδ).collar₁
      · obtain ⟨⟨z, t⟩, rfl⟩ := hw
        exact ⟨_, congrArg (fun y => G.collar₁ (y, _))
          (eq_of_mem_bicollarFibre hG hp (absorbInl_collar_mem hG hδ z _))⟩
      · rw [absorbInl_of_notMem hG hδ hw] at hp
        exact exists_collar_eq hG hp
    rintro _ (⟨t, rfl⟩ | ⟨s, rfl⟩)
    · exact key _ (.inl ⟨t, rfl⟩)
    · exact key _ (.inr ⟨s, rfl⟩)

/-- The collaring diffeomorphism is the inverse of the absorption. -/
theorem collaring_absorbInl (w : W) :
    (collaring hG hδ).toDiffeomorph (diffeomorph G (G.absorbInl hG hδ w)) = w :=
  ((G.absorbInl hG hδ).trans (diffeomorph G)).symm_apply_apply w

end Published2.Links.CollarGluing
