/-
The spheres with two and with three incoming circles as surfaces.
-/
import Canon.AlgebraicGeometry.Hamiltonian.FieldTheory
import Canon.Lemmas.Bordism.Genus
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Assembly.Bordism

/-!
# The spheres with two and with three incoming circles

The bordisms that define the values on the tube with two incoming circles and on the pair of pants
with three incoming circles are connected of genus zero.

## Main results

* `BordismB.exists_rep_twoIncoming`, `BordismB.exists_rep_threeIncoming`: representatives with one
  component of genus zero.
-/

noncomputable section

open scoped Classical Manifold ContDiff
open CategoryTheory BordismB

namespace BordismB

variable {M N L : ClosedOrientedManifold 1} {W₁ : BordismB M N} {W₂ : BordismB N L}
  {X : BordismB M L} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- A gluing of pieces without handles to a connected one, every component of the first piece
meeting the middle circles, is connected, and its genus is the number of middle circles less the
number of components of the first piece. -/
theorem IsGluing.exists_unique_genus (h : IsGluing W₁ W₂ X j₁ j₂)
    [Unique (ConnectedComponents W₂.carrier)] (hout : Function.Surjective W₁.compOut)
    (hg₁ : ∀ c, genus W₁ c = 0) (hg₂ : ∀ c, genus W₂ c = 0) :
    ∃ hX : Unique (ConnectedComponents X.carrier), genus X hX.default +
      Fintype.card (ConnectedComponents W₁.carrier) =
        Fintype.card (ConnectedComponents N.carrier) := by
  have hall : ∀ v, h.compMap v = h.compMap (Sum.inr default) := by
    rintro (a | b)
    · obtain ⟨e, rfl⟩ := hout a
      rw [h.compMap_edge, Subsingleton.elim (W₂.compIn e) default]
    · rw [Subsingleton.elim b default]
  have heq : ∀ c, c = h.compMap (Sum.inr default) := fun c ↦ by
    obtain ⟨v, rfl⟩ := h.compMap_surjective c
    exact hall v
  refine ⟨⟨⟨h.compMap (Sum.inr default)⟩, heq⟩, ?_⟩
  have key := genus_glue h (hasGenus _) (hasGenus _) (h.compMap (Sum.inr default))
  have h1 : Fintype.card {v // h.compMap v = h.compMap (Sum.inr default)} =
      Fintype.card (ConnectedComponents W₁.carrier) + 1 := by
    rw [Fintype.card_congr (_root_.Equiv.subtypeUnivEquiv hall), Fintype.card_sum]
    simp
  have h2 : Fintype.card {e : ConnectedComponents N.carrier //
      h.compMap (Sum.inl (W₁.compOut e)) = h.compMap (Sum.inr default)} =
        Fintype.card (ConnectedComponents N.carrier) :=
    Fintype.card_congr (_root_.Equiv.subtypeUnivEquiv fun e ↦ hall _)
  have h3 : ∑ v with h.compMap v = h.compMap (Sum.inr default),
      Sum.elim (genus W₁) (genus W₂) v = 0 :=
    Finset.sum_eq_zero fun v _ ↦ by rcases v with v | v <;> simp [hg₁, hg₂]
  simp only [← Nat.card_eq_fintype_card] at h1 h2 key ⊢
  rw [h1, h2, h3] at key
  change genus X (h.compMap (Sum.inr default)) + _ = _
  omega

/-- The circle has one component. -/
theorem card_components_circle :
    Fintype.card (ConnectedComponents circle.carrier) = 1 :=
  (Fintype.card_congr circleComponent.symm).trans Fintype.card_unit

/-- The tube with two incoming circles has a connected representative of genus zero. -/
theorem exists_rep_twoIncoming :
    ∃ (V : BordismB (circle.sum circle) (ClosedOrientedManifold.empty 1))
      (hV : Unique (ConnectedComponents V.carrier)),
      Hom.mk V = twoIncoming ∧ genus V hV.default = 0 := by
  have := connectedSpace_pants
  let _ : Unique (ConnectedComponents pants.carrier) := Classical.choice (nonempty_unique _)
  have := connectedSpace_cap
  let _ : Unique (ConnectedComponents cap.carrier) := Classical.choice (nonempty_unique _)
  obtain ⟨X, i₁, i₂, h⟩ := exists_isGluing pants cap
  obtain ⟨hX, hgX⟩ := h.exists_unique_genus
    (fun c ↦ ⟨circleComponent (), Subsingleton.elim _ _⟩) genus_pants fun c ↦ by
      rw [← genus_disc c]
      exact genus_reverse disc c
  rw [Fintype.card_unique, card_components_circle] at hgX
  exact ⟨X, hX, (Hom.mk_comp_mk_eq_of_isGluing h).symm, by omega⟩

/-- The sphere with three incoming circles has a connected representative of genus zero. -/
theorem exists_rep_threeIncoming :
    ∃ (V : BordismB ((circle.sum circle).sum circle) (ClosedOrientedManifold.empty 1))
      (hV : Unique (ConnectedComponents V.carrier)),
      Hom.mk V = threeIncoming ∧ genus V hV.default = 0 := by
  have := connectedSpace_pants
  let _ : Unique (ConnectedComponents pants.carrier) := Classical.choice (nonempty_unique _)
  have := connectedSpace_cap
  let _ : Unique (ConnectedComponents cap.carrier) := Classical.choice (nonempty_unique _)
  -- the pair of pants beside a cylinder
  let V₁ := pants.sum (cylinder circle)
  have hcyl := bijective_compIn_ofDiffeo (Diffeomorph.refl (𝓡 1) circle.carrier ∞)
    (Manifold.Orientation.Preserves.id _)
  have hcard : Fintype.card (ConnectedComponents V₁.carrier) = 2 := by
    rw [← Fintype.card_congr (sumCompEquiv pants (cylinder circle)), Fintype.card_sum,
      Fintype.card_unique,
      ← Fintype.card_congr (_root_.Equiv.ofBijective
        (compIn (cylinder circle)) hcyl), card_components_circle]
  have hg : ∀ c, genus V₁ c = 0 := fun c ↦ by
    obtain ⟨c | c, rfl⟩ := (sumCompEquiv pants (cylinder circle)).surjective c <;>
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    · exact (genus_sum_inl pants (cylinder circle) x).trans (genus_pants _)
    · exact (genus_sum_inr pants (cylinder circle) x).trans
        (genus_ofDiffeo (Diffeomorph.refl (𝓡 1) circle.carrier ∞)
          (Manifold.Orientation.Preserves.id _) _)
  have hout : Function.Surjective V₁.compOut := fun c ↦ by
    obtain ⟨c | c, rfl⟩ := (sumCompEquiv pants (cylinder circle)).surjective c
    · refine ⟨componentsInl circle circle (circleComponent ()), ?_⟩
      rw [Subsingleton.elim c (pants.compOut (circleComponent ()))]
      rfl
    · obtain ⟨a, rfl⟩ := hcyl.surjective c
      refine ⟨componentsInr circle circle a, ?_⟩
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
      exact congrArg ((ConnectedComponents.equivSum _ _).symm ∘ Sum.inr)
        (compOut_ofDiffeo (Diffeomorph.refl (𝓡 1) circle.carrier ∞)
          (Manifold.Orientation.Preserves.id _) x)
  -- the second pair of pants
  obtain ⟨X₁, j₁, j₂, h₁⟩ := exists_isGluing V₁ pants
  obtain ⟨hX₁, hgX₁⟩ := h₁.exists_unique_genus hout hg genus_pants
  have hN : Fintype.card (ConnectedComponents (circle.sum circle).carrier) = 2 := by
    let e : ConnectedComponents (circle.sum circle).carrier ≃ Unit ⊕ Unit :=
      (ConnectedComponents.equivSum circle.carrier circle.carrier).trans
        (circleComponent.symm.sumCongr circleComponent.symm)
    exact (Fintype.card_congr e).trans rfl
  rw [hcard, hN] at hgX₁
  -- the disc out of the circle
  obtain ⟨X, i₁, i₂, h₂⟩ := exists_isGluing X₁ cap
  have hgc : ∀ c, genus cap c = 0 := fun c ↦ by
    rw [← genus_disc c]
    exact genus_reverse disc c
  have hg₁ : ∀ c, genus X₁ c = 0 := fun c ↦ by
    rw [Subsingleton.elim c hX₁.default]
    omega
  have hout₁ : Function.Surjective X₁.compOut := fun c ↦
    ⟨circleComponent (), Subsingleton.elim _ _⟩
  obtain ⟨hX, hgX⟩ := h₂.exists_unique_genus hout₁ hg₁ hgc
  rw [Fintype.card_unique, card_components_circle] at hgX
  refine ⟨X, hX, ?_, by omega⟩
  rw [← Hom.mk_comp_mk_eq_of_isGluing h₂, ← Hom.mk_comp_mk_eq_of_isGluing h₁]
  rfl

end BordismB

end
