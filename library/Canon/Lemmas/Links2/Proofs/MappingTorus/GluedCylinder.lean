/-
Glued cylinders and mapping tori.
-/
import Canon.Lemmas.FloerLinks.Greene.Recognition.GluedCylinder
import Canon.Topology.MappingClassGroup.SignatureCocycle

/-!
# Glued cylinders and mapping tori

The proofs consider maps `Ψ` of the solid cylinder `D² × [0, 1]` that are injective except for the
gluing of the two ends by a homeomorphism `φ` of the disc, `FloerLinks.Greene.IsGluedBy`.  These
are the maps that factor through an injective map of the official mapping torus of `φ`,
`Homeomorph.MappingTorus`.  If `Ψ` is continuous with values in a Hausdorff space, its image is a
copy of the mapping torus.

## Main results

* `Published2.Links.MappingTorus.mk_eq_mk_iff`: the points that become equal in a mapping torus.
* `Published2.Links.MappingTorus.isGluedBy_iff`: glued cylinders as injective maps.
* `Published2.Links.MappingTorus.isGluedBy_iff_exists_isClosedEmbedding`: glued cylinders as closed
  embeddings.
-/

open Function Metric Topology
open scoped unitInterval

namespace Published2.Links.MappingTorus

/-- In the mapping torus of `f` the only identifications are those of `(x, 0)` with `(f x, 1)`. -/
theorem mk_eq_mk_iff {Y : Type*} [TopologicalSpace Y] (f : Y ≃ₜ Y) {a b : Y × I} :
    (Quot.mk _ a : f.MappingTorus) = Quot.mk _ b ↔
      a = b ∨ Homeomorph.MappingTorus.Rel f a b ∨ Homeomorph.MappingTorus.Rel f b a := by
  refine ⟨fun h => ?_, ?_⟩
  · replace h := Quot.eqvGen_exact h
    induction h with
    | rel x y h => exact .inr (.inl h)
    | refl x => exact .inl rfl
    | symm x y _ ih => exact ih.elim (fun h => .inl h.symm) fun h => .inr h.symm
    | trans x y z _ _ h h' =>
      rcases h with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact h'
      · rcases h' with rfl | ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩
        · exact .inr (.inl ⟨h1, h2, h3⟩)
        · exact absurd (h2.symm.trans h4) one_ne_zero
        · exact .inl (Prod.ext (f.injective (h3.symm.trans h6)) (h1.trans h4.symm))
      · rcases h' with rfl | ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩
        · exact .inr (.inr ⟨h1, h2, h3⟩)
        · exact .inl (Prod.ext (h3.trans h6.symm) (h2.trans h5.symm))
        · exact absurd (h5.symm.trans h1) one_ne_zero
  · rintro (rfl | h | h)
    exacts [rfl, Quot.sound h, (Quot.sound h).symm]

open FloerLinks.Greene

variable {X : Type} {Ψ : closedBall (0 : ℂ) 1 × I → X}
  {φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1}

/-- A map of the solid cylinder is glued by `φ` if it has equal values exactly at the points that
are equal in the mapping torus. -/
theorem isGluedBy_iff_forall : IsGluedBy Ψ φ ↔
    ∀ a b, Ψ a = Ψ b ↔ (Quot.mk _ a : φ.MappingTorus) = Quot.mk _ b := by
  refine forall₂_congr fun a b => ?_
  rw [mk_eq_mk_iff, Homeomorph.MappingTorus.Rel, Homeomorph.MappingTorus.Rel, Set.Icc.coe_eq_zero,
    Set.Icc.coe_eq_one, Set.Icc.coe_eq_zero, Set.Icc.coe_eq_one, and_left_comm (a := a.2 = 1)]

/-- **Glued cylinders are injective maps of mapping tori.** -/
theorem isGluedBy_iff : IsGluedBy Ψ φ ↔
    ∃ g : φ.MappingTorus → X, Injective g ∧ ∀ a, g (Quot.mk _ a) = Ψ a := by
  rw [isGluedBy_iff_forall]
  refine ⟨fun h => ⟨Quot.lift Ψ fun a b hab => (h a b).2 (Quot.sound hab), ?_, fun _ => rfl⟩, ?_⟩
  · rintro ⟨a⟩ ⟨b⟩ hab
    exact (h a b).1 hab
  · rintro ⟨g, hg, hval⟩ a b
    rw [← hval, ← hval, hg.eq_iff]

/-- **Continuous glued cylinders are copies of mapping tori.**  A continuous map of the solid
cylinder to a Hausdorff space is glued by `φ` exactly if it is the projection to the mapping torus
of `φ` followed by a closed embedding. -/
theorem isGluedBy_iff_exists_isClosedEmbedding [TopologicalSpace X] [T2Space X]
    (hΨ : Continuous Ψ) : IsGluedBy Ψ φ ↔
      ∃ g : φ.MappingTorus → X, IsClosedEmbedding g ∧ ∀ a, g (Quot.mk _ a) = Ψ a := by
  rw [isGluedBy_iff]
  refine exists_congr fun g => and_congr_left fun hval => ⟨fun hg => ?_, fun hg => hg.injective⟩
  exact Continuous.isClosedEmbedding
    (isQuotientMap_quot_mk.continuous_iff.2 (hΨ.congr fun a => (hval a).symm)) hg

end Published2.Links.MappingTorus
