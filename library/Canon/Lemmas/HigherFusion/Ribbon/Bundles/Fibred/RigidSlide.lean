import Canon.Lemmas.HigherCat.SlidingArrows
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Fibred.Rigid
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Fibred.Slide
import Canon.Lemmas.HigherFusion.Ribbon.Strata.OperationMaps

/-!
# Rigid isomorphisms of bundles with given fibres slide to identities

The isomorphisms of constructible bundles with given fibres that are the identity over the vertices
slide to identities.  So the classifying space of their simplicial groupoid is weakly equivalent to
the simplicial set of the bundles.

## Main results

* `HigherFusion.FibredBundle.isWeakEquivalence_rigidObjects`
-/

open CategoryTheory Set

noncomputable section

namespace HigherFusion.FibredBundle

open ConstructibleBundle (Hom pullFunctor)
open ParameterSpace (simplex IsSmooth)
open Region (Progress toVertex)

variable {P Q : ParameterSpace} {n : ℕ} {D : Fin (n + 1) → WalledFibre}

section Slide

variable {b b' : Family D P} {e : b.toConstructible ≅ b'.toConstructible} (he : IsRigid e.hom)
  (κ : Progress P)

include he

/-- The slide of a rigid isomorphism is rigid. -/
theorem IsRigid.slideIso : IsRigid (slideIso e κ).hom := fun j x hx hx' => by
  have e' : (x.1, toVertex κ.time x.2) = x := Prod.ext rfl (Prod.ext rfl (funext fun k => by
    have hk : x.2.2 k = 1 := congrFun hx' k
    simp [toVertex, hk]))
  have h := slideIso_of_mem e κ hx
  rw [e'] at h
  have h' := he j x hx hx'
  exact ⟨h.1.trans h'.1, fun t => (h.2 t).trans (h'.2 t)⟩

/-- The slide `1` of a rigid isomorphism is the identity. -/
theorem IsRigid.slide_of_eq_one (h : ∀ s, κ.time s = 1) :
    (⟨slide e κ, FibredBundle.slideIso e κ⟩ :
      Σ y : Family D P, b.toConstructible ≅ y.toConstructible) = ⟨b, .refl _⟩ :=
  FibredBundle.sigma_eq fun j x hx => by
    have h₁ := slideIso_of_mem e κ hx
    have h₂ := he j _ (b.toVertex_mem κ hx) (funext fun k =>
      (by simp [toVertex, h] : _ = (1 : ℝ)))
    have h₃ := Hom.eq_id_iff.1 (Eq.refl (𝟙 b.toConstructible)) j x ⟨(b.mem_cubeSpace hx).1, hx⟩
    exact ⟨h₁.1.trans (h₂.1.trans h₃.1.symm),
      fun t => (h₁.2 t).trans ((h₂.2 t).trans (h₃.2 t).symm)⟩

end Slide

namespace Rigid

/-- Isomorphisms from a bundle are equal, with their targets, if they are so without the conditions
on the link maps and on the vertices. -/
theorem sigma_eq {b c c' : Rigid D P} {e : b ⟶ c} {e' : b ⟶ c'}
    (h : (⟨c.1, e.1⟩ : Σ y : Family D P, b.1.toConstructible ≅ y.toConstructible) = ⟨c'.1, e'.1⟩) :
    (⟨c, e⟩ : Σ y, b ⟶ y) = ⟨c', e'⟩ := by
  obtain ⟨c, hc⟩ := c
  obtain ⟨c', hc'⟩ := c'
  obtain ⟨e, he⟩ := e
  obtain ⟨e', he'⟩ := e'
  cases h
  rfl

variable [FiniteDimensional ℝ P.Vec]

/-- The slide of a rigid isomorphism. -/
def slide {b c : Rigid D P} (κ : Progress P) (e : b ⟶ c) : Σ y : Rigid D P, b ⟶ y :=
  ⟨⟨FibredBundle.slide e.1 κ, .of_iso (slideIso e.1 κ) b.2⟩, ⟨slideIso e.1 κ, e.2.slideIso κ⟩⟩

/-- Slides pull back along smooth maps of the parameters. -/
theorem slide_pull [FiniteDimensional ℝ Q.Vec] {b c : Rigid D Q} (κ : Progress Q) (e : b ⟶ c)
    (g : P.Point → Q.Point) (hg : IsSmooth g) : slide (κ.pull g hg) ((Rigid.pull g hg).map e) =
      ⟨(Rigid.pull g hg).obj (slide κ e).1, (Rigid.pull g hg).map (slide κ e).2⟩ :=
  sigma_eq (FibredBundle.sigma_eq fun j x hx => by
    have h₁ := slideIso_of_mem ((Rigid.pull g hg).map e).1 (κ.pull g hg) hx
    have h₂ := slideIso_of_mem e.1 κ (j := j) (x := (x.1, g x.2.1, x.2.2)) hx
    exact ⟨h₁.1.trans h₂.1.symm, fun t => (h₁.2 t).trans (h₂.2 t).symm⟩)

end Rigid

/-- **Rigid isomorphisms slide to identities**: the constructible bundles with given fibres are the
classifying space of their simplicial groupoid, up to weak equivalence. -/
theorem isWeakEquivalence_rigidObjects (D : Fin (n + 1) → WalledFibre) :
    HigherCat.IsWeakEquivalence (HigherCat.objectsToNerve (rigidGroupoid D)) :=
  HigherCat.isWeakEquivalence_objectsToNerve
    (fun L => inferInstanceAs (IsGroupoid (Rigid D (simplex L.unop.len))))
    (fun {L} β {b c : Rigid D (simplex L.unop.len)} (e : b ⟶ c) =>
      Rigid.slide (Region.Operation.clockProgress β) e)
    (fun α β _ _ e => (congrArg (Rigid.slide · _)
      (Region.Operation.clockProgress_map α β)).trans (Rigid.slide_pull _ e _ _))
    (fun e => Rigid.sigma_eq (slide_of_eq_zero e.1 _ clock_const_zero))
    fun e => Rigid.sigma_eq (e.2.slide_of_eq_one _ clock_const_one)

end HigherFusion.FibredBundle

end
