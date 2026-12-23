/-
Isotopic laminations in the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Irreducible
import Canon.Lemmas.Links2.Proofs.MarkedSurface.Lamination
import Canon.MarkedSurface.Lamination.Proofs
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.BangleBasis

/-!
# Isotopy of laminations

In the proofs two integer laminations of a marked surface are isotopic when smooth families of
diagrams lead from one to the other.  Officially a lamination is the collection of its curves, as
sets of points with weights, and an isotopy is an ambient isotopy that fixes the marked points.

Both notions say when the bangles of two laminations are equal, in the skein algebra of the proofs
and in the official one.  So they agree when ambient isotopic curves of smooth laminations have the
same class in the skein algebra of the proofs.

## Main results

* `Published2.Links.MarkedSurface.isIsotopic_iff_of_mk_eq`: the two notions agree under this
  condition.
-/

noncomputable section

open Set
open scoped Manifold
open Canon.MarkedSurface (ClassicalSkeinAlgebra CurveDiagram IntegerLamination)
open MarkedSurface (AmbientIsotopic IsIntegerLamination LaminationIsotopic)

namespace Published2.Links.MarkedSurface

variable {S : Canon.MarkedSurface}

/-- A curve of an irreducible diagram is irreducible on its own. -/
theorem isIrreducible_single {D : CurveDiagram S} (hD : D.IsIrreducible) (i : Fin D.numCurves) :
    (D.single i).IsIrreducible :=
  ⟨fun _ _ s hs t ht e => ⟨Subsingleton.elim (α := Fin 1) _ _, (hD.1 i i s hs t ht e).2⟩,
    fun _ => hD.2 i⟩

/-- Irreducible diagrams with the same class are isotopic. -/
theorem isIsotopic_of_mk_eq (hS : ¬S.HasOncePuncturedSphereComponent) {D D' : CurveDiagram S}
    (hD : D.IsIrreducible) (hD' : D'.IsIrreducible)
    (h : ClassicalSkeinAlgebra.mk D = ClassicalSkeinAlgebra.mk D') : D.IsIsotopic D' := by
  obtain ⟨Φ, hΦ⟩ := Canon.MarkedSurface.exists_linearMap_mk_eq_value hS
  have e := (hΦ D).symm.trans ((congrArg Φ h).trans (hΦ D'))
  rw [CurveDiagram.value_of_isCrossingless hD.1, CurveDiagram.value_of_isCrossingless hD'.1,
    hD.crossinglessValue_eq, hD'.crossinglessValue_eq] at e
  exact CurveDiagram.isIsotopic_of_mk_eq (Finsupp.single_left_injective one_ne_zero e)

/-- Two laminations are isotopic in the proofs exactly when they are officially, provided that
ambient isotopic curves of them have the same class in the skein algebra of the proofs. -/
theorem isIsotopic_iff_of_mk_eq (hS : ¬S.HasOncePuncturedSphereComponent)
    (hb : ∀ (μ ν : IntegerLamination S) i j,
      AmbientIsotopic (S.marked : Set S.carrier) (μ.component i) (ν.component j) →
        ClassicalSkeinAlgebra.mk (μ.single i) = ClassicalSkeinAlgebra.mk (ν.single j))
    (μ ν : IntegerLamination S) : μ.IsIsotopic ν ↔
      LaminationIsotopic (S.marked : Set S.carrier) μ.weightedImage ν.weightedImage := by
  have hirr : ∀ μ : IntegerLamination S,
      IsIntegerLamination (S.marked : Set S.carrier) μ.weightedImage := fun μ =>
    μ.isIntegerLamination_weightedImage fun i j hij h => μ.not_isotopic i j hij <|
      isIsotopic_of_mk_eq hS (isIrreducible_single μ.isIrreducible i)
        (isIrreducible_single μ.isIrreducible j) (hb μ μ i j h)
  constructor
  · intro h
    have : SecondCountableTopology (EuclideanHalfSpace 2) :=
      inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
    have : SecondCountableTopology S.carrier :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S.carrier
    refine ((_root_.MarkedSurface.bangles_bands_bracelets_basis_proved
      (Manifold.Orientation.ofOther S.orientation)
      ⟨finrank_euclideanSpace_fin, S.marked.finite_toSet⟩ (fun x hx h1 => hS ⟨x, hx, h1⟩)
      (MarkedSurface.bangle (S.marked : Set S.carrier)) (.inl rfl)).2.2 _ _
      (hirr μ) (hirr ν)).1 ?_
    rw [← skeinHom_bangle, ← skeinHom_bangle, IntegerLamination.bangle_eq_of_isIsotopic h]
  · rintro ⟨h, hh, h0, hM, hw⟩
    classical
    have hmem : ∀ i, ∃ j, h 1 '' μ.component i = ν.component j := fun i => by
      have h1 : h 1 '' μ.component i ∈ ν.weightedImage.support := by
        rw [Finsupp.mem_support_iff, hw, μ.weightedImage_component]
        exact (μ.weight_pos i).ne'
      rw [ν.support_weightedImage, Finset.mem_image] at h1
      exact h1.imp fun j hj => hj.2.symm
    choose e he using hmem
    have hinj : Function.Injective e := fun i i' hii => μ.component_injective <|
      (h 1).injective.image_injective (by rw [he, he, hii])
    have hsurj : Function.Surjective e := fun j => by
      have h1 : (h 1).symm '' ν.component j ∈ μ.weightedImage.support := by
        rw [Finsupp.mem_support_iff, ← hw, ← image_comp]
        simpa using (ν.weight_pos j).ne'
      rw [μ.support_weightedImage, Finset.mem_image] at h1
      obtain ⟨i, -, hi⟩ := h1
      refine ⟨i, ν.component_injective ?_⟩
      rw [← he, hi, ← image_comp]
      simp
    have hbangle : μ.bangle = ν.bangle := by
      refine Fintype.prod_bijective e ⟨hinj, hsurj⟩ _ _ fun i => ?_
      have hwi : ν.weight (e i) = μ.weight i := by
        rw [← ν.weightedImage_component, ← he, hw, μ.weightedImage_component]
      rw [Bool.cond_self, Bool.cond_self, hwi, hb μ ν i (e i) ⟨h, hh, h0, hM, he i⟩]
    obtain ⟨b, hb⟩ := Canon.MarkedSurface.exists_basis_bangle hS
    exact (Relation.EqvGen.is_equivalence _).eqvGen_iff.1
      (Quot.eqvGen_exact (b.injective ((hb μ).trans (hbangle.trans (hb ν).symm))))

end Published2.Links.MarkedSurface
