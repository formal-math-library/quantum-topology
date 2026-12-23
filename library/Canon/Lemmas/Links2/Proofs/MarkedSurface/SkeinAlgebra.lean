/-
The skein algebra of smooth diagrams of a marked surface is the official one.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.LaminationIsotopy
import Canon.Lemmas.Links2.Proofs.MarkedSurface.SmoothCurve
import Canon.Lemmas.MarkedSurface.StateSum.Span

/-!
# The skein algebra of smooth diagrams

The proofs about skein algebras of marked surfaces at `q = 1` use the algebra of smooth diagrams,
`Canon.MarkedSurface.ClassicalSkeinAlgebra`.  The official algebra is made of the sets of points of
diagrams given by topological charts.  Sending a smooth diagram to its points is a homomorphism onto
the official algebra.  It is an isomorphism when ambient isotopic smooth curves have the same class.

## Main results

* `Published2.Links.MarkedSurface.skeinHom_surjective`: every official class comes from smooth
  diagrams.
* `Published2.Links.MarkedSurface.skeinHom_bijective_of_mk_eq`: the isomorphism.
-/

noncomputable section

open Set
open scoped Manifold
open Canon.MarkedSurface (ClassicalSkeinAlgebra CurveDiagram IntegerLamination)
open MarkedSurface (AmbientIsotopic IsIntegerLamination LaminationIsotopic SkeinAlgebra)

namespace Published2.Links.MarkedSurface

variable {S : Canon.MarkedSurface}

/-- The class of a connected irreducible curve is the image of the class of a smooth diagram. -/
theorem mk_mem_range_skeinHom {C : Set S.carrier}
    (hC : _root_.MarkedSurface.IsIrreducible (S.marked : Set S.carrier) C)
    (hconn : IsConnected (C \ (S.marked : Set S.carrier))) :
    SkeinAlgebra.mk (S.marked : Set S.carrier) C ∈ (skeinHom S).range := by
  obtain ⟨D, -, -, h⟩ := SmoothPoints.exists_curveDiagram_ambientIsotopic S hC hconn
  exact ⟨ClassicalSkeinAlgebra.mk D, (skeinHom_mk D).trans
    (SkeinAlgebra.mk_eq_of_ambientIsotopic hC.1 (h.isCurveDiagram hC.1) h).symm⟩

/-- A marked surface has a countable basis of open sets. -/
private theorem secondCountableTopology (S : Canon.MarkedSurface) :
    SecondCountableTopology S.carrier :=
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S.carrier

/-- Every official class is a combination of classes of smooth diagrams. -/
theorem skeinHom_surjective (S : Canon.MarkedSurface) : Function.Surjective (skeinHom S) := by
  have := secondCountableTopology S
  have hSM : _root_.MarkedSurface.IsMarkedSurface (𝓡∂ 2) S.carrier (S.marked : Set S.carrier) :=
    ⟨finrank_euclideanSpace_fin, S.marked.finite_toSet⟩
  have hspan := _root_.MarkedSurface.span_mk_isIrreducible (S := S.carrier) hSM.finite.isClosed
    fun K L hK hL => by
      obtain ⟨L', h1, h2, h3⟩ :=
        _root_.MarkedSurface.exists_ambientIsotopic_inGeneralPosition hSM.finite hK hL
      exact ⟨L', h1, h2, h3⟩
  suffices h : (⊤ : Submodule ℤ _) ≤ (skeinHom S).toIntAlgHom.range.toSubmodule from
    fun x => h (Submodule.mem_top (x := x))
  rw [← hspan, Submodule.span_le]
  rintro _ ⟨K, hK, rfl⟩
  obtain ⟨μ, hμ, hμK⟩ := hK.exists_isIntegerLamination_bangle_eq hSM
  rw [← hμK]
  exact Subring.prod_mem (skeinHom S).range fun C hC =>
    Subring.pow_mem _ (mk_mem_range_skeinHom (hμ.1 C hC).1 (hμ.1 C hC).2) _

/-- The homomorphism to the official skein algebra is an isomorphism, provided that ambient isotopic
curves of laminations have the same class in the algebra of smooth diagrams. -/
theorem skeinHom_bijective_of_mk_eq (hS : ¬S.HasOncePuncturedSphereComponent)
    (hb : ∀ (μ ν : IntegerLamination S) i j,
      AmbientIsotopic (S.marked : Set S.carrier) (μ.component i) (ν.component j) →
        ClassicalSkeinAlgebra.mk (μ.single i) = ClassicalSkeinAlgebra.mk (ν.single j)) :
    Function.Bijective (skeinHom S) := by
  have := secondCountableTopology S
  obtain ⟨b, hbasis⟩ := Canon.MarkedSurface.exists_basis_bangle hS
  obtain ⟨hind, -, hiso⟩ := _root_.MarkedSurface.bangles_bands_bracelets_basis_proved
    (Manifold.Orientation.ofOther S.orientation)
    ⟨finrank_euclideanSpace_fin, S.marked.finite_toSet⟩ (fun x hx h1 => hS ⟨x, hx, h1⟩)
    (MarkedSurface.bangle (S.marked : Set S.carrier)) (.inl rfl)
  have hlam : ∀ μ : IntegerLamination S,
      IsIntegerLamination (S.marked : Set S.carrier) μ.weightedImage := fun μ =>
    μ.isIntegerLamination_weightedImage fun i j hij h => μ.not_isotopic i j hij <|
      isIsotopic_of_mk_eq hS (isIrreducible_single μ.isIrreducible i)
        (isIrreducible_single μ.isIrreducible j) (hb μ μ i j h)
  have hval : ∀ μ, skeinHom S (b (Quot.mk _ μ)) =
      MarkedSurface.bangle (S.marked : Set S.carrier) μ.weightedImage := fun μ => by
    rw [hbasis, skeinHom_bangle]
  have hlin : LinearIndependent ℤ fun q => skeinHom S (b q) := by
    refine hind.comp (fun q => ⟨skeinHom S (b q), ?_⟩) fun q q' h => ?_
    · obtain ⟨μ, rfl⟩ := Quot.exists_rep q
      exact ⟨_, hlam μ, (hval μ).symm⟩
    · obtain ⟨μ, rfl⟩ := Quot.exists_rep q
      obtain ⟨ν, rfl⟩ := Quot.exists_rep q'
      exact Quot.sound ((isIsotopic_iff_of_mk_eq hS hb μ ν).2 ((hiso _ _ (hlam μ) (hlam ν)).1
        ((hval μ).symm.trans ((congrArg Subtype.val h).trans (hval ν)))))
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => b.repr.map_eq_zero_iff.1
    (linearIndependent_iff.1 hlin (b.repr x) ?_), skeinHom_surjective S⟩
  have h := (skeinHom S).toIntAlgHom.toLinearMap.map_finsupp_linearCombination (g := b) (b.repr x)
  rw [b.linearCombination_repr] at h
  exact h.symm.trans hx

end Published2.Links.MarkedSurface
