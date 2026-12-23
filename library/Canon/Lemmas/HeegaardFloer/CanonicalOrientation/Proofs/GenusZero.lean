/-
Lemmas only: the integral plus homology from a diagram without circles.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.SelfClassParity
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Diagram
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Proofs.TorsorAlgebra
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.TwistedQuotient
import Canon.Lemmas.HeegaardFloer.Invariance.GenericPaths
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.PositiveGenus
import Canon.Lemmas.HeegaardFloer.SphereRationalHomology
import Canon.Lemmas.KnotFloer.SurgeryFormula.SpinSplit

/-!
# Diagrams without circles

A diagram of a rational homology sphere with one generator counts no discs, so all its systems of
orientations are canonical.  Hence the integral plus homology computed by a diagram without circles
is also that of one of genus one.

## Main results

* `HeegaardFloer.isCanonicalOrientation_of_subsingleton`: one generator.
* `HeegaardFloer.IsPlusHomology.exists_genus_pos`: a diagram of positive genus.
-/

open scoped Manifold ContDiff Polynomial
open Set FloerAnalysis FloerAnalysis.Degeneration

noncomputable section

namespace HeegaardFloer

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o}

omit [CompactSpace M] in
/-- Between generators of a diagram with one generator there are no discs of index one. -/
theorem isEmpty_disc_of_subsingleton [Subsingleton D.Generator] (hg : 0 < D.genus)
    (J : D.StructurePath) (x y : D.Generator) : IsEmpty (Disc D.lower D.upper J x y) := by
  have hd : 0 < D.genus + 1 - 1 := hg
  refine ⟨fun ⟨⟨φ, hφ⟩, _⟩ => ?_⟩
  obtain rfl := Subsingleton.elim x y
  have := FloerTheory.TorsionNonvanishing.even_maslov_self (D := AnalyticBridge.pointed D hd) x hφ
  exact absurd this (by decide)

/-- On a rational homology sphere every system of orientations of a diagram with one generator is
canonical. -/
theorem isCanonicalOrientation_of_subsingleton (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M)
    [Subsingleton D.Generator] (hg : 0 < D.genus) (or : D.Orientations)
    (s : Manifold.VectorFieldClass (𝓡 3) M) : D.IsCanonicalOrientation or s := by
  have hd : 0 < D.genus + 1 - 1 := hg
  refine ⟨RationalGrading.isAdmissibleFor hM D .infinity s,
    SpinClass.spinGenerators_nonempty D hM hg s, AnalyticDiagram.holdsForGenericPath_mono
      (AnalyticBridge.holdsForGenericPath_isRegular D hd) fun J _ x₀ hx₀ => ?_⟩
  obtain ⟨ha, hb, hab⟩ := AnalyticBridge.isCurveFamily_and_crosses (D := D)
  have hz := RationalGrading.basepoint_mem_offCurves D
  have hempty := isEmpty_disc_of_subsingleton hg J
  have h0 : D.twistedInfinityDifferential or J (D.spinGenerators s) = 0 := by
    refine Finsupp.lhom_ext fun ⟨x, t⟩ r => ?_
    refine (twistedDifferential_single ha hb hab hz (fun x y τ => (hempty x y).elim τ) _
      (fun y _ => have := hempty x y; inferInstance) t r).trans ?_
    exact @finsum_of_isEmpty _ _ _ ⟨fun τ => (hempty x τ.1.1).elim τ.2⟩ _
  have hloop (ψ : Cls D.lower D.upper x₀ x₀) : (classShift D.basepoint ψ).2 = 0 := by
    have hper := Orientation.isPeriodicDomain_domain D (isDomain_classMultiplicity ψ)
    rw [← show range (AnalyticBridge.pointed D hd).w = {D.basepoint} from range_const] at hper
    funext p
    simp only [classShift, Pi.zero_apply]
    split_ifs with hp
    · exact RationalGrading.periodic_null hM D hd _ hper p
        fun h => hp (by simpa [curveUnion, Manifold3.circleSet] using h)
    · rfl
  have hV : ∀ t ∈ D.twistedBasis (D.spinGenerators s) x₀, t.2.2 = 0 := by
    rintro ⟨x, i, P⟩ ht
    obtain ⟨-, ψ, hψ⟩ := (mem_twistedBasis_iff hz).1 ht
    obtain rfl : x = x₀ := Subsingleton.elim _ _
    exact hψ.symm.trans (hloop ψ)
  rw [h0]
  refine hasLaurentHomology_zero (f := fun t => -t.2.1) ⟨fun _ _ => mem_univ _, ?_, ?_⟩ ?_
  · exact fun t ht t' ht' h => Prod.ext (Subsingleton.elim _ _)
      (Prod.ext (neg_injective h) ((hV t ht).trans (hV t' ht').symm))
  · obtain ⟨ψ⟩ := (SpinClass.mem_spinGenerators_iff_joined D hx₀).1 hx₀
    exact fun m _ => ⟨(x₀, -m, 0), (mem_twistedBasis_iff hz).2 ⟨hx₀, ψ, hloop ψ⟩, neg_neg m⟩
  · rintro t k (⟨rfl, rfl⟩ | ⟨ψ, n, P, hP, hk, rfl⟩) v -
    · change -(v.2.1 - 1) = -v.2.1 + 1
      ring
    · have h1 := RationalGrading.shiftedIndex_eq hM D hg (x := x₀) (y := x₀) hk
        ((isMaslovIndex_juxtapose ha hb hab x₀.2 x₀.2 x₀.2 hk hk _).2 rfl) hP.1
        (isClassMultiplicity_juxtapose hz x₀.2 x₀.2 x₀.2 hP.1 hP.1)
      change -(v.2.1 - n) = -v.2.1 + k
      linarith

omit [CompactSpace M] in
/-- Without circles the coefficients over the integers are zero. -/
theorem integralCoefficients_eq_zero_of_genus_eq_zero (h0 : D.genus = 0) (or : D.Orientations)
    (J : D.StructurePath) (G : Set D.Generator) (x y : G) (n : ℤ) :
    integralCoefficients or J G x y n = 0 := by
  obtain ⟨g, H₁, H₂, S, ι, α, β, z, hdg, B, V, η, h₁, h₂, h₃, h₄, h₅⟩ := D
  dsimp only at h0
  subst h0
  change AnalyticDiagram.integralHomology.count _ _ _ _ _ _ _ _ _ = 0
  unfold AnalyticDiagram.integralHomology.count
  split_ifs
  · rfl
  · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h =>
      one_ne_zero ((SphereDiagram.index_eq_zero_and_multiplicity_eq_zero (S := S)
        _ _ z φ).1 1 ((h.1 1).2 rfl))

/-- The integral plus homology can be computed on a diagram of positive genus. -/
theorem IsPlusHomology.exists_genus_pos [ConnectedSpace M] {s : Manifold.VectorFieldClass (𝓡 3) M}
    {V : ModuleCat.{0} ℤ[X]} (h : IsPlusHomology o s V) :
    ∃ (D : AnalyticDiagram o) (or : D.Orientations), 0 < D.genus ∧ D.IsCanonicalOrientation or s ∧
      D.HoldsForGenericPath fun J =>
        Nonempty (D.integralHomology or J .plus (D.spinGenerators s) ≃ₗ[ℤ[X]] V) := by
  obtain ⟨D, or, hc, h⟩ := h
  rcases Nat.eq_zero_or_pos D.genus with h0 | hg
  swap
  · exact ⟨D, or, hg, hc, h⟩
  have hM : Manifold3.IsRationalHomologySphere (𝓡 3) M := by
    have hs := D.isDiagram.complexStructure.isHeegaardSplitting
    rw [h0] at hs
    exact isRationalHomologySphere_of_homeomorph_sphere hs.nonempty_homeomorph_sphere.some
  obtain ⟨E, hE, hsub⟩ := exists_genus_one_of_genus_zero h0
  have hgE : 0 < E.genus := by omega
  have hdE : 0 < E.genus + 1 - 1 := hgE
  obtain ⟨or'⟩ := E.nonempty_orientations
  obtain ⟨J, ⟨e⟩⟩ := AnalyticBridge.exists_of_holdsForGenericPath h
  refine ⟨E, or', hgE, isCanonicalOrientation_of_subsingleton hM hgE or' s,
    AnalyticDiagram.holdsForGenericPath_mono (AnalyticBridge.holdsForGenericPath_isRegular E hdE)
      fun K _ => ?_⟩
  obtain ⟨-, ⟨hU⟩⟩ := gradingIndeterminacy_eq_zero_of_genus_eq_zero h0 (D.spinGenerators s)
  obtain ⟨x, hx⟩ := hc.2.1
  obtain ⟨y, hy⟩ := SpinClass.spinGenerators_nonempty E hM hgE s
  let ε : E.spinGenerators s ≃ D.spinGenerators s :=
    ⟨fun _ => ⟨x, hx⟩, fun _ => ⟨y, hy⟩, fun _ => Subtype.ext (hsub.elim _ _),
      fun z => Subtype.ext ((hU.uniq x).trans (hU.uniq z.1).symm)⟩
  have hempty := isEmpty_disc_of_subsingleton hgE K
  have hE0 (a b : E.spinGenerators s) (n : ℤ) :
      integralCoefficients or' K (E.spinGenerators s) a b n = 0 := by
    obtain ⟨ha, hb, hab⟩ := AnalyticBridge.isCurveFamily_and_crosses (D := E)
    have := hempty a.1 b.1
    exact (integralCount_eq ha hb hab (RationalGrading.basepoint_mem_offCurves E)
      (fun x y τ => (hempty x y).elim τ)
      (fun _ _ φ O => CoherentOrientation.diskSign or' K φ O) n).trans (finsum_of_isEmpty _)
  obtain ⟨e'⟩ := KnotFloer.SurgeryFormula.nonempty_levelHomology_equiv ε Flavour.plus.levels
    fun a b n => (integralCoefficients_eq_zero_of_genus_eq_zero h0 or J _ (ε a) (ε b) n).trans
      (hE0 a b n).symm
  exact ⟨e'.trans e⟩

end HeegaardFloer

end
