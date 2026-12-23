/-
The degrees of naturality maps and of conjugation involutions.
-/
import Canon.Lemmas.FloerTheory.ConjugationDegree.Proofs.Main
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Nonempty
import Canon.Lemmas.FloerTheory.InvolutiveCobordism.Proofs.BasedDiagrams
import Canon.Lemmas.HeegaardFloer.RelativeGradings
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.SphereRationalHomology
import Canon.Lemmas.FurtherProofs.FloerNaturality.Conjugation.Proofs.Involution
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Degrees.Proofs.DegreeZero
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Degrees.Proofs.GenusZero
import Canon.Lemmas.FurtherProofs.LightFloer.HeegaardFloer.SphereRationalHomology

/-!
# The degrees of naturality maps

In a structure with torsion first Chern class every naturality map is homotopic to a homogeneous
map, and so is every conjugation involution.  When naturality maps are unique up to homotopy, each
has a homotopy inverse, and between graded vertices it is homotopic to a map of degree zero.  As a
conjugation involution has a square homotopic to the identity, it is homotopic to one of degree
zero.

## Main results

* `FurtherProofs.FloerNaturality.exists_hasDegree_zero_of_isNaturalityMap`: naturality maps.
* `FurtherProofs.FloerNaturality.exists_hasDegree_zero_of_isConjugationInvolution`: conjugation
  involutions.
* `FurtherProofs.FloerNaturality.exists_isConjugationInvolution_hasDegree_zero`: existence.
-/

open scoped Manifold ContDiff
open HeegaardFloer FloerAnalysis StatementNotions
open FloerTheory FloerTheory.ConjugationDegree
open KnotFloer (IsHomogeneous)
open FurtherProofs.InvolutiveCobordism

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold}

/-- **The map of a small perturbation**, the identity of the generators of one embedded diagram, is
homogeneous. -/
theorem isHomogeneousUpToHomotopy_sameGenerators {f : Flavour}
    {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} (ht : HasTorsionChernClass X.orientation s)
    {n n' : FloerVertex X f s} {M : n.diagram.Generator → ℤ} {M' : n'.diagram.Generator → ℤ}
    (hM : n.diagram.IsRelativeGrading (n.diagram.spinGenerators s) M)
    (hM' : n'.diagram.IsRelativeGrading (n'.diagram.spinGenerators s) M')
    {h : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    (hI : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram n'.diagram h)
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains} (e : n.AreHomotopic n' φ (sameGenerators f s h)) :
    IsHomogeneousUpToHomotopy n n' M M' φ := by
  obtain ⟨hl, hu⟩ := range_eq_of_isImageDiagram hI
  refine isHomogeneousUpToHomotopy_of_levelMap e fun x y k x' y' k' h₁ h₂ => ?_
  simp only [pointCoefficient, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h₁ h₂
  rcases Nat.eq_zero_or_pos n.diagram.genus with h0 | h0
  · obtain ⟨-, ⟨u⟩⟩ := gradingIndeterminacy_eq_zero_of_genus_eq_zero h0
      (n.diagram.spinGenerators s)
    obtain ⟨-, ⟨u'⟩⟩ := gradingIndeterminacy_eq_zero_of_genus_eq_zero (hI.1.trans h0)
      (n'.diagram.spinGenerators s)
    rw [(u'.uniq y.1).trans (u'.uniq y'.1).symm, (u.uniq x.1).trans (u.uniq x'.1).symm, h₁.1, h₂.1]
  · obtain ⟨ε, hε, hεk⟩ := exists_diffeomorph_of_inclusion h0 (by rw [hI.1]; exact h0)
      (by simpa using hI.2.1.symm) h (hI.2.2.2.1.trans (by ext; rfl))
    have h3 := sub_eq_of_diffeomorph ht ht ε hε hI.1 (hεk ▸ hl) (hεk ▸ hu)
      (hεk ▸ hI.2.2.2.2.2.2) hM hM' x.2 x'.2 y.2 y'.2 (hεk ▸ h₁.2) (hεk ▸ h₂.2)
    omega

variable {s : X.SpinClass}

/-- **Naturality maps** are homotopic to homogeneous maps in all relative gradings. -/
theorem isHomogeneousUpToHomotopy_of_isNaturalityMap {f : Flavour}
    (ht : HasTorsionChernClass X.orientation s) {n m : FloerVertex X f s}
    {Φ : n.Chains →ₗ[ZMod 2] m.Chains} (h : IsNaturalityMap n m Φ) :
    ∀ {M : n.diagram.Generator → ℤ} {M' : m.diagram.Generator → ℤ},
      n.diagram.IsRelativeGrading (n.diagram.spinGenerators s) M →
      m.diagram.IsRelativeGrading (m.diagram.spinGenerators s) M' →
      IsHomogeneousUpToHomotopy n m M M' Φ := by
  induction h with
  | refl n => exact fun hM hM' => isHomogeneousUpToHomotopy_id ht n hM hM'
  | symm _ ψ hψ ih =>
    exact fun hM hM' => (ih hM' hM).homotopyInverse (InvolutiveCone.isHomogeneous_lowerLevel _ _)
      (InvolutiveCone.isHomogeneous_lowerLevel _ _) (isHomogeneous_chainDifferential ht _ hM')
      (isHomogeneous_chainDifferential ht _ hM) hψ
  | @trans a b c _ _ _ _ ih ih' =>
    obtain ⟨L, hL⟩ := FurtherNotions.RelativeGradings.exists_isRelativeGrading b.diagram
    exact fun hM hM' => (ih' (hL _) hM').comp (ih hM (hL _))
  | lower σ φ hφ => exact fun hM hM' => isHomogeneousUpToHomotopy_lower ht σ hM hM' hφ
  | upper σ φ hφ => exact fun hM hM' => isHomogeneousUpToHomotopy_upper ht σ hM hM' hφ
  | stabilisation K hs hK ε J' stretched long φ hφ =>
    exact fun hM hM' => isHomogeneousUpToHomotopy_stabilisation ht hM hM' stretched hφ
  | diffeomorphism d hd h hh φ hφ =>
    exact fun hM hM' => isHomogeneousUpToHomotopy_tautological ht d.toDiffeomorph hM hM' hh hφ
  | @continuation a J hJ φ hφ =>
    exact fun hM hM' => isHomogeneousUpToHomotopy_continuation ht a J hJ hM hM' hφ
  | perturbation hs h hh φ hφ =>
    exact fun hM hM' => isHomogeneousUpToHomotopy_sameGenerators ht hM hM' hh hφ

variable {deg deg' : DegreeFamily} {n m : FloerVertex X Flavour.minus s}
  {gr : n.diagram.spinGenerators s × Flavour.minus.levels → ℤ} {c : ℚ}
  {gr' : m.diagram.spinGenerators s × Flavour.minus.levels → ℤ} {c' : ℚ}

/-- **Naturality maps between graded vertices** are homotopic to homogeneous maps. -/
theorem isHomotopicToHomogeneous_of_isNaturalityMap
    (ht : HasTorsionChernClass X.orientation s) (h : n.IsMinusGrading deg' gr c)
    (h' : m.IsMinusGrading deg' gr' c') {Φ : n.Chains →ₗ[ZMod 2] m.Chains}
    (hΦ : IsNaturalityMap n m Φ) :
    IsHomotopicToHomogeneous gr gr' n.chainU n.chainDifferential m.chainU m.chainDifferential
      Φ := by
  obtain ⟨M, hM, rfl⟩ := h.exists_isLiftedGrading
  obtain ⟨M', hM', rfl⟩ := h'.exists_isLiftedGrading
  exact isHomogeneousUpToHomotopy_of_isNaturalityMap ht hΦ hM.1 hM'.1

variable (hdeg : IsAbsoluteGrading deg) (ht : HasTorsionChernClass X.orientation s)
  (S : HasNaturalityMaps Flavour.minus s)
include hdeg ht S

/-- Naturality maps have degree zero between graded vertices that both have positive genus or, over
the three-sphere, both have one generator of degree zero. -/
theorem exists_hasDegree_zero_of_cases
    (hcase : (0 < n.diagram.genus ∧ 0 < m.diagram.genus) ∨
      Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier ∧
      (Subsingleton n.diagram.Generator ∧ ∀ x ∈ n.diagram.spinGenerators s, deg n.diagram x = 0) ∧
        Subsingleton m.diagram.Generator ∧
          ∀ x ∈ m.diagram.spinGenerators s, deg m.diagram x = 0)
    (h : n.IsMinusGrading deg gr c) (h' : m.IsMinusGrading deg gr' c')
    {Φ : n.Chains →ₗ[ZMod 2] m.Chains} (hΦ : IsNaturalityMap n m Φ) :
    ∃ Φ₀, n.AreHomotopic m Φ Φ₀ ∧ n.HasDegree deg m 0 Φ₀ := by
  obtain ⟨k, Φ₁, hΦ₁, he⟩ := isHomotopicToHomogeneous_of_isNaturalityMap ht h h' hΦ
  obtain ⟨Ψ, hΨ⟩ := S.exists_map m n
  rcases hcase with ⟨hn, hm⟩ | ⟨hY, ⟨hn, hn0⟩, hm, hm0⟩
  · exact exists_homotopic_hasDegree_zero ht hdeg hn hm h h'
      (S.isHomotopyInverse hΦ hΨ) he hΦ₁
  obtain ⟨-, hc, hl, hr⟩ := S.isHomotopyInverse hΦ hΨ
  refine ⟨Φ₁, he, hasDegree_zero_of_subsingleton hY hn hm hn0 hm0 h h'
    ⟨he.2.1, hc, (he.symm.comp_left hc).trans hl, (he.symm.comp_right hc).trans hr⟩
    (k := (k : ℚ) + c' - c) fun p q hq => ?_⟩
  rw [InvolutiveCobordism.degree_eq h, InvolutiveCobordism.degree_eq h', hΦ₁ p q hq]
  push_cast
  ring

/-- **Naturality maps have degree zero** between any two graded vertices, up to homotopy. -/
theorem exists_hasDegree_zero_of_isNaturalityMap
    (h : n.IsMinusGrading deg gr c) (h' : m.IsMinusGrading deg gr' c')
    {Φ : n.Chains →ₗ[ZMod 2] m.Chains} (hΦ : IsNaturalityMap n m Φ) :
    ∃ Φ₀, n.AreHomotopic m Φ Φ₀ ∧ n.HasDegree deg m 0 Φ₀ := by
  by_cases hg : 0 < n.diagram.genus ∧ 0 < m.diagram.genus
  · exact exists_hasDegree_zero_of_cases hdeg ht S (.inl hg) h h' hΦ
  -- without circles the manifold is the three-sphere, which has a vertex of genus one
  obtain ⟨σ⟩ : Nonempty (X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    rcases Nat.eq_zero_or_pos n.diagram.genus with e | e
    · exact nonempty_diffeomorph_sphere_of_genus_eq_zero e
    · exact nonempty_diffeomorph_sphere_of_genus_eq_zero (D := m.diagram) (by omega)
  have hY := FloerAnalysis.isRationalHomologySphere_of_homeomorph_sphere' σ.toHomeomorph
  obtain ⟨D, hbase, hDg, hsub, -, h0⟩ := InvolutiveCobordism.exists_sphere_diagram X σ s
  obtain ⟨J, hJ⟩ := FloerTheory.GenericPaths.nonempty_genericPaths D
  let u : FloerVertex X Flavour.minus s :=
    ⟨D, J, hbase, RationalGrading.isAdmissibleFor hY D _ s, hJ⟩
  obtain ⟨M, a, hM⟩ := hdeg.lifts D s hDg ht
  have hu := IsLiftedGrading.isMinusGrading (n := u) hM rfl ht hdeg fun e => absurd e hDg.ne'
  obtain ⟨A, hA⟩ := S.exists_map n u
  obtain ⟨B, hB⟩ := S.exists_map u m
  obtain ⟨A₀, hAA, hA0⟩ := exists_hasDegree_zero_of_cases hdeg ht S
    (by
      rcases Nat.eq_zero_or_pos n.diagram.genus with e | e
      · exact .inr ⟨hY, ⟨subsingleton_generator_of_genus_eq_zero e, h.2.2.2.1 e⟩, hsub,
          h0 deg hdeg⟩
      · exact .inl ⟨e, hDg⟩)
    h hu hA
  obtain ⟨B₀, hBB, hB0⟩ := exists_hasDegree_zero_of_cases hdeg ht S
    (by
      rcases Nat.eq_zero_or_pos m.diagram.genus with e | e
      · exact .inr ⟨hY, ⟨hsub, h0 deg hdeg⟩,
          subsingleton_generator_of_genus_eq_zero e, h'.2.2.2.1 e⟩
      · exact .inl ⟨hDg, e⟩)
    hu h' hB
  refine ⟨B₀ ∘ₗ A₀, (S.areHomotopic n m Φ _ hΦ (hA.trans hB)).trans
    ((hAA.comp_left hBB.1).trans (hBB.comp_right hAA.2.1)), ?_⟩
  simpa using InvolutiveCobordism.hasDegree_comp hA0 hB0

omit ht

/-- **Every conjugation involution** of a self-conjugate structure is homotopic to one of degree
zero. -/
theorem exists_hasDegree_zero_of_isConjugationInvolution (h : n.IsMinusGrading deg' gr c)
    {ι : n.Chains →ₗ[ZMod 2] n.Chains} (hι : IsConjugationInvolution n n ι) :
    ∃ ψ, n.AreHomotopic n ι ψ ∧ IsConjugationInvolution n n ψ ∧ n.HasDegree deg' n 0 ψ := by
  have ht := TorsionGrading.hasTorsionChernClass_of_conj_eq X.orientation hι.1
  obtain ⟨M, hM, -⟩ := h.exists_isLiftedGrading
  obtain ⟨hs, -, n₁, k, Φ, hc, hΦ, e⟩ := id hι
  obtain ⟨_, _, g⟩ := InvolutiveCobordism.exists_isMinusGrading_normalised hdeg ht n₁
  obtain ⟨L, hL, -⟩ := g.exists_isLiftedGrading
  have hhom : IsHomogeneousUpToHomotopy n n M M ι :=
    .of_homotopic e ((isHomogeneousUpToHomotopy_of_isNaturalityMap ht hΦ hL.1 hM.1).comp
      (isHomogeneousUpToHomotopy_conjugationIso ht hc hs hM.1 hL.1))
  obtain ⟨ψ, hψ, eψ⟩ := exists_homotopic_isHomogeneous_zero (InvolutiveCone.isHomogeneous_U _)
    (isHomogeneous_chainDifferential ht n hM.1)
    (areHomotopic_id_of_isConjugationInvolution hs S hι hι) hhom
  refine ⟨ψ, eψ, ⟨hs, rfl, n₁, k, Φ, hc, hΦ, eψ.symm.trans e⟩, fun p q hq => ?_⟩
  have := hψ p q hq
  simp only [levelDegree, add_zero] at this
  rw [hM.2 _ p.1.2, hM.2 _ q.1.2, add_zero]
  have : ((M q.1.1 + 2 * (q.2 : ℤ) : ℤ) : ℚ) = ((M p.1.1 + 2 * (p.2 : ℤ) : ℤ) : ℚ) := by
    exact_mod_cast this
  push_cast at this
  linarith

/-- **A conjugation involution of degree zero** at every graded vertex. -/
theorem exists_isConjugationInvolution_hasDegree_zero (hs : SmoothEulerStructure.conj s = s)
    (h : n.IsMinusGrading deg' gr c) :
    ∃ ι, IsConjugationInvolution n n ι ∧ n.HasDegree deg' n 0 ι := by
  obtain ⟨ι, hι⟩ := exists_isConjugationInvolution (n := n) (m := n) hs S rfl
  obtain ⟨ψ, -, hψ, hψ₀⟩ := exists_hasDegree_zero_of_isConjugationInvolution hdeg S h hι
  exact ⟨ψ, hψ, hψ₀⟩

end FurtherProofs.FloerNaturality

end
