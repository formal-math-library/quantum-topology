/-
The three correction terms at a vertex with one generator, in degree zero.
-/
import Canon.Lemmas.FloerTheory.CorrectionTerm.SingleGenerator
import Canon.Lemmas.FloerTheory.InvolutiveCobordism.FreeCone
import Canon.Lemmas.FloerTheory.InvolutiveCobordism.Proofs.VertexMaps

/-!
# A vertex with one generator

With one generator the differential vanishes, every map of degree zero is diagonal and one that
squares to the identity up to homotopy is the identity.  So if the generator has degree zero, all
three correction terms, in the grading raised by two, are zero.

## Main results

* `FloerTheory.InvolutiveCobordism.correctionTerms_of_unique`: the three terms are zero.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis
open KnotFloer (IsHomogeneous)

noncomputable section

namespace FloerTheory.InvolutiveCobordism

variable {X : BasedThreeManifold} {t : X.SpinClass}

/-- The variable of a minus complex is injective: it shifts the basis. -/
theorem lowerLevel_minus_injective {G : Type*} :
    Function.Injective (lowerLevel (ZMod 2) G Flavour.minus.levels) := by
  let σ : G × Flavour.minus.levels → G × Flavour.minus.levels := fun p =>
    (p.1, ⟨(p.2 : ℤ) - 1, by have hp : (p.2 : ℤ) < 0 := p.2.2; change _ < (0 : ℤ); omega⟩)
  have e : lowerLevel (ZMod 2) G Flavour.minus.levels = Finsupp.lmapDomain (ZMod 2) (ZMod 2) σ := by
    refine Finsupp.lhom_ext fun p r => ?_
    have hm : (p.2 : ℤ) - 1 ∈ Flavour.minus.levels := (σ p).2.2
    rw [lowerLevel, Finsupp.linearCombination_single, dif_pos hm, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [e]
  refine Finsupp.mapDomain_injective fun p q h => ?_
  simp only [σ, Prod.mk.injEq, Subtype.mk.injEq, sub_left_inj] at h
  exact Prod.ext h.1 (Subtype.ext h.2)

/-- On a basis with distinct degrees an involution of degree zero is the identity. -/
theorem eq_one_of_injective_degree {B : Type*} {gr : B → ℤ} (hgr : Function.Injective gr)
    {φ : Module.End (ZMod 2) (B →₀ ZMod 2)} (h : IsHomogeneous gr gr 0 φ) (h2 : φ * φ = 1) :
    φ = 1 := by
  classical
  refine Finsupp.lhom_ext' fun b => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Module.End.one_apply]
  have hd : φ (Finsupp.single b 1) = Finsupp.single b (φ (Finsupp.single b 1) b) := by
    ext q
    by_cases e : b = q
    · subst e
      rw [Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne (Ne.symm e)]
      by_contra hq
      exact e (hgr (by simpa using (h b q (Finsupp.mem_support_iff.2 hq)).symm))
  rcases (show φ (Finsupp.single b 1) b = 0 ∨ φ (Finsupp.single b 1) b = 1 by
    generalize φ (Finsupp.single b 1) b = r
    revert r
    decide) with e | e
  · exfalso
    rw [e, Finsupp.single_zero] at hd
    have := LinearMap.congr_fun h2 (Finsupp.single b 1)
    rw [Module.End.mul_apply, hd, map_zero, Module.End.one_apply] at this
    exact one_ne_zero (Finsupp.single_eq_zero.1 this.symm)
  · rw [hd, e]

/-- With one generator, in degree zero, there is no differential, the pairs have distinct degrees
and one of them has the greatest degree, `-2`. -/
theorem exists_top_of_subsingleton (hY : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier)
    {deg : DegreeFamily} {m : FloerVertex X Flavour.minus t}
    (hsub : Subsingleton m.diagram.Generator) (hne : (m.diagram.spinGenerators t).Nonempty)
    (h0 : ∀ x ∈ m.diagram.spinGenerators t, deg m.diagram x = 0)
    {gr : m.diagram.spinGenerators t × Flavour.minus.levels → ℤ} {c : ℚ}
    (h : m.IsMinusGrading deg gr c) :
    m.chainDifferential = 0 ∧ Function.Injective gr ∧
      ∃ top, (∀ b, gr b ≤ gr top) ∧ (gr top : ℚ) + (c + 2) = 0 := by
  obtain ⟨M, H, rfl⟩ := exists_isGradedBy hY h
  have : Subsingleton (m.diagram.spinGenerators t) := ⟨fun u v => Subtype.ext (hsub.elim _ _)⟩
  obtain ⟨x, hx⟩ := hne
  refine ⟨?_, ?_, (⟨x, hx⟩, ⟨-1, show (-1 : ℤ) < 0 by norm_num⟩), ?_, ?_⟩
  · change levelDifferential (FloerVertex.vertexCounts m) Flavour.minus.levels = 0
    rw [show FloerVertex.vertexCounts m = fun _ _ _ => 0 from
      funext fun x => funext fun y => funext (eq_zero_of_subsingleton H x y)]
    exact Finsupp.lhom_ext fun p r => by simp [levelDifferential]
  · rintro ⟨u, i⟩ ⟨v, j⟩ e
    obtain rfl : u = v := Subsingleton.elim _ _
    simp only [levelDegree, add_right_inj] at e
    exact Prod.ext rfl (Subtype.ext (by simpa using e))
  · rintro ⟨u, i, hi⟩
    have hi' : i < 0 := hi
    obtain rfl : u = ⟨x, hx⟩ := Subsingleton.elim _ _
    simp only [levelDegree]
    omega
  · have e := degree_eq h (⟨x, hx⟩, ⟨-1, show (-1 : ℤ) < 0 by norm_num⟩)
    rw [h0 _ hx] at e
    push_cast at e
    linarith

/-- **One generator in degree zero**: the three correction terms are zero. -/
theorem correctionTerms_of_unique (hY : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier)
    (S : IsConjugationSystem Flavour.minus t) {deg : DegreeFamily}
    {m : FloerVertex X Flavour.minus t} (hsub : Subsingleton m.diagram.Generator)
    (hne : (m.diagram.spinGenerators t).Nonempty)
    (h0 : ∀ x ∈ m.diagram.spinGenerators t, deg m.diagram x = 0)
    {gr : m.diagram.spinGenerators t × Flavour.minus.levels → ℤ} {c : ℚ}
    (h : m.IsMinusGrading deg gr c) {ι : m.Chains →ₗ[ZMod 2] m.Chains}
    (hι : m.IsConjugationMap ι) (hι0 : m.HasDegree deg m 0 ι) :
    IsCorrectionTerm m.chainU m.chainDifferential gr (c + 2) 0 ∧
      Involutive.IsLowerCorrectionTerm m.chainU m.chainDifferential gr ι (c + 2) 0 ∧
      Involutive.IsUpperCorrectionTerm m.chainU m.chainDifferential gr ι (c + 2) 0 := by
  obtain ⟨hδ, hinj, top, hN, hval⟩ := exists_top_of_subsingleton hY hsub hne h0 h
  obtain rfl : ι = 1 := by
    refine eq_one_of_injective_degree hinj
      ((hasDegree_iff_self h ι).1 (by exact_mod_cast hι0)) ?_
    obtain ⟨-, -, K, -, hK⟩ := S.homotopic_sq hι
    rw [hδ, LinearMap.zero_comp, LinearMap.comp_zero, add_zero, sub_eq_zero] at hK
    exact hK
  have hU : Function.Injective m.chainU := lowerLevel_minus_injective
  rw [hδ, ← hval]
  exact correctionTerms_of_free hU hN (c + 2)

end FloerTheory.InvolutiveCobordism
