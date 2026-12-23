/-
Graded maps of the minus complexes at two vertices, and local maps along moves.
-/
import Canon.Lemmas.HeegaardFloer.Involutive.Invariance
import Canon.Lemmas.HeegaardFloer.MinusGrading
import Canon.Lemmas.HeegaardFloer.Proofs.InvolutiveSandwichVertex

/-!
# Maps of graded vertices

For vertices over rational homology spheres with minus gradings whose shifts differ by an integer,
a map has a degree exactly when it is homogeneous.  A composite along moves that is homotopic to a
map of degree zero then gives a local map between conjugation maps of degree zero.

## Main results

* `FloerTheory.InvolutiveCobordism.hasDegree_iff`: degrees as homogeneity.
* `FloerTheory.InvolutiveCobordism.isHomogeneous_chainDifferential`: the differential.
* `FloerTheory.InvolutiveCobordism.exists_isLocalMap_of_moves`: local maps along moves.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis
open KnotFloer (IsHomogeneous)

noncomputable section

namespace FloerTheory.InvolutiveCobordism

variable {X X' : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {s' : X'.SpinClass}
  {deg : DegreeFamily}

/-- The grading of the minus complex gives the degree of every pair. -/
theorem degree_eq {n : FloerVertex X f s} {gr : n.diagram.spinGenerators s × f.levels → ℤ}
    {c : ℚ} (h : n.IsMinusGrading deg gr c) (p : n.diagram.spinGenerators s × f.levels) :
    deg n.diagram p.1.1 + 2 * ((p.2 : ℤ) : ℚ) = gr p + c :=
  (h.2.2.2.2.2 p).symm

/-- A map has degree `k` exactly when it is homogeneous of the degree that the shifts give. -/
theorem hasDegree_iff {n : FloerVertex X f s} {m : FloerVertex X' f s'}
    {gr : n.diagram.spinGenerators s × f.levels → ℤ} {c : ℚ}
    {gr' : m.diagram.spinGenerators s' × f.levels → ℤ} {c' : ℚ}
    (h : n.IsMinusGrading deg gr c) (h' : m.IsMinusGrading deg gr' c') {t : ℤ}
    (hc : c = c' + t) {k : ℤ} (φ : n.Chains →ₗ[ZMod 2] m.Chains) :
    n.HasDegree deg m k φ ↔ IsHomogeneous gr gr' (t + k) φ :=
  forall_congr' fun p => forall_congr' fun q => forall_congr' fun _ => by
    rw [degree_eq h, degree_eq h', hc]
    constructor
    · intro e
      exact_mod_cast (by push_cast; linarith : ((gr' q : ℤ) : ℚ) = ((gr p + (t + k) : ℤ) : ℚ))
    · intro e
      rw [e]
      push_cast
      ring

/-- At a single vertex a map has degree `k` exactly when it is homogeneous of degree `k`. -/
theorem hasDegree_iff_self {n : FloerVertex X f s}
    {gr : n.diagram.spinGenerators s × f.levels → ℤ} {c : ℚ} (h : n.IsMinusGrading deg gr c)
    {k : ℤ} (φ : n.Chains →ₗ[ZMod 2] n.Chains) :
    n.HasDegree deg n k φ ↔ IsHomogeneous gr gr k φ := by
  rw [hasDegree_iff h h (t := 0) (by simp), zero_add]

variable {t : X.SpinClass}

/-- The variable of a minus complex has degree `-2`. -/
theorem isHomogeneous_chainU {n : FloerVertex X Flavour.minus t}
    {gr : n.diagram.spinGenerators t × Flavour.minus.levels → ℤ} {c : ℚ}
    (h : n.IsMinusGrading deg gr c) : IsHomogeneous gr gr (-2) n.chainU := by
  obtain ⟨M, -, rfl⟩ := h.exists_isLiftedGrading
  exact InvolutiveCone.isHomogeneous_U (G := n.diagram.spinGenerators t) fun x => M x

/-- The coefficients at a vertex of a rational homology sphere are graded by the minus grading. -/
theorem exists_isGradedBy (hY : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier)
    {n : FloerVertex X Flavour.minus t}
    {gr : n.diagram.spinGenerators t × Flavour.minus.levels → ℤ} {c : ℚ}
    (h : n.IsMinusGrading deg gr c) :
    ∃ M : n.diagram.spinGenerators t → ℤ,
      GradedTower.IsGradedBy (FloerVertex.vertexCounts n) M ∧ gr = levelDegree M := by
  obtain ⟨M, hM, rfl⟩ := h.exists_isLiftedGrading
  have : Finite n.diagram.Generator := AnalyticBridge.finite_generator n.diagram
  exact ⟨fun x => M x, GradedTower.isGradedBy_levelCount n.path hM.1
    (RationalGrading.gradingIndeterminacy_eq_zero' hY n.diagram _), rfl⟩

/-- The differential of a minus complex has degree `-1`. -/
theorem isHomogeneous_chainDifferential (hY : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier)
    {n : FloerVertex X Flavour.minus t}
    {gr : n.diagram.spinGenerators t × Flavour.minus.levels → ℤ} {c : ℚ}
    (h : n.IsMinusGrading deg gr c) : IsHomogeneous gr gr (-1) n.chainDifferential := by
  obtain ⟨M, H, rfl⟩ := exists_isGradedBy hY h
  have : Finite n.diagram.Generator := AnalyticBridge.finite_generator n.diagram
  intro p q hq
  have := H.lowersByOne Flavour.minus.levels p q (Finsupp.mem_support_iff.1 hq)
  omega

/-- The differential of a minus complex commutes with the variable. -/
theorem commute_chainU (hY : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier)
    {n : FloerVertex X Flavour.minus t}
    {gr : n.diagram.spinGenerators t × Flavour.minus.levels → ℤ} {c : ℚ}
    (h : n.IsMinusGrading deg gr c) : Commute n.chainU n.chainDifferential :=
  have : Finite n.diagram.Generator := AnalyticBridge.finite_generator n.diagram
  (exists_isGradedBy hY h).choose_spec.1.commute Flavour.minus

/-- **A local map along moves**: a composite homotopic to a map of degree zero. -/
theorem exists_isLocalMap_of_moves (hY : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier)
    (S : IsConjugationSystem Flavour.minus t) {n m : FloerVertex X Flavour.minus t}
    {gr : n.diagram.spinGenerators t × Flavour.minus.levels → ℤ} {c : ℚ}
    {gr' : m.diagram.spinGenerators t × Flavour.minus.levels → ℤ} {c' : ℚ}
    (h : n.IsMinusGrading deg gr c) (h' : m.IsMinusGrading deg gr' c') {k : ℤ} (hc : c = c' + k)
    {ι : n.Chains →ₗ[ZMod 2] n.Chains} {ι' : m.Chains →ₗ[ZMod 2] m.Chains}
    (hι : n.IsConjugationMap ι) (hι' : m.IsConjugationMap ι')
    (hι0 : n.HasDegree deg n 0 ι) (hι0' : m.HasDegree deg m 0 ι')
    {Φ Φ₀ : n.Chains →ₗ[ZMod 2] m.Chains} (hΦ : IsChainMoveComposite n m Φ)
    (he : n.AreHomotopic m Φ Φ₀) (h0 : n.HasDegree deg m 0 Φ₀) :
    ∃ K, Involutive.LocalMap.IsLocalMap n.chainU n.chainDifferential ι gr
      m.chainU m.chainDifferential ι' gr' k Φ₀ K := by
  have hΦ₀ : IsHomogeneous gr gr' k Φ₀ := by
    simpa using (hasDegree_iff h h' hc (k := 0) Φ₀).1 (by exact_mod_cast h0)
  have hιh : IsHomogeneous gr gr 0 ι := (hasDegree_iff_self h ι).1 (by exact_mod_cast hι0)
  have hι'h : IsHomogeneous gr' gr' 0 ι' := (hasDegree_iff_self h' ι').1 (by exact_mod_cast hι0')
  have hιc := (S.homotopic_of_isConjugationMap hι hι).1
  have hιc' := (S.homotopic_of_isConjugationMap hι' hι').1
  have hnat : n.AreHomotopic m (Φ₀ ∘ₗ ι) (ι' ∘ₗ Φ₀) :=
    ((he.symm.comp_right hιc).trans (S.natural hι hι' hΦ)).trans (he.comp_left hιc')
  obtain ⟨K, hK, hKU, hKe⟩ := Involutive.exists_homotopy_of_areEquivariantlyHomotopic
    (isHomogeneous_chainU h) (isHomogeneous_chainU h') (isHomogeneous_chainDifferential hY h)
    (isHomogeneous_chainDifferential hY h')
    (zero_add k ▸ Involutive.LocalMap.isHomogeneous_comp hιh hΦ₀)
    (add_zero k ▸ Involutive.LocalMap.isHomogeneous_comp hΦ₀ hι'h) hnat
  obtain ⟨Ψ, hΨ⟩ := S.exists_composite m n
  obtain ⟨-, hΨc, hl, hr⟩ := S.isHomotopyInverse hΦ hΨ
  obtain ⟨-, -, H, -, hH⟩ := ((he.symm.comp_left hΨc).trans hl)
  obtain ⟨-, -, H', -, hH'⟩ := ((he.symm.comp_right hΨc).trans hr)
  obtain ⟨hfU, hfδ⟩ := he.2.1
  refine ⟨K, Involutive.LocalMap.IsLocalMap.of_homotopyEquiv (g := Ψ) (H := H) (H' := H')
    (commute_chainU hY h) (LinearMap.congr_fun hfU) hKU (LinearMap.congr_fun hfδ)
    (LinearMap.congr_fun hΨc.1) (LinearMap.congr_fun hΨc.2) hKe hΦ₀ hK
    (fun v => ?_) fun v => ?_⟩
  · exact (ZModModule.sub_eq_add (Ψ (Φ₀ v)) v).symm.trans (LinearMap.congr_fun hH v)
  · exact (ZModModule.sub_eq_add (Φ₀ (Ψ v)) v).symm.trans (LinearMap.congr_fun hH' v)

end FloerTheory.InvolutiveCobordism
