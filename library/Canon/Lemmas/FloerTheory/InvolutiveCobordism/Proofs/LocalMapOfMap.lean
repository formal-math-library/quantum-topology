/-
The local map of a chain map of degree zero that commutes with the conjugation maps up to homotopy.
-/
import Canon.Lemmas.FloerTheory.InvolutiveCobordism.OneTowerMaps
import Canon.Lemmas.FloerTheory.InvolutiveCobordism.Proofs.VertexMaps
import Canon.Lemmas.HeegaardFloer.Involutive.Levels

/-!
# The local map of a cobordism map

Between vertices of rational homology spheres whose `HF^∞` is one tower, an equivariant chain map
of degree zero that commutes with the maps `ι` up to an equivariant homotopy, and carries one
cycle to a cycle that no power of `U` bounds, is a local map; its degree in the integral gradings
is the difference of their shifts, which is then an integer.

## Main results

* `FloerTheory.InvolutiveCobordism.hasOneTower_vertex`: the tower of `CF⁻` at a vertex.
* `FloerTheory.InvolutiveCobordism.exists_isLocalMap_of_map`: the local map.
-/

open scoped Manifold ContDiff Polynomial LaurentPolynomial
open Set HeegaardFloer FloerAnalysis
open KnotFloer (IsHomogeneous)

noncomputable section

namespace FloerTheory.InvolutiveCobordism

variable {X X' : BasedThreeManifold} {s : X.SpinClass} {s' : X'.SpinClass} {deg : DegreeFamily}

/-- With `∂∞ ∂∞ = 0` and one tower on `CF^∞`, the minus complex at a vertex has one tower. -/
theorem hasOneTower_vertex (hY : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier)
    {n : FloerVertex X Flavour.minus s}
    {gr : n.diagram.spinGenerators s × Flavour.minus.levels → ℤ} {c : ℚ}
    (h : n.IsMinusGrading deg gr c)
    (hinfinity : levelDifferential (FloerVertex.vertexCounts n) Flavour.infinity.levels ∘ₗ
        levelDifferential (FloerVertex.vertexCounts n) Flavour.infinity.levels = 0 ∧
      Nonempty (levelHomology (FloerVertex.vertexCounts n) Flavour.infinity.levels
        ≃ₗ[(ZMod 2)[X]] (ZMod 2)[T;T⁻¹])) :
    HasOneTower n.chainU n.chainDifferential := by
  obtain ⟨M, H, -⟩ := exists_isGradedBy hY h
  have : Finite n.diagram.Generator := AnalyticBridge.finite_generator n.diagram
  obtain ⟨e₁⟩ := InvolutiveCone.localized_minus_equiv H.finite H.eq_zero_of_neg hinfinity.1
  obtain ⟨e₂⟩ := hinfinity.2
  obtain ⟨e₃⟩ := InvolutiveCone.nonempty_equiv_localization
  exact ⟨(e₁.trans e₂).trans e₃⟩

/-- **The local map of a map of degree zero.** -/
theorem exists_isLocalMap_of_map (hY : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier)
    (hY' : Manifold3.IsRationalHomologySphere (𝓡 3) X'.carrier)
    {n : FloerVertex X Flavour.minus s} {m : FloerVertex X' Flavour.minus s'}
    {gr : n.diagram.spinGenerators s × Flavour.minus.levels → ℤ} {c : ℚ}
    {gr' : m.diagram.spinGenerators s' × Flavour.minus.levels → ℤ} {c' : ℚ}
    (h : n.IsMinusGrading deg gr c) (h' : m.IsMinusGrading deg gr' c')
    (he : HasOneTower n.chainU n.chainDifferential) (he' : HasOneTower m.chainU m.chainDifferential)
    {ι : n.Chains →ₗ[ZMod 2] n.Chains} {ι' : m.Chains →ₗ[ZMod 2] m.Chains}
    (hι0 : n.HasDegree deg n 0 ι) (hι0' : m.HasDegree deg m 0 ι')
    {F : n.Chains →ₗ[ZMod 2] m.Chains}
    (hF : IsEquivariantChainMap n.chainU n.chainDifferential m.chainU m.chainDifferential F)
    (hnat : AreEquivariantlyHomotopic n.chainU n.chainDifferential m.chainU m.chainDifferential
      (F ∘ₗ ι) (ι' ∘ₗ F))
    (hF0 : n.HasDegree deg m 0 F) {x : n.Chains} (hx : n.chainDifferential x = 0)
    (hnt : ∀ k : ℕ, (m.chainU ^ k) (F x) ∉ LinearMap.range m.chainDifferential) :
    ∃ (t : ℤ) (K : n.Chains →ₗ[ZMod 2] m.Chains), c = c' + t ∧
      Involutive.LocalMap.IsLocalMap n.chainU n.chainDifferential ι gr
        m.chainU m.chainDifferential ι' gr' t F K := by
  obtain ⟨p, q, hq⟩ : ∃ p q, q ∈ (F (Finsupp.single p 1)).support := by
    by_contra! hno
    refine hnt 0 ?_
    have : F = 0 := Finsupp.lhom_ext' fun p => LinearMap.ext_ring <|
      Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun q hq => hno p q hq)
    rw [this, LinearMap.zero_apply, map_zero]
    exact zero_mem _
  have hdeg := hF0 p q hq
  rw [degree_eq h, degree_eq h', add_zero] at hdeg
  have hc : c = c' + ((gr' q - gr p : ℤ) : ℚ) := by push_cast; linarith
  have hFh : IsHomogeneous gr gr' (gr' q - gr p) F := by
    simpa using (hasDegree_iff h h' hc (k := 0) F).1 (by exact_mod_cast hF0)
  have hιh : IsHomogeneous gr gr 0 ι := (hasDegree_iff_self h ι).1 (by exact_mod_cast hι0)
  have hι'h : IsHomogeneous gr' gr' 0 ι' := (hasDegree_iff_self h' ι').1 (by exact_mod_cast hι0')
  obtain ⟨K, hK, hKU, hKe⟩ := Involutive.exists_homotopy_of_areEquivariantlyHomotopic
    (isHomogeneous_chainU h) (isHomogeneous_chainU h') (isHomogeneous_chainDifferential hY h)
    (isHomogeneous_chainDifferential hY' h')
    (zero_add (gr' q - gr p) ▸ Involutive.LocalMap.isHomogeneous_comp hιh hFh)
    (add_zero (gr' q - gr p) ▸ Involutive.LocalMap.isHomogeneous_comp hFh hι'h) hnat
  exact ⟨gr' q - gr p, K, hc, isLocalMap_of_nontorsion he he' (commute_chainU hY h)
    (commute_chainU hY' h') (isHomogeneous_chainU h) (isHomogeneous_chainU h')
    (isHomogeneous_chainDifferential hY h) (isHomogeneous_chainDifferential hY' h')
    (LinearMap.congr_fun hF.1) (LinearMap.congr_fun hF.2) hKU hKe hFh hK hx hnt⟩

end FloerTheory.InvolutiveCobordism
