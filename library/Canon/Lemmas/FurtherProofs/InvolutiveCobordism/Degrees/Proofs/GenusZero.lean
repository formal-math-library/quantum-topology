import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Diffeomorph
import Canon.Lemmas.FloerTheory.InvolutiveCobordism.Intertwiner
import Canon.Lemmas.FloerTheory.InvolutiveCobordism.Proofs.SingleGenerator
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.SpinPlusInvariance

/-!
# Vertices without circles

A diagram without circles presents the three-sphere and has one generator.  A homotopy equivalence
between two vertices with one generator of degree zero is bijective, so it carries top degree to top
degree and has degree zero.

## Main results

* `FurtherProofs.InvolutiveCobordism.nonempty_diffeomorph_sphere_of_genus_eq_zero`: the
  three-sphere.
* `FurtherProofs.InvolutiveCobordism.hasDegree_zero_of_subsingleton`: no shift between single
  generators.
-/

open scoped Manifold ContDiff
open Metric HeegaardFloer FloerAnalysis FloerTheory

noncomputable section

namespace FurtherProofs.InvolutiveCobordism

variable {X : BasedThreeManifold} {s : X.SpinClass} {deg : DegreeFamily}
  {n m : FloerVertex X Flavour.minus s}
  {gr : n.diagram.spinGenerators s × Flavour.minus.levels → ℤ} {c : ℚ}
  {gr' : m.diagram.spinGenerators s × Flavour.minus.levels → ℤ} {c' : ℚ}

/-- **A manifold with a diagram without circles is the three-sphere.** -/
theorem nonempty_diffeomorph_sphere_of_genus_eq_zero
    {D : AnalyticDiagram X.orientation} (h0 : D.genus = 0) :
    Nonempty (X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have hs := D.isDiagram.complexStructure.isHeegaardSplitting
  rw [h0] at hs
  have : ConnectedSpace X.carrier := hs.connectedSpace
  obtain ⟨G⟩ := hs.nonempty_homeomorph_sphere
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    G.surjective.connectedSpace G.continuous
  exact Canon.nonempty_diffeomorph_of_homeomorph X.orientation.toOther
    (Manifold.sphereOrientation 3).toOther G

/-- Without circles there is at most one generator. -/
theorem subsingleton_generator_of_genus_eq_zero (hg : n.diagram.genus = 0) :
    Subsingleton n.diagram.Generator := by
  obtain ⟨-, ⟨hone⟩⟩ :=
    gradingIndeterminacy_eq_zero_of_genus_eq_zero hg (n.diagram.spinGenerators s)
  exact ⟨fun x y => (hone.uniq x).trans (hone.uniq y).symm⟩

/-- **No shift between single generators**: a map with a degree and a homotopy inverse between
vertices with one generator each, of degree zero, has degree zero. -/
theorem hasDegree_zero_of_subsingleton
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier)
    (hn : Subsingleton n.diagram.Generator) (hm : Subsingleton m.diagram.Generator)
    (hn0 : ∀ x ∈ n.diagram.spinGenerators s, deg n.diagram x = 0)
    (hm0 : ∀ x ∈ m.diagram.spinGenerators s, deg m.diagram x = 0)
    (h : n.IsMinusGrading deg gr c) (h' : m.IsMinusGrading deg gr' c')
    {φ : n.Chains →ₗ[ZMod 2] m.Chains} {ψ : m.Chains →ₗ[ZMod 2] n.Chains}
    (hinv : n.IsHomotopyInverse m φ ψ) {k : ℚ} (hk : n.HasDegree deg m k φ) :
    n.HasDegree deg m 0 φ := by
  classical
  by_cases hne : (n.diagram.spinGenerators s).Nonempty ∧ (m.diagram.spinGenerators s).Nonempty
  swap
  · exact fun p q _ => absurd ⟨⟨p.1.1, p.1.2⟩, ⟨q.1.1, q.1.2⟩⟩ hne
  obtain ⟨hδ, -, top, hN, hval⟩ :=
    InvolutiveCobordism.exists_top_of_subsingleton hY hn hne.1 hn0 h
  obtain ⟨hδ', -, top', hN', hval'⟩ :=
    InvolutiveCobordism.exists_top_of_subsingleton hY hm hne.2 hm0 h'
  obtain ⟨-, -, ⟨-, -, K, -, hK⟩, ⟨-, -, K', -, hK'⟩⟩ := hinv
  rw [hδ, LinearMap.zero_comp, LinearMap.comp_zero, add_zero, sub_eq_zero] at hK
  rw [hδ', LinearMap.zero_comp, LinearMap.comp_zero, add_zero, sub_eq_zero] at hK'
  have hdeg : ∀ p q, q ∈ (φ (Finsupp.single p 1)).support →
      (gr' q : ℚ) + c' = gr p + c + k := fun p q hq => by
    rw [← InvolutiveCobordism.degree_eq h, ← InvolutiveCobordism.degree_eq h']
    exact hk p q hq
  -- the image of the top pair bounds the shift above
  obtain ⟨q, hq⟩ : (φ (Finsupp.single top 1)).support.Nonempty := by
    refine Finsupp.support_nonempty_iff.2 fun e => ?_
    have e' : ψ (φ (Finsupp.single top 1)) = Finsupp.single top 1 := LinearMap.congr_fun hK _
    exact one_ne_zero (Finsupp.single_eq_zero.1
      (e'.symm.trans ((congrArg ψ e).trans (map_zero ψ))))
  have hle : k ≤ 0 := by
    have := hdeg top q hq
    have hq' : (gr' q : ℚ) ≤ gr' top' := by exact_mod_cast hN' q
    linarith
  -- the top pair of the target is met, which bounds it below
  obtain ⟨p, -, hp⟩ := InvolutiveCobordism.exists_mem_support_comp ψ φ (a := top') (c := top') <|
    Finsupp.mem_support_iff.2 <| ((congrArg (fun v : _ →₀ ZMod 2 => v top')
      (LinearMap.congr_fun hK' (Finsupp.single top' 1))).trans Finsupp.single_eq_same).trans_ne
        one_ne_zero
  have hge : 0 ≤ k := by
    have := hdeg p top' hp
    have hp' : (gr p : ℚ) ≤ gr top := by exact_mod_cast hN p
    linarith
  rwa [le_antisymm hle hge] at hk

end FurtherProofs.InvolutiveCobordism

end
