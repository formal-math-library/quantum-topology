/-
Every vertex of positive genus is related to one on a strongly admissible diagram.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.OneSurface.Proofs.SystemSteps
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceRelations.Proofs.WoundPair

/-!
# Strongly admissible vertices

The circles of a vertex of positive genus and a wound system in general position form a table of
systems on the Riemann surface of the vertex.  The triangle steps in the table relate the vertex to
one on a strongly admissible diagram with the same complex structure.

## Main definitions

* `FurtherProofs.FloerNaturality.vertexTable`: tables on the Riemann surface of a vertex.

## Main results

* `FurtherProofs.FloerNaturality.IsSurfaceRelation.exists_stronglyAdmissible`: the vertex.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.MOV HeegaardFloer.CurveFamily
open FurtherTheory.FloerNaturality.OneSurface FurtherTheory.FloerNaturality.OneSurface.SystemTable
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} (n : FloerVertex X f s)
  (hg : 0 < n.diagram.genus)

/-- **Tables on the Riemann surface of a vertex.** -/
abbrev vertexTable {N : ℕ} (hN : 2 ≤ N) (L : Fin N → Prop)
    (c : Fin N → Fin (n.diagram.genus + 1 - 1) → Circle → n.diagram.Surface)
    (hc : ∀ i, IsSystem {n.diagram.basepoint} (c i)) (hx : ∀ i j, i ≠ j → Crosses (c i) (c j))
    (h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
      range (c i m) ∩ range (c j m') ∩ range (c l m'') = ∅)
    (hpair : ∀ i j, L i → ¬L j → (n.stage hg).IsSystemPair (c i) (c j))
    (hsph : ∀ i j, L i → ¬L j →
      ∀ u v : ℂ → SymmetricProductSpace n.diagram.Surface (n.diagram.genus + 1 - 1),
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n.diagram.genus + 1 - 1) → ℂ) u →
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n.diagram.genus + 1 - 1) → ℂ) v →
        (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
        u 0 ∈ torus (range ∘ c i) ∩ torus (range ∘ c j) → ∀ z, u z = u 0) : SystemTable X N where
  two_le := hN
  genus := n.diagram.genus
  circles_pos := by omega
  lowerBody := closure (n.stage hg).side
  upperBody := (n.stage hg).sideᶜ
  Surface := n.diagram.Surface
  isOfType := (AnalyticBridge.pointed n.diagram (by omega)).isOfType
  inclusion := n.diagram.inclusion
  curve := c
  IsLower := L
  basepoint := n.diagram.basepoint
  inclusion_basepoint := n.inclusion_basepoint
  curve_isSmoothEmbedding i m := (hc i).isSmoothEmbedding m
  curve_disjoint i := (hc i).disjoint
  transverse i j hij m m' := hx i j hij m m'
  no_triple_point := h3
  basepoint_notMem i := by
    simp only [mem_iUnion, not_exists]
    exact fun m hm => disjoint_left.1 ((hc i).disjoint_avoid m) hm rfl
  component i p hp := by
    refine (hc i).isPreconnected_compl.subset_connectedComponentIn hp subset_rfl ?_
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    exact fun m hm => disjoint_left.1 ((hc i).disjoint_avoid m) hm rfl
  isDiagram i j hi hj := (hpair i j hi hj).stage.isComplexHeegaardDiagram (n.isOver_stage hg).isSide
  sphere_eq_const := hsph

variable {n}

/-- **Every vertex of positive genus is related to one on a strongly admissible diagram.** -/
theorem IsSurfaceRelation.exists_stronglyAdmissible {p q : Set (Set (Set X.carrier))}
    {R : FloerVertex X f s → FloerVertex X f s → Prop}
    (hR : IsSurfaceRelation n.diagram.lowerBody p q R)
    (hn : HasCirclesIn n.diagram.lowerBody p q n.diagram)
    (hqp : HasWoundSystems (n.stage hg) f s q p) (hgen : HasGeneralPosition (n.stage hg) p q) :
    ∃ n' : FloerVertex X f s, HasCirclesIn n.diagram.lowerBody p q n'.diagram ∧
      n'.diagram.IsAdmissibleFor .minus s ∧ R n n' ∧ R n' n := by
  have hover := n.isOver_stage hg
  have hside := hover.isSide
  have hw : (n.stage hg).map '' range (n.stage hg).diagram.w = {X.basepoint} := by
    rw [hover.basepoint_eq, n.inclusion_basepoint]
  have g := (n.stage hg).isSystemPair_self
  have hadm : g.stage.IsAdmissibleFor X.orientation f s :=
    Stage.IsOver.stage_isAdmissibleFor (A := g.stage) ⟨hover.1, hover.2, hover.3, hover.4, hover.5⟩
      hside
  obtain ⟨c, g', hcq, hstr, hbc, h3, heq, htri, hsph⟩ :=
    exists_woundPair hqp hgen hw (g := g) hn.lower_mem hn.upper_mem hadm
  have hpt : {n.diagram.basepoint} ⊆ range (n.stage hg).diagram.w :=
    singleton_subset_iff.2 ⟨(0 : Fin 1), rfl⟩
  have hkey : ∀ m m' m'' x, x ∈ range (n.diagram.lower m) → x ∈ range (n.diagram.upper m') →
      x ∉ range (c m'') := fun m m' m'' x h h' h'' => (h3 m m' m'').le ⟨⟨h, h'⟩, h''⟩
  let T := vertexTable n hg (N := 3) (by norm_num) (· = 0) ![n.diagram.lower, n.diagram.upper, c]
    (fun i => by
      fin_cases i
      exacts [g.lower.mono hpt, g.upper.mono hpt, g'.upper.mono hpt])
    (fun i j hij => by
      fin_cases i <;> fin_cases j
      exacts [absurd rfl hij, g.crosses, g'.crosses, crosses_symm g.crosses, absurd rfl hij, hbc,
        crosses_symm g'.crosses, crosses_symm hbc, absurd rfl hij])
    (fun i j l hij hjl hil m m' m'' => eq_empty_of_forall_notMem fun x ⟨⟨h, h'⟩, h''⟩ => by
      fin_cases i <;> fin_cases j <;> fin_cases l <;>
        first
        | exact absurd rfl hij
        | exact absurd rfl hjl
        | exact absurd rfl hil
        | exact hkey _ _ _ x h h' h''
        | exact hkey _ _ _ x h h'' h'
        | exact hkey _ _ _ x h' h h''
        | exact hkey _ _ _ x h' h'' h
        | exact hkey _ _ _ x h'' h h'
        | exact hkey _ _ _ x h'' h' h)
    (fun i j hi hj => by
      subst hi
      fin_cases j
      exacts [absurd rfl hj, g, g'])
    (fun i j hi hj => by
      subst hi
      fin_cases j
      exacts [absurd rfl hj, n.diagram.sphere_eq_const, hsph])
  obtain ⟨Δ⟩ := T.multiDiagram.nonempty_multiAnalyticData
  have h0 : T.IsLower 0 := rfl
  have h1 : ¬T.IsLower 1 := show ¬(1 : Fin 3) = 0 by decide
  have h2 : ¬T.IsLower 2 := show ¬(2 : Fin 3) = 0 by decide
  have o₁ : g.stage.IsOver (record Δ h0 h1) := ⟨rfl, rfl, rfl, rfl, hw.trans (by
    rw [← n.inclusion_basepoint])⟩
  have o₂ : g'.stage.IsOver (record Δ h0 h2) := ⟨rfl, rfl, rfl, rfl, hw.trans (by
    rw [← n.inclusion_basepoint])⟩
  obtain ⟨J₁, hJ₁⟩ := FloerTheory.GenericPaths.nonempty_genericPaths (record Δ h0 h1)
  obtain ⟨J₂, hJ₂⟩ := FloerTheory.GenericPaths.nonempty_genericPaths (record Δ h0 h2)
  let m₁ : FloerVertex X f s := vertex Δ h0 h1 (o₁.isAdmissibleFor hadm) hJ₁
  let m₂ : FloerVertex X f s := vertex Δ h0 h2 (o₂.isAdmissibleFor (hstr.isAdmissibleFor f)) hJ₂
  have k₁ : HasCirclesIn n.diagram.lowerBody p q m₁.diagram :=
    ⟨hover.lowerBody_eq.symm, hn.lower_mem, hn.upper_mem⟩
  have k₂ : HasCirclesIn n.diagram.lowerBody p q m₂.diagram :=
    ⟨hover.lowerBody_eq.symm, hn.lower_mem, hcq⟩
  have hI : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram m₁.diagram
      (Homeomorph.refl _) :=
    ⟨rfl, (image_id _).trans hover.lowerBody_eq, (image_id _).trans hover.upperBody_eq, rfl,
      congrArg range (funext fun _ => image_id _), congrArg range (funext fun _ => image_id _), rfl⟩
  have e₁ : R n m₁ :=
    hR.of_isImageDiagram hg hn k₁ hI mdifferentiable_id mdifferentiable_id
  have e₁' : R m₁ n :=
    hR.of_isImageDiagram hg k₁ hn (isImageDiagram_symm hI) mdifferentiable_id mdifferentiable_id
  have htri' : IsAdmissibleForPairings (T.lowerBody ∩ T.upperBody) (T.circles 0) (T.circles 1)
      (T.circles 2) (T.inclusion T.basepoint) (T.pairing s 0 1) (fun _ k => k = 0)
      (T.pairing s 0 2) f := by
    rw [T.inclusion_basepoint]
    exact htri
  have e₂ : R m₁ m₂ := hR.of_upper k₁ k₂
    (upperStep Δ h0 h1 h2 (by decide) (heq (0 : Fin 1)).1 htri' hJ₁.1 hJ₂.1)
  have e₂' : R m₂ m₁ := hR.of_upper k₂ k₁
    (upperStep Δ h0 h2 h1 (by decide) (heq (0 : Fin 1)).2 (isAdmissibleForPairings_swap htri')
      hJ₂.1 hJ₁.1)
  exact ⟨m₂, k₂, o₂.isAdmissibleFor (hstr.isAdmissibleFor .minus), hR.trans e₁ e₂,
    hR.trans e₂' e₁'⟩

end FurtherProofs.FloerNaturality

end
