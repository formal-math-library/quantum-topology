/-
Conjugation carries composites along chains of moves to composites.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.BasedDiffeomorphism
import Canon.Lemmas.HeegaardFloer.Conjugation.Eta
import Canon.Lemmas.HeegaardFloer.Conjugation.System
import Canon.Lemmas.HeegaardFloer.Conjugation.Vertices

/-!
# From moves to composites along moves

Two conjugates of one vertex are joined by a tautological move whose chain map intertwines the two
maps `η`.  So, when composites are unique up to homotopy and conjugates exist, it is enough that
conjugation carries the chain map of each single move to a composite, for some conjugates of its
ends: induction along the chain gives it for all composites and all conjugates, which makes the
complexes an `FloerAnalysis.IsConjugationSystem`.

## Main results

* `FloerAnalysis.FloerVertex.IsConjugate.exists_composite_conjugationIso`: two conjugates of one
  vertex are joined by a composite under which the maps `η` correspond.
* `FloerAnalysis.IsConjugationSystem.of_moves`: a conjugation system from the single moves.
-/

open scoped Manifold ContDiff
open HeegaardFloer

noncomputable section

namespace FloerAnalysis

variable {X : BasedThreeManifold} {f : Flavour}

namespace FloerVertex.IsConjugate

variable {s s' : X.SpinClass}  {n : FloerVertex X f s}
  {n' n'' : FloerVertex X f s'} {h : n.diagram.Surface ≃ₜ n'.diagram.Surface}
  {k : n.diagram.Surface ≃ₜ n''.diagram.Surface}

/-- The relabelling between two conjugates of one vertex is `η` back and then `η`. -/
theorem conjugationIso_trans (hc : n.IsConjugate n' h) (hc' : n.IsConjugate n'' k)
    (hs : SmoothEulerStructure.conj s = s') (hs' : SmoothEulerStructure.conj s' = s) :
    n'.carryTuples n'' (h.symm.trans k) =
      n.conjugationIso n'' k ∘ₗ n'.conjugationIso n h.symm := by
  obtain ⟨e, he, he'⟩ := hc.symm.exists_equiv hs' hs
  obtain ⟨d, hd, hd'⟩ := hc'.exists_equiv hs hs'
  have hed : ∀ y z, Carries (h.symm.trans k) y.1.1 z.1.1 ↔ z = e.trans d y := fun y z => by
    have hy : Carries (k ∘ h.symm) y.1.1 (d (e y)).1.1 :=
      ((he y _).2 rfl).trans ((hd _ _).2 rfl)
    refine ⟨fun hyz => Subtype.ext (Subtype.ext (Carries.unique hyz hy)), ?_⟩
    rintro rfl
    exact hy
  rw [he', hd', carryTuples_eq_lmapDomain (e.trans d) hed]
  exact Finsupp.lmapDomain_comp (ZMod 2) (ZMod 2) (Prod.map (⇑e) id) (Prod.map (⇑d) id)

/-- **Two conjugates of one vertex** are joined by a composite along moves, the tautological map of
the identity of the manifold, which carries the one map `η` to the other. -/
theorem exists_composite_conjugationIso (hc : n.IsConjugate n' h)
    (hc' : n.IsConjugate n'' k) (hs : SmoothEulerStructure.conj s = s')
    (hs' : SmoothEulerStructure.conj s' = s) :
    ∃ Θ, IsChainMoveComposite n' n'' Θ ∧
      Θ ∘ₗ n.conjugationIso n' h = n.conjugationIso n'' k := by
  have ht := hc.isTransport hc'
  have hΘ : IsEquivariantChainMap n'.chainU n'.chainDifferential n''.chainU n''.chainDifferential
      (n'.carryTuples n'' (h.symm.trans k)) := by
    rw [hc.conjugationIso_trans hc' hs hs']
    exact (hc'.isEquivariantChainMap_conjugationIso hs hs').comp
      (hc.symm.isEquivariantChainMap_conjugationIso hs' hs)
  refine ⟨_, .move (.tautological n' n'' (BasedDiffeomorphism.id X)
    (BasedDiffeomorphism.isIsotopicToId_id X) ⟨_, ht⟩) _ ⟨_, ht, hΘ.homotopic⟩, ?_⟩
  rw [hc.conjugationIso_trans hc' hs hs', LinearMap.comp_assoc, hc.conjugationIso_comp hs hs',
    LinearMap.comp_id]

end FloerVertex.IsConjugate

variable {s : X.SpinClass}

/-- **A conjugation system from the single moves.**  For a self-conjugate `s`, if composites exist
and are unique up to homotopy, conjugates exist, and the chain map of every move is carried by
`η` at some conjugates of its two ends to a composite, then conjugation acts on composites. -/
theorem IsConjugationSystem.of_moves (hs : SmoothEulerStructure.conj s = s)
    (hex : ∀ n n' : FloerVertex X f s, ∃ Φ, IsChainMoveComposite n n' Φ)
    (huniq : ∀ (n n' : FloerVertex X f s) Φ Φ', IsChainMoveComposite n n' Φ →
      IsChainMoveComposite n n' Φ' → n.AreHomotopic n' Φ Φ')
    (hconj : ∀ n : FloerVertex X f s, ∃ (n' : FloerVertex X f s) (h : _), n.IsConjugate n' h)
    (hmove : ∀ (n m : FloerVertex X f s) (μ : ElementaryMove n m) φ, μ.IsChainMap φ →
      ∃ (n' m' : FloerVertex X f s) (h : _) (k : _) (Φ' : n'.Chains →ₗ[ZMod 2] m'.Chains),
        n.IsConjugate n' h ∧ m.IsConjugate m' k ∧ IsChainMoveComposite n' m' Φ' ∧
          n.AreHomotopic m' (Φ' ∘ₗ n.conjugationIso n' h) (m.conjugationIso m' k ∘ₗ φ)) :
    IsConjugationSystem f s := by
  refine ⟨hex, huniq, hconj, fun n n' h hc =>
    ⟨hc.isEquivariantChainMap_conjugationIso hs hs, h.symm, hc.symm,
      hc.conjugationIso_comp hs hs⟩, ?_⟩
  intro n n' m m' h k Φ hc hk hΦ
  have chainMap : ∀ {a b : FloerVertex X f s} {Φ : a.Chains →ₗ[ZMod 2] b.Chains},
      IsChainMoveComposite a b Φ →
        IsEquivariantChainMap a.chainU a.chainDifferential b.chainU b.chainDifferential Φ :=
    fun hΦ => (huniq _ _ _ _ hΦ hΦ).1
  induction hΦ generalizing n' m' with
  | refl a =>
    obtain ⟨Θ, hΘ, e⟩ := hc.exists_composite_conjugationIso hk hs hs
    refine ⟨Θ, hΘ, ?_⟩
    rw [e, LinearMap.comp_id]
    exact (hk.isEquivariantChainMap_conjugationIso hs hs).homotopic
  | @move a b μ φ hφ =>
    obtain ⟨a', b', i, j, Φ', ha, hb, hΦ', e⟩ := hmove a b μ φ hφ
    obtain ⟨Θ, hΘ, eΘ⟩ := hc.exists_composite_conjugationIso ha hs hs
    obtain ⟨Ξ, hΞ, eΞ⟩ := hb.exists_composite_conjugationIso hk hs hs
    refine ⟨Ξ ∘ₗ (Φ' ∘ₗ Θ), (hΘ.trans hΦ').trans hΞ, ?_⟩
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc, eΘ, ← eΞ, LinearMap.comp_assoc]
    exact e.comp_left (chainMap hΞ)
  | @symm a b φ hφ ψ hψ ih =>
    obtain ⟨Θ, hΘ, eΘ⟩ := ih m' n' k h hk hc
    obtain ⟨Θ', hΘ'⟩ := hex n' m'
    refine ⟨Θ', hΘ', ?_⟩
    have hη := hc.isEquivariantChainMap_conjugationIso hs hs
    have hη' := hk.isEquivariantChainMap_conjugationIso hs hs
    have h₁ := (hψ.2.2.2.symm.comp_left hη).comp_left (chainMap hΘ')
    have h₂ := (eΘ.symm.comp_right hψ.2.1).comp_left (chainMap hΘ')
    have h₃ := (huniq _ _ _ _ (hΘ.trans hΘ') (.refl m')).comp_right (hη'.comp hψ.2.1)
    simp only [LinearMap.comp_id, LinearMap.id_comp, LinearMap.comp_assoc] at h₁ h₂ h₃
    exact h₁.trans (h₂.trans h₃)
  | @trans a b c φ φ' hφ hφ' ih ih' =>
    obtain ⟨b', j, hb⟩ := hconj b
    obtain ⟨Θ, hΘ, eΘ⟩ := ih n' b' h j hc hb
    obtain ⟨Θ', hΘ', eΘ'⟩ := ih' b' m' j k hb hk
    refine ⟨Θ' ∘ₗ Θ, hΘ.trans hΘ', ?_⟩
    have h₁ := eΘ.comp_left (chainMap hΘ')
    have h₂ := eΘ'.comp_right (chainMap hφ)
    simp only [LinearMap.comp_assoc] at h₁ h₂ ⊢
    exact h₁.trans h₂

end FloerAnalysis
