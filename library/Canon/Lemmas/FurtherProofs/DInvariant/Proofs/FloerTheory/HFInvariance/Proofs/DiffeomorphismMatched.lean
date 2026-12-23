import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Proofs.BiholomorphMatched
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Proofs.LocalStep

/-!
# Diffeomorphic placed diagrams are matched

A pointed diffeomorphism over the space gives a deformation of the complex structure of the first
diagram with ends biholomorphic to the two.  The matchings near each parameter compose along the
line, which is connected, and with those of the ends they match the two placed sets (Ozsváth and
Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*, Theorem 6.1).

## Main results

* `FurtherProofs.DInvariant.HeegaardFloer.signedMatched_deformedPlaced`: any two parameters of a
  deformation.
* `FurtherProofs.DInvariant.HeegaardFloer.signedMatched_of_isPointedDiffeomorphism`: diffeomorphic
  placed diagrams. -/

open scoped Manifold ContDiff Topology

open Set Function Filter FloerAnalysis FloerAnalysis.FlavourLevels FloerAnalysis.SymFamily

open HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport HeegaardFloer.CurveFamily

noncomputable section

namespace FurtherProofs.DInvariant.HeegaardFloer

open _root_.HeegaardFloer

variable {Y : Type} [TopologicalSpace Y] {f : Flavour}

/-- Biholomorphic placed diagrams are matched in the direction of the biholomorphism too. -/
theorem signedMatched_of_biholomorph' {P Q : PlacedSet Y}
    (σ : P.diagram.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.diagram.Surface)
    (hl : range (fun i => range (σ ∘ P.diagram.lower i)) = range (range ∘ Q.diagram.lower))
    (hu : range (fun i => range (σ ∘ P.diagram.upper i)) = range (range ∘ Q.diagram.upper))
    (hw : σ '' range P.diagram.w = range Q.diagram.w) (hk : P.diagram.k = 1)
    (himg : IsImageSet σ P.gens Q.gens)
    (hemb : Topology.IsEmbedding P.map) (hmap : Q.map ∘ σ = P.map)
    (hlow : Q.lowerBody = P.lowerBody) (hup : Q.upperBody = P.upperBody)
    (hP : IsClassClosed P.diagram P.gens) (hPf : AdmitsFlavour P.diagram P.gens f)
    (hQ : IsClassClosed Q.diagram Q.gens) (hQf : AdmitsFlavour Q.diagram Q.gens f) :
    SignedMatched f P Q := by
  obtain ⟨hl', hu', hw', hk', himg', hemb', hmap'⟩ :=
    biholomorph_symm_hypotheses σ hl hu hw hk himg hemb hmap
  exact signedMatched_of_biholomorph σ.symm hl' hu' hw' hk' himg' hemb' hmap' hlow.symm hup.symm
    hQ hQf hP hPf

variable {D₀ : PointedDiagram} {S' : Type} [TopologicalSpace S'] [ChartedSpace ℂ S']
  [RiemannSurface S'] (F : Beltrami.Deformation D₀.Surface S')

/-- A deformed set has a generator where the first set has one. -/
theorem nonempty_deformedSet_iff {V : Set D₀.Generator} (t : ℝ) :
    (deformedSet F V t).Nonempty ↔ V.Nonempty := by
  refine ⟨fun ⟨y, x, hx, _⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ?_⟩
  exact ⟨_, (mem_iff_pushGenerator_mem_deformedSet F V t x).1 hx⟩

/-- **Any two parameters of a deformation are matched**, with a strong antichain in every flavour
and with an antichain for hat. -/
theorem signedMatched_deformedPlaced (hk : D₀.k = 1) (lb ub : Set Y) (ι : D₀.Surface → Y)
    {V : Set D₀.Generator} (hV : IsClassClosed D₀ V)
    (hf : HasStrongDomainAntichain D₀ V ∨ HasDomainAntichain D₀ V ∧ f.levels = {0}) (s t : ℝ) :
    SignedMatched f (deformedPlaced F lb ub ι V s) (deformedPlaced F lb ub ι V t) := by
  have hk0 : ∀ r, 0 < (deformedPlaced F lb ub ι V r).diagram.k := fun r =>
    show 0 < D₀.k by omega
  have hne : ∀ a b, (deformedSet F V a).Nonempty → (deformedSet F V b).Nonempty := fun a b h =>
    (nonempty_deformedSet_iff F b).2 ((nonempty_deformedSet_iff F a).1 h)
  exact PreconnectedSpace.induction₂'
    (fun a b => SignedMatched f (deformedPlaced F lb ub ι V a) (deformedPlaced F lb ub ι V b))
    (eventually_signedMatched_deformedPlaced F hk lb ub ι hV hf)
    ⟨fun a b c h h' => h.trans h' (hk0 b) fun ha _ => hne a b ha⟩ s t

/-- **Diffeomorphic placed diagrams are matched.**  A pointed diffeomorphism over the space that
keeps the bodies and carries one set of generators to the other matches the placed sets, with a
strong antichain on the first in every flavour and with an antichain for hat. -/
theorem signedMatched_of_isPointedDiffeomorphism {P Q : PlacedSet Y}
    (e : P.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.diagram.Surface)
    (he : P.diagram.IsPointedDiffeomorphism Q.diagram e) (hk : P.diagram.k = 1)
    (himg : IsImageSet e P.gens Q.gens) (hemb : Topology.IsEmbedding P.map)
    (hmap : Q.map ∘ e = P.map)
    (hlow : Q.lowerBody = P.lowerBody) (hup : Q.upperBody = P.upperBody)
    (hP : IsClassClosed P.diagram P.gens)
    (hf : HasStrongDomainAntichain P.diagram P.gens ∨
      HasDomainAntichain P.diagram P.gens ∧ f.levels = {0})
    (hQ : IsClassClosed Q.diagram Q.gens) (hQf : AdmitsFlavour Q.diagram Q.gens f) :
    SignedMatched f P Q := by
  obtain ⟨D, lb, ub, ι, V⟩ := P
  obtain ⟨D', lb', ub', ι', V'⟩ := Q
  dsimp only at *
  subst hlow hup
  set F := Beltrami.Deformation.ofDiffeomorph e he.1
  obtain ⟨σ₀, hσ₀, hl₀, hu₀, hw₀⟩ := F.exists_biholomorph_diagramAt_zero
    (show F.weight 0 = 0 from Real.smoothTransition.zero)
  obtain ⟨σ₁, hσ₁, hl₁, hu₁, hw₁⟩ := Beltrami.Deformation.exists_biholomorph_diagramAt_one e he
    (show (Beltrami.Deformation.ofDiffeomorph e he.1).weight 1 = 1 from Real.smoothTransition.one)
  have hPf : AdmitsFlavour D V f :=
    match hf with
    | Or.inl h => Or.inl h
    | Or.inr h => Or.inr ⟨h.1, h.2 ▸ bddBelow_singleton⟩
  have hcl := isClassClosed_deformedSet F hP
  have hadm := admitsFlavour_deformedSet F hf
  have hembt : ∀ t, Topology.IsEmbedding (ι ∘ F.toBase t) := fun t =>
    hemb.comp (F.toBase t).toHomeomorph.isEmbedding
  have h₀ : SignedMatched f (⟨D, lb', ub', ι, V⟩ : PlacedSet Y)
      (deformedPlaced F lb' ub' ι V 0) :=
    signedMatched_of_biholomorph (P := deformedPlaced F lb' ub' ι V 0) (Q := ⟨D, lb', ub', ι, V⟩)
      σ₀ hl₀ hu₀ hw₀ hk (fun h x y q hx hy => by
        have hb : symmetricMap (F.toBase 0) x.1 = y.1 := by
          rw [hx, hy, symmetricMap_mk]
          exact congrArg SymmetricProductSpace.mk (funext fun i => (hσ₀ (q i)).symm)
        show symmetricMap (F.toBase 0) x.1 ∈ Subtype.val '' V ↔ _
        rw [hb]
        exact Subtype.val_injective.mem_set_image)
      (hembt 0) (funext fun p => congrArg ι (hσ₀ p)) rfl rfl (hcl 0) (hadm 0) hP hPf
  have h₁ : SignedMatched f (deformedPlaced F lb' ub' ι V 1)
      (⟨D', lb', ub', ι', V'⟩ : PlacedSet Y) :=
    signedMatched_of_biholomorph' (P := deformedPlaced F lb' ub' ι V 1)
      (Q := ⟨D', lb', ub', ι', V'⟩) σ₁ hl₁ hu₁ hw₁ hk (fun h x y q hx hy => by
        obtain ⟨x₀, rfl⟩ := (D.pushGenerator (F.toBase 1).symm
          (F.isOrientationPreservingOn_fromBase 1)).surjective x
        have hb : symmetricMap (F.toBase 1) (symmetricMap (F.toBase 1).symm x₀.1) = x₀.1 :=
          (symmetricHomeomorph (F.toBase 1)).apply_symm_apply x₀.1
        show symmetricMap (F.toBase 1) (symmetricMap (F.toBase 1).symm x₀.1) ∈ Subtype.val '' V ↔ _
        rw [hb, Subtype.val_injective.mem_set_image]
        refine himg h x₀ y (fun i => F.toBase 1 (q i)) ?_ (hy.trans ?_)
        · rw [← hb]
          exact (congrArg (symmetricMap (F.toBase 1)) hx).trans (symmetricMap_mk _ _)
        · exact congrArg SymmetricProductSpace.mk (funext fun i => hσ₁ _))
      (hembt 1) (funext fun p => (congrArg ι' (hσ₁ p)).trans (congrFun hmap _)) rfl rfl
      (hcl 1) (hadm 1) hQ hQf
  have hk' : ∀ t, 0 < (deformedPlaced F lb' ub' ι V t).diagram.k := fun t =>
    show 0 < D.k by omega
  exact (h₀.trans (signedMatched_deformedPlaced F hk lb' ub' ι hP hf 0 1) (hk' 0) fun h _ =>
    (nonempty_deformedSet_iff F 0).2 h).trans h₁ (hk' 1) fun h _ =>
      (nonempty_deformedSet_iff F 1).2 h

end FurtherProofs.DInvariant.HeegaardFloer

end
