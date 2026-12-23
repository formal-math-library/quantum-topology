/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.Representatives
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.StripWeight
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.Edges

/-!
# Colours of the faces of a plexus as labels of edges

The faces of a plexus are the edges of its triangulation, cut open along the strips.  Their colours
are simple objects of the degrees of these edges.

## Main results

* `FurtherTheory.GraphHQFT.PlexusPresentation.bijOn_colour`: the labels of the edges.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.SurgeryHQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.PlexusPresentation

open RibbonGraph

variable {X : Type v'} [TopologicalSpace X] {x₀ : X} {P : GGraph X x₀} {Q : PlexusPresentation P}
  {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x₀ ≃* G} {x : ∀ l, Row (Q.mark l)}
  {A : P.graph.StripMap} {η : ∀ q, Path (Q.map.1.1 q) x₀}
  {S : (P.graph.region Q.map.1.1 η (A.rowTri x)).System φ} {C : Type u}

theorem isLabel_label (r : Q.Face) : Q.IsLabel φ r (Q.label φ r) :=
  (existsUnique_isLabel φ r).choose_spec.1

/-- The label of a colour. -/
def FaceColouring.labels {n : G → ℕ} {I : ∀ a, Fin (n a) → C} (c : Q.FaceColouring φ I)
    (r : Q.Face) : Σ a, Fin (n a) :=
  ⟨Q.label φ r, (c.2 r).choose⟩

theorem FaceColouring.labels_spec {n : G → ℕ} {I : ∀ a, Fin (n a) → C} (c : Q.FaceColouring φ I)
    (r : Q.Face) : I (c.labels r).1 (c.labels r).2 = c.1 r :=
  (c.2 r).choose_spec

/-- **Colours of the faces are labels of the edges** of the cut triangulation. -/
theorem bijOn_colour {E : Q.Face → S.Space} (hE : BijOn E univ S.system.edgeCentres)
    (hlab : ∀ r, Q.IsLabel φ r (colourDeg S.degree S.system (E r))) {n : G → ℕ}
    {I : ∀ a, Fin (n a) → C} (hI : ∀ a, Function.Injective (I a)) (b : Σ a, Fin (n a)) :
    BijOn (fun c : Q.FaceColouring φ I => extend E c.labels fun _ => b) univ
      {c | (∀ p ∈ S.system.edgeCentres, (c p).1 = colourDeg S.degree S.system p) ∧
        ∀ p ∉ S.system.edgeCentres, c p = b} := by
  have h₀ : ∀ z : Q.FaceColouring φ I, ∀ p ∉ S.system.edgeCentres,
      extend E z.labels (fun _ => b) p = b :=
    fun z p hp => extend_apply' _ _ _ fun ⟨r, hr⟩ => hp (hr ▸ hE.mapsTo (mem_univ r))
  have hinj : Function.Injective E := injOn_univ.1 hE.injOn
  have hdeg : ∀ r, Q.label φ r = colourDeg S.degree S.system (E r) := fun r =>
    (existsUnique_isLabel φ r).unique (isLabel_label r) (hlab r)
  refine ⟨fun z _ => ⟨fun p hp => ?_, h₀ z⟩, fun z _ z' _ e => ?_, fun c hc => ?_⟩
  · obtain ⟨r, -, rfl⟩ := hE.surjOn hp
    exact (congrArg Sigma.fst (hinj.extend_apply _ _ r)).trans (hdeg r)
  · refine Subtype.ext (funext fun r => ?_)
    have h : z.labels r = z'.labels r :=
      (hinj.extend_apply _ _ r).symm.trans ((congrFun e _).trans (hinj.extend_apply _ _ r))
    rw [← z.labels_spec, ← z'.labels_spec, h]
  · have h : ∀ r, (c (E r)).1 = Q.label φ r := fun r =>
      (hc.1 _ (hE.mapsTo (mem_univ r))).trans (hdeg r).symm
    let z : Q.FaceColouring φ I := ⟨fun r => I (c (E r)).1 (c (E r)).2, fun r => h r ▸ ⟨_, rfl⟩⟩
    refine ⟨z, mem_univ _, funext fun p => ?_⟩
    by_cases hp : p ∈ S.system.edgeCentres
    · obtain ⟨r, -, rfl⟩ := hE.surjOn hp
      have key : ∀ a b : Σ a, Fin (n a), a.1 = b.1 → I a.1 a.2 = I b.1 b.2 → a = b := by
        rintro ⟨a, i⟩ ⟨_, j⟩ rfl h
        exact congrArg (Sigma.mk a) (hI a h)
      exact (hinj.extend_apply _ _ r).trans (key _ _ (h r).symm (z.labels_spec r))
    · exact (h₀ _ p hp).trans (hc.2 p hp).symm

end FurtherTheory.GraphHQFT.PlexusPresentation

end
