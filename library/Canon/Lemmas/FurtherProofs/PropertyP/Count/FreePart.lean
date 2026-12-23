/-
Connected parts of twisted spaces on which a perturbation vanishes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Connected
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Volume
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Perturbation

/-!
# Free parts of twisted spaces

Sums of transports are taken along paths on which the perturbation vanishes.  For generic sums the
paths must reach the torus ends, so they run in an open connected part of the space which contains
the ends far out.

## Main definitions

* `FurtherProofs.PropertyP.IsFreePart X P W`: such a part.

## Main results

* `FurtherProofs.PropertyP.TwistedSpace.isPreconnected_of_cover`: a part which is connected up to
  the group and contains the ends far out is connected.
* `FurtherProofs.PropertyP.TwistedSpace.IsConnected.preconnectedSpace_carrier`: the covering is
  connected.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

namespace TorusEnd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]

variable (Φ : TorusEnd e G) {T : ℝ} (hT : 0 ≤ T)

include hT

/-- The part of an end after a given time is connected. -/
theorem isPreconnected_image : IsPreconnected (Φ.toFun '' {p | T < p.1}) :=
  (convex_halfSpace_gt (LinearMap.fst ℝ ℝ (Fin 3 → ℝ)).isLinear T).isPreconnected.image _
    (Φ.contMDiffOn_toFun.continuousOn.mono fun _ hp => hT.trans_lt hp)

/-- The part of an end after a given time is invariant. -/
theorem smul_mem_image (g : G) {x : M} (hx : x ∈ Φ.toFun '' {p | T < p.1}) :
    g • x ∈ Φ.toFun '' {p | T < p.1} := by
  obtain ⟨⟨t, y⟩, ht, rfl⟩ := hx
  exact ⟨(t, fun i => y i + Φ.shift g i), ht, (Φ.smul_toFun g t y (hT.trans_lt ht)).symm⟩

end TorusEnd

/-- An open connected part `W` of the space on which the perturbation vanishes and which contains
the ends far out. -/
structure IsFreePart (X : TwistedSpace) (P : Perturbation (I := 𝓡 4) X.frame pairTwist)
    (W : Set X) : Prop where
  isOpen : IsOpen W
  isPreconnected : IsPreconnected W
  smul_mem (g : Fin 2 → ℤˣ) {x : X} : x ∈ W → g • x ∈ W
  disjoint : Disjoint W P.support
  exists_subset : ∃ T, {x | T < X.time x} ⊆ W

namespace TwistedSpace

variable {X : TwistedSpace}

/-- A part which is connected up to the group and contains the ends far out is connected. -/
theorem isPreconnected_of_cover (hX : 0 < X.card) {W U : Set X} {T : ℝ}
    (hT : {x | T < X.time x} ⊆ W) (hU : IsPreconnected U)
    (hUW : ∀ g : Fin 2 → ℤˣ, ∀ x ∈ U, g • x ∈ W)
    (hcover : ∀ x ∈ W, ∃ g : Fin 2 → ℤˣ, g • x ∈ U) : IsPreconnected W := by
  have h0 := le_max_right T 0
  set Φ := X.ends ⟨0, hX⟩
  have hF : Φ.toFun '' {p | max T 0 < p.1} ⊆ W := by
    rintro _ ⟨⟨t, y⟩, ht, rfl⟩
    refine hT ?_
    show T < X.time (Φ.toFun (t, y))
    rw [X.isEndSystem.height _ _ _ (h0.trans_lt ht)]
    exact (le_max_left _ _).trans_lt ht
  have hx₀ : Φ.toFun (max T 0 + 1, 0) ∈ Φ.toFun '' {p | max T 0 < p.1} :=
    ⟨_, lt_add_one (max T 0), rfl⟩
  obtain ⟨g₀, hg₀⟩ := hcover _ (hF hx₀)
  refine isPreconnected_of_forall (Φ.toFun (max T 0 + 1, 0)) fun x hx => ?_
  obtain ⟨g, hg⟩ := hcover x hx
  refine ⟨(g⁻¹ • ·) '' U ∪ Φ.toFun '' {p | max T 0 < p.1}, union_subset ?_ hF, Or.inr hx₀,
    Or.inl ⟨g • x, hg, inv_smul_smul g x⟩, .union _ ⟨_, hg₀, rfl⟩
      (Φ.smul_mem_image h0 _ (Φ.smul_mem_image h0 _ hx₀))
      (hU.image _ (X.isTwist.contMDiff_smul g⁻¹).continuous.continuousOn)
      (Φ.isPreconnected_image h0)⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hUW _ y hy

/-- The covering of a connected twisted space is connected. -/
theorem IsConnected.preconnectedSpace_carrier (h : X.IsConnected) : PreconnectedSpace X := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 4)) X
  set Φ := X.ends ⟨0, h.1⟩
  set F := Φ.toFun '' {p | 0 < p.1}
  have hx₀ : Φ.toFun (1, 0) ∈ F := ⟨_, zero_lt_one (α := ℝ), rfl⟩
  have hF : F ⊆ connectedComponent (Φ.toFun (1, 0)) :=
    (Φ.isPreconnected_image le_rfl).subset_connectedComponent hx₀
  have hC := h.2 (connectedComponent (Φ.toFun (1, 0))) isClopen_connectedComponent
    (fun g x hx => ?_) ⟨_, mem_connectedComponent⟩
  · exact ⟨hC ▸ isPreconnected_connectedComponent⟩
  · have h1 : IsPreconnected ((g • ·) '' connectedComponent (Φ.toFun (1, 0))) :=
      isPreconnected_connectedComponent.image _ (X.isTwist.contMDiff_smul g).continuous.continuousOn
    rw [connectedComponent_eq (hF (Φ.smul_mem_image le_rfl g hx₀))]
    exact h1.subset_connectedComponent ⟨_, mem_connectedComponent, rfl⟩ ⟨x, hx, rfl⟩

end TwistedSpace

end FurtherProofs.PropertyP
