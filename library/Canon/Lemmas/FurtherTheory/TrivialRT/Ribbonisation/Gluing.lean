import Canon.Lemmas.DefectTQFT.Bord.MapLaws
import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.Union
import Canon.Lemmas.FurtherTheory.DefectMap.Relabel
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerValue

/-!
# Gluing of ribbonisations

The value of a bordism does not depend on the framing of its lines, and that of two bordisms glued
along their common end is the composite of their values.

## Main results

* `DefectTQFT.Ribbonisation.value_eq_value`: independence of the framing.
* `DefectTQFT.Ribbonisation.value_union`: gluing is composition.
-/

universe u

open Finset FurtherTheory FurtherTheory.EulerRT

noncomputable section

namespace DefectTQFT

open StratifiedComplex

variable {k : Type u} [Field k]

/-- The state sum of a bordism that consists of two parts glued along their common end. -/
theorem stateSumMap_union {M N P : DefectObj (_root_.trivialRTData k)} {W : Prebordism M N}
    {V : Prebordism N P} {U : Prebordism M P} (hW : W.IsDecorated) (hV : V.IsDecorated)
    (hmid : ∀ v ∈ N.complex.vertices, W.outMap v = V.inMap v)
    (hcap : ∀ s ∈ W.complex.faces, s ∈ V.complex.faces → ∃ t ∈ N.complex.faces,
      t.image W.outMap = s) (hc : U.complex = W.complex.union V.complex)
    (hi : ∀ v ∈ M.complex.vertices, U.inMap v = W.inMap v)
    (ho : ∀ v ∈ P.complex.vertices, U.outMap v = V.outMap v) {μ : ObjectMarking M.complex}
    {ν : ObjectMarking N.complex} {π : ObjectMarking P.complex}
    (d : Decoration W.complex W.inMap W.outMap μ ν) (d' : Decoration V.complex V.inMap V.outMap ν π)
    (dU : Decoration U.complex U.inMap U.outMap μ π) :
    dU.stateSumMap = d'.stateSumMap ∘ₗ d.stateSumMap := by
  have hcap' : ∀ s ∈ (W.complex.map id).faces, s ∈ (V.complex.map id).faces →
      ∃ t ∈ N.complex.faces, t.image (id ∘ W.outMap) = s := by
    rw [map_id, map_id]
    exact hcap
  have hc' : U.complex = (W.complex.map id).union (V.complex.map id) := by rw [map_id, map_id, hc]
  have h := Prebordism.isGluing_union hW hV (Set.injOn_id _) (Set.injOn_id _) hmid hcap' hc' hi ho
  have hU := Prebordism.isDecorated_of_union hW hV (Set.injOn_id _) (Set.injOn_id _) hmid hcap' hc'
    hi ho
  rw [map_id, map_id] at h
  have hi' : Set.EqOn W.inMap U.inMap M.complex.vertices := fun v hv => (hi v hv).symm
  have ho' : Set.EqOn V.outMap U.outMap P.complex.vertices := fun v hv => (ho v hv).symm
  have hmid' : Set.EqOn V.inMap W.outMap N.complex.vertices := fun v hv => (hmid v hv).symm
  obtain ⟨dA, hdA⟩ := d.exists_congr hi' (Set.eqOn_refl _ _)
  obtain ⟨dB, hdB⟩ := d'.exists_congr hmid' ho'
  obtain ⟨d₀, hd₀⟩ := h.exists_decoration dA dB
  rw [← d.stateSumMap_congr_ends dA hdA hi' (Set.eqOn_refl _ _),
    ← d'.stateSumMap_congr_ends dB hdB hmid' ho',
    show dU.stateSumMap = d₀.stateSumMap from LinearMap.ext fun φ => funext fun y =>
      finsum_congr fun x => by rw [congrFun (congrFun (Decoration.stateSum_eq hU dU d₀) x) y]]
  exact h.stateSumMap_eq_comp dA dB hU.hasFacets
    (fun _ _ _ _ h h₁ h₂ h₃ h₄ => hU.surfaceJoined_of_mem h h₁ h₂ h₃ h₄) d₀ hd₀

namespace Ribbonisation

variable {X Y T : DefectObj (eulerRTData k)} {W : DefectBordism X Y} {μ : EndFraming X.complex}
  {ν : EndFraming Y.complex} {π : EndFraming T.complex}

/-- The value does not depend on the framing of the lines inside a bordism. -/
theorem value_eq_value (d d' : Framing W.complex W.inMap W.outMap μ ν) : value d = value d' := by
  refine LinearMap.ext fun g => ?_
  obtain ⟨g, rfl⟩ := (Equiv.arrowCongr (endColouring fixesStrata_higherLabel X.complex)
    (Equiv.refl k)).symm.surjective g
  let D := decoration ((TrivialRT.toPointed k).bordism W).isDecorated
    (framing fixesStrata_higherLabel d)
  exact (value_comp d D g).trans (value_comp d' D g).symm

/-- **Gluing.**  The value of two bordisms glued along their common end is the composite of their
values. -/
theorem value_union {V : DefectBordism Y T} {U : DefectBordism X T}
    (hmid : ∀ v ∈ Y.complex.vertices, W.outMap v = V.inMap v)
    (hcap : ∀ s ∈ W.complex.faces, s ∈ V.complex.faces → ∃ t ∈ Y.complex.faces,
      t.image W.outMap = s) (hc : U.complex = W.complex.union V.complex)
    (hi : ∀ v ∈ X.complex.vertices, U.inMap v = W.inMap v)
    (ho : ∀ v ∈ T.complex.vertices, U.outMap v = V.outMap v)
    (d : Framing W.complex W.inMap W.outMap μ ν) (d' : Framing V.complex V.inMap V.outMap ν π)
    (dU : Framing U.complex U.inMap U.outMap μ π) : value dU = value d' ∘ₗ value d := by
  let h := TrivialRT.toPointed k
  refine LinearMap.ext fun g => ?_
  obtain ⟨g, rfl⟩ := (Equiv.arrowCongr (endColouring fixesStrata_higherLabel X.complex)
    (Equiv.refl k)).symm.surjective g
  let D := decoration (h.bordism W).isDecorated (framing fixesStrata_higherLabel d)
  let D' := decoration (h.bordism V).isDecorated (framing fixesStrata_higherLabel d')
  let DU := decoration (h.bordism U).isDecorated (framing fixesStrata_higherLabel dU)
  refine (value_comp dU DU g).trans (Eq.trans ?_ (congrArg (value d') (value_comp d D g)).symm)
  refine Eq.trans ?_ (value_comp d' D' (D.stateSumMap g)).symm
  refine congrArg (· ∘ endColouring fixesStrata_higherLabel T.complex) (LinearMap.congr_fun
    (stateSumMap_union (h.bordism W).isDecorated (h.bordism V).isDecorated ?_ ?_ ?_ ?_ ?_ D D' DU)
      g)
  · exact fun v hv => hmid v ((vertices_mapLabel _ _).subset hv)
  · exact fun s hs hs' =>
      (hcap s ((faces_mapLabel _ _).subset hs) ((faces_mapLabel _ _).subset hs')).imp
      fun t ht => ⟨(faces_mapLabel _ _).superset ht.1, ht.2⟩
  · exact (congrArg (StratifiedComplex.mapLabel _) hc).trans (union_mapLabel _ _ _).symm
  · exact fun v hv => hi v ((vertices_mapLabel _ _).subset hv)
  · exact fun v hv => ho v ((vertices_mapLabel _ _).subset hv)

end Ribbonisation

end DefectTQFT
