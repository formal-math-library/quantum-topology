/-
Triangulations on a Farey set with renamed cusps.
-/
import Canon.Lemmas.FareySet.Marking
import Canon.Lemmas.QuantumTrace.Bridge.Transport

/-!
# Renaming the cusps of a lifted triangulation

A permutation of the cusps which preserves the cyclic order and normalises the group carries a
triangulation on a Farey set to a triangulation on the same Farey set.  So a rotation of the
special points and a homeomorphism of the surface, read on the cusps, act on the triangulations
of one Farey set, with no arc and no isotopy.

## Main results

* `GarsideBaxter.DonaldsonThomas.exists_renamed_triangulation`: the renamed triangulation.
* `GarsideBaxter.DonaldsonThomas.hasFaceLifts_of_lift`: a lifted homeomorphism carries the lifts
  of the faces to those of the renamed triangulation.
-/

open Filter Topology FareySet FareySet.IdealTriangulation

namespace GarsideBaxter.DonaldsonThomas

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {C : Type*} [CircularOrder C]
  {G : Type*} [Group G] [MulAction G C] [MulAction G X] [SimplyConnectedSpace X] {p : X → S}
  {cusp : C → Filter X} {ι : Type*} {n : ℕ}

/-- **The renamed triangulation.**  For a permutation `φ` of the cusps that preserves the cyclic
order and intertwines the action with itself through `ρ` there is a triangulation on the same
Farey set with an edge of index `i` between `φ a` and `φ b` whenever `T` has one between `a` and
`b`; it has the same table of sides, read through `φ`. -/
theorem exists_renamed_triangulation (T : FareySet.IdealTriangulation G p cusp ι) (ρ : G ≃* G)
    (φ : C ≃ C) (hφρ : ∀ (g : G) (c : C), φ (g • c) = ρ g • φ c)
    (hord : ∀ a b c : C, sbtw (φ a) (φ b) (φ c) ↔ sbtw a b c) :
    ∃ U : FareySet.IdealTriangulation G p cusp ι, (∀ s, U.label (Sym2.map φ s) = T.label s) ∧
      ∀ {side : Fin n → Fin 3 → ι} {π : C × C × C → Fin n × Fin 3},
        IsCornerMap G T.label side π →
          IsCornerMap G U.label side fun t => π (φ.symm t.1, φ.symm t.2.1, φ.symm t.2.2) := by
  have hφρ' : ∀ (g : G) (c : C), φ.symm (g • c) = ρ.symm g • φ.symm c := fun g c => by
    rw [φ.symm_apply_eq, hφρ]
    simp
  have hord' : ∀ a b c : C, sbtw (φ.symm a) (φ.symm b) (φ.symm c) ↔ sbtw a b c := fun a b c => by
    rw [← hord]
    simp
  have hlaws := T.isLabelling.comp_equiv ρ.symm φ.symm hφρ' hord'
  have hex : ∀ i : ι, ∃ s : Sym2 C, T.label (Sym2.map φ.symm s) = some i := fun i => by
    obtain ⟨s, hs⟩ := T.exists_label_eq i
    exact ⟨Sym2.map φ s, by simpa [Sym2.map_map] using hs⟩
  obtain ⟨U, hU⟩ := T.exists_label_eq_of_laws _ hlaws.label_smul hlaws.exists_smul_eq hex
    hlaws.label_eq_none_of_isDiag hlaws.not_crosses hlaws.finite_crosses hlaws.exists_crosses
  refine ⟨U, fun s => ?_, fun hπ => ?_⟩
  · rw [hU]
    simp [Sym2.map_map]
  · rw [hU]
    exact hπ.comp_equiv ρ.symm φ.symm hφρ' hord'

/-- If a homeomorphism `h` of the surface lifts to `Ψ`, which carries the cusp `c` to the cusp
`φ c`, then the image of a triangulation has its lifts at the cusps renamed by `φ`. -/
theorem hasFaceLifts_of_lift {T U : FareySet.IdealTriangulation G p cusp ι} {φ : C ≃ C}
    (hU : ∀ s, U.label (Sym2.map φ s) = T.label s)
    (hord : ∀ a b c : C, sbtw (φ a) (φ b) (φ c) ↔ sbtw a b c)
    {μ μ' : Surface.IdealTriangulation S (Fin n) ι} {π : C × C × C → Fin n × Fin 3}
    (hL : HasFaceLifts p cusp T.label μ π) {h : S → S}
    (hμ : ∀ f x, μ'.faceMap f x = h (μ.faceMap f x))
    {Ψ : X → X} (hΨc : Continuous Ψ) (hΨ : ∀ z, p (Ψ z) = h (p z))
    (hΨφ : ∀ c, Tendsto Ψ (cusp c) (cusp (φ c))) :
    HasFaceLifts p cusp U.label μ' fun t => π (φ.symm t.1, φ.symm t.2.1, φ.symm t.2.2) := by
  intro v x y hvxy
  have hlab : ∀ a b, U.label s(a, b) = T.label s(φ.symm a, φ.symm b) := fun a b => by
    rw [← hU]
    simp
  have hc : IdealTriangulation.IsCorner T.label (φ.symm v) (φ.symm x) (φ.symm y) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hord]
      simpa using hvxy.1
    all_goals rw [← hlab]
    exacts [hvxy.2.1, hvxy.2.2.1, hvxy.2.2.2]
  obtain ⟨L, hLc, hLp, hLv, hLx, hLy⟩ := hL _ _ _ hc
  refine ⟨Ψ ∘ L, hΨc.comp hLc, fun z => ?_, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, hΨ, hLp, hμ]
  · simpa using (hΨφ _).comp hLv
  · simpa using (hΨφ _).comp hLx
  · simpa using (hΨφ _).comp hLy

end GarsideBaxter.DonaldsonThomas
