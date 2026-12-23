import Canon.Lemmas.FurtherTheorems.WalkerWang.Excitations
import Canon.Lemmas.FurtherTheorems.WalkerWang.StringEnds
import Canon.Lemmas.FurtherNotions.BoundaryStrings.EdgeFlips
import Canon.Lemmas.FurtherNotions.BoundaryStrings.SignDefects

/-!
# The vertices that an operator excites

## Main results

* `FurtherNotions.BoundaryStrings.StringPath.createsExcitations_op_iff`: an open string makes a pair of
  excitations at its two ends and at no other vertices.
* `FurtherNotions.BoundaryStrings.CreatesExcitations.vertexProj_apply_signTheory`: in the toric code and
  in the semion model these are the vertices with `B_v = -1`.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

open CombinatorialMapB FusionTheory LatticeConjectures LatticeConjectures.SignModel
  FurtherTheorems.WalkerWang FurtherNotions.WalkerWang

namespace FurtherNotions.BoundaryStrings

universe u

section

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F P Q : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {T : FusionTheory M} {B : T.Braiding} {Γ : CombinatorialMapB D V E F}
  {L : PlaquetteCurves Γ P} {b : {dir : E → D // Γ.IsBranching dir}} {u v : V}
  {W : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
    EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
  {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}

/-- **An open string makes a pair of excitations at its two ends** and at no other vertices, in a
lattice with a ground state. -/
theorem StringPath.createsExcitations_op_iff {K : PlaquetteCurves Γ Q} {i : P → Q}
    (C : StringPath K) (hK : ∃ f, IsSubsystem i L K f) (hL : ∀ d, L.HasPassage d)
    (once : ∀ p, ∀ x ∈ L.loop p, ∀ y ∈ L.loop p, x.2.1 = false → y.2.1 = false →
      Γ.edge x.1 = Γ.edge y.1 → x = y)
    (hΩ : Ω ∈ L.groundSpace T B b) (h0 : Ω ≠ 0) (hC : C.IsOpenPath) {s : M} (hs : s ≠ T.one) :
    CreatesExcitations L T B b (C.op T B b s) u v ↔ s(u, v) = s(C.source, C.target) := by
  have key := C.createsExcitations_op hK hL once (B := B) (b := b) hC hs
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h₁ w := (h.vertexProj_ne_iff hΩ h0 w).symm.trans (key.vertexProj_ne_iff hΩ h0 w)
    have h₂ := hC.2
    obtain ⟨⟨_, _, _, C', _, _, -, hC', he, -⟩, -⟩ := h
    have hne : u ≠ v := by
      rintro rfl
      exact hC'.2 (Sym2.mk_isDiag_iff.1 (he ▸ Sym2.mk_isDiag_iff.2 rfl))
    obtain hu | hu := (h₁ u).1 (Or.inl rfl) <;> obtain hv | hv := (h₁ v).1 (Or.inr rfl)
    · exact absurd (hu.trans hv.symm) hne
    · rw [hu, hv]
    · rw [hu, hv, Sym2.eq_swap]
    · exact absurd (hu.trans hv.symm) hne
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 h
    · exact key
    · simpa only [CreatesExcitations, Sym2.eq_swap (a := C.source), or_comm] using key

end

/-- **Vertex defects of the toric code and of the semion model**: in the state that an operator with
a pair of excitations makes of a ground state, `B_v = -1` at the two vertices and `B_v = 1` at all
others. -/
theorem CreatesExcitations.vertexProj_apply_signTheory {D V E F P : Type} [Fintype D]
    [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {Γ : CombinatorialMapB D V E F} {L : PlaquetteCurves Γ P}
    {b : {dir : E → D // Γ.IsBranching dir}} {w : Bool} {u v : V}
    {W : EuclideanSpace ℂ ((x : E ⊕ V) → (signTheory w).SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → (signTheory w).SiteBasis Γ x)}
    {x : EuclideanSpace ℂ ((x : E ⊕ V) → (signTheory w).SiteBasis Γ x)}
    (h : CreatesExcitations L (signTheory w) (signBraiding w) b W u v)
    (hx : x ∈ L.groundSpace (signTheory w) (signBraiding w) b) (h0 : x ≠ 0) : W x ≠ 0 ∧
      ∀ z, (signTheory w).vertexProj Γ b z (W x) = if z = u ∨ z = v then 0 else W x := by
  have hL := L.trivalent
  obtain ⟨⟨n, K, i, C, s, a, -, hC, he, hW⟩, -⟩ := id h
  have hz z : z = C.source ∨ z = C.target ↔ z = u ∨ z = v := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 he
    exacts [Iff.rfl, or_comm]
  have h₁ z := (h.vertexProj_ne_iff hx h0 z).trans (hz z).symm
  -- the string starts at both ends
  have hs l (hl : W x (signConfig w l) ≠ 0) :=
    (C.exists_config_of_op_apply_ne_zero hC.1 hC.2 (vertexProj_of_mem_groundSpace hx) fun h =>
      hl (by rw [hW x hx, PiLp.smul_apply, h, smul_zero])).imp
        (exists_config_signConfig_iff w hL b l C.source s).1
        (exists_config_signConfig_iff w hL b l C.target _).1
  obtain rfl : s = -1 := (Int.units_eq_one_or s).resolve_left fun hs' =>
    (h₁ C.source).2 (Or.inl rfl)
      ((vertexProj_eq_self_iff w hL b C.source).2 fun l hl => (hs l hl).1.trans hs')
  refine ⟨fun h0 => (h₁ C.source).2 (Or.inl rfl) (by rw [h0, map_zero]), fun z => ?_⟩
  rw [← if_congr (hz z) rfl rfl]
  split_ifs with hz'
  · refine (vertexProj_eq_zero_iff w hL b z).2 fun l hl => ?_
    obtain rfl | rfl := hz'
    exacts [(hs l hl).1, (hs l hl).2]
  · exact not_not.1 (mt (h₁ z).1 hz')

end FurtherNotions.BoundaryStrings
