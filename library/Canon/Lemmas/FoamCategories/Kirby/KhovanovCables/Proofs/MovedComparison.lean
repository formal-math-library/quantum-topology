/-
Comparisons of one tower with a drawn link and with a relabelling of it.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.KeptStates
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.Proportional
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.RelabelledComparison
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.TowerComparison

/-!
# One tower compared with two diagrams

The word of a tower may read as a diagram and as a relabelled one.  If the relabelling keeps the
names of crossings and points, then it is, up to a scalar, the map of labelled states of the
identity of the tower.

## Main results

* `FoamCat.exists_stagePlace`: all crossings and points of the word of a tower are in its stages.
* `FoamCat.areProportional_relabelStates`: the relabelling of the states.
-/

open CategoryTheory BarNatan
open Canon.LinkHomology

noncomputable section

namespace FoamCat

/-- **The crossings and points of the word of a tower** are those of its stages. -/
theorem exists_stagePlace : ∀ {S : List TowerStage}, S ≠ [] → ∀ {x : WordSpot},
    x.IsIn (stagesWord S).length → ∃ p : StagePlace S, p.1.2.up (stageOffset S p.1.1) = x
  | [], h, _, _ => absurd rfl h
  | s :: S, _, x, hx => by
    by_cases h : x.IsIn s.word.length
    · exact ⟨⟨(0, x), s, rfl, h⟩, WordSpot.up_zero x⟩
    obtain ⟨y, rfl, hy⟩ : ∃ y : WordSpot, y.up s.word.length = x ∧
        y.IsIn (stagesWord S).length := by
      have hl : (stagesWord (s :: S)).length = s.word.length + (stagesWord S).length :=
        List.length_append ..
      rw [hl] at hx
      rcases x with l | ⟨l, a⟩
      · have h : ¬l < s.word.length := h
        have hx : l < s.word.length + (stagesWord S).length := hx
        exact ⟨.inl (l - s.word.length), congrArg Sum.inl (Nat.sub_add_cancel (not_lt.1 h)),
          show l - s.word.length < _ by omega⟩
      · have h : ¬l ≤ s.word.length := h
        have hx : l ≤ s.word.length + (stagesWord S).length := hx
        exact ⟨.inr (l - s.word.length, a), congrArg Sum.inr (Prod.ext (by simp; omega) rfl),
          show l - s.word.length ≤ _ by omega⟩
    rcases eq_or_ne S [] with rfl | hS
    · refine absurd ?_ h
      rcases y with l | ⟨l, a⟩
      · exact absurd hy (Nat.not_lt_zero l)
      · obtain rfl : l = 0 := Nat.le_zero.1 hy
        exact (Nat.zero_add _).le
    · obtain ⟨⟨⟨j, z⟩, t, ht, hz⟩, rfl⟩ := exists_stagePlace hS hy
      refine ⟨⟨(j + 1, z), t, ht, hz⟩, ?_⟩
      rw [WordSpot.up_up]
      exact congrArg (z.up ·) (List.length_append ..)

variable {k : Type} [Field k] [CharZero k] {K : TangleKom k 0} {Z Z' : Canon.DrawnDiagram} {d : ℤ}
  {φ : ∀ i, EmptyChains K i →ₗ[k] Chains k Z.diagram}
  {φ' : ∀ i, EmptyChains K i →ₗ[k] Chains k Z'.diagram}

/-- **The relabelling of the states** is, up to a scalar, the map of the identity of a complex
compared with both diagrams, if it keeps the crossings and the points of the complex. -/
theorem areProportional_relabelStates (M : Z.diagram.Relabelling Z'.diagram)
    (h : IsStateComparison K Z.diagram d φ) (h' : IsStateComparison K Z'.diagram d φ')
    (hcross : ∀ c, ∃ t, IsCrossingAt φ t c ∧ IsCrossingAt φ' t (M.crossing c))
    (hpoint : ∀ q, ∃ A, IsPointUnder φ A q ∧ IsPointUnder φ' A (M.point q)) :
    AreProportional (relabelStates k M) (carryStates h φ' (𝟙 K.1 : K.1 ⟶ K.1).f) := by
  have hZ := Z.drawing.isPlanar_ofLinkDiagram
  have hZ' := Z'.drawing.isPlanar_ofLinkDiagram
  have h'' := h.relabel M hZ hZ'
  obtain ⟨c, hc⟩ : ∃ c : k, carryStates h'' φ' (𝟙 K.1 : K.1 ⟶ K.1).f = c • LinearMap.id := by
    refine exists_eq_smul_id (isPlanar_diagram Z') (fun g g' hg => ⟨fun x => ?_, ?_⟩)
      (fun q => ?_) (khovanovDifferential_comp_carryStates h'' h' _)
    · obtain ⟨t, ht, ht'⟩ := hcross (M.crossing.symm x)
      have e := M.crossing.apply_symm_apply x
      exact mem_state_iff_of_carryStates_ne_zero h'' (KeepsState.id t)
        (e ▸ ht.relabel M hZ hZ') (e ▸ ht') hg
    · exact (degree_of_carryStates_ne_zero h'' h' _ hg).2.trans (by rw [sub_self, add_zero])
    · obtain ⟨A, hA, hA'⟩ := hpoint (M.inverse.point q)
      have e : M.point (M.inverse.point q) = q := M.inverse.point_inverse_point q
      exact pointDot_comp_carryStates h'' (CarriesDot.id A) (e ▸ hA.relabel M hZ hZ') (e ▸ hA')
  refine ⟨relabelStates k M, 1, c, khovanovDifferential_comp_relabelStates M hZ hZ',
    .of_eq (one_smul _ _).symm, .of_eq ?_⟩
  rw [← carryStates_comp_relabelStates M h h'' φ' (𝟙 K.1), hc, LinearMap.smul_comp,
    LinearMap.id_comp]

end FoamCat

end
