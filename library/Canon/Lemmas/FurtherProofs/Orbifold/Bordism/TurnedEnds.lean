/-
The numbers of bordisms over orbifolds whose isomorphism turns the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Invariance
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.OfEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.TurnedModel
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Families
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Signs

/-!
# Bordisms whose ends are turned

An isomorphism of bordisms may be far out on the ends conjugation by gauge transformations of the
closed three-orbifolds, which need not extend to the bordisms.  It does not change the numbers of
solutions, up to homotopy and one sign for all of them.

## Main results

* `FurtherProofs.Orbifold.Bordism.IsTurnedIsomorphism.exists_isCount`: common numbers of
  solutions.
* `FurtherProofs.Orbifold.Bordism.IsTurnedIsomorphism.isHomotopic`: **the numbers of bordisms
  whose ends are turned** are homotopic.
-/

open scoped Quaternion
open Set Function

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} {r : ι → ℕ} {r' : κ → ℕ}
  {X X' : Bordism N N'} {j U}

/-- **Common numbers of solutions**: if an isomorphism turns the ends, then the second bordism has
the same numbers as one which is isomorphic to the first one. -/
theorem IsTurnedIsomorphism.exists_isCount [Finite ι] [Finite κ] (h : X.IsTurnedIsomorphism X' j U)
    (hr : Injective r) (hr' : Injective r') :
    ∃ (X₁ : Bordism N N') (j₁ : OpenPartialHomeomorph X.Space X₁.Space) (U₁ : _) (m₁ : X₁.Model)
      (m' : X'.Model) (c : Entries N N'), X.IsIsomorphism X₁ j₁ U₁ ∧
        m₁.IsCount m₁.ends.slicedData r r' c ∧ m'.IsCount m'.ends.slicedData r r' c := by
  obtain ⟨m', G, W, V, b, u, R, hb, hW, hG⟩ := h.exists_ends
  have h1 : X.IsIsomorphism (W.toBordism X'.hasIndexStep fun _ hU hne =>
      hW.time_eq ▸ m'.exists_time_pos hU hne) j fun _ => .refl ℝ ℍ[ℝ] := by
    refine ⟨h.source_eq, h.target_eq, hG.isPositive, fun _ _ _ => rfl, hG.isCovered, fun i => ?_,
      fun k => ?_⟩
    · obtain ⟨r, hr⟩ := m'.exists_incoming i
      obtain ⟨_, -, s, hs⟩ := h.exists_incoming i
      refine ⟨max 0 (max r s), fun p hp => ⟨?_, rfl⟩⟩
      obtain ⟨h2, h3, h4⟩ := (max_lt_iff.1 (lt_neg.1 hp)).imp id max_lt_iff.1
      exact (hs p (lt_neg.1 h4)).1.trans ((hr p (lt_neg.1 h3)).symm.trans
        (hW.map_eq (.inl i) (h2.trans_eq (neg_one_mul _).symm)))
    · obtain ⟨r, hr⟩ := m'.exists_outgoing k
      obtain ⟨_, -, s, hs⟩ := h.exists_outgoing k
      refine ⟨max 0 (max r s), fun p hp => ⟨?_, rfl⟩⟩
      obtain ⟨h2, h3, h4⟩ := (max_lt_iff.1 hp).imp id max_lt_iff.1
      exact (hs p h4).1.trans ((hr p h3).symm.trans
        (hW.map_eq (.inr k) (h2.trans_eq (one_mul _).symm)))
  -- regular data which begin late on the ends
  have hR := hW.nonneg
  let m₁ := W.toModel X'.hasIndexStep fun _ hU hne => hW.time_eq ▸ m'.exists_time_pos hU hne
  obtain ⟨P, -, hPw, hPs, hP⟩ : ∃ P : Family G Unit, P.metric () = 1 ∧
      P.IsWithin {x | R + 1 ≤ W.time x} ∧ P.IsSlicedAfter W 0 (R + 1) ∧
        P.IsRegularOver W (fun _ _ => ()) univ 0 := m₁.exists_isRegularOver (by linarith)
  obtain ⟨P', hP', hPm, hPt⟩ := hb.exists_family hW (C := {x | R + 1 ≤ W.time x})
    (isClosed_le continuous_const W.isEndSystem.contMDiff.continuous)
    (fun x hx => (lt_add_one R).trans_le hx) hPw hP.isCylindrical
  have h2 : hb.IsImage (P.problem fun _ _ => ()) (P'.problem fun _ _ => ()) :=
    ⟨fun l x => congr(($hPm l).toFun x), fun l A x hA => hPt l A hA x, fun _ _ => rfl⟩
  have h3 (x) : (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 0 :=
    (hP.isRegularTo x).mono fun z hz => ⟨hz, subset_closure trivial⟩
  have h4 (x) : (P'.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ m'.ends.withLimits x} 0 := by
    have h6 : h2.transfer.isomorphism.pairs ⁻¹' {z | z.2 ∈ m'.ends.withLimits x} =
        {z | z.2 ∈ W.withLimits x} := Set.ext fun z => hb.carry_mem_withLimits hW
    exact h2.transfer.isomorphism.isRegularTo_iff.2 (h6 ▸ h3 x)
  have h5 := (hPs.isSliced (by linarith) one_pos).mem_slicedData
  obtain ⟨o', ho'⟩ := exists_isCoherent hr hr' hP'
  obtain ⟨o, ho, h6⟩ := QuaternionBundle.IsTurn.exists_isCoherent hW h2
    (fun e => (Sum.elim N N' e).isCoherent.isInvariant) ho'
  exact ⟨W.toBordism _ _, j, _, m₁, m', _, h1,
    ⟨P, o, hP.isCylindrical, ⟨1, h5⟩, h3, ho, rfl⟩, P', o', hP', ⟨1, fun l => hPm ▸
      hb.mem_slicedData hW (hPt l) (h5 l)⟩, h4, ho', funext₂ fun x y =>
        congrArg Int.cast (h6 _ _).symm⟩

/-- **The numbers of bordisms whose ends are turned** are homotopic, up to a sign. -/
theorem IsTurnedIsomorphism.isHomotopic [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {c c' : Entries N N'} (h : X.IsTurnedIsomorphism X' j U) (hc : IsCount X r r' c)
    (hc' : IsCount X' r r' c') : Entries.IsHomotopic r r' c c' := by
  obtain ⟨X₁, j₁, U₁, m₁, m₁', c₁, h1, h2, h3⟩ := h.exists_isCount hc.1 hc.2.1
  obtain ⟨m, hm⟩ := hc.exists_model
  obtain ⟨m', hm'⟩ := hc'.exists_model
  exact (h1.isHomotopic_of_model hc.1 hc.2.1 hm h2).trans
    (X'.isIsomorphism_refl.isHomotopic_of_model hc.1 hc.2.1 h3 hm')

end FurtherProofs.Orbifold.Bordism
