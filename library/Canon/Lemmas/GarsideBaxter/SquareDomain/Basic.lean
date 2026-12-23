import Canon.Lemmas.GarsideBaxter.SquareDomain.OrbitSpace
import Canon.Lemmas.GarsideBaxter.SquareDomain.TitsConvex
import Canon.Lemmas.HomotopyGroup.Basic
import Canon.Lemmas.Topology.HomotopyEquivPathConnected
import Canon.Topology.EilenbergMacLane
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.CompactOpen

/-!
# The two domains of the `K(π, 1)` problem

Over the interior `I` of the Tits cone the complement of the arrangement is formed in `I × V*`
or in the square `I × I`. Pushing the imaginary part along the real part by an invariant amount
gives a homotopy equivalence of the orbit spaces.

* `GarsideBaxter.nonempty_homotopyEquiv_square`: the homotopy equivalence.
* `GarsideBaxter.isEilenbergMacLane_square`: from the domain `I × V*` to the square.
-/

open CoxeterMatrix Set Filter Topology
open scoped unitInterval ContinuousMap

namespace GarsideBaxter

/-- A homotopy equivalent space of a `K(G, 1)` is one. -/
theorem isEilenbergMacLaneOneB_of_homotopyEquiv {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {G : Type*} [Group G] (e : X ≃ₕ Y) (h : IsEilenbergMacLaneOneB G Y) :
    IsEilenbergMacLaneOneB G X := by
  have := h.1
  refine ⟨e.pathConnectedSpace, fun x => ?_⟩
  obtain ⟨hπ, hn⟩ := h.2 (e x)
  refine ⟨hπ.map fun f => (show FundamentalGroup X x ≃* FundamentalGroup Y (e x) from
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).fullyFaithfulFunctor.mulEquivEnd
      (FundamentalGroupoid.mk x)).trans f, fun n h2 => ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine HomotopyGroup.subsingleton_iff.2 fun g => ?_
  obtain ⟨H⟩ := e.left_inv
  obtain ⟨L⟩ := (HomotopyGroup.subsingleton_iff.1 (hn n h2) (GenLoop.map e.toFun g)).map e.invFun
  let H' : ContinuousMap.Homotopy g.1 (GenLoop.map e.invFun (GenLoop.map e.toFun g)).1 :=
    ⟨⟨fun p => H.symm (p.1, g.1 p.2), H.symm.continuous.comp
      (continuous_fst.prodMk (g.1.continuous.comp continuous_snd))⟩,
      fun p => H.symm.apply_zero _, fun p => H.symm.apply_one _⟩
  let L' : ContinuousMap.Homotopy (GenLoop.map e.invFun (GenLoop.map e.toFun g)).1
      (ContinuousMap.const _ (e.invFun (e.toFun x))) := L.toHomotopy
  refine GenLoop.homotopic_const_of_homotopy g (H'.trans L') fun s t ht t' ht' => ?_
  simp only [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · change H.symm (_, g.1 t) = H.symm (_, g.1 t')
    rw [show g.1 t = x from g.2 t ht, show g.1 t' = x from g.2 t' ht']
  · exact (L.eq_fst _ ht).trans ((GenLoop.map e.invFun (GenLoop.map e.toFun g)).2 t ht
      |>.trans ((GenLoop.map e.invFun (GenLoop.map e.toFun g)).2 t' ht').symm) |>.trans
        (L.eq_fst _ ht').symm

variable {B : Type*} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)

/-- The multiples of the real part that move a pair into the square, taken non-negative. -/
def shiftTimes (p : (B → ℝ) × (B → ℝ)) : Set ℝ :=
  {a | 0 ≤ a ∧ p.2 + a • p.1 ∈ interior M.titsCone}

/-- The least non-negative such multiple, increased by one. -/
noncomputable def shift (p : (B → ℝ) × (B → ℝ)) : ℝ := sInf (shiftTimes M p) + 1

omit [Fintype B] [DecidableEq B] in
/-- A real part in the interior moves every pair into the square. -/
theorem shiftTimes_nonempty {p : (B → ℝ) × (B → ℝ)} (hp : p.1 ∈ interior M.titsCone) :
    (shiftTimes M p).Nonempty := by
  have hc : Continuous fun e : ℝ => e • p.2 + p.1 := by fun_prop
  have h : ∀ᶠ e in 𝓝[>] (0 : ℝ), e • p.2 + p.1 ∈ interior M.titsCone :=
    (hc.continuousAt.eventually (isOpen_interior.mem_nhds (by simpa using hp))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨e, he, he0⟩ := (h.and (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have he0 : (0 : ℝ) < e := he0
  refine ⟨e⁻¹, (inv_pos.2 he0).le, ?_⟩
  simpa [smul_add, smul_smul, he0.ne'] using
    smul_mem_interior_titsCone M (inv_pos.2 he0) he

/-- Every multiple beyond the least one moves the pair into the square. -/
theorem add_smul_mem {p : (B → ℝ) × (B → ℝ)} (hp : p.1 ∈ interior M.titsCone) {a : ℝ}
    (ha : sInf (shiftTimes M p) < a) : p.2 + a • p.1 ∈ interior M.titsCone := by
  obtain ⟨b, hb, hba⟩ := exists_lt_of_csInf_lt (shiftTimes_nonempty M hp) ha
  have h := add_mem_interior_titsCone M hb.2 (smul_mem_interior_titsCone M (sub_pos.2 hba) hp)
  have he : p.2 + b • p.1 + (a - b) • p.1 = p.2 + a • p.1 := by module
  rwa [he] at h

omit [Fintype B] [DecidableEq B] in
/-- The least multiple is non-negative. -/
theorem zero_le_sInf_shiftTimes (p : (B → ℝ) × (B → ℝ)) : 0 ≤ sInf (shiftTimes M p) :=
  Real.sInf_nonneg fun _ h => h.1

omit [Fintype B] [DecidableEq B] in
/-- The shift is positive. -/
theorem zero_lt_shift (p : (B → ℝ) × (B → ℝ)) : 0 < shift M p :=
  add_pos_of_nonneg_of_pos (zero_le_sInf_shiftTimes M p) one_pos

/-- The shift is continuous over the interior. -/
theorem continuousOn_shift : ContinuousOn (shift M) {p | p.1 ∈ interior M.titsCone} := by
  intro p hp
  refine ContinuousWithinAt.add ?_ continuousWithinAt_const
  have hmem : ∀ᶠ q in 𝓝[{p | p.1 ∈ interior M.titsCone}] p, q.1 ∈ interior M.titsCone :=
    eventually_mem_nhdsWithin
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rcases lt_or_ge a 0 with ha0 | ha0
    · exact Eventually.of_forall fun q => ha0.trans_le (zero_le_sInf_shiftTimes M q)
    obtain ⟨a', ha1, ha2⟩ := exists_between ha
    obtain ⟨a'', ha3, ha4⟩ := exists_between ha1
    have hout : p.2 + a' • p.1 ∉ interior M.titsCone := fun h =>
      not_le.2 ha2 (csInf_le ⟨0, fun _ h => h.1⟩ ⟨by linarith, h⟩)
    have hc : Continuous fun q : (B → ℝ) × (B → ℝ) => (p.2 - q.2) + a' • p.1 - a'' • q.1 := by
      fun_prop
    have hnear : ∀ᶠ q in 𝓝 p, (p.2 - q.2) + a' • p.1 - a'' • q.1 ∈ interior M.titsCone := by
      refine hc.continuousAt.eventually (isOpen_interior.mem_nhds ?_)
      simpa [sub_smul] using smul_mem_interior_titsCone M (sub_pos.2 ha4) hp
    filter_upwards [nhdsWithin_le_nhds hnear, hmem] with q hq hq1
    refine ha3.trans_le (le_csInf (shiftTimes_nonempty M hq1) fun b hb => ?_)
    by_contra hlt
    rw [not_le] at hlt
    have h := add_mem_interior_titsCone M
      (add_mem_interior_titsCone M hb.2 (smul_mem_interior_titsCone M (sub_pos.2 hlt) hq1)) hq
    refine hout ?_
    have he : q.2 + b • q.1 + (a'' - b) • q.1 + ((p.2 - q.2) + a' • p.1 - a'' • q.1) =
        p.2 + a' • p.1 := by module
    rwa [he] at h
  · obtain ⟨a', ha1, ha2⟩ := exists_between ha
    have ha0 : 0 ≤ a' := (zero_le_sInf_shiftTimes M p).trans ha1.le
    have hc : Continuous fun q : (B → ℝ) × (B → ℝ) => q.2 + a' • q.1 := by fun_prop
    filter_upwards [nhdsWithin_le_nhds
      (hc.continuousAt.eventually (isOpen_interior.mem_nhds (add_smul_mem M hp ha1)))] with q hq
    exact lt_of_le_of_lt (csInf_le ⟨0, fun _ h => h.1⟩ ⟨ha0, hq⟩) ha2

omit [DecidableEq B] in
/-- The shift is invariant. -/
theorem shift_dualTitsRepresentation (w : M.Group) (p : (B → ℝ) × (B → ℝ)) :
    shift M (M.dualTitsRepresentation w p.1, M.dualTitsRepresentation w p.2) = shift M p := by
  refine congrArg (fun s => sInf s + 1) (ext fun a => ?_)
  refine and_congr_right fun _ => ?_
  rw [← map_smul, ← map_add, M.dualTitsRepresentation_mem_interior_iff]

variable {Y Y' : Set ((B → ℝ) × (B → ℝ))}

/-- Moving the imaginary part along the real part by a part `c` of the shift, from one set of
pairs to another. -/
noncomputable def pushMap (c : ℝ) (h : ∀ p ∈ Y, (p.1, p.2 + (c * shift M p) • p.1) ∈ Y') :
    M.dualTitsRepresentation.DiagonalOrbitSpace Y →
      M.dualTitsRepresentation.DiagonalOrbitSpace Y' :=
  orbitLift (fun p => orbitClass ⟨(p.1.1, p.1.2 + (c * shift M p.1) • p.1.1), h p.1 p.2⟩)
    (by
      intro p q w hw
      refine orbitClass_eq w ?_
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hw
      simp only at h1 h2 ⊢
      rw [map_add, map_smul, ← shift_dualTitsRepresentation M w p.1, hw, h1, h2])

/-- The push by parts `c t` of the shift is continuous jointly in the time and the orbit. -/
theorem continuous_pushMap {T : Type*} [TopologicalSpace T] [LocallyCompactSpace T] {c : T → ℝ}
    (hc : Continuous c) (hY : ∀ p ∈ Y, p.1 ∈ interior M.titsCone)
    (h : ∀ t, ∀ p ∈ Y, (p.1, p.2 + (c t * shift M p) • p.1) ∈ Y') :
    Continuous fun q : T × M.dualTitsRepresentation.DiagonalOrbitSpace Y =>
      pushMap M (c q.1) (h q.1) q.2 := by
  refine Topology.IsQuotientMap.continuous_lift_prod_right isQuotientMap_orbitClass ?_
  simp only [pushMap, orbitLift_orbitClass]
  refine isQuotientMap_orbitClass.continuous.comp (Continuous.subtype_mk ?_ _)
  have hs : Continuous fun p : Y => shift M p.1 :=
    (continuousOn_shift M).comp_continuous continuous_subtype_val fun p => hY _ p.2
  have hp := continuous_subtype_val.comp (continuous_snd (X := T) (Y := Y))
  exact (continuous_fst.comp hp).prodMk ((continuous_snd.comp hp).add
    (((hc.comp continuous_fst).mul (hs.comp continuous_snd)).smul (continuous_fst.comp hp)))

/-- The orbit spaces over the square and over `I × V*` are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_square :
    Nonempty (M.dualTitsRepresentation.DiagonalOrbitSpace M.squareArrangementComplement ≃ₕ
      M.dualTitsRepresentation.DiagonalOrbitSpace M.tubeArrangementComplement) := by
  set S := M.squareArrangementComplement
  set T := M.tubeArrangementComplement
  have hsq : ∀ c : ℝ, 0 ≤ c → ∀ p ∈ S, (p.1, p.2 + (c * shift M p) • p.1) ∈ S := by
    rintro c hc p ⟨hp1, hp2, hr⟩
    refine ⟨hp1, ?_, fun r hR hfix =>
      hr r hR ⟨hfix.1, by simpa [hfix.1] using hfix.2⟩⟩
    rcases hc.eq_or_lt with rfl | hc
    · simpa using hp2
    · exact add_mem_interior_titsCone M hp2
        (smul_mem_interior_titsCone M (mul_pos hc (zero_lt_shift M p)) hp1)
  have hin : ∀ p ∈ T, (p.1, p.2 + (1 * shift M p) • p.1) ∈ S :=
    fun p hp => ⟨hp.1, by simpa [shift] using add_smul_mem M hp.1 (lt_add_one _),
      fun r hR hfix => hp.2 r hR ⟨hfix.1, by simpa [hfix.1] using hfix.2⟩⟩
  have hall : ∀ c : ℝ, ∀ p ∈ T, (p.1, p.2 + (c * shift M p) • p.1) ∈ T :=
    fun c p hp => ⟨hp.1, fun r hR hfix => hp.2 r hR ⟨hfix.1, by simpa [hfix.1] using hfix.2⟩⟩
  have hincl : ∀ p ∈ S, (p.1, p.2 + ((0 : ℝ) * shift M p) • p.1) ∈ T :=
    fun p hp => ⟨hp.1, fun r hR hfix => hp.2.2 r hR ⟨hfix.1, by simpa [hfix.1] using hfix.2⟩⟩
  have hc1 := continuous_pushMap M (T := Unit) (c := fun _ => (0 : ℝ)) continuous_const
    (fun p hp => hp.1) (fun _ => hincl)
  have hc2 := continuous_pushMap M (T := Unit) (c := fun _ => (1 : ℝ)) continuous_const
    (fun p hp => hp.1) (fun _ => hin)
  refine ⟨⟨⟨_, hc1.comp ((continuous_const (y := ())).prodMk continuous_id)⟩,
    ⟨_, hc2.comp ((continuous_const (y := ())).prodMk continuous_id)⟩, ⟨?_⟩, ⟨?_⟩⟩⟩
  · refine ⟨⟨fun q => pushMap M (1 - (q.1 : ℝ)) (hsq _ (sub_nonneg.2 q.1.2.2)) q.2,
      continuous_pushMap M (c := fun t : I => 1 - (t : ℝ)) (by fun_prop) (fun p hp => hp.1)
        fun t => hsq _ (sub_nonneg.2 t.2.2)⟩, fun q => ?_, fun q => ?_⟩ <;>
      obtain ⟨p, rfl⟩ := surjective_orbitClass q <;>
      exact orbitClass_eq 1 (by simp [shift, shiftTimes])
  · refine ⟨⟨fun q => pushMap M (1 - (q.1 : ℝ)) (hall _) q.2,
      continuous_pushMap M (c := fun t : I => 1 - (t : ℝ)) (by fun_prop) (fun p hp => hp.1)
        fun t => hall _⟩, fun q => ?_, fun q => ?_⟩ <;>
      obtain ⟨p, rfl⟩ := surjective_orbitClass q <;>
      exact orbitClass_eq 1 (by simp)

/-- **The square domain**: if the group acts freely and properly discontinuously over `I × V*`
with a `K(A, 1)` as orbit space, then it does so over `I × I`. -/
theorem isEilenbergMacLane_square
    (h : M.dualTitsRepresentation.ActsFreelyProperlyDiscontinuouslyOn
        M.tubeArrangementComplement ∧
      IsEilenbergMacLaneOneB M.BraidGroup
        (M.dualTitsRepresentation.DiagonalOrbitSpace M.tubeArrangementComplement)) :
    M.dualTitsRepresentation.ActsFreelyProperlyDiscontinuouslyOn
        M.squareArrangementComplement ∧
      IsEilenbergMacLaneOneB M.BraidGroup
        (M.dualTitsRepresentation.DiagonalOrbitSpace M.squareArrangementComplement) := by
  obtain ⟨⟨hinv, hfree, hfin⟩, hK⟩ := h
  have hsub : M.squareArrangementComplement ⊆ M.tubeArrangementComplement :=
    fun p hp => ⟨hp.1, hp.2.2⟩
  refine ⟨⟨fun w p hp => ?_,
    fun p hp => hfree p (hsub hp), fun K hK' => hfin K (hK'.trans hsub)⟩, ?_⟩
  · obtain ⟨hI, hr⟩ := hinv w p (hsub hp)
    exact ⟨hI, (M.dualTitsRepresentation_mem_interior_iff w p.2).2 hp.2.1, hr⟩
  exact (nonempty_homotopyEquiv_square M).elim fun e =>
    isEilenbergMacLaneOneB_of_homotopyEquiv e hK

end GarsideBaxter
