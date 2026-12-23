/-
Numbers of solutions modulo automorphisms on isomorphic bordisms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Invariance
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.FormSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CarriedSums
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.FormComparison

/-!
# Numbers of solutions modulo automorphisms on isomorphic bordisms

An isomorphism of bordisms carries data which live late on the ends along, with the automorphisms
which keep them, and with the signs which belong to a two-form.  So the numbers of solutions modulo
automorphisms agree on isomorphic bordisms, up to a boundary.

## Main results

* `FurtherProofs.Orbifold.Bordism.IsIsomorphism.orbitNumber_sub_mem_range`: **any two data**.
* `FurtherProofs.Orbifold.Bordism.IsIsomorphism.sub_mem_range_boundary`: **the numbers of
  solutions**.
-/

open scoped Manifold Quaternion
open Set Function
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {N : ι → FloerSlice}
  {N' : κ → FloerSlice} {X X' : Bordism N N'} {S : ∀ i, (N i).Symmetry}
  {S' : ∀ k, (N' k).Symmetry} {r : ι → ℕ} {r' : κ → ℕ}

/-- Isomorphic bordisms have data with the same numbers of solutions. -/
private theorem IsIsomorphism.exists_isFormFamily {j U} (h : X.IsIsomorphism X' j U)
    (hr : Injective r) (hr' : Injective r') {a : X.OrientingForm S S'} {a' : X'.OrientingForm S S'}
    (ha : a.IsPullback a' j) {m : X.Model} {w : m.bundle.TwoForm}
    (hw : w.IsPartOf X.frame (.refl X.Space) a.toFun)
    (hwW : m.ends.IsAtEnds (fun e => (normalSigns S S' e).unitForm) w) {m' : X'.Model}
    {w' : m'.bundle.TwoForm} (hw' : w'.IsPartOf X'.frame (.refl X'.Space) a'.toFun)
    (hwW' : m'.ends.IsAtEnds (fun e => (normalSigns S S' e).unitForm) w') :
    ∃ (P : Family m.bundle Unit) (P' : Family m'.bundle Unit)
      (o : ∀ x, P.Signs (m.ends.withLimits x)) (o' : ∀ x, P'.Signs (m'.ends.withLimits x)),
        m.IsFormFamily S S' r r' w P o univ ∧ m'.IsFormFamily S S' r r' w' P' o' univ ∧
        P'.metric () = 1 ∧ (∃ R, (P.metric (), P.term ()) ∈ m.ends.continuationData R) ∧
        (∃ R, (P'.metric (), P'.term ()) ∈ m'.ends.continuationData R) ∧
        toOrbits m.ends S S' (fun x y => entries o (P.problem fun _ _ => ()) univ x y /
            m.ends.hiddenOrder) =
          toOrbits m'.ends S S' (fun x y => entries o' (P'.problem fun _ _ => ()) univ x y /
            m'.ends.hiddenOrder) := by
  have (e : ι ⊕ κ) : ConnectedSpace (slice N N' e).Slice :=
    inferInstanceAs (ConnectedSpace (Sum.elim N N' e).datum.Slice)
  have hN (e : ι ⊕ κ) : (slice N N' e).term.IsRegular := (Sum.elim N N' e).isRegular
  obtain ⟨ρ, hρ, hj, hE⟩ := h.exists_isEquivalence m m'
  obtain ⟨R₀, hR₀, h1⟩ := m'.ends.exists_isRegularTo_commutingData (G := groups S S')
    (Sum.rec (fun i => (S i).isSymmetryGroup) fun k => (S' k).isSymmetryGroup)
    (Sum.rec (fun i => (S i).isSlight_compl_regular) fun k => (S' k).isSlight_compl_regular)
    (fun _ hU => m'.exists_time_pos (isClopenOnStrata hU)) hN
  obtain ⟨R, hR, hRρ⟩ : ∃ R, R₀ ≤ R ∧ ρ + 2 ≤ R :=
    ⟨max R₀ (ρ + 2), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨P, h0, hPw, hPs, hPc, hP, hk⟩ := h1 R hR
  obtain ⟨o, ho, hoD⟩ := hwW'.exists_isOrientedBy (r := Sum.elim r r') hN (eq_of_order_eq hr hr')
    hPc (d := fun e => (Sum.elim N N' e).degree)
    (Sum.rec (fun i => (S i).degree_inl) fun k => (S' k).degree_inl)
    (o₀ := fun e => (Sum.elim N N' e).signs)
    (Sum.rec (fun i => (S i).isGivenBy) fun k => (S' k).isGivenBy)
  -- the image of a datum which begins late
  have hj' k t y (ht : ρ + 1 < endSign ι κ k * t) := hj k t y ((lt_add_one ρ).trans ht)
  have hG (l x) : ((P.metric l).toFun x).PosDef := by
    have h1 : (P.metric l).toFun x = 1 := congrArg (fun G => G.toFun x) h0
    exact h1 ▸ Matrix.PosDef.one
  have hC : IsClosed {x | R ≤ m'.ends.time x} :=
    isClosed_le continuous_const m'.ends.isEndSystem.contMDiff.continuous
  have hK (x) (hx : m.ends.time x ≤ ρ) : ¬R ≤ m'.ends.time (j x) := fun h1 => by
    have h2 := hE.max_time_eq hj le_rfl hρ x
    rw [max_eq_left hx, max_eq_right (by linarith)] at h2
    linarith
  have h2 := hPc.carry hPw hE hC hK hj
  have h3 := Family.IsSliced.carry hE hj' (fun x hx => hx.trans (lt_add_one ρ).le) (by linarith)
    (by linarith) (fun y hy => hRρ.trans hy) hPw hC hK (hPs.isSliced (by linarith) (by linarith))
  have h4 := Family.isImage_carry hPw hE hC hK hG (c := fun _ _ => ()) (c' := fun _ _ => ())
    fun _ _ => rfl
  obtain ⟨o', ho', hoD', h5⟩ := h4.exists_isOrientedBy hPc h2 (fun _ _ _ _ => rfl) hj hN
    (eq_of_order_eq hr hr') a'.isOrientingForm m'.agreesAlong.isPositive.symm hw' hwW'
    (OpenPartialHomeomorph.refl_trans j ▸ hw.trans ha) hwW ho hoD
  have h6 {X : Bordism N N'} {m : X.Model} {R} {P : Family m.bundle Unit}
      (h : P.IsSliced m.ends R) : ∃ R, (P.metric (), P.term ()) ∈ m.ends.continuationData R :=
    ⟨R, QuaternionBundle.Ends.slicedData_subset
      (fun _ hU => m.exists_time_pos (isClopenOnStrata hU)) (h.mem_slicedData ())⟩
  refine ⟨_, P, o', o, ⟨h2.isRegularOver fun x => ?_, fun l V hV b hb => ?_, ho', hoD'⟩,
    ⟨hPc.isRegularOver hP, fun _ => h0.symm ▸ hk, ho, hoD⟩, h0, h6 h3,
    h6 (hPs.isSliced (by linarith) one_pos), ?_⟩
  · exact (h4.isRegularTo_iff (fun _ => continuous_of_discreteTopology)
      (fun _ => continuous_of_discreteTopology) hj).2 (hP x)
  · obtain ⟨V', hV', ⟨b', hb'⟩, h7⟩ := hE.exists_isTurn_symm hj hV hb
    exact Family.keeps_carry hPw hE hC hK hb h7 (h := hb') (hk V' hV' b' hb')
  · funext s t
    refine (hE.orbitSum_eq hj _ _).trans (congrArg (m'.ends.orbitSum _ · _) (funext fun z => ?_))
    exact congrArg₂ (· / ·) (h5 _ univ) (congrArg Nat.cast (hE.hiddenOrder_eq hj))

/-- **Data on isomorphic bordisms**: the numbers of solutions modulo automorphisms differ by a
boundary. -/
theorem IsIsomorphism.orbitNumber_sub_mem_range {j U} (h : X.IsIsomorphism X' j U)
    (hr : Injective r) (hr' : Injective r') {a : X.OrientingForm S S'} {a' : X'.OrientingForm S S'}
    (ha : a.IsPullback a' j) {m : X.Model} {w : m.bundle.TwoForm}
    (hw : w.IsPartOf X.frame (.refl X.Space) a.toFun) {m' : X'.Model} {w' : m'.bundle.TwoForm}
    (hw' : w'.IsPartOf X'.frame (.refl X'.Space) a'.toFun) {P : Family m.bundle Unit} {o}
    (hP : m.IsFormFamily S S' r r' w P o univ) (hPm : P.metric () = 1)
    (hPR : ∃ R, (P.metric (), P.term ()) ∈ m.ends.continuationData R) {P' : Family m'.bundle Unit}
    {o'} (hP' : m'.IsFormFamily S S' r r' w' P' o' univ) (hPm' : P'.metric () = 1)
    (hPR' : ∃ R, (P'.metric (), P'.term ()) ∈ m'.ends.continuationData R) :
    ((fun s t => QuaternionBundle.orbitNumber (m'.ends.symmetries (groups S S'))
        (P'.problem fun _ _ => ()) {z | z.2 ∈ m'.ends.withOrbits (groups S S') (orbits s t)}
          (solutionSign o')) - fun s t => QuaternionBundle.orbitNumber
            (m.ends.symmetries (groups S S')) (P.problem fun _ _ => ())
              {z | z.2 ∈ m.ends.withOrbits (groups S S') (orbits s t)} (solutionSign o) :
        OrbitEntries S S') ∈ (OrbitEntries.boundary r r').range := by
  have h1 := a.isAtEnds hw
  have h1' := a'.isAtEnds hw'
  obtain ⟨P₀, P₁, o₀, o₁, h2, h3, h4, h5, h6, h7⟩ := h.exists_isFormFamily hr hr' ha hw h1 hw' h1'
  rw [hP.orbitNumber_eq hPm, hP'.orbitNumber_eq hPm']
  have h8 := add_mem (h3.toOrbits_sub_mem_range hr hr' h1' h4 h6 hP' hPR')
    (hP.toOrbits_sub_mem_range hr hr' h1 hPm hPR h2 h5)
  rwa [h7, sub_add_sub_cancel] at h8

/-- The numbers of solutions modulo automorphisms are those of data which can be compared. -/
theorem IsOrbitCount.exists_isFormFamily {a : X.OrientingForm S S'} {c : OrbitEntries S S'}
    (hc : X.IsOrbitCount r r' a c) : ∃ (m : X.Model) (w : m.bundle.TwoForm)
      (P : Family m.bundle Unit) (o : ∀ x, P.Signs (m.ends.withLimits x)),
        w.IsPartOf X.frame (.refl X.Space) a.toFun ∧ m.IsFormFamily S S' r r' w P o univ ∧
        P.metric () = 1 ∧ (∃ R, (P.metric (), P.term ()) ∈ m.ends.continuationData R) ∧
        c = fun s t => QuaternionBundle.orbitNumber (m.ends.symmetries (groups S S'))
          (P.problem fun _ _ => ()) {z | z.2 ∈ m.ends.withOrbits (groups S S') (orbits s t)}
            (solutionSign o) := by
  obtain ⟨-, -, m, w, P, o, hPm, ⟨R, hR, hPs⟩, hP, hPG, hw, ho, hoD, rfl⟩ := hc
  exact ⟨m, w, P, o, hw, ⟨hP, fun _ => hPm.symm ▸ hPG, ho, hoD⟩, hPm, ⟨R,
    QuaternionBundle.Ends.slicedData_subset (fun _ hU => m.exists_time_pos (isClopenOnStrata hU))
      ((hPs.isSliced hR hR).mem_slicedData ())⟩, rfl⟩

/-- **Isomorphic bordisms**: the numbers of solutions modulo automorphisms differ by a boundary. -/
theorem IsIsomorphism.sub_mem_range_boundary {j U} (h : X.IsIsomorphism X' j U)
    {a : X.OrientingForm S S'} {a' : X'.OrientingForm S S'} (ha : a.IsPullback a' j)
    {c c' : OrbitEntries S S'} (hc : X.IsOrbitCount r r' a c) (hc' : X'.IsOrbitCount r r' a' c') :
    c' - c ∈ (OrbitEntries.boundary r r').range := by
  obtain ⟨m, w, P, o, hw, h1, h2, h3, rfl⟩ := hc.exists_isFormFamily
  obtain ⟨m', w', P', o', hw', h1', h2', h3', rfl⟩ := hc'.exists_isFormFamily
  exact h.orbitNumber_sub_mem_range hc.1 hc.2.1 ha hw hw' h1 h2 h3 h1' h2' h3'

end FurtherProofs.Orbifold.Bordism
