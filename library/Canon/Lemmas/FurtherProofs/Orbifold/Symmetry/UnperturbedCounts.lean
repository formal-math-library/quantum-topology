/-
Numbers of solutions modulo automorphisms of the equation without perturbations.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CarriedOrbits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CoarserCounts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ExistsCount
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.KeptSigns

/-!
# Counts without perturbations

If all solutions of the equation without perturbations on a bordism are regular, then this equation
gives the numbers of solutions modulo automorphisms.  If all solutions with given limits are
equivalent, then their number is a sign.

## Main result

* `FurtherProofs.Orbifold.Bordism.exists_isOrbitCount_of_term_eq_zero`
-/

open scoped Manifold Quaternion
open Set Function

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {N : ι → FloerSlice}
  {N' : κ → FloerSlice} {X : Bordism N N'} {S : ∀ i, (N i).Symmetry}
  {S' : ∀ k, (N' k).Symmetry} {r : ι → ℕ} {r' : κ → ℕ} {m : X.Model} {P : Family m.bundle Unit}

/-- **The equation without perturbations** gives the numbers of solutions if all solutions are
regular.  If all solutions with given limits are equivalent, then their number is a sign. -/
theorem exists_isOrbitCount_of_term_eq_zero (h1 : P.metric () = 1) (h0 : P.fixedTerm.toFun = 0)
    (h0' : P.term () = 0) (hP : P.IsCylindrical m.ends)
    (hreg : ∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ m.ends.withLimits x} 1)
    (a : X.OrientingForm S S') (hr : Injective r) (hr' : Injective r') :
    ∃ (w : m.bundle.TwoForm) (o : ∀ x, P.Signs (m.ends.withLimits x)) (c : OrbitEntries S S'),
      w.IsPartOf X.frame (.refl X.Space) a.toFun ∧
      m.ends.IsOrientedBy (normalSigns S S') (Sum.elim r r') w o ∧ X.IsOrbitCount r r' a c ∧
      ∀ s t A₀, (P.problem fun _ _ => ()).IsSolution ((), A₀) →
        (P.problem fun _ _ => ()).IsRegular ((), A₀) →
        A₀ ∈ m.ends.withOrbits (groups S S') (orbits s t) →
        (∀ A ∈ m.ends.withOrbits (groups S S') (orbits s t),
          (P.problem fun _ _ => ()).IsSolution ((), A) →
          (P.problem fun _ _ => ()).IsRegular ((), A) →
            m.bundle.AreSymmetric (m.ends.symmetries (groups S S')) A₀ A) →
        c s t = solutionSign o ((), A₀) := by
  have (e : ι ⊕ κ) : ConnectedSpace (slice N N' e).Slice :=
    inferInstanceAs (ConnectedSpace (Sum.elim N N' e).datum.Slice)
  obtain ⟨w, hw, hwW⟩ := a.exists_isPartOf m
  obtain ⟨o, ho, ho'⟩ := hwW.exists_isOrientedBy (r := Sum.elim r r')
    (fun e => (Sum.elim N N' e).isRegular) (eq_of_order_eq hr hr') hP
    (d := fun e => (Sum.elim N N' e).degree)
    (Sum.rec (fun i => (S i).degree_inl) fun k => (S' k).degree_inl)
    (o₀ := fun e => (Sum.elim N N' e).signs)
    (Sum.rec (fun i => (S i).isGivenBy) fun k => (S' k).isGivenBy)
  obtain ⟨t, N₁, J, h⟩ := m.ends.exists_isProductSystem (G := P.metric ()) (R' := 1)
    (fun x _ => h1 ▸ rfl) le_rfl one_pos
  have h2 : m.bundle.IsSliced {x | m.ends.time x < 1} t N₁ 0 :=
    ⟨fun _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩
  have hk : (1, P.term ()) ∈ m.bundle.commutingData (m.ends.symmetries (groups S S')) :=
    fun U hU b h A hA x => by simp [h0']
  refine ⟨w, o, _, hw, ho', ⟨hr, hr', m, w, P, o, h1,
    ⟨1, one_pos, fun _ => ⟨_, _, t, N₁, J, h, h0 ▸ h2, h0' ▸ h2⟩⟩, hP.isRegularOver hreg,
      hk, hw, ho, ho', rfl⟩, fun s t A₀ hA₀ hR hm hu => ?_⟩
  have h𝒰 := QuaternionBundle.innerAutomorphisms_le_symmetries (W := m.ends) (G := groups S S')
    (Sum.rec (fun i => (S i).isSymmetryGroup.innerAutomorphisms_le)
      fun k => (S' k).isSymmetryGroup.innerAutomorphisms_le)
  set K : Set (Unit × (X.Space → PropertyP.FormSpace)) :=
    {z | z.2 ∈ m.ends.withOrbits (groups S S') (orbits s t)}
  have h3 {A} (hA : A ∈ ((P.problem fun _ _ => ()).coarsen (m.bundle.AreSymmetric
      (m.ends.symmetries (groups S S')))).solutions K) :=
    (P.problem fun _ _ => ()).solutions_coarsen K ▸ hA
  refine (Problem.count_eq_sum (R := {((), A₀)}) _ (fun z hz z' hz' _ he hz₀ => ?_)
    (fun z hz => ?_) fun z hz hz₀ => ?_).trans (Finset.sum_singleton _ _)
  · have h4 := h3 hz
    have h5 := h3 hz'
    obtain ⟨x, -, hx⟩ := h4.2
    obtain ⟨U, hU, b, h, h6⟩ :=
      (QuaternionBundle.isGaugeEquivalent_coarsen_iff h𝒰 h4.1.isField h5.1.isField).1 he
    refine ⟨?_, solutionSign_eq_of_areSymmetric hP ⟨(), h1⟩ (fun _ => h1 ▸ hk) ho.isInvariant ho'
      h4.1 hz₀ hx ⟨U, hU, b, h, h6⟩⟩
    have hI : h.IsImage (P.problem fun _ _ => ()) (P.problem fun _ _ => ()) :=
      ⟨fun _ _ => rfl, fun l A x hA => hk U hU b h A hA x, fun _ _ => rfl⟩
    have h7 := (hI.transfer.isomorphism.isRegular_iff h4.1).2 hz₀
    obtain ⟨⟨⟩, B⟩ := z'
    obtain rfl : h.carry z.2 = B := h6
    exact h7
  · obtain rfl := Finset.mem_singleton.1 hz
    exact ⟨(P.problem fun _ _ => ()).solutions_coarsen K ▸ ⟨hA₀, hm⟩, hR⟩
  · have h4 := h3 hz
    refine ⟨((), A₀), ⟨Finset.mem_singleton_self _, rfl, .rel _ _ (.inr (hu _ h4.2 h4.1 hz₀))⟩, ?_⟩
    rintro w ⟨hw, -⟩
    exact Finset.mem_singleton.1 hw

end FurtherProofs.Orbifold.Bordism
