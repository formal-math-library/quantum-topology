/-
Solutions which lose one trajectory and at which the linearised problem is onto.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.LostEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.OneTrajectory

/-!
# The linearised problem at solutions which lose one trajectory

On a four-orbifold with cylindrical ends let solutions converge, without bubbles, to a solution at
which the linearised problem is onto, and let the dimension which they lose at the ends be one.  If
the trajectories of dimension one are regular, then the linearised problem is onto at almost all of
these solutions.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.surjective_linearization`: trajectories of dimension one.
* `FurtherProofs.Orbifold.Family.IsCylindricalAfter.eventually_surjective_of_isBrokenLimit`:
  solutions which lose one trajectory.
-/

open Set Filter Function
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

/-- **Trajectories of dimension one** are regular if all trajectories are up to this dimension. -/
theorem SliceDatum.surjective_linearization {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [J.Boundaryless] {N : SliceDatum J} [ConnectedSpace N.Slice]
    (hN : N.term.IsRegular) {s s' : N.CriticalClass}
    (hN' : ((N.family Unit).problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ N.cylinder.between (fun _ => s) fun _ => s'} 1)
    {c : N.CriticalClass → N.CriticalClass → ℝ}
    (hi : N.cylinder.HasIndices N.perturbation fun z => c (z (.inl 0)) (z (.inr 0)))
    {B : ℝ × N.Slice → FormSpace} (hB : N.term.IsSolutionOn univ B) (hb : ∃ C, ∀ p, ‖B p‖ ≤ C)
    (hx : B ∈ N.cylinder.between (fun _ => s) fun _ => s')
    (h : 4 * N.bundle.cylinder.charge B + c s s' = 1) :
    Surjective (((N.family Unit).problem fun _ _ => ()).linearization ((), B)) := by
  have hk (k : Fin 1 ⊕ Fin 1) :
      (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).term.IsRegular := by
    rcases k with k | k <;> exact hN
  have hC (k : Fin 1 ⊕ Fin 1) :
      ConnectedSpace (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).Slice := by
    rcases k with k | k <;> exact inferInstanceAs (ConnectedSpace N.Slice)
  have hs : ((N.family Unit).problem fun _ _ => ()).IsSolution ((), B) :=
    ⟨⟨hB.isConnection, hb⟩, (equation_family_eq_zero_iff_isSolutionOn hB.isConnection).2 hB, rfl⟩
  have hi' : N.cylinder.HasIndices (N.family Unit).fixedTerm
      fun z => c (z (.inl 0)) (z (.inr 0)) := hi
  obtain ⟨d, ⟨L, hL, hF, hd⟩, h1⟩ := hi'.exists_hasDimension hk (N.isAdapted_family Unit)
    (N.bundle.cylinder.theory.isCondition_of_subsingleton fun (_ : Unit) _ => ()) (fun _ => .one)
      hs.isField hs.equation_eq_zero ((SliceDatum.between_eq s s').subset hx)
  rw [add_sub_cancel_right] at h1
  rw [hL.linearization_eq]
  refine hN' _ ⟨hs, hx⟩ L hL hF (hd.trans_le ?_)
  exact_mod_cast (h1.trans h).le

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] {P : Family F Λ} {x : ∀ k, (N k).CriticalClass}

open Classical in
/-- **Solutions which lose one trajectory**: the linearised problem is onto if it is onto at the
limit and if the trajectories of dimension one are regular. -/
theorem Family.IsCylindricalAfter.eventually_surjective_of_isBrokenLimit
    (hP : P.IsCylindricalAfter W 0) (hN : ∀ k, (N k).IsMorse)
    (hN' : ∀ k s t, (((N k).family Unit).problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ (N k).cylinder.between (fun _ => s) fun _ => t} 1)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) {ι : Type}
    {l : Ultrafilter ι} {z : ι → Λ × (M → FormSpace)} {z' : Λ × (M → FormSpace)}
    {u : ∀ k, (N k).CriticalClass} {q : κ → ℝ}
    {c : ∀ k, (N k).CriticalClass → (N k).CriticalClass → ℝ}
    (h : W.IsBrokenLimit (P.problem fun _ _ => ()) l z x z' u 0 q)
    (hz : ∀ i, (P.problem fun _ _ => ()).IsSolution (z i)) (hzx : ∀ i, (z i).2 ∈ W.withLimits x)
    (hc : ∀ k, (N k).IsGrading (c k))
    (hi : ∀ k, (N k).cylinder.HasIndices (N k).perturbation fun z =>
      c k (z (.inl 0)) (z (.inr 0))) (k₀ : κ)
    (he : ∀ k, 4 * q k + (if 0 < ε k then c k (u k) (x k) else c k (x k) (u k)) =
      if k = k₀ then 1 else 0)
    (h' : Surjective ((P.problem fun _ _ => ()).linearization z')) :
    ∀ᶠ i in l, Surjective ((P.problem fun _ _ => ()).linearization (z i)) := by
  have (k : κ) := (hN k).connectedSpace
  obtain ⟨t, τ, S, D, B, ht, hl, hτ, hD, hDz, hS, hB, hq, hE⟩ := h.exists_isTrajectoryLimit
    (fun k => (hN k).isRegular) hP.isCylindrical.isAdapted (fun i => (hz i).isField.1)
    (fun i => (hz i).equation_eq_zero) hzx hc ((he k₀).trans (if_pos rfl))
    fun k hk => (he k).trans (if_neg hk)
  refine hP.eventually_surjective_of_isTrajectoryLimit hN hM hz ht hl h' hτ hD hDz hS hB ?_
    (SliceDatum.surjective_linearization (hN k₀).isRegular (hN' k₀ _ _) (hi k₀) hB.isSolutionOn
      hB.exists_norm_le hB.mem_between hq) hE
  split_ifs <;> rfl

end FurtherProofs.Orbifold
