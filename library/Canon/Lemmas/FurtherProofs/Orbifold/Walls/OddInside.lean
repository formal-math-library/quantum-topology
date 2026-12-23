/-
Complete data inside of a wall where all indices are odd.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Parity
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.ExistsNeck
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Faces
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.PassageMap

/-!
# Odd insides of walls

The inside of a wall is a bordism with one end.  If its parity and the degrees of the generators at
the wall add up to one, then all indices inside are odd.  So regular solutions there are never
isolated.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.hasParity_of_toBordism`: the parity of the ends.
* `FurtherProofs.Orbifold.WallPart.IsComplete.hasDimensionsAlong_one`: **odd insides**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Module

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace Bordism SliceType

/-- The parity of a bordism is that of its ends. -/
theorem QuaternionBundle.Ends.hasParity_of_toBordism {ι κ : Type} [Fintype ι] [Fintype κ]
    {N : ι → FloerSlice} {N' : κ → FloerSlice} {M : Type} [TopologicalSpace M] [MeasurableSpace M]
    [BorelSpace M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] [T2Space M]
    {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F : QuaternionBundle T}
    {W : F.Ends (slice N N') (endSign ι κ)}
    {hM : HasIndexStep (indexStep FloerSlice) (𝓘(ℝ, ℝ).prod (𝓡 3)) M} {h} {c : ZMod 2}
    (hc : (W.toBordism hM h).HasParity c) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] {P : Family F Λ} (hP : P.IsCylindrical W) :
    W.HasParity P fun x => c + ∑ e, (Sum.elim N N' e).degree (x e) := by
  obtain rfl : ‹MeasurableSpace M› = borel M := BorelSpace.measurable_eq
  exact hc (W.toModel hM h) hP

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ} {J : FloerSlice} {w : Wall F J.datum r}

/-- **Odd insides.**  If all indices inside of a wall are odd, then the solutions for complete data
there have at least the dimension one. -/
theorem WallPart.IsComplete.hasDimensionsAlong_one {X : WallPart (fun _ : Unit => w) fun _ => 1}
    {V : Family X.bundle Unit} {c : ℝ} (hV : X.IsComplete V c) (hr : 0 ≤ r)
    (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M)
    {R : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice fun _ : Unit => J)} {e e' m m' a S}
    (hR : R.IsPart F {x | w.place x < 0} e e' m m' a S) {δ : ℝ} (hδ : 0 < δ)
    (he' : ∀ q : ℝ × J.Space, 1 < q.1 → e' (.inr ()) q = w.map (-(δ * (1 + q.1)⁻¹), q.2))
    (hm' : ∀ q, m' (.inr ()) q = .refl ℝ ℍ[ℝ]) {d : ZMod 2} (hJ : ∀ s, J.degree s = d)
    (hd : R.HasParity (d + 1)) : V.HasDimensionsAlong X.ends ⊤ 1 := by
  have := J.connectedSpace
  have hX : Nonempty X.part := ⟨(X.ends.endAt ()).map (0, Classical.arbitrary J.Space)⟩
  have hk {P : (Empty ⊕ Empty) ⊕ (Empty ⊕ Unit) → Prop} (h : P (.inr (.inr ()))) : ∀ k, P k := by
    rintro ((k | k) | (k | k))
    exacts [k.elim, k.elim, k.elim, h]
  obtain ⟨W, hW⟩ := X.ends.exists_isReindexed (N' := slice (Sum.elim noSlice noSlice)
    (Sum.elim noSlice fun _ : Unit => J)) (ε' := endSign (Empty ⊕ Empty) (Empty ⊕ Unit))
    ((Equiv.emptySum _ _).trans (Equiv.emptySum _ _)) (hk rfl) (hk rfl)
  have hWp := X.isPiece.of_isReindexed (w₁ := Sum.rec (Sum.rec (fun k => k.elim) fun k => k.elim)
    (Sum.rec (fun k => k.elim) fun _ => w)) hW (hk .rfl)
  have hMp : HasIndexStep (indexStep FloerSlice) (𝓘(ℝ, ℝ).prod (𝓡 3)) X.part :=
    hM.hasIndexStep.openPart X.part
  have hWt (U : Set X.part) (hU : IsClopenOnStrata (𝓘(ℝ, ℝ).prod (𝓡 3)) U) (hne : U.Nonempty) :
      ∃ y ∈ U, 0 < W.time y := hW.time_eq ▸ X.exists_time_pos U hU hne
  have hP := hW.isCylindrical hV.isIn.toIsCylindrical
  -- the part of the wall is the bordism
  obtain ⟨j, hj, hjt, hjA, hjv⟩ := hWp.exists_agreesAlong hr (δ := fun _ => δ) fun _ => hδ
  have hU : j '' univ = {x | w.place x < 0} := by
    rw [← hj, j.image_source_eq_target, hjt]
    ext x
    exact ⟨fun h => by simpa [endSign] using h (.inr (.inr ())), fun h => hk (by
      show 1 * w.place x < 0
      rwa [one_mul])⟩
  have h0 := (isEmbedded_refl (W.toBordism hMp hWt)).isPart_refl.trans hjA.isPositive
    (fun _ _ _ => rfl) hjA.isCovered hj.ge
  obtain ⟨Φ, hΦ⟩ := hR.isIsomorphism_of_eqOn { h0 with target_eq := h0.target_eq.trans hU }
    (r := δ + 1) (by linarith) (Sum.rec (fun k => k.elim) fun k => k.elim)
    (Sum.rec (fun k => k.elim) fun _ q hq => by
      have h1 := hjv (.inr (.inr ())) q.1 (le_of_lt hq) q.2
      simp only [endSign, Sum.elim_inr, one_mul] at h1
      exact (he' q (by linarith [show δ + 1 < q.1 from hq])).trans h1.symm)
    (Sum.rec (fun k => k.elim) fun k => k.elim) (Sum.rec (fun k => k.elim) fun _ _ _ _ => hm' _)
  have h1 := QuaternionBundle.Ends.HasParity.hasDimensionsFrom_one
    (QuaternionBundle.Ends.hasParity_of_toBordism (hΦ.hasParity hd) hP) (fun x => by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Sum.elim_inr, Finset.univ_unique,
        Finset.sum_singleton, zero_add, finrank_zero_of_subsingleton, Nat.cast_zero]
      refine (congrArg (d + 1 + ·) (hJ _)).trans ?_
      linear_combination CharTwo.add_self_eq_zero d)
    fun x z hz L hL hF hd => (hW.isComplete hV.isComplete).isRegularTo x z hz L hL hF
      (hd.trans zero_le_one)
  have := sigmaCompactSpace_quotient (𝓘(ℝ, ℝ).prod (𝓡 3)) X.part
  exact hW.symm.hasDimensionsAlong ((Family.HasDimensionsFrom.hasDimensionsAlong hMp (hk J.isMorse)
    hP hWt (l₀ := ()) fun x d z hz _ => h1 z hz trivial).mono (fun s hs =>
      mem_top.2 (eq_univ_of_forall fun _ => mem_of_mem_nhds hs)) le_rfl)

end FurtherProofs.Orbifold
