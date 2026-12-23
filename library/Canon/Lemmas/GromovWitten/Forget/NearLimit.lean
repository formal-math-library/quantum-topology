/-
Forgetting the last mark of stable curves which converge by maps.
-/
import Canon.Lemmas.GromovWitten.Hodge.NearLimit
import Canon.Lemmas.StableMappingClass.Moduli.Maps.ForgetContinuity

/-!
# Forgetting the last mark of converging curves

Let stable curves converge, and let each of them stay stable without its last mark.  Then they tend
to their limit by maps which carry the last mark to the last mark, and by the same maps the curves
without that mark tend to the stabilisation of the limit.

## Main results

* `GromovWitten.exists_isNearLimit_forget`.
-/

open Filter Function Set Topology Metric StableMappingClass.Moduli RiemannSurface
open scoped Manifold

noncomputable section

namespace GromovWitten

variable {g n : ℕ} {C' : StableNodalCurve g (n + 1)} {C : StableNodalCurve g n}
  {i : C.carrier → C'.carrier}

/-- **Coordinates of the stabilised curve** for which curves are nearly within it by the restricted
maps, for small radii. -/
theorem exists_stabilised_coordinates (hg : 2 < 2 * g + n) (H : IsStabilisationMap C' C i)
    {z : (Fin C'.nodes × Bool) ⊕ Fin (n + 1) → OpenPartialHomeomorph C'.carrier ℂ}
    (hz : IsCoordinateSystem (specialPoint C') z) :
    ∃ zC, IsCoordinateSystem (specialPoint C) zC ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ (ε : ℝ) (D : StableNodalCurve g n) (f : C'.carrier → D.carrier),
        IsNearlyWithinBy (fun s => z (Sum.map id Fin.castSucc s)) r ε D f →
          IsNearlyWithinBy zC r ε D (f ∘ i) := by
  obtain ⟨hi, hi', ⟨his, hin, him⟩ | ⟨P, rfl, hgen, hc, hr, hn, hm⟩⟩ := H
  · obtain ⟨e, rfl⟩ := exists_biholomorph_of_bijective hi hi' ⟨hi'.injective, his⟩
    obtain ⟨zC, hzC, hren⟩ := exists_renamed_coordinates (g := g) (p := keptSpecial C')
      (z := fun s => z (Sum.map id Fin.castSucc s)) ⟨fun s => hz.1 _,
        hz.2.comp_of_injective (injective_id.sumMap (Fin.castSucc_injective n))⟩
      (injective_keptSpecial C') e (q := specialPoint C) ((toNodalCurve C).injective_branch.sumElim
        C.injective_mark fun p m h => C.mark_ne_branch m p h.symm)
      (by
        have h1 := hin.symm
        rw [StableNodalCurve.nodePairs, StableNodalCurve.nodePairs, ← range_comp] at h1
        exact h1) fun j => (him j).symm
    exact ⟨zC, hzC, Eventually.of_forall fun r ε D f hf => hren r ε D f hf⟩
  · exact exists_limit_coordinates hg hi hi' hgen hc hr hn hm hz

/-- **Forgetting the last mark of converging curves.** -/
theorem exists_isNearLimit_forget (hg : 2 < 2 * g + n) (H : IsStabilisationMap C' C i)
    {D' : ℕ → StableNodalCurve g (n + 1)} {D : ℕ → StableNodalCurve g n}
    (d : ∀ k, Biholomorph (D k).carrier (D' k).carrier)
    (hd : ∀ k, Sym2.map (d k).toEquiv '' (D k).nodePairs = (D' k).nodePairs)
    (hdm : ∀ k j, (D' k).mark (Fin.castSucc j) = (d k).toEquiv ((D k).mark j))
    (hD : Tendsto (fun k => StableNodalCurve.Moduli.mk (D' k)) atTop
      (𝓝 (StableNodalCurve.Moduli.mk C'))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : ∀ k, C'.carrier → (D' (φ k)).carrier,
      IsNearLimit C' (fun k => D' (φ k)) h ∧
      IsNearLimit C (fun k => D (φ k)) (fun k => (d (φ k)).toEquiv.symm ∘ h k ∘ i) ∧
      ∀ k, h k (C'.mark (Fin.last n)) = (D' (φ k)).mark (Fin.last n) := by
  have := C'.compactSpace
  obtain ⟨z, hz⟩ := exists_isCoordinateSystem (p := specialPoint C')
    ((toNodalCurve C').injective_branch.sumElim C'.injective_mark
      fun p m hpm => C'.mark_ne_branch m p hpm.symm)
  obtain ⟨zC, hzC, hlim⟩ := exists_stabilised_coordinates hg H hz
  set w : (Fin C'.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C'.carrier ℂ :=
    fun s => z (Sum.map id Fin.castSucc s)
  set r : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 2) with hrdef
  have hr : ∀ m, r m ∈ Ioo (0 : ℝ) 1 := fun m =>
    ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith [m.cast_nonneg (α := ℝ)]⟩
  have hr0 : Tendsto r atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hK : ∀ m, IsCompact (core w (r m)) ∧ Disjoint (core w (r m)) C'.branchSet := fun m => by
    refine ⟨(isClosed_core fun s => ball_subset_closedBall.trans
      ((closedBall_subset_closedBall (hr m).2.le).trans (hz.1 _).2.2.2)).isCompact,
      Set.disjoint_left.2 fun p hp hb => ?_⟩
    obtain ⟨k, b, rfl⟩ := exists_branch_eq hb
    refine hp (.inl (k, b)) ⟨0, mem_ball_self (hr m).1, ?_⟩
    change (z (.inl (k, b))).symm 0 = _
    rw [← (hz.1 (.inl (k, b))).2.2.1, (z (.inl (k, b))).left_inv (hz.1 (.inl (k, b))).2.1]
    rfl
  obtain ⟨φ, hφ, hdef⟩ := extraction_forall_of_eventually' (P := fun m k =>
      C'.IsDeformationWithin (core w (r m)) (r m) (D' k)) fun m =>
    eventually_atTop.1 (tendsto_mk_iff.1 hD _ _ (hK m).1 (hK m).2 (hr m).1)
  choose h hh hhD hlast using fun m => exists_isNearlyWithinBy_forget (d (φ m)) (hd _) (hdm _) hz
    (hr m).1 (hr m).2.le (hdef m)
  refine ⟨φ, hφ, h, ⟨z, hz, fun s hs ε hε => ?_⟩, ⟨zC, hzC, fun s hs ε hε => ?_⟩, hlast⟩
  · filter_upwards [hr0.eventually (gt_mem_nhds hs.1), hr0.eventually (gt_mem_nhds hε)]
      with m hm hm'
    exact ((hh m).of_le hz (hr m).1 hm.le hs.2).mono hm'.le
  · filter_upwards [hr0.eventually (gt_mem_nhds hs.1), hr0.eventually (gt_mem_nhds hε),
      (tendsto_nhdsWithin_iff.2 ⟨hr0, Eventually.of_forall fun m => (hr m).1⟩).eventually hlim]
      with m hm hm' hml
    exact ((hml _ _ _ (hhD m)).of_le hzC (hr m).1 hm.le hs.2).mono hm'.le

end GromovWitten
