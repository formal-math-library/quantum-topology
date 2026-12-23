/-
The defects of sums over the summands, for manifolds cut along discs with one rim.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Discs.Proofs.Capping
import Canon.Lemmas.FurtherProofs.UniversalPairing.Discs.Proofs.Recognition
import Canon.Lemmas.FurtherProofs.UniversalPairing.Discs.Proofs.Sphere
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Proofs.SphereTier

/-!
# Cutting along discs with one rim

Two manifolds bounded by the same surface are cut along properly embedded discs over one annulus.
The discs make up a sphere of the union, so the union of the cut manifolds is the union, cut along
this sphere and capped.  Hence sums over the irreducible summands have the same defects on both
pairs, and a chain of such sums decides the manifolds if it decides the cut ones.

## Main results

* `UniversalPairing.IsDiscCut.counts_unionClass`: the summands of the unions.
* `UniversalPairing.IsDiscCut.decides`
-/

open Set Filter Function Topology BordismB KneserMilnor FieldTheoryResults.UniversalPairing
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

variable {S S' : ClosedOrientedManifold 2} {A B : SigmaManifold S} {A' B' : SigmaManifold S'}
  {k : Circle × ℝ → S.carrier} {d : Disc × ℝ → A.carrier} {d' : Disc × ℝ → B.carrier}
  {i : EuclideanSpace ℝ (Fin 2) ⊕ EuclideanSpace ℝ (Fin 2) → S'.carrier}
  {e : S.carrier → S'.carrier} {j : EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3 → A'.carrier}
  {j' : EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3 → B'.carrier} {f : A.carrier → A'.carrier}
  {f' : B.carrier → B'.carrier}

/-- The complement of the surface is dense in a union. -/
theorem dense_compl_seam {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
    {b : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold 3}
    {x : A.carrier → X.carrier} {y : B.carrier → X.carrier} (h : A.IsUnionAlong B a b X x y) :
    Dense (range (x ∘ A.boundaryMap))ᶜ := fun z => by
  by_cases hz : z ∈ range (x ∘ A.boundaryMap)
  · obtain ⟨p, rfl⟩ := hz
    obtain ⟨ha, -, hx, -, hxi, -⟩ := h
    have hc : Continuous fun t : ℝ => x (a (Manifold.halfLineMk t, p)) :=
      hx.continuous.comp (ha.1.contMDiff.continuous.comp
        (Manifold.continuous_halfLineMk.prodMk continuous_const))
    have hlim : Tendsto (fun t : ℝ => x (a (Manifold.halfLineMk t, p))) (𝓝[>] 0)
        (𝓝 ((x ∘ A.boundaryMap) p)) := by
      rw [comp_apply, ← ha.2.2 p]
      exact hc.continuousWithinAt
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rintro ⟨q, hq⟩
    have h1 := congrArg (fun r => Manifold.halfLineCoord r.1)
      (ha.2.1 ((ha.2.2 q).trans (hxi hq)))
    simp only [Manifold.halfLineCoord_mk, max_self] at h1
    rw [max_eq_left ht.le] at h1
    exact ht.ne h1
  · exact subset_closure hz

/-- **The summands of the union** of two manifolds cut along discs with one rim. -/
theorem IsDiscCut.counts_unionClass (h : IsDiscCut A A' k d i e j f)
    (h' : IsDiscCut B B' k d' i e j' f') :
    summandCount (unionClass (.mk A) (.mk B)) = summandCount (unionClass (.mk A') (.mk B')) ∧
      handleNumber (unionClass (.mk A) (.mk B)) = handleNumber (unionClass (.mk A') (.mk B')) + 1 +
        componentNumber (unionClass (.mk A) (.mk B)) -
          componentNumber (unionClass (.mk A') (.mk B')) := by
  obtain ⟨X, hX⟩ := SigmaManifold.exists_isUnion A B
  obtain ⟨X', hX'⟩ := SigmaManifold.exists_isUnion A' B'
  rw [unionClass_mk hX, unionClass_mk hX']
  obtain ⟨a, b, x, y, hX⟩ := hX
  obtain ⟨a', b', x', y', hX'⟩ := hX'
  obtain ⟨q, -, hq, -, -, hqd⟩ := h.isCapping.exists_union h'.isCapping hX hX'
  have hF := isSphereFamily_union h.isThickDisc h'.isThickDisc hX
  have hcut : cut {x '' (d '' {q | q.2 = 0}) ∪ y '' (d' '' {q | q.2 = 0})} =
      (x '' (d '' {q | q.2 = 0}) ∪ y '' (d' '' {q | q.2 = 0}))ᶜ := congrArg _ (sUnion_singleton _)
  have := counts_eq_of_isPuncturing hF (g := q) (hcut ▸ hq)
    (((dense_compl_seam hX).open_subset_closure_inter hF.isOpen_cut).trans
      (closure_mono fun z hz => hqd z (hcut.subset hz.1) hz.2))
  rwa [ncard_singleton, Nat.cast_one] at this

/-- **Manifolds are decided by their cuts along discs with one rim.** -/
theorem IsDiscCut.decides {ι : Type*} [LinearOrder ι] {c : ι → DiffeoClass 3 → ℝ}
    (h : IsDiscCut A A' k d i e j f) (h' : IsDiscCut B B' k d' i e j' f')
    (hA : ∀ x, ∃ p, A.boundaryMap p ∈ connectedComponent x)
    (hc : Decides (prepend handleDeficit fun t => primeSum (c t)) A' B') :
    Decides (prepend handleDeficit fun t => primeSum (c t)) A B := by
  have hdef : ∀ t, defect (prepend handleDeficit (fun t => primeSum (c t)) t) (.mk A) (.mk B) =
      defect (prepend handleDeficit (fun t => primeSum (c t)) t) (.mk A') (.mk B') := fun t => by
    cases t with
    | bot =>
      have h1 := congrArg (Int.cast : ℤ → ℝ) (h.counts_unionClass h').2
      have h2 := congrArg (Int.cast : ℤ → ℝ) (h.counts_unionClass h).2
      have h3 := congrArg (Int.cast : ℤ → ℝ) (h'.counts_unionClass h').2
      push_cast at h1 h2 h3
      simp only [prepend, WithBot.recBotCoe_bot, defect, handleDeficit]
      linarith
    | coe t =>
      simp only [prepend, WithBot.recBotCoe_coe, defect, primeSum, (h.counts_unionClass h').1,
        (h.counts_unionClass h).1, (h'.counts_unionClass h').1]
  rw [Decides, funext hdef, forall_congr' fun i => Eq.congr_left (hdef i)]
  exact ⟨hc.1, fun h0 => h.equiv h' hA (hc.2 h0)⟩

end UniversalPairing
