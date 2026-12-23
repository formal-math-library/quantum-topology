/-
The parts between the walls in a four-orbifold exist.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.ExistsPiece
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.PassageSigns

/-!
# Parts between walls exist

Disjoint walls in a four-orbifold with a bundle bound a part with a metric, a connection and a
perturbation of the equation for which they are its ends, if each component of a stratum comes near
a wall.

## Main results

* `FurtherProofs.Orbifold.WallPart.nonempty`: parts between walls.
* `FurtherProofs.Orbifold.Passage.nonempty`: passages from one wall to another one.
-/

open scoped Manifold
open Set TopologicalSpace Function

namespace FurtherProofs.Orbifold

open Bordism OrbifoldSpace

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ}

/-- **Parts between walls exist.** -/
theorem WallPart.nonempty {κ : Type} [Finite κ] [Nonempty κ] {N : κ → SliceDatum (𝓡 3)}
    [∀ k, Nonempty (N k).Slice] (w : ∀ k, Wall F (N k) r) (hr : 0 ≤ r) {ε : κ → ℝ}
    (hε : ∀ k, ε k * ε k = 1) (hw : Pairwise (onFun Disjoint fun k => (w k).core))
    (hw' : ∀ k l x, k ≠ l → x ∈ (w k).core → ε l * (w l).place x ≤ -(r + 4))
    (hK : IsCompact {x | ∀ k, ε k * (w k).place x ≤ 0}) (hV : ∀ V : Set M,
      (∀ x, (∀ k, ε k * (w k).place x < r + 3) →
        IsClopenOnStratumAt (𝓘(ℝ, ℝ).prod (𝓡 3)) V x) →
      (∃ x ∈ V, ∀ k, ε k * (w k).place x < r + 3) →
        ∃ x ∈ V, (∀ k, ε k * (w k).place x < r + 3) ∧ ∃ k, -(r + 3) < ε k * (w k).place x) :
    Nonempty (WallPart w ε) := by
  let O : Opens M := ⟨{x | ∀ k, ε k * (w k).place x < r + 3}, by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_lt (continuous_const.mul (w k).continuous_place) continuous_const⟩
  have hO : Nonempty O := by
    let k := Classical.arbitrary κ
    let y := Classical.arbitrary (N k).Slice
    have h1 : ((0 : ℝ), y) ∈ (w k).map.source := by
      rw [(w k).source_eq]
      exact ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
    refine ⟨(w k).map (0, y), fun l => ?_⟩
    by_cases h : k = l
    · subst h
      rw [(w k).place_map h1]
      linarith
    · linarith [hw' k l _ h ((w k).target_subset ((w k).map.map_source h1))]
  obtain ⟨T₁, F₁, W, hW⟩ := exists_isPiece w hr hε (O := O) (fun _ => Iff.rfl) hw hw' hK
  have : SigmaCompactSpace O := sigmaCompactSpace_quotient (𝓘(ℝ, ℝ).prod (𝓡 3)) O
  obtain ⟨Q, hQR, hQl, hQ, hQ', -, hQb, -⟩ := W.exists_isLate_isSmoothTerm one_pos
  rw [one_add_one_eq_two] at hQ'
  refine ⟨⟨O, T₁, F₁, W, hW, fun U hU ⟨x, hx⟩ => ?_, Q, ⟨hQR, hQl, hQ, 2, hQ'⟩, hQ', hQb _⟩⟩
  have h1 (x : M) (hx : ∀ k, ε k * (w k).place x < r + 3) :
      IsClopenOnStratumAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (Subtype.val '' U) x := by
    let i := O.openPartialHomeomorphSubtypeCoe hO
    obtain ⟨e, he⟩ := F.toMetricBundle.isIdentification_onPart (j := i) (fun _ _ => rfl) ⟨x, hx⟩
      trivial
    refine ((hU _).preimage (j := i.symm) he.toIsLift.symm).congr ?_
    filter_upwards [O.2.mem_nhds hx] with z hz
    obtain ⟨z, rfl⟩ : ∃ z' : O, z'.1 = z := ⟨⟨z, hz⟩, rfl⟩
    rw [Subtype.val_injective.mem_set_image]
    exact (congrArg (· ∈ U) (i.left_inv trivial)).to_iff
  obtain ⟨_, ⟨y, hy, rfl⟩, -, k, hk⟩ := hV _ h1 ⟨x, ⟨x, hx, rfl⟩, x.2⟩
  exact ⟨y, hy, W.isEndSystem.iUnion_target.le (mem_iUnion.2 ⟨k, (hW.mem_target_iff k hr).2 hk⟩)⟩

variable {N N' : FloerSlice} {w : Wall F N.datum r} {w' : Wall F N'.datum r}

/-- **Passages exist.** -/
theorem Passage.nonempty (hr : 0 ≤ r) (hw : w.AreApart w' 1 1)
    (hK : IsCompact {x | 0 ≤ w.place x ∧ w'.place x ≤ 0}) (hV : ∀ V : Set M,
      (∀ x, -(r + 3) < w.place x → w'.place x < r + 3 →
        IsClopenOnStratumAt (𝓘(ℝ, ℝ).prod (𝓡 3)) V x) →
      (∃ x ∈ V, -(r + 3) < w.place x ∧ w'.place x < r + 3) →
        ∃ x ∈ V, -(r + 3) < w.place x ∧ w'.place x < r + 3 ∧
          (w.place x < r + 3 ∨ -(r + 3) < w'.place x)) : Nonempty (Passage w w') := by
  have h1 (x : M) : (∀ k, endSign Unit Unit k * (Sum.rec (fun _ => w) (fun _ => w') k : Wall F
      (slice (fun _ : Unit => N) (fun _ : Unit => N') k) r).place x < r + 3) ↔
        -(r + 3) < w.place x ∧ w'.place x < r + 3 := by
    rw [Sum.forall]
    show (∀ _ : Unit, -1 * w.place x < r + 3) ∧ (∀ _ : Unit, 1 * w'.place x < r + 3) ↔ _
    simp only [forall_const]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  have h2 (k) : Nonempty (slice (fun _ : Unit => N) (fun _ : Unit => N') k).Slice := by
    rcases k with k | k
    exacts [N.connectedSpace.toNonempty, N'.connectedSpace.toNonempty]
  suffices h : Nonempty (WallPart (N := slice (fun _ : Unit => N) fun _ : Unit => N')
      (Sum.rec (fun _ => w) fun _ => w') (endSign Unit Unit)) by
    obtain ⟨X⟩ := h
    obtain ⟨σ⟩ := Bordism.nonempty_signSystem X.ends X.late (r := fun _ => 0) (r' := fun _ => 0)
      (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
    exact ⟨⟨X, σ⟩⟩
  refine WallPart.nonempty _ hr (by rintro (_ | _) <;> norm_num [endSign]) ?_ ?_ ?_ ?_
  · rintro (_ | _) (_ | _) h
    exacts [(h rfl).elim, hw.disjoint_core, hw.disjoint_core.symm, (h rfl).elim]
  · rintro (_ | _) (_ | _) x h hx
    exacts [(h rfl).elim, hw.place_le_of_mem_core hx, hw.symm.place_le_of_mem_core hx, (h rfl).elim]
  · refine (congrArg IsCompact (Set.ext fun x => ?_)).mpr hK
    rw [mem_ofPred_eq, Sum.forall]
    show (∀ _ : Unit, -1 * w.place x ≤ 0) ∧ (∀ _ : Unit, 1 * w'.place x ≤ 0) ↔ _
    simp only [forall_const, neg_one_mul, one_mul, Left.neg_nonpos_iff, mem_ofPred_eq]
  · rintro V hV' ⟨x, hx, hx'⟩
    obtain ⟨y, hy, h3, h4, h5⟩ := hV V (fun x h h' => hV' x ((h1 x).2 ⟨h, h'⟩))
      ⟨x, hx, (h1 x).1 hx'⟩
    refine ⟨y, hy, (h1 y).2 ⟨h3, h4⟩, h5.elim (fun h => ⟨.inl (), ?_⟩) fun h => ⟨.inr (), ?_⟩⟩
    · show _ < -1 * w.place y
      linarith
    · show _ < 1 * w'.place y
      linarith

end FurtherProofs.Orbifold
