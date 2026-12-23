/-
Four-orbifolds with cylindrical ends as bordisms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Datum
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Reindexed

/-!
# Orbifolds with cylindrical ends

A four-orbifold with a bundle whose metric and connection are products on the ends is a bordism, if
each component of a stratum has an end and the local groups are small enough.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.ofCobordism`: the ends of a cobordism.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.toBordism`: the bordism.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.toModel`: its metric and connection.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

open Bordism OrbifoldSpace SliceType

variable {𝒮 : Type*} [SliceType 𝒮] {ι κ : Type} {N : ι → 𝒮} {N' : κ → 𝒮} {M : Type}
  [TopologicalSpace M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F : QuaternionBundle T}
  (W : F.Ends (slice N N') (endSign ι κ))

/-- The late parts of the ends. -/
private theorem mem_iUnion_image_iff {r : ℝ} (hr : 0 ≤ r) {x : M} :
    x ∈ ⋃ k, (W.endAt k).map '' {p | r < endSign ι κ k * p.1} ↔ r < W.time x := by
  rw [mem_iUnion]
  constructor
  · rintro ⟨k, p, hp, rfl⟩
    have hp : r < endSign ι κ k * p.1 := hp
    exact hp.trans_eq (W.isEndSystem.apply_map k p
      (((W.endAt k).mem_source_map p).2 (hr.trans_lt hp))).symm
  · intro hx
    obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (hr.trans_lt hx)
    exact ⟨k, p, hx.trans_eq (W.isEndSystem.apply_map k p hp), rfl⟩

/-- The late part of an end is closed. -/
private theorem isClosed_image (k : ι ⊕ κ) :
    IsClosed ((W.endAt k).map '' {p | 1 ≤ endSign ι κ k * p.1}) := by
  convert W.isEndSystem.isClosed_inter k one_pos using 1
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    have h1 := ((W.endAt k).mem_source_map p).2 (one_pos.trans_le hp)
    exact ⟨(W.endAt k).map.map_source h1, hp.trans_eq (W.isEndSystem.apply_map k p h1).symm⟩
  · rintro ⟨hx, hx'⟩
    obtain ⟨p, hp, rfl⟩ := (W.endAt k).map.image_source_eq_target.symm ▸ hx
    exact ⟨p, hx'.trans_eq (W.isEndSystem.apply_map k p hp), rfl⟩

/-- The ends of a cobordism from one datum to another. -/
def ofCobordism {K K' : 𝒮} (W : F.Cobordism (fun _ : Fin 1 => datum K) fun _ : Fin 1 =>
    datum K') : F.Ends (slice (fun _ : Unit => K) fun _ : Unit => K') (endSign Unit Unit) where
  endAt
    | .inl _ => W.endAt (.inl 0)
    | .inr _ => W.endAt (.inr 0)
  sign_mul_self
    | .inl _ => W.sign_mul_self (.inl 0)
    | .inr _ => W.sign_mul_self (.inr 0)
  time := W.time
  isEndSystem := by
    have h : Bijective (Sum.map (fun _ : Unit => (0 : Fin 1)) fun _ : Unit => (0 : Fin 1)) := by
      refine ⟨by rintro (i | i) (j | j) h <;> simp_all, ?_⟩
      rintro (i | i) <;> obtain rfl := Subsingleton.elim 0 i
      exacts [⟨.inl (), rfl⟩, ⟨.inr (), rfl⟩]
    convert W.isEndSystem.comp h using 2 with k
    rcases k with k | k <;> rfl

theorem isReindexed_ofCobordism {K K' : 𝒮} (W : F.Cobordism (fun _ : Fin 1 => datum K)
    fun _ : Fin 1 => datum K') : (ofCobordism W).IsReindexed W
      ((Equiv.ofUnique Unit (Fin 1)).sumCongr (Equiv.ofUnique Unit (Fin 1))) where
  slice_eq k := by rcases k with k | k <;> rfl
  sign_eq k := by rcases k with k | k <;> rfl
  time_eq := rfl
  endAt_heq k := by rcases k with k | k <;> exact .rfl

variable [T2Space M] (hM : HasIndexStep (indexStep 𝒮) (𝓘(ℝ, ℝ).prod (𝓡 3)) M)
  (h : ∀ U : Set M, IsClopenOnStrata (𝓘(ℝ, ℝ).prod (𝓡 3)) U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)

/-- **A four-orbifold with cylindrical ends** as a bordism. -/
def toBordism : Bordism N N' where
  Space := M
  hasIndexStep := hM
  frame := T
  bundle := F
  incoming i := (W.endAt (.inl i)).map
  outgoing k := (W.endAt (.inr k)).map
  source_incoming i := Set.ext fun p => ((W.endAt (.inl i)).mem_source_map p).trans
    (by simp [endSign])
  source_outgoing k := Set.ext fun p => ((W.endAt (.inr k)).mem_source_map p).trans
    (by simp [endSign])
  agreesAlong_incoming i := ⟨(W.endAt (.inl i)).isIdentification.toIsIdentification.isPositive,
    (W.endAt (.inl i)).isIdentification.isCovered⟩
  agreesAlong_outgoing k := ⟨(W.endAt (.inr k)).isIdentification.toIsIdentification.isPositive,
    (W.endAt (.inr k)).isIdentification.isCovered⟩
  isClosed_incoming i := (congrArg (fun s => IsClosed ((W.endAt (.inl i)).map '' s))
    (Set.ext fun p => show 1 ≤ -1 * p.1 ↔ p.1 ≤ -1 by rw [neg_one_mul, le_neg])).mp
      (W.isClosed_image (.inl i))
  isClosed_outgoing k := (congrArg (fun s => IsClosed ((W.endAt (.inr k)).map '' s))
    (Set.ext fun p => show 1 ≤ 1 * p.1 ↔ 1 ≤ p.1 by rw [one_mul])).mp (W.isClosed_image (.inr k))
  disjoint := by
    have h := W.isEndSystem.disjoint
    rintro (i | k) (i' | k') hne <;> exact h hne
  isCompact r hr := by
    refine (congrArg IsCompact (Set.ext fun x => ?_)).mp (W.isEndSystem.isCompact_le r)
    refine (not_lt.symm.trans (not_congr (W.mem_iUnion_image_iff hr).symm)).trans (not_congr ?_)
    rw [iUnion_sum]
    refine or_congr (mem_iUnion.trans (.trans ?_ mem_iUnion.symm))
      (mem_iUnion.trans (.trans ?_ mem_iUnion.symm))
    · exact exists_congr fun i => Iff.of_eq (congrArg (fun s => x ∈ (W.endAt (.inl i)).map '' s)
        (Set.ext fun p => show r < -1 * p.1 ↔ p.1 < -r by rw [neg_one_mul, lt_neg]))
    · exact exists_congr fun k => Iff.of_eq (congrArg (fun s => x ∈ (W.endAt (.inr k)).map '' s)
        (Set.ext fun p => show r < 1 * p.1 ↔ r < p.1 by rw [one_mul]))
  exists_mem_target U hU hne := by
    obtain ⟨y, hy, hy'⟩ := h U hU hne
    obtain ⟨k | k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hy'
    exacts [⟨_, hy, .inl ⟨k, (W.endAt (.inl k)).map.map_source hp⟩⟩,
      ⟨_, hy, .inr ⟨k, (W.endAt (.inr k)).map.map_source hp⟩⟩]

/-- The metric and the connection of the bordism. -/
def toModel : (W.toBordism hM h).Model where
  frame := T
  bundle := F
  agreesAlong := .refl _
  ends := W
  exists_incoming _ := ⟨0, fun _ _ => rfl⟩
  exists_outgoing _ := ⟨0, fun _ _ => rfl⟩

end FurtherProofs.Orbifold.QuaternionBundle.Ends
