import Canon.Lemmas.GarsideBaxter.DualBraid.BlockSubspace
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Order.Fin.Basic

/-!
# Noncrossing partitions of a subset

An order embedding `f : Fin k ↪o Fin n` extends vectors by zero. This carries the subspaces of
the noncrossing partitions of `k` points onto the members of `ncSubspaces K n` below the
partition whose one block is the range of `f`. Leaving out one point `i` identifies the members
that are compatible with a leaf pair at `i`.

* `GarsideBaxter.DualBraid.pushSetoid`: the partition carried along an embedding.
* `GarsideBaxter.DualBraid.blockEmbed`: the linear map.
* `GarsideBaxter.DualBraid.image_ncSubspaces`: its effect on the noncrossing subspaces.
* `GarsideBaxter.DualBraid.compatible_eq`: the members compatible with a leaf pair.
-/

namespace GarsideBaxter.DualBraid

open Graph.Transfer (merge detach IsAlone)

variable {K : Type*} [Field K] {k n : ℕ} (f : Fin k ↪o Fin n)

/-- The partition `r` carried along `f`; the points outside the range are alone. -/
def pushSetoid (r : Setoid (Fin k)) : Setoid (Fin n) where
  r a b := a = b ∨ ∃ x y, r x y ∧ f x = a ∧ f y = b
  iseqv := by
    refine ⟨fun a => Or.inl rfl, ?_, ?_⟩
    · rintro a b (rfl | ⟨x, y, h, rfl, rfl⟩)
      exacts [Or.inl rfl, Or.inr ⟨y, x, r.symm h, rfl, rfl⟩]
    · rintro a b c (rfl | ⟨x, y, h, rfl, rfl⟩) (h' | ⟨y', z, h', hy, rfl⟩)
      exacts [Or.inl h', Or.inr ⟨y', z, h', hy, rfl⟩, h' ▸ Or.inr ⟨x, y, h, rfl, rfl⟩,
        Or.inr ⟨x, z, r.trans h (f.injective hy ▸ h'), rfl, rfl⟩]

/-- On the range the carried partition is the given one. -/
theorem pushSetoid_apply (r : Setoid (Fin k)) (x y : Fin k) :
    pushSetoid f r (f x) (f y) ↔ r x y := by
  refine ⟨?_, fun h => Or.inr ⟨x, y, h, rfl, rfl⟩⟩
  rintro (h | ⟨x', y', h, hx, hy⟩)
  · exact f.injective h ▸ r.refl x
  · rwa [← f.injective hx, ← f.injective hy]

/-- Carrying along an embedding keeps partitions noncrossing. -/
theorem isNoncrossing_pushSetoid {r : Setoid (Fin k)} (hr : r.IsNoncrossing) :
    (pushSetoid f r).IsNoncrossing := by
  rintro a b c d hab hbc hcd (rfl | ⟨x, z, hxz, rfl, rfl⟩) (rfl | ⟨y, w, hyw, rfl, rfl⟩)
  iterate 2 exact absurd (hab.trans hbc) (lt_irrefl _)
  · exact absurd (hbc.trans hcd) (lt_irrefl _)
  · exact (pushSetoid_apply f r x y).2
      (hr x y z w (f.lt_iff_lt.1 hab) (f.lt_iff_lt.1 hbc) (f.lt_iff_lt.1 hcd) hxz hyw)

/-- Pulling back along an embedding keeps partitions noncrossing. -/
theorem isNoncrossing_comap {s : Setoid (Fin n)} (hs : s.IsNoncrossing) :
    (Setoid.comap f s).IsNoncrossing :=
  fun _ _ _ _ hab hbc hcd hac hbd => hs _ _ _ _ (f.lt_iff_lt.2 hab) (f.lt_iff_lt.2 hbc)
    (f.lt_iff_lt.2 hcd) hac hbd

/-- A partition below the one block of the range is carried from its pull back. -/
theorem pushSetoid_comap {s : Setoid (Fin n)} (hs : s ≤ pushSetoid f ⊤) :
    pushSetoid f (Setoid.comap f s) = s := by
  refine Setoid.ext fun a b => ⟨?_, fun h => ?_⟩
  · rintro (rfl | ⟨x, y, h, rfl, rfl⟩)
    exacts [Setoid.refl' _ a, h]
  · rcases hs h with e | ⟨x, y, -, rfl, rfl⟩
    exacts [Or.inl e, Or.inr ⟨x, y, h, rfl, rfl⟩]

variable (K)

/-- Extension by zero along `f`. -/
noncomputable def extendZero : (Fin k → K) →ₗ[K] Fin n → K :=
  Function.ExtendByZero.linearMap K f

variable {K}

/-- Extension by zero at a point of the range. -/
theorem extendZero_apply (v : Fin k → K) (x : Fin k) : extendZero K f v (f x) = v x :=
  f.injective.extend_apply _ _ _

/-- Extension by zero of the difference of two unit vectors. -/
theorem extendZero_edgeVector (x y : Fin k) :
    extendZero K f (edgeVector K x y) = edgeVector K (f x) (f y) := by
  funext a
  by_cases h : ∃ z, f z = a
  · obtain ⟨z, rfl⟩ := h
    simp only [extendZero_apply, edgeVector, Pi.sub_apply, Pi.single_apply, f.injective.eq_iff]
    congr
  · rw [show extendZero K f (edgeVector K x y) a = 0 from Function.extend_apply' _ _ _ h]
    have hx : a ≠ f x := fun e => h ⟨x, e.symm⟩
    have hy : a ≠ f y := fun e => h ⟨y, e.symm⟩
    simp [edgeVector, hx, hy]

/-- Extension by zero carries the subspace of a partition onto that of the carried one. -/
theorem map_extendZero (r : Setoid (Fin k)) :
    (partitionSubspace K r).map (extendZero K f) = partitionSubspace K (pushSetoid f r) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (partitionSubspace_le fun a b h => ?_))
    (partitionSubspace_le fun a b h => ?_)
  · rw [Submodule.mem_comap, extendZero_edgeVector, edgeVector_mem_iff, pushSetoid_apply]
    exact h
  · rcases h with rfl | ⟨x, y, h, rfl, rfl⟩
    · simp [edgeVector]
    · exact ⟨_, (edgeVector_mem_iff r x y).2 h, extendZero_edgeVector f x y⟩

variable (K)

/-- Extension by zero on the vectors with sum zero. -/
noncomputable def blockEmbed : SumZero K k →ₗ[K] SumZero K n :=
  (extendZero K f).restrict fun v hv => by
    have h : extendZero K f v ∈ (partitionSubspace K ⊤).map (extendZero K f) :=
      Submodule.mem_map_of_mem hv
    rw [map_extendZero] at h
    exact partitionSubspace_le_iff.2 le_top h

variable {K}

/-- Extension by zero is injective. -/
theorem blockEmbed_injective : Function.Injective (blockEmbed K f) := by
  intro v w h
  refine Subtype.ext (funext fun x => ?_)
  have := congrFun (congrArg Subtype.val h) (f x)
  rwa [blockEmbed, LinearMap.coe_restrict_apply, LinearMap.coe_restrict_apply, extendZero_apply,
    extendZero_apply] at this

/-- The image of the subspace of a partition. -/
theorem map_blockEmbed (r : Setoid (Fin k)) :
    (blockSubspace K r).map (blockEmbed K f) = blockSubspace K (pushSetoid f r) := by
  refine Submodule.map_injective_of_injective (Submodule.injective_subtype _) ?_
  rw [map_blockSubspace, ← map_extendZero, ← map_blockSubspace r, ← Submodule.map_comp,
    ← Submodule.map_comp]
  rfl

/-- The range of the extension is the subspace of the one block of the range. -/
theorem range_blockEmbed :
    LinearMap.range (blockEmbed K f) = blockSubspace K (pushSetoid f (⊤ : Setoid (Fin k))) := by
  rw [← Submodule.map_top, ← blockSubspace_top, map_blockEmbed]

/-- **The noncrossing subspaces of a subset.** Extension by zero carries `ncSubspaces K k` onto
the members of `ncSubspaces K n` in its range. -/
theorem image_ncSubspaces :
    Submodule.map (blockEmbed K f) '' ncSubspaces K k =
      {W ∈ ncSubspaces K n | W ≤ LinearMap.range (blockEmbed K f)} := by
  refine Set.ext fun W => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨map_blockEmbed (K := K) f r ▸ blockSubspace_mem (isNoncrossing_pushSetoid f hr),
      LinearMap.map_le_range⟩
  · rintro ⟨⟨s, hs, rfl⟩, hle⟩
    rw [range_blockEmbed, blockSubspace_le_iff] at hle
    exact ⟨_, blockSubspace_mem (isNoncrossing_comap f hs),
      by rw [map_blockEmbed, pushSetoid_comap f hle]⟩

variable {m : ℕ}

/-- The one block of the points other than `i`. -/
theorem pushSetoid_succAbove (i : Fin (m + 1)) :
    pushSetoid (Fin.succAboveOrderEmb i) (⊤ : Setoid (Fin m)) =
      detach (⊤ : Setoid (Fin (m + 1))) i := by
  refine Setoid.ext fun a b => ⟨?_, ?_⟩
  · rintro (rfl | ⟨x, y, -, rfl, rfl⟩)
    exacts [Setoid.refl' _ a,
      Or.inr ⟨Fin.succAbove_ne i x, Fin.succAbove_ne i y, trivial⟩]
  · rintro (rfl | ⟨ha, hb, -⟩)
    · exact Setoid.refl' _ a
    · obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq ha
      obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hb
      exact Or.inr ⟨x, y, trivial, rfl, rfl⟩

/-- **The members compatible with a leaf pair** are the sums of nothing or the line of the pair
with a member for the points other than `i`. -/
theorem compatible_eq {i j : Fin (m + 1)} (hne : i ≠ j)
    (hij : (i.val + 1) % (m + 1) = j.val ∨ (j.val + 1) % (m + 1) = i.val) :
    {W ∈ ncSubspaces K (m + 1) | blockSubspace K (merge ⊥ i j) ≤ W ∨
        W ≤ blockSubspace K (detach ⊤ i)} =
      Set.image2 (· ⊔ ·) {⊥, blockSubspace K (merge ⊥ i j)}
        (Submodule.map (blockEmbed K (Fin.succAboveOrderEmb i)) '' ncSubspaces K m) := by
  rw [image_ncSubspaces, range_blockEmbed, pushSetoid_succAbove]
  refine Set.ext fun W => ⟨?_, ?_⟩
  · rintro ⟨hW, h | h⟩
    · refine ⟨_, Or.inr rfl, W ⊓ blockSubspace K (detach ⊤ i),
        ⟨inf_leaf_mem hW i, inf_le_right⟩, ?_⟩
      change _ ⊔ _ = W
      rw [inf_comm, ← sup_inf_assoc_of_le _ h, (isCompl_leaf hne).sup_eq_top, top_inf_eq]
    · exact ⟨⊥, Or.inl rfl, W, ⟨hW, h⟩, bot_sup_eq W⟩
  · rintro ⟨a, ha, b, ⟨hb, hbH⟩, rfl⟩
    rcases ha with rfl | rfl
    · exact ⟨by simpa using hb, Or.inr (by simpa using hbH)⟩
    · exact ⟨(sup_comm _ _).subst (motive := (· ∈ ncSubspaces K (m + 1))) (sup_leaf_mem hb hij),
        Or.inl le_sup_left⟩

end GarsideBaxter.DualBraid
