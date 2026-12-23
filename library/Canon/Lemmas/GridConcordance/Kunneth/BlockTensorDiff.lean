/-
The complex of the block states of a block sum is a tensor product.
-/
import Canon.Lemmas.GridConcordance.Algebra.TensorEquivalence
import Canon.Lemmas.GridConcordance.Kunneth.BlockCone
import Canon.Lemmas.GridConcordance.Kunneth.BlockTensor

/-!
# The complex of the block states as a tensor product

The generators of the block states of a block sum, free of the two corner variables, are the
pairs of a generator of the hat complex of the first part at its corner and one of the block
states of the second part placed at the left edge.  The differential is that of the tensor
product of the hat complex and the complex of the block states at the edge.

## Main definitions

* `GridConcordance.innerGen`: the inner generator of a block generator at the left edge.
* `GridConcordance.blockTensorEquiv`: the pairs of generators.

## Main results

* `GridConcordance.blockTensorEquiv_apply`: a pair is glued.
* `GridConcordance.blockDiff_blockTensorEquiv`: the differential.
-/

open Fin Grid Grid.Diagram

namespace GridConcordance

variable {o k : ℕ}

/-- Every generator with a block state is glued from one of each part. -/
theorem exists_eq_glueGen {g : Equiv.Perm (Fin (o + 1 + k)) × (Fin (o + 1 + k) → ℕ)}
    (hg : IsBlockState g.1) : ∃ u v, g = glueGen u v := by
  obtain ⟨x, y, hxy⟩ := exists_eq_blockPerm hg
  exact ⟨(x, fun i => g.2 (castAdd k i)), (y, fun j => g.2 (natAdd (o + 1) j)),
    Prod.ext hxy (Fin.append_castAdd_natAdd).symm⟩

/-- A generator of the corner at the left edge. -/
def edgeGen : Equiv.Perm (Fin (0 + 1)) × (Fin (0 + 1) → ℕ) :=
  (1, 0)

/-- At the left edge a block generator is glued from the corner. -/
theorem exists_eq_glueGen_edge (w : BlockIndex 0 k) : ∃ v, w.1 = glueGen edgeGen v := by
  obtain ⟨u, v, h⟩ := exists_eq_glueGen w.2.1
  refine ⟨v, h.trans (congrArg (fun u => glueGen u v) (Prod.ext ?_ (funext fun i => ?_)))⟩
  · exact Equiv.ext fun i => Subsingleton.elim (α := Fin 1) _ _
  · have hc := w.2.2.1
    rw [h] at hc
    rw [Subsingleton.elim (α := Fin 1) i (last 0)]
    simpa [glueGen, edgeGen] using hc

/-- The inner generator of a block generator at the left edge. -/
noncomputable def innerGen (w : BlockIndex 0 k) : Equiv.Perm (Fin k) × (Fin k → ℕ) :=
  (exists_eq_glueGen_edge w).choose

/-- The inner generator is the one that is glued to the corner. -/
theorem val_eq_glueGen_innerGen (w : BlockIndex 0 k) : w.1 = glueGen edgeGen (innerGen w) :=
  (exists_eq_glueGen_edge w).choose_spec

/-- The inner generator determines the block generator at the left edge. -/
theorem innerGen_injective : Function.Injective (innerGen (k := k)) := fun w w' h =>
  Subtype.ext (by rw [val_eq_glueGen_innerGen w, val_eq_glueGen_innerGen w', h])

/-- The inner exponent of the top line vanishes. -/
theorem innerGen_snd_eq_zero (w : BlockIndex 0 k) {l : Fin k}
    (hl : blockTop 0 k = natAdd (0 + 1) l) : (innerGen w).2 l = 0 := by
  have h := w.2.2.2
  rw [val_eq_glueGen_innerGen w, hl] at h
  simpa [glueGen] using h

/-- The top line among the inner ones does not depend on the first part. -/
theorem blockTop_eq_natAdd_iff {o' : ℕ} {l : Fin k} :
    blockTop o k = natAdd (o + 1) l ↔ blockTop o' k = natAdd (o' + 1) l := by
  simp only [Fin.ext_iff, val_blockTop, val_natAdd]
  omega

/-- A glued pair as a block generator. -/
noncomputable def blockTensorMap (hk : k ≠ 0)
    (p : HatIndex (last o : Fin (o + 1)) × BlockIndex 0 k) : BlockIndex o k :=
  ⟨glueGen p.1.1 (innerGen p.2), isBlockState_blockPerm _ _, by simpa [glueGen] using p.1.2, by
    obtain ⟨l, hl⟩ : ∃ l : Fin k, blockTop o k = natAdd (o + 1) l :=
      ⟨⟨k - 1, by omega⟩, blockTop_eq_natAdd (by simp only; omega)⟩
    simpa [glueGen, hl] using innerGen_snd_eq_zero p.2 (blockTop_eq_natAdd_iff.1 hl)⟩

/-- Every block generator is a glued pair, in one way. -/
theorem blockTensorMap_bijective (hk : k ≠ 0) :
    Function.Bijective (blockTensorMap (o := o) hk) := by
  obtain ⟨l, hl⟩ : ∃ l : Fin k, blockTop o k = natAdd (o + 1) l :=
    ⟨⟨k - 1, by omega⟩, blockTop_eq_natAdd (by simp only; omega)⟩
  refine ⟨fun p p' h => ?_, fun g => ?_⟩
  · obtain ⟨h1, h2⟩ := glueGen_inj.1 (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext h1) (innerGen_injective h2)
  · obtain ⟨u, v, h⟩ := exists_eq_glueGen g.2.1
    have hc := g.2.2.1
    have ht := g.2.2.2
    rw [h] at hc ht
    simp only [glueGen, hl, Fin.append_left, Fin.append_right] at hc ht
    let w : BlockIndex 0 k := ⟨glueGen edgeGen v, isBlockState_blockPerm _ _,
      by simp [glueGen, edgeGen], by simp [glueGen, blockTop_eq_natAdd_iff.1 hl, ht]⟩
    have hw : innerGen w = v := (glueGen_inj.1 (val_eq_glueGen_innerGen w).symm).2
    exact ⟨(⟨u, hc⟩, w), Subtype.ext
      (show glueGen u (innerGen w) = g.1 by rw [hw, h])⟩

/-- **The pairs of generators are the generators of the block states.** -/
noncomputable def blockTensorEquiv (hk : k ≠ 0) :
    HatIndex (last o : Fin (o + 1)) × BlockIndex 0 k ≃ BlockIndex o k :=
  Equiv.ofBijective _ (blockTensorMap_bijective hk)

/-- A pair is glued. -/
theorem blockTensorEquiv_apply (hk : k ≠ 0)
    (p : HatIndex (last o : Fin (o + 1)) × BlockIndex 0 k) :
    (blockTensorEquiv hk p).1 = glueGen p.1.1 (innerGen p.2) :=
  rfl

/-- **The differential of the block states is that of the tensor product.**  The `O`s of `H` are
those of `G₁` and `q`, and those of `D` are `q` beside one corner. -/
theorem blockDiff_blockTensorEquiv {H : Diagram (o + 1 + k)} {G₁ : Diagram (o + 1)}
    {D : Diagram (0 + 1 + k)} {q : Equiv.Perm (Fin k)} (hk : k ≠ 0)
    (hO : H.O = blockPerm G₁.O q) (hDO : D.O = blockPerm 1 q) (h₁ : G₁.O (last o) = last o)
    (hq : blockPerm G₁.O q (blockTop o k) = blockTop o k)
    (z : HatIndex (last o : Fin (o + 1)) × BlockIndex 0 k →₀ ZMod 2) :
    blockDiff H (Finsupp.mapDomain (blockTensorEquiv hk) z) =
      Finsupp.mapDomain (blockTensorEquiv hk)
        (tensorBoundary (hatDiff G₁ (last o)) (blockDiff D) z) := by
  classical
  obtain ⟨l, hl⟩ : ∃ l : Fin k, blockTop o k = natAdd (o + 1) l :=
    ⟨⟨k - 1, by omega⟩, blockTop_eq_natAdd (by simp only; omega)⟩
  have hql : q l = l := by
    rw [hl, blockPerm_natAdd] at hq
    exact natAdd_injective _ _ hq
  suffices key : blockDiff H ∘ₗ Finsupp.lmapDomain (ZMod 2) (ZMod 2) (blockTensorEquiv hk) =
      Finsupp.lmapDomain (ZMod 2) (ZMod 2) (blockTensorEquiv hk) ∘ₗ
        tensorBoundary (hatDiff G₁ (last o)) (blockDiff D) from LinearMap.congr_fun key z
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring (Finsupp.ext fun g => ?_)
  obtain ⟨⟨u', w'⟩, rfl⟩ := (blockTensorEquiv hk).surjective g
  obtain ⟨u, w⟩ := p
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, Finsupp.mapDomain_apply (blockTensorEquiv hk).injective,
    tensorBoundary, LinearMap.add_apply, Finsupp.add_apply, tensorMap_single_apply,
    LinearMap.id_apply, blockDiff, hatDiff, restrictDiff_single_apply, blockTensorEquiv_apply]
  have hfree : ∀ i ∈ ({castAdd k (last o), blockTop o k} : Finset _),
      (glueGen u'.1 (innerGen w')).2 i = 0 := by
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    exact (blockTensorEquiv hk (u', w')).2.2
  rw [gensDiff, ← avoidOp_apply_of_free H _ _ hfree, avoidOp_glueGen hO h₁ hl hql,
    Finsupp.add_apply, gensDiff, ← avoidOp_apply_of_free G₁ {last o} _ (fun i hi => by
      rw [Finset.mem_singleton.1 hi]; exact u'.2),
    gensDiff, ← avoidOp_apply_of_free D {castAdd k (last 0), blockTop 0 k} _ (q := w'.1)
      (fun i hi => by
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact w'.2.2.1
        · rw [Finset.mem_singleton.1 hi]; exact w'.2.2.2),
    val_eq_glueGen_innerGen w, avoidOp_glueGen_edge hDO (blockTop_eq_natAdd_iff.1 hl) hql,
    val_eq_glueGen_innerGen w']
  have hinj₂ : ∀ e : ℕ, ∀ s : Equiv.Perm (Fin (e + 1)) × (Fin (e + 1) → ℕ),
      Function.Injective fun v : Equiv.Perm (Fin k) × (Fin k → ℕ) => glueGen s v :=
    fun e s _ _ h => (glueGen_inj.1 h).2
  rw [Finsupp.mapDomain_apply (hinj₂ 0 edgeGen) _ (innerGen w')]
  congr 1
  · rw [Finsupp.single_apply]
    by_cases h : w = w'
    · subst h
      rw [if_pos rfl, mul_one]
      exact Finsupp.mapDomain_apply (fun _ _ h => (glueGen_inj.1 h).1) _ u'.1
    · rw [if_neg h, mul_zero, Finsupp.mapDomain_of_notMem_range]
      rintro ⟨s, hs⟩
      exact h (innerGen_injective (glueGen_inj.1 hs).2)
  · rw [Finsupp.single_apply]
    by_cases h : u = u'
    · subst h
      rw [if_pos rfl, one_mul]
      exact Finsupp.mapDomain_apply (hinj₂ o u.1) _ (innerGen w')
    · rw [if_neg h, zero_mul, Finsupp.mapDomain_of_notMem_range]
      rintro ⟨s, hs⟩
      exact h (Subtype.ext (glueGen_inj.1 hs).1)

end GridConcordance
