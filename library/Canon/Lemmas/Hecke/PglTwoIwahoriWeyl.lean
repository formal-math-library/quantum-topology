/-
The Iwahori–Weyl group of `PGL₂` and its length function.
-/
import Canon.Lemmas.Hecke.SlTwoIwahoriWeyl
import Canon.Lemmas.RootSystem.ReductiveExamples

/-!
# The Iwahori–Weyl group of `PGL₂`

For the root datum `IntegralRootDatum.pgl2` the coweight lattice is `ℤ`, with `⟨α, v⟩ = v` and
`α^∨ = 2`. The affine reflections are the maps `v ↦ 2n - v`, and the Iwahori–Weyl group is the
group of all affine automorphisms `v ↦ e v + k` of `ℤ` (`RootDatumSl2.affineMap e k`, `e = ±1`):
it contains the translations by all the coweights, not only by the multiples of the coroot. Its
length is `|k|` for `e = 1` and `|k - 1|` for `e = -1`, so that `v ↦ 1 - v` has length `0`; the
affine reflections of length one are `v ↦ -v` and `v ↦ 2 - v`.
-/

namespace IntegralRootDatum

open RootPairing RootDatumSl2

/-- The pairing of the roots `±1` of `pgl2` with a coweight `v`. -/
theorem pgl2_root' (i : Bool) (v : ℤ) : pgl2.root' i v = (bif i then 1 else -1) * v := rfl

/-- The coroots of `pgl2` are `±2`. -/
theorem pgl2_coroot (i : Bool) : pgl2.coroot i = bif i then 2 else -2 := rfl

/-- Of the two roots of `pgl2`, the root `1` is the positive one. -/
theorem pgl2Base_isPos_iff (i : Bool) : pgl2Base.IsPos i ↔ i = true := by
  cases i
  · simpa using (rankOneBase_isPos 1 2 (by norm_num)).2
  · simpa using (rankOneBase_isPos 1 2 (by norm_num)).1

/-- The set of positive roots of `pgl2` is `{α}`. -/
theorem filter_isPos_pgl2Base [DecidablePred pgl2Base.IsPos] :
    Finset.univ.filter pgl2Base.IsPos = {true} := by
  ext i
  rw [Finset.mem_filter, Finset.mem_singleton, pgl2Base_isPos_iff]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- The reflection of the coweights of `pgl2` is `v ↦ -v`. -/
theorem pgl2_coreflection (i : Bool) : (pgl2.coreflection i).toAffineEquiv = affineMap (-1) 0 := by
  ext v
  change pgl2.coreflection i v = _
  rw [coreflection_apply, pgl2_root', pgl2_coroot]
  cases i <;> simp <;> ring

/-- The affine reflection `s_{α,n}` of the coweights of `pgl2` is `v ↦ n α^∨ - v`. -/
theorem pgl2_flip_affineReflection (i : Bool) (n : ℤ) :
    pgl2.flip.affineReflection i n = affineMap (-1) (n * bif i then 2 else -2) := by
  ext v
  rw [affineReflection_apply, ← coreflection_eq_flip_reflection, coreflection_apply, pgl2_root']
  cases i <;> simp [pgl2_coroot] <;> ring

/-- The Iwahori–Weyl group of `pgl2` is the group of all affine automorphisms of `ℤ`. -/
theorem mem_iwahoriWeylGroup_pgl2 (x : ℤ ≃ᵃ[ℤ] ℤ) : x ∈ pgl2.iwahoriWeylGroup := by
  obtain ⟨e, k, rfl⟩ := exists_eq_affineMap x
  have hk : AffineEquiv.constVAdd ℤ ℤ k ∈ pgl2.iwahoriWeylGroup :=
    Subgroup.subset_closure (Or.inl ⟨k, rfl⟩)
  have hs : affineMap (-1) 0 ∈ pgl2.iwahoriWeylGroup :=
    Subgroup.subset_closure (Or.inr ⟨true, pgl2_coreflection true⟩)
  rcases Int.units_eq_one_or e with rfl | rfl
  · have h : affineMap 1 k = AffineEquiv.constVAdd ℤ ℤ k := by
      ext v
      simp
    rw [h]
    exact hk
  · have h : affineMap (-1) k = AffineEquiv.constVAdd ℤ ℤ k * affineMap (-1) 0 := by
      ext v
      simp
    rw [h]
    exact Subgroup.mul_mem _ hk hs

/-- The length of `v ↦ e v + k` in the Iwahori–Weyl group of `pgl2`: `|k|` if `e = 1` and
`|k - 1|` if `e = -1`. -/
theorem iwahoriLength_pgl2_affineMap (e : ℤˣ) (k : ℤ) :
    pgl2.iwahoriLength pgl2Base (affineMap e k) =
      if e = 1 then k.natAbs else (k - 1).natAbs := by
  classical
  unfold iwahoriLength
  rw [filter_isPos_pgl2Base, Finset.sum_singleton]
  have hc : (∃ j, pgl2Base.IsPos j ∧
      ∀ v, pgl2.root' true ((affineMap e k).linear v) = pgl2.root' j v) ↔ e = 1 := by
    constructor
    · rintro ⟨j, hj, h⟩
      rw [pgl2Base_isPos_iff] at hj
      subst hj
      have h1 := h 1
      simp only [pgl2_root', affineMap_linear_apply, cond_true, one_mul, mul_one] at h1
      exact Units.ext h1
    · rintro rfl
      exact ⟨true, (pgl2Base_isPos_iff true).2 rfl, fun v => by simp⟩
  by_cases he : e = 1
  · rw [if_pos (hc.2 he), if_pos he, pgl2_root', affineMap_apply, cond_true, one_mul, mul_zero,
      add_zero]
  · rw [if_neg (fun h => he (hc.1 h)), if_neg he, pgl2_root', affineMap_apply, cond_true, one_mul,
      mul_zero, add_zero]

/-- The element `v ↦ e v + k` of the Iwahori–Weyl group of `pgl2`. -/
def pgl2Element (e : ℤˣ) (k : ℤ) : pgl2.iwahoriWeylGroup :=
  ⟨affineMap e k, mem_iwahoriWeylGroup_pgl2 _⟩

/-- The value of `pgl2Element`. -/
theorem coe_pgl2Element (e : ℤˣ) (k : ℤ) :
    (pgl2Element e k : ℤ ≃ᵃ[ℤ] ℤ) = affineMap e k := rfl

/-- Every element of the Iwahori–Weyl group of `pgl2` is `v ↦ e v + k`. -/
theorem exists_eq_pgl2Element (x : pgl2.iwahoriWeylGroup) : ∃ e k, x = pgl2Element e k := by
  obtain ⟨e, k, h⟩ := exists_eq_affineMap (x : ℤ ≃ᵃ[ℤ] ℤ)
  exact ⟨e, k, Subtype.ext h⟩

/-- `pgl2Element e k` determines `e` and `k`. -/
theorem pgl2Element_injective {e e' : ℤˣ} {k k' : ℤ} (h : pgl2Element e k = pgl2Element e' k') :
    e = e' ∧ k = k' :=
  affineMap_injective (congrArg Subtype.val h)

/-- The composite of two elements of the Iwahori–Weyl group of `pgl2`. -/
theorem pgl2Element_mul (e e' : ℤˣ) (k k' : ℤ) :
    pgl2Element e k * pgl2Element e' k' = pgl2Element (e * e') (k + e * k') :=
  Subtype.ext (affineMap_mul e e' k k')

/-- The identity of the Iwahori–Weyl group of `pgl2`. -/
theorem pgl2Element_one_zero : pgl2Element 1 0 = 1 :=
  Subtype.ext affineMap_one_zero

/-- The length of `v ↦ e v + k` in the Iwahori–Weyl group of `pgl2`. -/
theorem iwahoriLength_pgl2Element (e : ℤˣ) (k : ℤ) :
    pgl2.iwahoriLength pgl2Base (pgl2Element e k) =
      if e = 1 then k.natAbs else (k - 1).natAbs :=
  iwahoriLength_pgl2_affineMap e k

/-- The elements of length one of the Iwahori–Weyl group of `pgl2` that are affine reflections
are `v ↦ -v` and `v ↦ 2 - v`. -/
theorem iwahoriLength_pgl2_eq_one_and_reflection_iff (s : pgl2.iwahoriWeylGroup) :
    (pgl2.iwahoriLength pgl2Base s = 1 ∧
        ∃ i n, (s : ℤ ≃ᵃ[ℤ] ℤ) = pgl2.flip.affineReflection i n) ↔
      s = pgl2Element (-1) 0 ∨ s = pgl2Element (-1) 2 := by
  obtain ⟨e, k, rfl⟩ := exists_eq_pgl2Element s
  simp only [coe_pgl2Element, iwahoriLength_pgl2_affineMap, pgl2_flip_affineReflection]
  constructor
  · rintro ⟨hl, i, n, h⟩
    obtain ⟨rfl, rfl⟩ := affineMap_injective h
    simp only [show (-1 : ℤˣ) ≠ 1 by decide, if_false] at hl
    have hk : (n * bif i then 2 else -2) = 0 ∨ (n * bif i then 2 else -2) = 2 := by omega
    rcases hk with hk | hk
    · exact Or.inl (by rw [hk])
    · exact Or.inr (by rw [hk])
  · rintro (h | h)
    · obtain ⟨rfl, rfl⟩ := pgl2Element_injective h
      exact ⟨by decide, true, 0, by simp⟩
    · obtain ⟨rfl, rfl⟩ := pgl2Element_injective h
      exact ⟨by decide, true, 1, by simp⟩

end IntegralRootDatum
