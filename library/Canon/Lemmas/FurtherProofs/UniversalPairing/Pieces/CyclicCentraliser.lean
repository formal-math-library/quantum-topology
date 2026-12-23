/-
Centralisers in free products of cyclic groups.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.VertexFreeProduct
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Centralisers in free products

An element that commutes with a cyclically reduced word `w` of a free product changes the length of
all high powers of `w` by the same number.  This number is a homomorphism to the integers, and it
vanishes only at the identity.  So the centraliser of `w` is cyclic.  In a free product of cyclic
groups the centraliser of every element of infinite order is cyclic.

## Main results

* `UniversalPairing.exists_centralizer_hom`: cyclically reduced words.
* `UniversalPairing.isCyclic_centralizer_coprodI`: free products of cyclic groups.
-/

open Monoid Monoid.CoprodI Filter

namespace UniversalPairing

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [DecidableEq ι] [∀ i, DecidableEq (G i)]

/-- **What commutes with a cyclically reduced word** changes the length of its high powers by a
constant, and is known by it. -/
theorem exists_centralizer_hom {w : Word G} (hw : w.toList ≠ [])
    (hcyc : ∀ a ∈ w.toList.getLast?, ∀ b ∈ w.toList.head?, a.1 ≠ b.1) :
    ∃ φ : Subgroup.centralizer {w.prod} →* Multiplicative ℤ, Function.Injective φ := by
  choose v hv hvp using Word.exists_toList_eq_flatten_replicate hcyc
  have hlen : ∀ N, N ≤ (v N).toList.length := fun N => by
    rw [hv, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
    exact Nat.le_mul_of_pos_right N (List.length_pos_iff.2 hw)
  have hhead : ∀ n N, n ≤ N → (v N).toList.take n = (v n).toList.take n := fun n N h => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [hv (n + k), List.replicate_add, List.flatten_append, ← hv n,
      List.take_append_of_le_length (hlen n)]
  have hcomm : ∀ (x : Subgroup.centralizer {w.prod}) N, Commute (x : CoprodI G) (v N).prod :=
    fun x N => hvp N ▸ Commute.pow_right (Subgroup.mem_centralizer_singleton_iff.1 x.2) N
  -- the change of the length
  have hshift : ∀ x : CoprodI G, ∃ c : ℤ, ∀ y : Subgroup.centralizer {w.prod}, ∀ᶠ N in atTop,
      ((x • (y : CoprodI G) • v N).toList.length : ℤ) = ((y : CoprodI G) • v N).toList.length + c :=
    fun x => by
      obtain ⟨n, hn⟩ := exists_smul_eq_append x
      obtain ⟨a, -, ha, -⟩ := exists_take_drop (v n) n
      refine ⟨(x • a).toList.length - n, fun y => ?_⟩
      obtain ⟨d, hd⟩ := exists_take_prefix_smul (y : CoprodI G)
      filter_upwards [eventually_ge_atTop (n + d)] with N hN
      have hpre := hd (v N) (hcomm y N)
      have h1 := hlen N
      have h2 : a.toList = ((y : CoprodI G) • v N).toList.take n := by
        obtain ⟨t, ht⟩ := hpre
        rw [ha, ← hhead n N (by omega), ← ht, List.take_append_of_le_length
          (by rw [List.length_take]; omega), List.take_take, min_eq_left (by omega)]
      have h3 := hpre.length_le
      rw [List.length_take] at h3
      rw [hn _ a h2, List.length_append, List.length_drop]
      omega
  choose c hc using hshift
  have hc1 : ∀ x, ∀ᶠ N in atTop, ((x • v N).toList.length : ℤ) = (v N).toList.length + c x :=
    fun x => by simpa using hc x 1
  refine ⟨
    { toFun := fun x => .ofAdd (c x)
      map_one' := ?_
      map_mul' := fun x y => ?_ }, (injective_iff_map_eq_one _).2 fun x hx => ?_⟩
  · obtain ⟨N, hN⟩ := (hc1 1).exists
    rw [one_smul] at hN
    exact congrArg Multiplicative.ofAdd (by simpa using hN)
  · obtain ⟨N, h1, h2, h3⟩ := ((hc1 (x * y)).and ((hc1 y).and (hc x y))).exists
    rw [mul_smul] at h1
    exact congrArg Multiplicative.ofAdd (show c (x * y) = c x + c y by omega)
  · replace hx : c x = 0 := hx
    obtain ⟨d, hd⟩ := exists_take_prefix_smul (x : CoprodI G)
    obtain ⟨e, he⟩ := Word.exists_drop_suffix_smul (x : CoprodI G)
    obtain ⟨N, h1, h2⟩ := ((hc1 x).and (eventually_ge_atTop (d + e))).exists
    have h3 := hlen N
    have h4 : (x : CoprodI G) • v N = v N := by
      refine Word.ext (eq_of_prefix_of_suffix (by omega) (hd _ (hcomm x N)) (List.take_prefix _ _)
        (he (v N)) (List.drop_suffix _ _) ?_)
      rw [List.length_take, List.length_drop]
      omega
    have h5 := congrArg Word.prod h4
    rw [Word.prod_smul, mul_eq_right] at h5
    exact Subtype.ext h5

/-- **Centralisers in free products of cyclic groups**: that of an element of infinite order is
cyclic. -/
theorem isCyclic_centralizer_coprodI [∀ i, IsCyclic (G i)] {u : CoprodI G}
    (hu : ∀ n : ℤ, n ≠ 0 → u ^ n ≠ 1) : IsCyclic (Subgroup.centralizer {u}) := by
  -- conjugation by `p`
  have key : ∀ {p v : CoprodI G} {K : Subgroup (CoprodI G)}, u = p * v * p⁻¹ → IsCyclic K →
      (∀ x, Commute x v → x ∈ K) → IsCyclic (Subgroup.centralizer {u}) := fun {p v K} hp hK h => by
    refine isCyclic_of_injective (((MulAut.conj p⁻¹).toMonoidHom.comp
      (Subgroup.centralizer {u}).subtype).codRestrict K fun x => h _ ?_) fun x y hxy => ?_
    · have hx : (x : CoprodI G) * u = u * x := Subgroup.mem_centralizer_singleton_iff.1 x.2
      rw [show v = p⁻¹ * u * p by rw [hp]; group]
      calc p⁻¹ * x * p⁻¹⁻¹ * (p⁻¹ * u * p) = p⁻¹ * (x * u) * p := by group
        _ = p⁻¹ * u * p * (p⁻¹ * x * p⁻¹⁻¹) := by rw [hx]; group
    · exact Subtype.ext ((MulAut.conj p⁻¹).injective (congrArg Subtype.val hxy))
  rcases exists_conj_of_or_neWord u with rfl | ⟨i, c, p, hp⟩ | ⟨i, j, w, p, hij, hp⟩
  · exact absurd (one_zpow 1) (hu 1 one_ne_zero)
  · have hc : c ≠ 1 := fun h => hu 1 one_ne_zero (by
      rw [hp, h, map_one, mul_one, mul_inv_cancel, one_zpow])
    refine key hp (isCyclic_of_surjective (of (M := G) (i := i)).rangeRestrict
      (of (M := G) (i := i)).rangeRestrict_surjective) fun x hx => ?_
    exact (LowDimensionalTopology.FreeProduct.eq_and_mem_range_of_conj hc
      (mul_inv_eq_iff_eq_mul.2 hx.eq)).2
  · obtain ⟨φ, hφ⟩ := exists_centralizer_hom (w := w.toWord) w.toList_ne_nil fun a ha b hb => by
      obtain rfl := Option.some.inj (w.toList_getLast?.symm.trans ha)
      obtain rfl := Option.some.inj (w.toList_head?.symm.trans hb)
      exact hij.symm
    exact key hp (isCyclic_of_injective φ hφ) fun x hx =>
      Subgroup.mem_centralizer_singleton_iff.2 hx.eq

end UniversalPairing
