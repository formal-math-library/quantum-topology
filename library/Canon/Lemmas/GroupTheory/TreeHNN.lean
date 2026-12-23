/-
A group acting on a tree with one orbit of vertices and one orbit of edges is an HNN extension.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.HNNExtension

/-!
# HNN extensions from actions on trees

A group `G` acts on a tree by graph automorphisms and without inversions, every edge is a
translate of the edge from a vertex `v` to its translate `t • v`.  If an injective homomorphism
`ι : K →* G` has the stabiliser of `v` as its image, and the elements of `K` fixing `t • v` lie in
the subgroup `B` that `t` pairs with `A`, then `G` is the HNN extension of `K` with stable letter
`t`.

## Main results

* `HNNExtension.lift_bijective_of_tree`
-/

namespace HNNExtension

variable {G K V : Type*} [Group G] [Group K] [MulAction G V] {A B : Subgroup K} {φ : A ≃* B}
  {T : SimpleGraph V}

/-- The vertex `z` lies beyond the neighbour `n` of `v`: the path from `v` to `z` starts with the
edge to `n`. -/
private def Beyond (T : SimpleGraph V) (v n z : V) : Prop :=
  ∃ p : T.Walk v z, p.IsPath ∧ ¬ p.Nil ∧ p.snd = n

/-- An element that respects adjacency moves what lies beyond a neighbour beyond its image. -/
private theorem beyond_smul (hadj : ∀ (g : G) ⦃x y : V⦄, T.Adj x y → T.Adj (g • x) (g • y))
    (g : G) {v n z : V} (h : Beyond T v n z) : Beyond T (g • v) (g • n) (g • z) := by
  obtain ⟨p, hp, hnil, rfl⟩ := h
  refine ⟨p.map ⟨fun x => g • x, fun h => hadj g h⟩, hp.map (MulAction.injective g), ?_, ?_⟩
  · simpa [SimpleGraph.Walk.nil_map_iff] using hnil
  · exact SimpleGraph.Walk.getVert_map _ _ _

/-- What lies beyond a neighbour of `v` is reached from any other neighbour through `v`. -/
private theorem beyond_of_adj (hT : T.IsTree) {v m z : V} (hm : T.Adj m v)
    (hz : z = v ∨ ∃ n, n ≠ m ∧ Beyond T v n z) : Beyond T m v z := by
  rcases hz with rfl | ⟨n, hne, p, hp, -, hsnd⟩
  · exact ⟨.cons hm .nil, by simp [hm.ne], by simp, by simp⟩
  · have hmp : m ∉ p.support := fun h => hne ((hsnd.symm.trans
      (hT.isAcyclic.eq_snd_of_adj_start hp hm.symm h).symm))
    exact ⟨.cons hm p, hp.cons hmp, by simp, by simp⟩

/-- A group that acts without inversions on a tree, every edge being a translate of the edge
from `v` to `t • v`, is the HNN extension of the stabiliser of `v` with stable letter `t`. -/
theorem lift_bijective_of_tree (hT : T.IsTree)
    (hadj : ∀ (g : G) ⦃x y : V⦄, T.Adj x y → T.Adj (g • x) (g • y)) (v : V) (t : G)
    (hedge : T.Adj v (t • v))
    (hedges : ∀ ⦃x y : V⦄, T.Adj x y →
      ∃ g : G, (x = g • v ∧ y = g • t • v) ∨ (y = g • v ∧ x = g • t • v))
    (hinv : ∀ g : G, g • v = t • v → g • t • v ≠ v)
    (ι : K →* G) (hι : Function.Injective ι) (hrange : ι.range = MulAction.stabilizer G v)
    (hB : ∀ k : K, ι k • t • v = t • v → k ∈ B)
    (hconj : ∀ a : A, t * ι a = ι (φ a : K) * t) :
    Function.Bijective (lift ι t hconj) := by
  have hfix : ∀ k, ι k • v = v := fun k =>
    (hrange ▸ (⟨k, rfl⟩ : ι k ∈ ι.range) : ι k ∈ MulAction.stabilizer G v)
  have hfix' : ∀ g : G, g • v = v → ∃ k, ι k = g := fun g hg => by
    have : g ∈ ι.range := hrange ▸ hg
    exact this
  -- an element of `K` fixing the other neighbour lies in `A`
  have hA : ∀ k : K, ι k • t⁻¹ • v = t⁻¹ • v → k ∈ A := fun k hk => by
    obtain ⟨l, hl⟩ := hfix' (t * ι k * t⁻¹) (by rw [mul_smul, mul_smul, hk, smul_inv_smul])
    have hlB : l ∈ B := hB l (by
      rw [hl, smul_smul, mul_assoc, inv_mul_cancel, mul_one, mul_smul, hfix])
    have e := hconj (φ.symm ⟨l, hlB⟩)
    rw [MulEquiv.apply_symm_apply] at e
    have : ι (φ.symm ⟨l, hlB⟩ : K) = ι k := by
      refine mul_left_cancel (a := t) (e.trans ?_)
      rw [hl, mul_assoc, inv_mul_cancel, mul_one]
    exact hι this ▸ (φ.symm ⟨l, hlB⟩).2
  refine ⟨(injective_iff_map_eq_one _).2 fun z hz => ?_, ?_⟩
  · -- a reduced word that contains the stable letter moves `v`
    obtain ⟨d⟩ := NormalWord.TransversalPair.nonempty K A B
    obtain ⟨w, rfl⟩ := (NormalWord.equiv φ d).symm.surjective z
    have hnext : ∀ u : ℤˣ, T.Adj v (t ^ (u : ℤ) • v) := fun u => by
      rcases Int.units_eq_one_or u with rfl | rfl
      · simpa using hedge
      · simpa using (hadj t⁻¹ hedge).symm
    have turn : ∀ (u u' : ℤˣ) (k : K), (k ∈ toSubgroup A B u → u = u') →
        ι k • t ^ (u' : ℤ) • v ≠ t ^ (-(u : ℤ)) • v := fun u u' k hk he => by
      rcases Int.units_eq_one_or u with rfl | rfl <;>
        rcases Int.units_eq_one_or u' with rfl | rfl
      · simp only [Units.val_one, zpow_one, zpow_neg] at he
        have e1 : (t * ι k) • t • v = v := by rw [mul_smul, he, smul_inv_smul]
        exact hinv (t * ι k) (by rw [mul_smul, hfix]) e1
      · exact absurd (hk (hA k (by simpa using he))) (by decide)
      · exact absurd (hk (hB k (by simpa using he))) (by decide)
      · simp only [Units.val_neg, Units.val_one, neg_neg, zpow_one, zpow_neg] at he
        refine hinv (ι k * t⁻¹) (by rw [mul_smul]; exact he) ?_
        rw [mul_smul, inv_smul_smul, hfix]
    have key : ∀ w : NormalWord d, w.toList = [] ∨ ∃ u n, Option.map Prod.fst w.toList.head? =
        some u ∧ lift ι t hconj (w.prod φ) • v = ι w.head • n ∧
          Beyond T v (t ^ (u : ℤ) • v) n := fun w => by
      induction w using NormalWord.consRecOn with
      | ofGroup g => exact Or.inl rfl
      | cons g u w h1 h2 ih =>
        refine Or.inr ⟨u, t ^ (u : ℤ) • (lift ι t hconj (w.prod φ) • v), rfl, ?_, ?_⟩
        · rw [NormalWord.prod_cons, map_mul, map_mul, map_zpow, lift_of, lift_t, mul_smul,
            mul_smul, NormalWord.cons_head]
        have hm : T.Adj (t ^ (-(u : ℤ)) • v) v := by
          have := hnext (-u)
          simpa using this.symm
        have hb := beyond_smul hadj (t ^ (u : ℤ)) (beyond_of_adj hT hm (z :=
          lift ι t hconj (w.prod φ) • v) ?_)
        · simpa [smul_smul] using hb
        rcases ih with hl | ⟨u', n, hu', hn, hB'⟩
        · left
          simp [NormalWord.ReducedWord.prod, hl, hfix]
        · refine Or.inr ⟨ι w.head • t ^ (u' : ℤ) • v, turn u u' w.head (h2 u' hu'), ?_⟩
          rw [hn]
          have := beyond_smul hadj (ι w.head) hB'
          rwa [hfix] at this
    rcases key w with hl | ⟨u, n, -, hn, p, hp, hnil, -⟩
    · have hprod : w.prod φ = of w.head := by
        simp [NormalWord.ReducedWord.prod, hl]
      have : w.head = 1 := hι (by
        rw [map_one, ← hz]
        show _ = lift ι t hconj (w.prod φ)
        rw [hprod, lift_of])
      show w.prod φ = 1
      rw [hprod, this, map_one]
    · exfalso
      have hz' : lift ι t hconj (w.prod φ) = 1 := hz
      rw [hz', one_smul] at hn
      have hnv : n = v := MulAction.injective (ι w.head) (hn.symm.trans (hfix _).symm)
      subst hnv
      exact hnil (SimpleGraph.Walk.isPath_iff_nil.1 hp)
  · -- the orbit of `v` under the image is closed under adjacency
    rw [← MonoidHom.range_eq_top, eq_top_iff]
    intro g _
    set R := (lift ι t hconj).range
    have hιR : ∀ k, ι k ∈ R := fun k => ⟨of k, lift_of _ _ _ _⟩
    have htR : t ∈ R := ⟨HNNExtension.t, lift_t _ _ _⟩
    have hstep : ∀ {x y : V}, T.Adj x y → (∃ r ∈ R, x = r • v) → ∃ r ∈ R, y = r • v := by
      rintro x y hxy ⟨r, hr, rfl⟩
      obtain ⟨h, ⟨h1, rfl⟩ | ⟨rfl, h1⟩⟩ := hedges hxy
      · obtain ⟨k, hk⟩ := hfix' (r⁻¹ * h) (by rw [mul_smul, ← h1, inv_smul_smul])
        refine ⟨r * ι k * t, R.mul_mem (R.mul_mem hr (hιR k)) htR, ?_⟩
        rw [hk, mul_inv_cancel_left, mul_smul]
      · obtain ⟨k, hk⟩ := hfix' (r⁻¹ * (h * t)) (by
          rw [mul_smul, mul_smul, ← h1, inv_smul_smul])
        refine ⟨r * ι k * t⁻¹, R.mul_mem (R.mul_mem hr (hιR k)) (R.inv_mem htR), ?_⟩
        rw [hk, mul_inv_cancel_left, mul_inv_cancel_right]
    have hall : ∀ {x y : V}, T.Walk x y → (∃ r ∈ R, x = r • v) → ∃ r ∈ R, y = r • v := by
      intro x y p
      induction p with
      | nil => exact id
      | cons h _ ih => exact fun hx => ih (hstep h hx)
    obtain ⟨r, hr, hgv⟩ :=
      hall (hT.connected.preconnected v (g • v)).some ⟨1, R.one_mem, (one_smul G v).symm⟩
    obtain ⟨k, hk⟩ := hfix' (r⁻¹ * g) (by rw [mul_smul, hgv, inv_smul_smul])
    simpa [hk] using R.mul_mem hr (hιR k)

end HNNExtension
