/-
The subtree on which a mark is visible.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Footprints
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.CrossingTori
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.RigidTree
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.Subtrees

/-!
# Where a mark is visible on a tree

The fundamental group of a union of two three-manifolds acts on the tree of their common surface.
A mark of the group is visible at a vertex when its footprint in the stabiliser is visible.  These
vertices form a subtree that is not empty.  A mark that is visible at both ends of an edge is also
visible in the stabiliser of the edge.

## Main definitions

* `UniversalPairing.Mark.IsVisibleIn`: marks with a visible footprint in a subgroup.

## Main results

* `UniversalPairing.IsTiedTree.livesAt_iff_meets_or_isLarge`: where fibre classes are visible.
* `UniversalPairing.IsTiedTree.isSubtree_isVisibleIn`: the vertices form a subtree.
* `UniversalPairing.IsTiedTree.isVisibleIn_inf`: visibility in the stabiliser of an edge.
-/

open SimpleGraph MulAction Function Canon.TreeSplitting LowDimensionalTopology.Splitting
open scoped commutatorElement

namespace UniversalPairing

section Fibre

variable {G V : Type*} [Group G] [MulAction G V] {T : SimpleGraph V}

/-- Commutators of elements that keep a class commute with a power of every member. -/
theorem PowerClass.exists_commute_zpow {h x y : G} (hx : x ∈ stabilizer G (PowerClass.mk h))
    (hy : y ∈ stabilizer G (PowerClass.mk h)) : ∃ k : ℤ, k ≠ 0 ∧ Commute ⁅x, y⁆ (h ^ k) := by
  have key : ∀ {x m n}, x * h ^ m * x⁻¹ = h ^ n → ∀ s : ℤ,
      x * h ^ (m * s) * x⁻¹ = h ^ (n * s) ∧ x⁻¹ * h ^ (n * s) * x = h ^ (m * s) := fun e s => by
    rw [zpow_mul, zpow_mul, ← e, conj_zpow]
    exact ⟨rfl, by group⟩
  obtain ⟨m, n, -, hn, e⟩ := mem_stabilizer_mk.1 hx
  obtain ⟨p, q, -, hq, e'⟩ := mem_stabilizer_mk.1 hy
  refine ⟨q * n, mul_ne_zero hq hn, mul_inv_eq_iff_eq_mul.1 ?_⟩
  calc ⁅x, y⁆ * h ^ (q * n) * ⁅x, y⁆⁻¹ =
      x * (y * (x⁻¹ * (y⁻¹ * h ^ (q * n) * y) * x) * y⁻¹) * x⁻¹ := by
        rw [commutatorElement_def]
        group
    _ = h ^ (q * n) := by
      rw [(key e' n).2, mul_comm p, (key e p).2, mul_comm m, (key e' m).1, mul_comm q, (key e q).1,
        mul_comm n]

namespace IsTiedTree

variable (hT : IsTiedTree G T) {c : PowerClass G} {v w : V}
include hT

/-- **A large part of the stabiliser of a fibre class** fixes only vertices at which the class
lives. -/
theorem livesAt_of_isLarge (hc : IsFibreClass c) (h : IsLarge (stabilizer G c ⊓ stabilizer G v)) :
    c.LivesAt T v := by
  by_contra hv
  have hS : IsSubtree T {x | c.LivesAt T x} := ⟨c.exists_livesAt hT.isTree hT.adj_smul,
    fun _ _ _ hx hy hz => hx.of_between hT.isTree hT.adj_smul hy hz⟩
  obtain ⟨u, hu, hnear⟩ := hS.exists_nearest hT.isTree v
  obtain ⟨u', hu', hd⟩ := exists_adj_dist_add_one hT.isTree.connected (r := u) (s := v)
    fun e => hv (e ▸ hu)
  have hout : ¬ c.LivesAt T u' := fun h => by
    have e : T.dist v u + T.dist u u' = T.dist v u' := hnear u' h
    rw [dist_comm, ← hd, dist_comm (u := v)] at e
    omega
  -- what fixes the vertex and keeps the class fixes the edge towards the vertex
  have hfix : ∀ g ∈ stabilizer G c ⊓ stabilizer G v, g • u = u ∧ g • u' = u' := fun g hg => by
    have hgu : g • u = u := by
      have h1 := PowerClass.LivesAt.smul hT.isTree hT.adj_smul hu g
      rw [mem_stabilizer_iff.1 hg.1] at h1
      have e : T.dist v u + T.dist u (g • u) = T.dist v (g • u) := hnear _ h1
      have e' : T.dist v (g • u) = T.dist v u := by
        conv_lhs => rw [← mem_stabilizer_iff.1 hg.2]
        exact Canon.TreePotential.dist_smul hT.isTree hT.adj_smul g v u
      exact (hT.isTree.connected.dist_eq_zero_iff.1 (by omega : T.dist u (g • u) = 0)).symm
    exact ⟨hgu, smul_eq_of_step hT.isTree hT.adj_smul hgu hg.2 hu' hd⟩
  obtain ⟨x, hx, y, hy, z, hz, t, ht, hne⟩ := h
  have hsq : ∀ {x y}, x ∈ stabilizer G c ⊓ stabilizer G v → y ∈ stabilizer G c ⊓ stabilizer G v →
      ⁅x ^ 2, y ^ 2⁆ ∈ stabilizer G c ⊓ stabilizer G v := fun {x y} hx hy => by
    have h1 := pow_mem hx 2
    have h2 := pow_mem hy 2
    exact mul_mem (mul_mem (mul_mem h1 h2) (inv_mem h1)) (inv_mem h2)
  set g := ⁅x ^ 2, y ^ 2⁆
  set k := ⁅z ^ 2, t ^ 2⁆
  -- two of these elements fix a second edge at the nearest vertex
  obtain ⟨b, hb, hbu, hgb, hkb⟩ : ∃ b, T.Adj u b ∧ u' ≠ b ∧ g • b = b ∧ k • b = b := by
    by_cases hh : c.IsHorizontal V
    · obtain ⟨b, -, hb, -, -, hcb, -, -⟩ := hh.exists_adj hT.isTree hT.adj_smul hu
      exact ⟨b, hb, fun e => hout (e ▸ hcb),
        hh.commutator_smul_eq hT.isTree hT.adj_smul hx.1 hy.1 hcb,
        hh.commutator_smul_eq hT.isTree hT.adj_smul hz.1 ht.1 hcb⟩
    · obtain ⟨w, hw⟩ := not_forall_not.1 hh
      obtain ⟨h, hhu, rfl⟩ := PowerClass.LivesAt.meets hT.isTree hT.adj_smul hu hw
      obtain ⟨m, hm, hgm⟩ := PowerClass.exists_commute_zpow (pow_mem hx.1 2) (pow_mem hy.1 2)
      obtain ⟨n, hn, hkn⟩ := PowerClass.exists_commute_zpow (pow_mem hz.1 2) (pow_mem ht.1 2)
      have hgm : Commute g (h ^ (m * n)) := by
        rw [zpow_mul]
        exact hgm.zpow_right n
      have hkn : Commute k (h ^ (m * n)) := by
        rw [mul_comm, zpow_mul]
        exact hkn.zpow_right m
      have hmem : h ^ (m * n) • u = u := zpow_mem hhu (m * n)
      refine ⟨h ^ (m * n) • u', ?_, fun e => hout ?_, ?_, ?_⟩
      · have h1 := hT.adj_smul (h ^ (m * n)) hu'
        rwa [hmem] at h1
      · exact PowerClass.Meets.livesAt (PowerClass.meets_mk.2 ⟨m * n, mul_ne_zero hm hn, e.symm⟩)
      · rw [smul_smul, hgm.eq, mul_smul, (hfix g (hsq hx hy)).2]
      · rw [smul_smul, hkn.eq, mul_smul, (hfix k (hsq hz ht)).2]
  -- so the class lives at the first vertex towards `v`
  let K := Subgroup.closure {g, k}
  have hK : ∀ {L : Subgroup G}, g ∈ L → k ∈ L → K ≤ L := fun h1 h2 =>
    (Subgroup.closure_le _).2 (Set.insert_subset h1 (Set.singleton_subset_iff.2 h2))
  obtain ⟨hgu, hgu'⟩ := hfix g (hsq hx hy)
  obtain ⟨hku, hku'⟩ := hfix k (hsq hz ht)
  have hKu := hK (L := stabilizer G u) hgu hku
  have hKu' := hK (L := stabilizer G u') hgu' hku'
  have hlarge := hT.isLarge hu' hKu hKu' g (Subgroup.subset_closure (Set.mem_insert g _)) k
    (Subgroup.subset_closure (Set.mem_insert_of_mem g rfl)) hne
  have hle : K ≤ stabilizer G u ⊓ stabilizer G u' ⊓ stabilizer G b :=
    le_inf (le_inf hKu hKu') (hK hgb hkb)
  obtain ⟨d, hd, -, -, hdu, -, hd'⟩ := hT.exists_isFibreClass hu' hb hbu (hlarge.mono hle)
  obtain rfl : c = d := hT.eq_of_isLarge hc hd
    (hlarge.mono (le_inf (hK (hsq hx hy).1 (hsq hz ht).1) (hle.trans hd')))
  exact hout hdu

/-- **The vertices at which a fibre class lives** are those whose stabiliser has a member or a large
part of the stabiliser of the class. -/
theorem livesAt_iff_meets_or_isLarge (hc : IsFibreClass c) : c.LivesAt T v ↔
    c.Meets (stabilizer G v) ∨ IsLarge (stabilizer G c ⊓ stabilizer G v) := by
  refine ⟨fun h => ?_, fun h => h.elim (·.livesAt) (hT.livesAt_of_isLarge hc)⟩
  by_cases hh : c.IsHorizontal V
  · obtain ⟨h1, h2⟩ := hT.isLarge_axisFixer hc hh
    exact .inr (h1.mono (le_inf h2 fun g hg => PowerClass.mem_axisFixer.1 hg v h))
  · obtain ⟨w, hw⟩ := not_forall_not.1 hh
    exact .inl (h.meets hT.isTree hT.adj_smul hw)

/-- The stabiliser of two vertices at which a fibre class lives has a member or a large part of the
stabiliser of the class. -/
theorem meets_inf_or_isLarge (hc : IsFibreClass c) (hv : c.LivesAt T v) (hw : c.LivesAt T w) :
    c.Meets (stabilizer G v ⊓ stabilizer G w) ∨
      IsLarge (stabilizer G c ⊓ (stabilizer G v ⊓ stabilizer G w)) := by
  by_cases hh : c.IsHorizontal V
  · obtain ⟨h1, h2⟩ := hT.isLarge_axisFixer hc hh
    exact .inr (h1.mono (le_inf h2 fun g hg =>
      ⟨PowerClass.mem_axisFixer.1 hg v hv, PowerClass.mem_axisFixer.1 hg w hw⟩))
  · obtain ⟨u, hu⟩ := not_forall_not.1 hh
    exact .inl ((hv.meets hT.isTree hT.adj_smul hu).exists_mem_inf
      (hw.meets hT.isTree hT.adj_smul hu))

end IsTiedTree

end Fibre

variable {Γ P : Type} [Group Γ] [Group P]

/-- **A mark is visible in a subgroup** when the subgroup has a member or a large part of the
stabiliser of a fibre class, two elements of a solid piece that do not commute, or an element of a
torus that is not the identity. -/
def Mark.IsVisibleIn (L : Subgroup Γ) : Mark Γ → Prop
  | fibre c _ => c.Meets L ∨ IsLarge (stabilizer Γ c ⊓ L)
  | rigid K _ => ∃ g ∈ K ⊓ L, ∃ k ∈ K ⊓ L, ¬ Commute g k
  | torus T _ => T ⊓ L ≠ ⊥

/-- A mark is visible in the image of a group when its footprint in the group is visible. -/
theorem Mark.isVisible_footprint_iff {f : P →* Γ} (hf : Injective f) {w : Mark Γ} :
    (w.footprint f).IsVisible ↔ w.IsVisibleIn f.range := by
  cases w with
  | fibre c hc =>
    refine or_congr ⟨fun ⟨x, hx⟩ => ⟨f x, ⟨x, rfl⟩, hx⟩, ?_⟩ ?_
    · rintro ⟨_, ⟨x, rfl⟩, hx⟩
      exact ⟨x, hx⟩
    · rw [inf_comm, ← Subgroup.map_comap_eq, isLarge_map_iff hf]
      rfl
  | rigid K hK =>
    constructor
    · rintro ⟨g, hg, k, hk, hgk⟩
      exact ⟨f g, ⟨hg, g, rfl⟩, f k, ⟨hk, k, rfl⟩, fun h => hgk (h.of_map hf)⟩
    · rintro ⟨_, ⟨hg, g, rfl⟩, _, ⟨hk, k, rfl⟩, hgk⟩
      exact ⟨g, hg, k, hk, fun h => hgk (h.map f)⟩
  | torus T hT =>
    refine not_congr ?_
    rw [inf_comm, ← Subgroup.map_comap_eq, (Subgroup.map_eq_bot_iff_of_injective _ hf)]
    rfl

section Mark

variable {V : Type} [MulAction Γ V] {T : SimpleGraph V} (hT : IsTiedTree Γ T) (w : Mark Γ)
include hT

/-- **The vertices at which a mark is visible** form a subtree. -/
theorem IsTiedTree.isSubtree_isVisibleIn (hfin : ∀ g : Γ, IsOfFinOrder g → g = 1) :
    IsSubtree T {v | w.IsVisibleIn (stabilizer Γ v)} := by
  cases w with
  | fibre c hc =>
    have h : {v | (Mark.fibre c hc).IsVisibleIn (stabilizer Γ v)} = {v | c.LivesAt T v} :=
      Set.ext fun v => (hT.livesAt_iff_meets_or_isLarge hc).symm
    rw [h]
    exact ⟨c.exists_livesAt hT.isTree hT.adj_smul,
      fun _ _ _ hx hy hz => hx.of_between hT.isTree hT.adj_smul hy hz⟩
  | rigid K hK =>
    have h : {v : V | (Mark.rigid K hK).IsVisibleIn (stabilizer Γ v)} = {v | LivesAt K v} := by
      ext v
      constructor
      · rintro ⟨g, hg, k, hk, h⟩
        exact ⟨g, hg.1, k, hk.1, hg.2, hk.2, h⟩
      · rintro ⟨g, hg, k, hk, h1, h2, h⟩
        exact ⟨g, ⟨hg, h1⟩, k, ⟨hk, h2⟩, h⟩
    rw [h]
    exact ⟨hK.1.1.exists_livesAt hT.isTree hT.adj_smul,
      fun _ _ _ hx hy hz => hK.1.1.livesAt_of_between hT.isTree hT.adj_smul hx hy hz⟩
  | torus P hP =>
    exact ⟨hP.exists_inf_stabilizer_ne_bot hT.isTree hT.adj_smul hfin, fun _ _ _ hx hy hz =>
      inf_stabilizer_ne_bot_of_between hT.isTree hT.adj_smul (fun _ h _ h' => hP.commute h h')
        hx hy hz⟩

/-- **A mark that is visible at both ends of an edge** is visible in the stabiliser of the edge. -/
theorem IsTiedTree.isVisibleIn_inf {v v' : V} (h : T.Adj v v')
    (hv : w.IsVisibleIn (stabilizer Γ v)) (hv' : w.IsVisibleIn (stabilizer Γ v')) :
    w.IsVisibleIn (stabilizer Γ v ⊓ stabilizer Γ v') := by
  cases w with
  | fibre c hc =>
    exact hT.meets_inf_or_isLarge hc ((hT.livesAt_iff_meets_or_isLarge hc).2 hv)
      ((hT.livesAt_iff_meets_or_isLarge hc).2 hv')
  | rigid K hK =>
    obtain ⟨g, hg, k, hk, h1⟩ := hv
    obtain ⟨g', hg', k', hk', h2⟩ := hv'
    obtain ⟨x, hx, y, hy, h3, h4, h5, h6, h7⟩ := hK.1.1.exists_not_commute_of_livesAt hT.isTree
      hT.adj_smul ⟨g, hg.1, k, hk.1, hg.2, hk.2, h1⟩ ⟨g', hg'.1, k', hk'.1, hg'.2, hk'.2, h2⟩ h
      (by simp [Between])
    exact ⟨x, ⟨hx, h3, h4⟩, y, ⟨hy, h5, h6⟩, h7⟩
  | torus P hP =>
    obtain ⟨⟨g, hgP, hg⟩, hg1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hv
    obtain ⟨⟨k, hkP, hk⟩, hk1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hv'
    refine Subgroup.ne_bot_iff_exists_ne_one.2 ?_
    by_cases hgv : g • v' = v'
    · exact ⟨⟨g, hgP, hg, hgv⟩, fun e => hg1 (Subtype.ext (Subtype.ext_iff.1 e : g = 1))⟩
    have hadj := hT.adj_smul g h
    rw [mem_stabilizer_iff.1 hg] at hadj
    have hkv : k • v = v := smul_eq_of_between hT.isTree hT.adj_smul hk
      (by rw [smul_smul, (hP.commute hkP hgP).eq, mul_smul, mem_stabilizer_iff.1 hk])
      (dist_eq_add_of_adj hT.isTree h hadj (Ne.symm hgv)).symm
    exact ⟨⟨k, hkP, hkv, hk⟩, fun e => hk1 (Subtype.ext (Subtype.ext_iff.1 e : k = 1))⟩

end Mark

end UniversalPairing
