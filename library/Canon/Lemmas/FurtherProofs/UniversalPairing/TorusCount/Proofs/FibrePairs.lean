/-
Commuting fibre classes on the tree of a surface with tori.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.SurfaceTori

/-!
# Pairs of fibre classes and the tree of a surface

Two different fibre classes with commuting members belong to a torus of a closed three-manifold.
When the manifold is cut along a surface, then either one of the two classes is horizontal, and the
other one meets the fixer of its line, or both classes meet the stabiliser of a common vertex.  The
numbers of the pairs with a horizontal class, and of those with exactly one common vertex, are
numbers of pairs at one vertex.

## Main results

* `UniversalPairing.IsSurfaceTree.ncard_innerPairs`: the pairs with one common vertex.
* `UniversalPairing.IsSurfaceTree.ncard_thickPairs`: the pairs with a horizontal class.
-/

open SimpleGraph MulAction Function Canon.TreeSplitting LowDimensionalTopology.Splitting

namespace UniversalPairing

attribute [local instance] conjSubgroup

variable {Γ V : Type*} [Group Γ] [MulAction Γ V] {T : SimpleGraph V}
  {G E : Type*} [Group G] [MulAction G E] {f : G →* Γ} {ε : E → V} {v : V}

/-- Commuting classes whose members fix vertices have members that fix a common vertex. -/
theorem PowerClass.Commutes.exists_meets (hT : T.IsTree) (hadj : PreservesAdj Γ T)
    {c d : PowerClass Γ} (h : c.Commutes d) {u u' : V} (hc : c.Meets (stabilizer Γ u))
    (hd : d.Meets (stabilizer Γ u')) :
    ∃ v : V, c.Meets (stabilizer Γ v) ∧ d.Meets (stabilizer Γ v) := by
  obtain ⟨x, hx, rfl⟩ := hc
  obtain ⟨y, hy, rfl⟩ := hd
  obtain ⟨m, n, hm, hn, hmn⟩ := h.exists_zpow
  rw [← mk_zpow x hm, ← mk_zpow y hn]
  replace hx := zpow_mem hx m
  replace hy := zpow_mem hy n
  generalize x ^ m = x at *
  generalize y ^ n = y at *
  induction hk : T.dist u u' using Nat.strong_induction_on generalizing u u' with
  | _ k ih =>
    rcases eq_or_ne u u' with rfl | hne
    · exact ⟨u, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
    obtain ⟨p, hp, hp'⟩ := exists_adj_between hT hne
    have e : T.dist u p + T.dist p u' = T.dist u u' := hp'
    rw [dist_eq_one_iff_adj.2 hp] at e
    rcases smul_eq_or_smul_eq hT hadj hmn hx hy hp' with hxp | hyp
    · exact ih _ (by omega) hxp hy rfl
    rcases eq_or_ne (y • u) u with hyu | hyu
    · exact ⟨u, ⟨x, hx, rfl⟩, ⟨y, hyu, rfl⟩⟩
    -- otherwise the first element fixes two neighbours of the next vertex
    have h1 : T.Adj p (y • u) := by
      have := hadj y hp.symm
      rwa [hyp] at this
    have h2 : x • y • u = y • u := by rw [smul_smul, hmn.eq, mul_smul, hx]
    have h3 : x • p = p := smul_eq_of_between hT hadj hx h2 (by
      show T.dist u p + T.dist p (y • u) = T.dist u (y • u)
      exact (dist_eq_add_of_adj hT hp.symm h1 hyu.symm).symm)
    exact ⟨p, ⟨x, h3, rfl⟩, ⟨y, hyp, rfl⟩⟩

/-- The large overlaps at a vertex. -/
theorem IsVertexModel.map_mem_largeOverlaps (h : IsVertexModel T v f ε) {K : Subgroup G} :
    K.map f ∈ largeOverlaps Γ T v ↔
      IsLarge K ∧ ∃ a b : E, a ≠ b ∧ stabilizer G a ⊓ stabilizer G b = K := by
  refine and_congr (isLarge_map_iff h.injective) ⟨?_, ?_⟩
  · rintro ⟨a, b, ha, hb, hab, e⟩
    obtain ⟨a, rfl⟩ := h.adj_iff.1 ha
    obtain ⟨b, rfl⟩ := h.adj_iff.1 hb
    rw [← h.map_inf_stabilizer, (Subgroup.map_injective h.injective).eq_iff] at e
    exact ⟨a, b, fun e => hab (e ▸ rfl), e⟩
  · rintro ⟨a, b, hab, e⟩
    exact ⟨ε a, ε b, h.adj a, h.adj b, h.injective_edge.ne hab, by rw [← h.map_inf_stabilizer, e]⟩

namespace IsSurfaceTree

section Horizontal

variable (hT : IsSurfaceTree Γ T) {c d : PowerClass Γ}
include hT

/-- A fibre class that commutes with another one, which is horizontal, meets the fixer of its
line. -/
theorem meets_axisFixer (hcd : (c, d) ∈ fibrePairs Γ) (hh : d.IsHorizontal V) :
    c.Meets (d.axisFixer T) := by
  obtain ⟨hc, hd, hne, x, y, rfl, rfl, hxy⟩ := hcd
  obtain ⟨γ, hγ, hlive, hmove⟩ := hh.exists_translation hT.isTree hT.adj_smul
  obtain ⟨s, hs⟩ := hmove x hxy
  rcases eq_or_ne s 0 with rfl | hs0
  · refine ⟨x, PowerClass.mem_axisFixer.2 fun u hu => ?_, rfl⟩
    obtain ⟨i, rfl⟩ := (hlive u).1 hu
    rw [hs, add_zero]
  -- otherwise both classes have the same line
  exfalso
  have hbet := fun i => (hγ.between_iff hT.isTree hT.adj_smul hs0 hs).2 ⟨i, rfl⟩
  have hlive' : ∀ u, (PowerClass.mk y).LivesAt T u → (PowerClass.mk x).LivesAt T u := fun u hu => by
    obtain ⟨i, rfl⟩ := (hlive u).1 hu
    exact ⟨x, rfl, hbet i⟩
  have hhx : (PowerClass.mk x).IsHorizontal V := fun u hu => by
    obtain ⟨m, hm, e⟩ := PowerClass.meets_mk.1 hu
    have e' := smul_eq_of_zpow_smul_eq hT.isTree hT.adj_smul (hbet 0) hm e
    rw [hs] at e'
    have := hγ.injective e'
    omega
  obtain ⟨a, b, ha, hb, hab, hca, hcb, -⟩ := hh.exists_adj hT.isTree hT.adj_smul
    ((hlive (γ 0)).2 ⟨0, rfl⟩)
  have h0 := (hlive (γ 0)).2 ⟨0, rfl⟩
  refine hne (hT.eq_of_axisFixer_le hc hhx hd ?_)
  rw [← (hT.axisFixer_eq hc hhx ha hb hab (hlive' _ h0) (hlive' a hca) (hlive' b hcb)).1,
    (hT.axisFixer_eq hd hh ha hb hab h0 hca hcb).1]
  exact (hT.isLarge_axisFixer hd hh).2

/-- A horizontal fibre class has a member that commutes with the fixer of its line and carries every
vertex of the line to the second next one. -/
theorem exists_tie_of_isHorizontal (hd : IsFibreClass d) (hh : d.IsHorizontal V)
    (hv : d.LivesAt T v) : ∃ h : Γ, PowerClass.mk h = d ∧ (∀ k ∈ d.axisFixer T, Commute k h) ∧
      ∀ u, d.LivesAt T u → Even (T.dist v u) → ∃ n : ℤ, h ^ n • v = u := by
  obtain ⟨a, b, ha, hb, hab, hda, hdb, -⟩ := hh.exists_adj hT.isTree hT.adj_smul hv
  obtain ⟨e, hL, -⟩ := hT.axisFixer_eq hd hh ha hb hab hv hda hdb
  obtain ⟨h, hha, hhv, hh'⟩ := hT.exists_tie ha hb hab (e ▸ hL)
  obtain ⟨h1, h2, h3, h4⟩ := PowerClass.isHorizontal_mk hT.isTree hT.adj_smul ha hb hab hha hhv
  rw [e] at hh'
  have hle : d.axisFixer T ≤ stabilizer Γ (PowerClass.mk h) := fun k hk => by
    rw [mem_stabilizer_iff, PowerClass.smul_mk, (hh' k hk).eq, mul_inv_cancel_right]
  have hfib : IsFibreClass (PowerClass.mk h) :=
    ⟨fun e => h1 v (e ▸ ⟨1, one_mem _, rfl⟩), hL.mono hle⟩
  obtain rfl : d = PowerClass.mk h := hT.eq_of_axisFixer_le hd hh hfib hle
  refine ⟨h, rfl, hh', fun u hu hvu => ?_⟩
  obtain ⟨γ, hγ, hlive, hmove⟩ := h1.exists_translation hT.isTree hT.adj_smul
  obtain ⟨s, hs⟩ := hmove h (.refl h)
  obtain ⟨i, rfl⟩ := (hlive v).1 hv
  obtain ⟨j, rfl⟩ := (hlive u).1 hu
  have h5 : T.Adj b (h • γ i) := hha ▸ (hT.adj_smul h ha).symm
  have h6 := dist_eq_add_of_adj hT.isTree hb.symm h5 hhv.symm
  rw [hs, hγ, dist_eq_one_iff_adj.2 hb, dist_eq_one_iff_adj.2 (hs i ▸ h5)] at h6
  rw [hγ] at hvu
  obtain ⟨n, hn⟩ := hvu
  obtain ⟨m, hm⟩ : ∃ m : ℤ, j = i + m * s := by
    rcases (by omega : s = 2 ∨ s = -2) with rfl | rfl <;>
      rcases (by omega : i - j = 2 * n ∨ j - i = 2 * n) with h | h
    exacts [⟨-n, by omega⟩, ⟨n, by omega⟩, ⟨n, by omega⟩, ⟨-n, by omega⟩]
  exact ⟨m, by rw [IsLine.zpow_smul hs, hm]⟩

end Horizontal

variable (hT : IsSurfaceTree Γ T) (h : IsVertexModel T v f ε)
include hT h

/-- **The pairs of fibre classes at one vertex.** -/
theorem ncard_innerPairs : (orbit Γ '' {c | c ∈ fibrePairs Γ ∧ ∃ γ : Γ, ∀ u : V,
      c.1.Meets (stabilizer Γ u) ∧ c.2.Meets (stabilizer Γ u) ↔ u = γ • v}).ncard =
    (orbit G '' innerPairs G E).ncard := by
  have hmeets : ∀ (γ : Γ) (c : PowerClass Γ) (u : V), (γ • c).Meets (stabilizer Γ u) ↔
      c.Meets (stabilizer Γ (γ⁻¹ • u)) := fun γ c u => by
    rw [← PowerClass.meets_stabilizer_smul (c := c) (v := γ⁻¹ • u) γ, smul_inv_smul]
  refine ncard_image_orbit_eq h.range_eq
    (S := fun c => {u | c.1.Meets (stabilizer Γ u) ∧ c.2.Meets (stabilizer Γ u)})
    (r := fun c d => d.1.map f = c.1 ∧ d.2.map f = c.2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro γ c ⟨hc, δ, hδ⟩
    refine ⟨smul_mem_fibrePairs hc γ, γ * δ, fun u => ?_⟩
    rw [Prod.smul_fst, Prod.smul_snd, hmeets, hmeets, hδ, inv_smul_eq_iff, mul_smul]
  · rintro γ c - u ⟨h1, h2⟩
    refine ⟨(hmeets γ _ _).2 ?_, (hmeets γ _ _).2 ?_⟩ <;> rwa [inv_smul_smul]
  · exact fun c ⟨hc, δ, hδ⟩ => ⟨δ, (hδ _).2 rfl⟩
  · rintro c ⟨hc, δ, hδ⟩ hv γ hγ
    exact ⟨1, one_smul _ _, (one_smul _ _).trans (((hδ v).1 hv).trans ((hδ _).1 hγ).symm)⟩
  · rintro ⟨c, d⟩ ⟨⟨hc, hd, hne, hcd⟩, δ, hδ⟩ ⟨hcv, hdv⟩
    obtain ⟨c, rfl⟩ := h.exists_map_eq.1 hcv
    obtain ⟨d, rfl⟩ := h.exists_map_eq.1 hdv
    dsimp only at *
    replace hcd := hcd.of_map h.injective
    have hno : ∀ a : E, ¬ (c.Meets (stabilizer G a) ∧ d.Meets (stabilizer G a)) := fun a ⟨h1, h2⟩ =>
      (h.adj a).ne (((hδ v).1 ⟨hcv, hdv⟩).trans
        ((hδ _).1 ⟨h.meets_iff.2 h1, h.meets_iff.2 h2⟩).symm)
    -- a fibre class that comes from the other side of a torus would share the torus
    have key : ∀ {c d : PowerClass G}, IsFibreClass (c.map f) → c.Commutes d →
        (∀ a : E, ¬ (c.Meets (stabilizer G a) ∧ d.Meets (stabilizer G a))) → c ∈ edgeMarks G E :=
      fun {c d} hc hcd hno => by
        by_contra hcE
        obtain ⟨a, -, ha, ha'⟩ := hT.exists_torus h hc hcE
        obtain ⟨x, y, rfl, rfl, hxy⟩ := hcd
        refine hno a ⟨ha, y, ha' _ ?_, rfl⟩
        have := (PowerClass.meets_stabilizer_smul y).2 ha
        rwa [PowerClass.smul_mk, ← hxy.eq, mul_inv_cancel_right] at this
    exact ⟨(c, d), ⟨key hc hcd hno, key hd hcd.symm fun a ha => hno a ha.symm,
      fun e => hne (congrArg _ e), hcd, hno⟩, rfl, rfl⟩
  · rintro ⟨c, d⟩ ⟨hc, hd, hne, hcd, hno⟩
    have hv : ∀ c : PowerClass G, (c.map f).Meets (stabilizer Γ v) := fun c =>
      h.exists_map_eq.2 ⟨c, rfl⟩
    refine ⟨(c.map f, d.map f), ⟨⟨hT.isFibreClass_map h hc, hT.isFibreClass_map h hd,
      (PowerClass.map_injective h.injective).ne hne, hcd.map f⟩, 1, fun u => ?_⟩,
      ⟨hv c, hv d⟩, rfl, rfl⟩
    rw [one_smul]
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun e => e ▸ ⟨hv c, hv d⟩⟩
    by_contra hu
    obtain ⟨x, hx, hx'⟩ := exists_adj_between hT.isTree (Ne.symm hu)
    obtain ⟨a, rfl⟩ := h.adj_iff.1 hx
    exact hno a ⟨h.meets_iff.1 ((hv c).of_between hT.isTree hT.adj_smul h1 hx'),
      h.meets_iff.1 ((hv d).of_between hT.isTree hT.adj_smul h2 hx')⟩
  · rintro c - ⟨d, d'⟩ ⟨e, e'⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
    exact Prod.ext (PowerClass.map_injective h.injective (h1.trans h3.symm))
      (PowerClass.map_injective h.injective (h2.trans h4.symm))
  · rintro ⟨c, c'⟩ - ⟨d, d'⟩ - - - e ⟨h1, h2⟩ ⟨h3, h4⟩
    exact Prod.ext (h1.symm.trans h3) (h2.symm.trans h4)
  · rintro ⟨c, c'⟩ ⟨d, d'⟩ ⟨h1, h2⟩ g
    exact ⟨(PowerClass.map_smul f g d).trans (congrArg _ h1),
      (PowerClass.map_smul f g d').trans (congrArg _ h2)⟩

/-- **The pairs with a horizontal class.** -/
theorem ncard_thickPairs (hv : ∀ x y, T.Adj x y → (∃ γ : Γ, γ • v = x) ∨ ∃ γ : Γ, γ • v = y) :
    (orbit Γ '' {c | c ∈ fibrePairs Γ ∧ c.2.IsHorizontal V}).ncard =
      (orbit G '' thickPairs G E).ncard := by
  have hhor : ∀ (γ : Γ) {c : PowerClass Γ}, c.IsHorizontal V → (γ • c).IsHorizontal V :=
    fun γ c hc u hu => hc (γ⁻¹ • u) (by
      rwa [← PowerClass.meets_stabilizer_smul (c := c) (v := γ⁻¹ • u) γ, smul_inv_smul])
  have hfix : ∀ {d : PowerClass Γ}, d.LivesAt T v →
      ((d.axisFixer T).comap f).map f = d.axisFixer T := fun {d} hd =>
    Subgroup.map_comap_eq_self (h.range_eq.ge.trans' fun k hk => PowerClass.mem_axisFixer.1 hk v hd)
  refine ncard_image_orbit_eq h.range_eq (S := fun c => {u | c.2.LivesAt T u})
    (r := fun c d => d.1.map f = c.1 ∧ (c.2.axisFixer T).comap f = d.2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun γ c ⟨hc, hh⟩ => ⟨smul_mem_fibrePairs hc γ, hhor γ hh⟩
  · exact fun γ c _ u hu => hu.smul hT.isTree hT.adj_smul γ
  · rintro c ⟨hc, hh⟩
    obtain ⟨w, hw⟩ := c.2.exists_livesAt hT.isTree hT.adj_smul
    obtain ⟨a, b, ha, -, -, hca, -⟩ := hh.exists_adj hT.isTree hT.adj_smul hw
    rcases hv w a ha with ⟨γ, rfl⟩ | ⟨γ, rfl⟩
    · exact ⟨γ, hw⟩
    · exact ⟨γ, hca⟩
  · rintro ⟨c, d⟩ ⟨hcd, hh⟩ hdv γ hγ
    obtain ⟨h, rfl, hk, hu⟩ := hT.exists_tie_of_isHorizontal hcd.2.1 hh hdv
    obtain ⟨n, hn⟩ := hu _ hγ (hT.even_dist γ v)
    obtain ⟨k, hk', rfl⟩ := hT.meets_axisFixer hcd hh
    refine ⟨h ^ n, Prod.ext ?_ ?_, hn⟩
    · change PowerClass.mk (h ^ n * k * (h ^ n)⁻¹) = .mk k
      rw [← ((hk k hk').zpow_right n).eq, mul_inv_cancel_right]
    · exact zpow_mem (PowerClass.mem_stabilizer_self h) n
  · rintro ⟨c, d⟩ ⟨hcd, hh⟩ hdv
    have hL := (hT.bijOn_axisFixer v).mapsTo ⟨hcd.2.1, hh, hdv⟩
    rw [← hfix hdv, h.map_mem_largeOverlaps] at hL
    obtain ⟨k, hk, rfl⟩ := hT.meets_axisFixer hcd hh
    obtain ⟨g, rfl⟩ := h.range_eq.ge (PowerClass.mem_axisFixer.1 hk v hdv)
    refine ⟨(.mk g, _), ⟨?_, ⟨g, hk, rfl⟩, hL⟩, rfl, rfl⟩
    by_contra hgE
    obtain ⟨a, -, -, ha⟩ := hT.exists_torus h (c := .mk g) hcd.1 hgE
    obtain ⟨-, x, y, hxy, e⟩ := hL
    have hg : g ∈ stabilizer G x ⊓ stabilizer G y := e.ge hk
    exact hxy ((ha x ⟨g, hg.1, rfl⟩).trans (ha y ⟨g, hg.2, rfl⟩).symm)
  · rintro ⟨c, K⟩ ⟨hc, hcK, hK⟩
    obtain ⟨d, ⟨hd, hh, hdv⟩, e⟩ := (hT.bijOn_axisFixer v).surjOn (h.map_mem_largeOverlaps.2 hK)
    obtain ⟨z, rfl, hk, -⟩ := hT.exists_tie_of_isHorizontal hd hh hdv
    obtain ⟨k, hkK, rfl⟩ := hcK
    refine ⟨(.mk (f k), .mk z), ⟨⟨hT.isFibreClass_map h hc, hd, fun e' => ?_, f k, z, rfl, rfl,
      hk _ (e ▸ ⟨k, hkK, rfl⟩)⟩, hh⟩, hdv, rfl, ?_⟩
    · exact hh v ⟨f k, h.smul_eq k, e'⟩
    · exact (congrArg _ e).trans (Subgroup.comap_map_eq_self_of_injective h.injective K)
  · rintro c - ⟨d, K⟩ ⟨d', K'⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
    exact Prod.ext (PowerClass.map_injective h.injective (h1.trans h3.symm)) (h2.symm.trans h4)
  · rintro ⟨c, d⟩ ⟨hcd, hh⟩ ⟨c', d'⟩ ⟨hcd', hh'⟩ hdv hdv' ⟨e, K⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
    refine Prod.ext (h1.symm.trans h3) ((hT.bijOn_axisFixer v).injOn ⟨hcd.2.1, hh, hdv⟩
      ⟨hcd'.2.1, hh', hdv'⟩ ?_)
    rw [← hfix hdv, ← hfix hdv']
    exact congrArg _ (h2.trans h4.symm)
  · rintro ⟨c, d⟩ ⟨c', K⟩ ⟨h1, h2⟩ g
    refine ⟨(PowerClass.map_smul f g c').trans (congrArg _ h1), ?_⟩
    change ((f g • d).axisFixer T).comap f = g • K
    rw [PowerClass.axisFixer_smul hT.isTree hT.adj_smul]
    exact (comap_smul_subgroup f g _).trans (congrArg (g • ·) h2)

end IsSurfaceTree

end UniversalPairing
