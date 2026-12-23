/-
Seifert vertices of a tree of tori have separated edges.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Tori.Proofs.TorusTree
import Canon.Lemmas.FurtherProofs.UniversalPairing.Tori.SeifertSeparation

/-!
# Seifert vertices of a tree of tori

The boundary tori of a Seifert manifold with boundary are told apart by the elements that are no
powers of the fibre.  So the edges at the Seifert vertices of a tree of tori are separated in every
profinite completion of the group.

## Main results

* `UniversalPairing.IsSeifertVertex.exists_separatesAt`: separation in finite quotients.
* `UniversalPairing.IsSeifertVertex.separatesEdges`: separation in the completion.
-/

open Function LowDimensionalTopology.SeifertBordered MulAction

namespace UniversalPairing

variable {G α : Type*} [Group G] [MulAction G α] {T : SimpleGraph α} {v b' : α} {t x : G}

/-- **Tori of Seifert vertices are told apart in finite quotients.** -/
theorem IsSeifertVertex.exists_separatesAt [Group.ResiduallyFinite G] (h : IsSeifertVertex T v t)
    (hb' : T.Adj v b') (hx : x ∈ stabilizer G v ⊓ stabilizer G b') (hxt : x ∉ Subgroup.zpowers t) :
    ∃ N₀ : Subgroup G, N₀.Normal ∧ N₀.FiniteIndex ∧ ∀ (N : Subgroup G) [N.Normal] [N.FiniteIndex],
      N ≤ N₀ → ∀ b, T.Adj v b → ∀ u ∈ stabilizer G v,
        (∀ g ∈ stabilizer G v, g ∈ N → g • u • b' ≠ b) →
          SeparatesAt T N v b ((u * x * u⁻¹) ^ N.index) := by
  obtain ⟨ε, g, r, n, γ, β, e, a, hL, -, ht, -, hst, -, hsurj⟩ := h
  obtain ⟨l, c, rfl⟩ := hsurj b' hb'
  obtain ⟨z, hz, hzl⟩ := exists_separatesCircle (β := β) hL l
  obtain ⟨N₀, hN₀⟩ := Group.exists_finiteIndexNormalSubgroup_notMem
    ((e.symm z : stabilizer G v) : G) (by simpa using hz)
  -- the element as one of the boundary subgroup
  have hfix : ∀ {j} {d y : stabilizer G v}, (y : G) • (d : G) • a j = (d : G) • a j →
      e (d⁻¹ * y * d) ∈ peripheralSubgroup j := fun {j d y} h => (hst j _).1 (by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, mul_smul, mul_smul, h, Subgroup.coe_inv, inv_smul_smul])
  obtain ⟨x, rfl⟩ : ∃ y : stabilizer G v, (y : G) = x := ⟨⟨x, hx.1⟩, rfl⟩
  obtain ⟨k, i, hki⟩ := mem_peripheralSubgroup.1 (hfix hx.2)
  have hk : k ≠ 0 := by
    rintro rfl
    have := normal_zpowers_fibre_bordered (ε := ε) (g := g) (n := n) (α := γ) (β := β)
    have h1 := this.conj_mem _ (Subgroup.zpow_mem_zpowers fibre i) (e c)
    rw [zpow_zero, one_mul] at hki
    rw [hki, map_mul, map_mul, map_inv] at h1
    obtain ⟨m, hm⟩ := h1
    refine hxt ⟨m, ?_⟩
    have h2 := congrArg e.symm hm
    simp [mul_assoc] at h2
    rw [← h2, ← ht]
    rfl
  refine ⟨N₀.toSubgroup, inferInstance, inferInstance, fun N _ _ hN b hb u hu hbad => ?_⟩
  obtain ⟨j, d, rfl⟩ := hsurj b hb
  obtain ⟨u, rfl⟩ : ∃ y : stabilizer G v, (y : G) = u := ⟨⟨u, hu⟩, rfl⟩
  let V := N.comap ((stabilizer G v).subtype.comp e.symm.toMonoidHom)
  have hV : ∀ y : stabilizer G v, e y ∈ V ↔ (y : G) ∈ N := fun y => by
    simp [V]
  have hVf : V.FiniteIndex := ⟨by
    rw [Subgroup.index_comap]
    exact fun h => Subgroup.FiniteIndex.index_ne_zero
      (Subgroup.index_eq_zero_of_relIndex_eq_zero h)⟩
  refine ⟨k.natAbs * N.index + 1, fun p hp hkp => ?_⟩
  have := NeZero.of_pos hp.pos
  obtain ⟨K, hK, hK', hKp, hcomm, hsep⟩ := hzl V (fun h => hN₀ (hN (by simpa [V] using h))) p
  have hmem : ∀ y : stabilizer G v,
      (y : G) ∈ (K.comap e.toMonoidHom).map (stabilizer G v).subtype ↔ e y ∈ K := fun y =>
    ⟨fun ⟨y', hy', h⟩ => Subtype.ext (a1 := y') (a2 := y) h ▸ hy', fun h => ⟨y, h, rfl⟩⟩
  refine ⟨(K.comap e.toMonoidHom).map (stabilizer G v).subtype, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact y.2
  · rw [Subgroup.relIndex, Subgroup.subgroupOf,
      Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _),
      Subgroup.index_comap_of_surjective _ e.surjective]
    exact hK'.index_ne_zero
  · rintro h hh _ ⟨y, hy, rfl⟩
    exact (hmem (⟨h, hh⟩ * y * ⟨h, hh⟩⁻¹)).2 (by
      rw [map_mul, map_mul, map_inv]
      exact hK.conj_mem _ hy _)
  · intro b _ y hy hyN
    exact (hmem (⟨y, hy.1⟩ ^ p)).2 (by
      rw [map_pow]
      exact hKp _ ((hV _).2 hyN))
  intro y hy hyN _ h hh hhN hhy
  obtain ⟨y, rfl⟩ : ∃ z : stabilizer G v, (z : G) = y := ⟨⟨y, hy.1⟩, rfl⟩
  obtain ⟨h, rfl⟩ : ∃ z : stabilizer G v, (z : G) = h := ⟨⟨h, hh⟩, rfl⟩
  have hx' : (e (u * c))⁻¹ * e ((u * x * u⁻¹) ^ N.index) * e (u * c) =
      periph l ^ (k * N.index) * fibre ^ (i * N.index) := by
    rw [zpow_mul, zpow_mul, zpow_natCast, zpow_natCast,
      ← ((commute_periph_fibre l).zpow_zpow k i).mul_pow, hki, ← map_pow, ← map_inv, ← map_mul,
      ← map_mul]
    nth_rw 2 [← inv_inv (u * c)]
    rw [← conj_pow]
    congr 2
    group
  have hxN := (hV ((u * x * u⁻¹) ^ N.index)).2 (N.pow_index_mem _)
  have h1 := mul_mem (inv_mem (hcomm _ ((hV h).2 hhN) _ hxN))
    ((hmem (h * (u * x * u⁻¹) ^ N.index * h⁻¹ * y⁻¹)).1 hhy)
  obtain ⟨rfl, w, hw, hws⟩ := hsep (k * N.index) (i * N.index)
    (fun hd => by
      rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast] at hd
      have := Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.2 hk)
        (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)) hd
      omega)
    (by
      rw [← hx']
      simpa using Subgroup.Normal.conj_mem inferInstance _ hxN (e (u * c))⁻¹)
    ((e (u * c))⁻¹ * e d) j _ (hfix hy.2)
    (by
      have h2 := Subgroup.Normal.conj_mem inferInstance _ ((hV y).2 hyN) (e (u * c))⁻¹
      rwa [show (e (u * c))⁻¹ * e y * (e (u * c))⁻¹⁻¹ =
        (e (u * c))⁻¹ * e d * e (d⁻¹ * y * d) * ((e (u * c))⁻¹ * e d)⁻¹ by
          rw [map_mul e (d⁻¹ * y), map_mul e d⁻¹, map_inv]; group] at h2)
    (by
      have h2 := hK.conj_mem _ h1 (e (u * c))⁻¹
      rw [← hx']
      convert h2 using 1
      simp only [map_mul e (h * _ * _), map_mul e (h * _), map_mul e h, map_mul e (d⁻¹ * y),
        map_mul e d⁻¹, map_inv]
      group)
  have h3 := (hst j ((e.symm w) * (u * c)⁻¹ * d)).2 (by
    rw [map_mul, map_mul, map_inv, e.apply_symm_apply, mul_assoc]
    exact hws)
  have hwN : ((e.symm w : stabilizer G v) : G) ∈ N := hw
  refine hbad _ (u * c * (e.symm w)⁻¹ * (u * c)⁻¹).2
    (Subgroup.Normal.conj_mem inferInstance _ (inv_mem hwN) ((u * c : stabilizer G v) : G)) ?_
  rw [Subgroup.coe_mul, Subgroup.coe_mul, mul_smul, mul_smul, smul_eq_iff_eq_inv_smul,
    Subgroup.coe_inv, inv_smul_eq_iff] at h3
  rw [← mul_smul (u : G), ← Subgroup.coe_mul _ u c, ← mul_smul, ← Subgroup.coe_mul,
    inv_mul_cancel_right, Subgroup.coe_mul, mul_smul, h3]
  rfl

/-- **Seifert vertices separate their edges** in every completion. -/
theorem IsSeifertVertex.separatesEdges {X Y : Type} [Group X] [Group Y] [Group.FG Y]
    [Group.ResiduallyFinite Y] [MulAction Y α] {j : Y →* permLimit X} {t : Y}
    (h : IsSeifertVertex T v t) (hT : IsTorusTree Y T)
    (hpow : ∀ a : α, ∀ᶠ n in Nat.primePairs, ∃ K, IsPowerSubgroup T (⊤ : Subgroup Y) n a K)
    (hj : IsCompletionMap j) : SeparatesEdges j T v := by
  have := hT.finite_orbits
  refine (separatesEdges_of_forall_exists (fun a ha => ?_) fun b hb x y hx hy =>
    hT.commute hb hx hy).of_isCompletionMap hj
  -- an element of the torus that is no power of the fibre
  obtain ⟨x, hx, hxt⟩ : ∃ x ∈ stabilizer Y v ⊓ stabilizer Y a, x ∉ Subgroup.zpowers t := by
    by_contra! hle
    obtain ⟨e⟩ := hT.edge ha
    have h1 : IsCyclic ↥(stabilizer Y v ⊓ stabilizer Y a) :=
      isCyclic_of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
    exact not_isAddCyclic_prod_of_infinite_nontrivial ℤ ℤ
      (isCyclic_multiplicative_iff.1 (e.isCyclic.1 h1))
  obtain ⟨N₀, _, _, hN₀⟩ := h.exists_separatesAt ha hx hxt
  refine ⟨x, mem_inf_stabilizer.1 hx, fun b hb p => exists_smul_eq_of_conj fun N _ _ => ?_⟩
  refine exists_normal_forall_exists_smul_eq_of_le hT.isTree (fun g _ _ h => hT.smul_adj g h)
    (fun g _ _ h => hT.smul_ne g h) hT.exists_finite_edges hpow N₀
    (fun N _ _ hN u hu hbad => hN₀ N hN b hb u hu hbad) ?_ (fun w _ hw m hm hwm => hw ?_) hx.1 N
  · obtain ⟨e⟩ := hT.edge hb
    have : Nontrivial ↥(stabilizer Y v ⊓ stabilizer Y b) := e.toEquiv.nontrivial
    obtain ⟨w, hw⟩ := exists_ne (1 : ↥(stabilizer Y v ⊓ stabilizer Y b))
    exact ⟨w, w.2, fun h => hw (Subtype.ext h)⟩
  · exact hT.torsionFree w (isOfFinOrder_iff_pow_eq_one.2 ⟨m, Nat.pos_of_ne_zero hm, hwm⟩)

end UniversalPairing
