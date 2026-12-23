/-
Solid pieces of a group and the vertices of a tree.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.RigidTree
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Solid

/-!
# Solid pieces are vertex groups

A rigid piece contains the fibres of every larger subgroup, because it is maximal.  So, when a group
acts on a tree so that elements fixing one edge commute, and the stabiliser of every vertex is
unsplit or has a fibre, the solid pieces are the unsplit stabilisers.

## Main results

* `UniversalPairing.IsRigidPiece.isFibreOf`: a rigid piece contains the fibres of larger subgroups.
* `UniversalPairing.IsSolidPiece.exists_eq_stabilizer`: solid pieces are vertex groups.
-/

open MulAction Function

namespace UniversalPairing

variable {G : Type*} [Group G]

/-- An unsplit group that acts on two points has two elements which fix both and do not commute. -/
theorem IsUnsplit.exists_not_commute_of_pair (hG : IsUnsplit G) {α : Type} [MulAction G α] {a b : α}
    (h : ∀ c, c = a ∨ c = b) : ∃ g k : G, g • a = a ∧ k • a = a ∧ ¬ Commute g k := by
  classical
  by_contra! hc
  have : Nonempty α := ⟨a⟩
  have hcard : ENat.card α ≤ 2 := by
    rw [← Set.encard_univ]
    refine (Set.encard_le_encard (t := {a, b}) fun c _ => h c).trans ?_
    exact (Set.encard_insert_le {b} a).trans (by rw [Set.encard_singleton, one_add_one_eq_two])
  have hfix : ∀ {g : G} {c : α}, g • c = c → g • a = a := fun {g c} hg => by
    rcases h c with rfl | rfl
    · exact hg
    · rcases h (g • a) with h1 | h1
      · exact h1
      · rw [← hg] at h1
        exact (smul_left_cancel g h1) ▸ hg
  obtain ⟨v, hv, -⟩ := hG α ⊤
    { isTree := ⟨SimpleGraph.connected_top, .of_card_le_two hcard⟩
      adj_smul := fun g _ _ h e => h (smul_left_cancel g e)
      commute := fun _ _ _ g k h1 _ h3 _ => hc g k (hfix h1) (hfix h3) }
  obtain ⟨g, k, hgk⟩ := hG.exists_not_commute
  exact hgk (hc g k (hfix (hv g)) (hfix (hv k)))

/-- An unsplit subgroup has two elements which commute with a given fibre of a larger subgroup, but
not with each other. -/
theorem IsUnsplit.exists_commute_isFibreOf {G : Type} [Group G] {K : Subgroup G} (hK : IsUnsplit K)
    {t : G} (ht : ∀ k ∈ K, k * t * k⁻¹ = t ∨ k * t * k⁻¹ = t⁻¹) :
    ∃ g ∈ K, ∃ k ∈ K, Commute g t ∧ Commute k t ∧ ¬ Commute g k := by
  let α := {x : G // x = t ∨ x = t⁻¹}
  let _ : MulAction K α :=
    { smul := fun k x => ⟨k * x.1 * (k : G)⁻¹, x.2.elim (fun h => by rw [h]; exact ht k k.2)
        fun h => (ht k k.2).symm.imp (fun h' => by rw [h, ← conj_inv, h', inv_inv])
          fun h' => by rw [h, ← conj_inv, h']⟩
      one_smul := fun x => Subtype.ext (show 1 * x.1 * 1⁻¹ = x.1 by group)
      mul_smul := fun g k x => Subtype.ext (show (g * k : G) * x.1 * (g * k : G)⁻¹ =
        g * (k * x.1 * (k : G)⁻¹) * (g : G)⁻¹ by group) }
  obtain ⟨g, k, hg, hk, hgk⟩ := hK.exists_not_commute_of_pair (a := (⟨t, .inl rfl⟩ : α))
    (b := ⟨t⁻¹, .inr rfl⟩) fun c => c.2.imp Subtype.ext Subtype.ext
  refine ⟨g, g.2, k, k.2, ?_, ?_, fun h => hgk (Subtype.ext h)⟩
  · exact mul_inv_eq_iff_eq_mul.1 (congrArg Subtype.val hg)
  · exact mul_inv_eq_iff_eq_mul.1 (congrArg Subtype.val hk)

/-- **A rigid piece contains the fibres of larger subgroups.** -/
theorem IsRigidPiece.isFibreOf {G : Type} [Group G] {K L : Subgroup G} (hK : IsRigidPiece K)
    (hKL : K ≤ L) {t : G} (ht : IsFibreOf t L) : IsFibreOf t K := by
  refine ⟨?_, fun k hk => ht.2 k (hKL hk)⟩
  let M := K ⊔ Subgroup.zpowers t
  have htM : t ∈ M := (le_sup_right : _ ≤ M) (Subgroup.mem_zpowers t)
  suffices h : IsUnsplit M from hK.2 h le_sup_left htM
  intro V _ T hT
  have hK' := IsUnsplit.congr hK.1 (Subgroup.subgroupOfEquivOfLe (le_sup_left : K ≤ M)).symm
  obtain ⟨v, hv, huniq⟩ := hK'.existsUnique_le_stabilizer hT
  refine ⟨v, fun g => ?_, fun w hw => huniq w fun g _ => hw g⟩
  -- the fibre fixes the vertex, as it moves it to one fixed by elements that do not commute
  let τ : M := ⟨t, htM⟩
  have hτ : τ • v = v := by
    obtain ⟨g, hg, k, hk, hgt, hkt, hgk⟩ := hK.1.exists_commute_isFibreOf fun k hk =>
      ht.2 k (hKL hk)
    have hc : ∀ x : M, (x : G) ∈ K → Commute (x : G) t → x • τ • v = τ • v := fun x hx hxt => by
      rw [smul_smul, show x * τ = τ * x from Subtype.ext hxt.eq, mul_smul]
      exact congrArg _ (hv hx)
    by_contra hne
    let g' : M := ⟨g, (le_sup_left : K ≤ M) hg⟩
    let k' : M := ⟨k, (le_sup_left : K ≤ M) hk⟩
    exact hgk (congrArg Subtype.val (Canon.TreeSplitting.commute_of_fix_two hT.isTree hT.adj_smul
      hT.commute hne (g := g') (k := k') (hc g' hg hgt) (hv hg) (hc k' hk hkt) (hv hk)).eq)
  have h : (⊤ : Subgroup M) ≤ stabilizer M v := by
    rw [← Subgroup.subgroupOf_self, Subgroup.subgroupOf_sup le_sup_left le_sup_right]
    refine sup_le hv fun k hk => ?_
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (Subgroup.mem_subgroupOf.1 hk)
    rw [show k = τ ^ n from Subtype.ext hn.symm]
    exact zpow_mem (mem_stabilizer_iff.2 hτ) n
  exact h (Subgroup.mem_top g)

section Vertex

variable {V : Type} [MulAction G V] {T : SimpleGraph V}

/-- An unsplit vertex group is a rigid piece. -/
theorem IsUnsplit.isRigidPiece_stabilizer (hT : IsCommutativeTree G T) {v : V}
    (hv : IsUnsplit (stabilizer G v)) : IsRigidPiece (stabilizer G v) :=
  ⟨hv, fun L hL hvL => by
    obtain ⟨w, hw, -⟩ := IsUnsplit.existsUnique_le_stabilizer hL hT
    exact ((hv.existsUnique_le_stabilizer hT).unique (hvL.trans hw) le_rfl) ▸ hw⟩

variable {G : Type} [Group G] [MulAction G V]

/-- **Solid pieces are vertex groups** when every vertex group is unsplit or has a fibre. -/
theorem IsSolidPiece.exists_eq_stabilizer (hT : IsCommutativeTree G T)
    (hV : ∀ v : V, IsUnsplit (stabilizer G v) ∨ ∃ t, t ≠ 1 ∧ IsFibreOf t (stabilizer G v))
    {K : Subgroup G} (hK : IsSolidPiece K) : ∃ v : V, K = stabilizer G v := by
  obtain ⟨v, hv, -⟩ := IsUnsplit.existsUnique_le_stabilizer hK.1.1 hT
  rcases hV v with h | ⟨t, ht1, ht⟩
  · exact ⟨v, hK.1.eq_of_le h hv⟩
  · exact absurd (hK.2 t (hK.1.isFibreOf hv ht)) ht1

end Vertex

end UniversalPairing
