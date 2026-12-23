/-
The charts of the obstruction theory at the fixed maps cover the space of stable maps.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.CompactSpace
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.Fibre
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.OfMaps

/-!
# The charts of the obstruction theory cover the space of stable maps

The multiplicative group moves every stable map to the sphere towards the maps that it fixes.  So an
invariant open set that contains the fixed maps is the whole space.  In particular the charts of an
obstruction theory at the fixed maps cover the whole space of stable maps.

## Main results

* `GromovWitten.FixedMaps.exists_forall_mem_of_range_subset`
* `GromovWitten.FixedMaps.exists_forall_mem_range_toSpace`
-/

open Filter GromovWitten.TorusKnotBrane Set StableMappingClass.Recon Topology

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroFormAction

/-- The multiplicative group moves every divisor on the sphere towards a fixed one. -/
theorem FormSpace.exists_forall_exists_smul_mem {r : ℕ} (x : FormSpace r) :
    ∃ j, ∀ N ∈ 𝓝 (point j), ∃ t : Unit → ℂˣ, t • x ∈ N := by
  obtain ⟨a, rfl⟩ := isOpenQuotientMap_mk.surjective x
  obtain ⟨j, hj, hmin⟩ := exists_minimal_of_wellFoundedLT (fun j => a.1 j ≠ 0)
    (Function.ne_iff.1 a.2)
  have h0 (i) (h : i < j) : a.1 i = 0 := not_imp_comm.1 (hmin (y := i)) fun h' => (h' h.le).not_gt h
  let b (u : ℂ) : NonzeroForm r := ⟨fun i => u ^ ((i : ℕ) - j) * a.1 i, fun h => hj (by
    simpa using congrFun h j)⟩
  have hb : Continuous fun u => mk (b u) := mk.continuous.comp (by fun_prop)
  have hbj : mk (b 0) = point j := by
    refine mk_eq_mk_iff.2 ⟨Units.mk0 (a.1 j) hj, Subtype.ext (funext fun i => ?_)⟩
    rcases lt_trichotomy i j with h | rfl | h
    · simp [b, NonzeroForm.smul_val, h.ne, h0 i h]
    · simp [b, NonzeroForm.smul_val, Units.smul_def]
    · simp [b, NonzeroForm.smul_val, h.ne', Nat.sub_ne_zero_of_lt h]
  refine ⟨j, fun N hN => ?_⟩
  obtain ⟨u, hu, hu0 : u ≠ 0⟩ := ((((hb.tendsto 0).eventually (hbj ▸ hN)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ))).exists
  refine ⟨fun _ => (Units.mk0 u hu0)⁻¹, mem_of_eq_of_mem ?_ hu⟩
  refine (smul_mk (fun _ => (Units.mk0 u hu0)⁻¹, (Units.mk0 u hu0)⁻¹ ^ (j : ℕ)) a).trans
    (congrArg mk (Subtype.ext (funext fun i => ?_)))
  rcases lt_or_ge i j with h | h
  · simp [b, NonzeroForm.smul_val, h0 i h]
  · simp [b, NonzeroForm.smul_val, Units.smul_def, pow_sub₀ u hu0 h, mul_comm]

namespace FixedMaps

attribute [local instance] nonzeroSeqAction

variable {g d : ℕ}

/-- **Every stable map moves towards fixed maps with one graph**: it lies in all invariant open sets
that contain the fixed maps with this graph. -/
theorem exists_forall_mem_of_range_subset (hd : 0 < d) (x : StableMap.SmallModuli g 0 d) :
    ∃ (a b e : ℕ) (Γ : FixedGraph g d 0 a b e), ∀ U : Set (StableMap.SmallModuli g 0 d), IsOpen U →
      (∀ t : Unit → ℂˣ, ∀ y ∈ U, t • y ∈ U) → range (graphMap hd Γ) ⊆ U → x ∈ U := by
  by_contra! h
  choose U hU hUt hΓ hx using h
  have hr : 2 * g + 2 * d - 2 + 2 = 2 * g + 2 * d := by omega
  have := StableMap.compactSpace_stableMaps (g := g) (n := 0) hd
  obtain ⟨j, hj⟩ := FormSpace.exists_forall_exists_smul_mem (branchMap hd hr x)
  obtain ⟨s, -, -, hs⟩ := exists_finset_graphs hd hr j
  have hV : IsOpen (⋃ Γ ∈ s, U _ _ _ Γ.graph) := isOpen_biUnion fun _ _ => hU ..
  obtain ⟨t, ht⟩ := hj (branchMap hd hr '' (⋃ Γ ∈ s, U _ _ _ Γ.graph)ᶜ)ᶜ <|
    (hV.isClosed_compl.isCompact.image (branchMap hd hr).continuous).isClosed.isOpen_compl.mem_nhds
      fun ⟨y, hy, hyj⟩ => hy ((hs.superset.trans (iUnion₂_mono fun _ _ => hΓ ..)) hyj)
  obtain ⟨Γ, -, h⟩ := mem_iUnion₂.1 (by_contra fun h => ht ⟨_, h, branchMap_smul hd hr t x⟩)
  exact hx _ _ _ Γ.graph (inv_smul_smul t x ▸ hUt _ _ _ _ t⁻¹ _ h)

/-- **The charts cover the whole space of stable maps**: for every map there is a graph such that
all charts at the fixed maps with this graph contain the map. -/
theorem exists_forall_mem_range_toSpace (hd : 0 < d) (x : StableMap.SmallModuli g 0 d) :
    ∃ (a b e : ℕ) (Γ : FixedGraph g d 0 a b e), ∀ K : GraphObstructionChart hd Γ,
      x ∈ range K.toSpace := by
  obtain ⟨a, b, e, Γ, h⟩ := exists_forall_mem_of_range_subset hd x
  refine ⟨a, b, e, Γ, fun K => h _ K.isOpenMap_toSpace.isOpen_range ?_ ?_⟩
  · rintro t _ ⟨y, rfl⟩
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (t ()).1 K.power_pos
    have hu0 : u ≠ 0 := fun h => (t ()).ne_zero (by rw [← hu, h, zero_pow K.power_pos.ne'])
    exact ⟨_, (K.toSpace_smul (fun _ => Units.mk0 u hu0) y).trans
      (congrArg (· • K.toSpace y) (funext fun _ => Units.ext hu))⟩
  · rintro _ ⟨y, rfl⟩
    refine ⟨_, (K.toSpace_zero (fun i => y (.inl i), fun i => y (.inr i))).trans
      (congrArg (graphMap hd Γ) (funext fun v => ?_))⟩
    cases v <;> rfl

end FixedMaps

end GromovWitten
