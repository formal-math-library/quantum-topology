/-
Eventual values of a sequence of connections on the loops of a set.
-/
import Canon.Lemmas.LinkHomotopy.Colouring.PathValue
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Order.Filter.Germ.Basic

/-!
# Eventual values of a sequence of connections

Flat connections on open sets that finally contain every compact part of a set `T` send the loops
of `T` to germs of sequences, multiplicatively.  So loops that agree modulo a term of the lower
central series that is trivial in the group of values finally have equal values.

## Main result

* `LinkHomotopy.eventually_pathValue_eq`.
-/

open Set Filter
open scoped Topology unitInterval

noncomputable section

namespace LinkHomotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type*} [Group G]

/-- A term of the lower central series that is trivial in a group is trivial in the sequences of
that group. -/
theorem lowerCentralSeries_pi_eq_bot {ι : Type*} {q : ℕ}
    (h : (⊤ : Subgroup G).lowerCentralSeries q = ⊥) :
    (⊤ : Subgroup (ι → G)).lowerCentralSeries q = ⊥ := by
  refine eq_bot_iff.2 fun f hf => Subgroup.mem_bot.2 (funext fun i => ?_)
  have := Subgroup.mem_map_of_mem (Pi.evalMonoidHom (fun _ : ι => G) i) hf
  rw [Subgroup.map_lowerCentralSeries,
    Subgroup.map_top_of_surjective _ fun g => ⟨fun _ => g, rfl⟩, h, Subgroup.mem_bot] at this
  exact this

/-- **Loops congruent modulo a term of the lower central series that is trivial in `G` finally
have the same values.** -/
theorem eventually_pathValue_eq {U : ℕ → Set E} (hU : ∀ k, IsOpen (U k)) {c : ℕ → E → E → G}
    (hc : ∀ k, IsFlatOn (U k) (c k)) {T : Set E} (f : C(E, E))
    (hT : ∀ K ⊆ T, IsCompact K → ∀ᶠ k in atTop, f '' K ⊆ U k) {q : ℕ}
    (hq : (⊤ : Subgroup G).lowerCentralSeries q = ⊥) {x : T} (l l' : Path x x)
    (h : (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)))⁻¹ *
        MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l')) ∈
      (⊤ : Subgroup (FundamentalGroup T x)ᵐᵒᵖ).lowerCentralSeries q) :
    ∀ᶠ k in atTop, pathValue (c k) _ _ ((l.map continuous_subtype_val).map f.continuous) =
      pathValue (c k) _ _ ((l'.map continuous_subtype_val).map f.continuous) := by
  classical
  let V : Path x x → Germ (atTop : Filter ℕ) G := fun γ =>
    ↑fun k => pathValue (c k) _ _ ((γ.map continuous_subtype_val).map f.continuous)
  have hrange : ∀ {Z : Type} [TopologicalSpace Z] [CompactSpace Z] (g : Z → T),
      Continuous g → ∀ᶠ k in atTop, ∀ z, f (g z) ∈ U k := fun {Z} _ _ g hg => by
    refine (hT (range fun z => (g z : E)) (range_subset_iff.2 fun z => (g z).2)
      (isCompact_range (continuous_subtype_val.comp hg))).mono fun k hk z => hk ⟨_, ⟨z, rfl⟩, rfl⟩
  let W : Path.Homotopic.Quotient x x → Germ (atTop : Filter ℕ) G :=
    Quotient.lift V fun γ γ' ⟨F⟩ => Germ.coe_eq.2 <| by
      filter_upwards [hrange F F.continuous] with k hk
      refine ((hc k).isCocycleOn_pathValue (hU k)).2 _ _ (fun t => ?_) (fun t => ?_) ?_
      · simpa using hk (0, t)
      · simpa using hk (1, t)
      · exact ⟨⟨⟨⟨fun z => ⟨f (F z), hk z⟩,
            (f.continuous.comp (continuous_subtype_val.comp F.continuous)).subtype_mk _⟩,
          fun t => Subtype.ext (by simp), fun t => Subtype.ext (by simp)⟩,
          fun t z hz => by
            rcases hz with rfl | rfl <;> exact Subtype.ext (by simp)⟩⟩
  have htrans : ∀ γ γ' : Path x x, W (Path.Homotopic.Quotient.mk (γ.trans γ')) =
      W (Path.Homotopic.Quotient.mk γ) * W (Path.Homotopic.Quotient.mk γ') := fun γ γ' => by
    show V _ = V γ * V γ'
    simp only [V, ← Germ.coe_mul]
    refine Germ.coe_eq.2 ?_
    filter_upwards [hrange γ γ.continuous, hrange γ' γ'.continuous] with k hk hk'
    rw [Pi.mul_apply, Path.map_trans, Path.map_trans]
    exact ((hc k).isCocycleOn_pathValue (hU k)).1 _ _ hk hk'
  let Φ : (FundamentalGroup T x)ᵐᵒᵖ →* Germ (atTop : Filter ℕ) G :=
    MonoidHom.mk' (fun y => W (FundamentalGroup.toPath y.unop)) fun y z => by
      obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath y.unop)
      obtain ⟨γ', hγ'⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath z.unop)
      rw [← hγ, ← hγ', ← htrans, MulOpposite.unop_mul, Path.Homotopic.Quotient.mk_trans, hγ, hγ']
      rfl
  have hbot : (⊤ : Subgroup (Germ (atTop : Filter ℕ) G)).lowerCentralSeries q = ⊥ := by
    rw [← Subgroup.map_top_of_surjective (Germ.coeMulHom (atTop : Filter ℕ) (M := G))
        (Quotient.mk_surjective), ← Subgroup.map_lowerCentralSeries,
      lowerCentralSeries_pi_eq_bot hq, Subgroup.map_bot]
  have hmem := Subgroup.mem_map_of_mem Φ h
  rw [Subgroup.map_lowerCentralSeries] at hmem
  have : Φ _ ∈ (⊤ : Subgroup (Germ (atTop : Filter ℕ) G)).lowerCentralSeries q :=
    Subgroup.lowerCentralSeries_mono q le_top hmem
  rw [hbot] at this
  rw [Subgroup.mem_bot, map_mul, map_inv, inv_mul_eq_one] at this
  exact Germ.coe_eq.1 this

end LinkHomotopy

end
