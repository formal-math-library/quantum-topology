/-
Examples and properties of amenable groups.
-/
import Canon.Lemmas.Links2.InvariantMean.Measure
import Canon.Lemmas.SingularHomology.Bounded.GroupMean
import Mathlib.GroupTheory.FreeGroup.Orbit

/-!
# Amenable groups

## Main results

* `Published2.IsAmenable.of_surjective`, `Published2.IsAmenable.of_injective`,
  `Published2.IsAmenable.prod`: quotients, subgroups and products of amenable groups are amenable.
* `Published2.isAmenable_of_finite`, `Published2.isAmenable_of_commGroup`: finite groups and
  commutative groups are amenable.
* `Published2.not_isAmenable_freeGroup`: a free group with two free generators is not amenable.
-/

open scoped ENNReal lp ComplexOrder Pointwise

namespace Published2

variable {Γ Δ : Type*} [Group Γ] [Group Δ]

/-- The composite of bounded functions with a map. -/
noncomputable def pullback {α β : Type*} (φ : α → β) : ℓ^∞(β, ℂ) →ₗ[ℂ] ℓ^∞(α, ℂ) where
  toFun f := boundedFunction (fun x => f (φ x)) ‖f‖ fun x => norm_apply_le f (φ x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem pullback_apply {α β : Type*} (φ : α → β) (f : ℓ^∞(β, ℂ)) (x : α) :
    pullback φ f x = f (φ x) :=
  rfl

/-- A map `s` from an amenable group `Γ` to a group `Δ` that commutes with enough translations gives
an invariant mean on `Δ`. -/
theorem IsAmenable.of_map (hΓ : IsAmenable Γ) (s : Γ → Δ)
    (hs : ∀ d : Δ, ∃ g : Γ, ∀ x, s (g * x) = d * s x) : IsAmenable Δ := by
  obtain ⟨m, hm⟩ := hΓ
  refine ⟨m ∘ₗ pullback s, fun f hf => hm.nonneg _ fun x => hf (s x), hm.map_one,
    fun d f f' h => ?_⟩
  obtain ⟨g, hg⟩ := hs d
  exact hm.map_translate g _ _ fun x => (h (s x)).trans (by rw [pullback_apply, hg])

/-- Quotients of amenable groups are amenable. -/
theorem IsAmenable.of_surjective (hΓ : IsAmenable Γ) (φ : Γ →* Δ) (hφ : Function.Surjective φ) :
    IsAmenable Δ :=
  hΓ.of_map φ fun d => (hφ d).imp fun g hg x => by rw [map_mul, hg]

/-- An isomorphism preserves amenability. -/
theorem isAmenable_congr (e : Γ ≃* Δ) : IsAmenable Γ ↔ IsAmenable Δ :=
  ⟨fun h => h.of_surjective e.toMonoidHom e.surjective,
    fun h => h.of_surjective e.symm.toMonoidHom e.symm.surjective⟩

/-- Subgroups of amenable groups are amenable. -/
theorem IsAmenable.of_injective (hΓ : IsAmenable Γ) (φ : Δ →* Γ) (hφ : Function.Injective φ) :
    IsAmenable Δ := by
  have key (x : Γ) : ∃ d : Δ,
      φ d = x * (Quotient.out (Quotient.mk (QuotientGroup.rightRel φ.range) x))⁻¹ :=
    QuotientGroup.rightRel_apply.1 (Quotient.mk_out (s := QuotientGroup.rightRel φ.range) x)
  choose s hs using key
  refine hΓ.of_map s fun d => ⟨φ d, fun x => hφ ?_⟩
  have e : Quotient.mk (QuotientGroup.rightRel φ.range) (φ d * x) =
      Quotient.mk (QuotientGroup.rightRel φ.range) x :=
    Quotient.sound (QuotientGroup.rightRel_apply.2 ⟨d⁻¹, by simp⟩)
  rw [map_mul, hs, hs, e, mul_assoc]

/-- Products of amenable groups are amenable. -/
theorem IsAmenable.prod (hΓ : IsAmenable Γ) (hΔ : IsAmenable Δ) : IsAmenable (Γ × Δ) := by
  obtain ⟨m, hm⟩ := hΓ
  obtain ⟨n, hn⟩ := hΔ
  -- the mean over the second factor, as a function of the first
  let N : ℓ^∞(Γ × Δ, ℂ) →ₗ[ℂ] ℓ^∞(Γ, ℂ) :=
    { toFun f := boundedFunction (fun x => n (pullback (fun y => (x, y)) f)) ‖f‖ fun x =>
        (hn.norm_map_le _).trans (lp.norm_le_of_forall_le (norm_nonneg _) fun y =>
          norm_apply_le f (x, y))
      map_add' f g := by
        ext x
        change n (pullback _ (f + g)) = n _ + n _
        rw [map_add, map_add]
      map_smul' c f := by
        ext x
        change n (pullback _ (c • f)) = c * n _
        rw [map_smul, map_smul, smul_eq_mul] }
  refine ⟨m ∘ₗ N, fun f hf => hm.nonneg _ fun x => hn.nonneg _ fun y => hf (x, y), ?_,
    fun g f f' h => hm.map_translate g.1 _ _ fun x => hn.map_translate g.2 _ _ fun y => h (x, y)⟩
  have : N 1 = 1 := by
    ext x
    exact hn.map_one
  rw [LinearMap.comp_apply, this, hm.map_one]

/-- Finite groups are amenable. -/
theorem isAmenable_of_finite [Finite Γ] : IsAmenable Γ := by
  let _ : MeasurableSpace Γ := ⊤
  have : MeasurableSingletonClass Γ := ⟨fun _ => trivial⟩
  exact isAmenable_of_isFoelner (l := (⊤ : Filter Unit)) .univ_of_isFiniteMeasure

/-- Commutative groups are amenable. -/
theorem isAmenable_of_commGroup {A : Type*} [CommGroup A] : IsAmenable A := by
  obtain ⟨L, h1, h2, h3, h4⟩ := SingularSubdivision.hasInvariantMean_of_commGroup (G := A)
  exact .of_real L h1 h2 h3 h4

/-- A free group with two free generators is not amenable: it is covered by translates of the words
that start with a letter or its inverse, for each of the two generators. -/
theorem not_isAmenable_freeGroup {α : Type*} [Nontrivial α] : ¬ IsAmenable (FreeGroup α) := by
  classical
  intro h
  obtain ⟨μ, h1, h2, h3⟩ := h.exists_measure
  have hmono {S T : Set (FreeGroup α)} (hST : S ⊆ T) : μ S ≤ μ T := by
    rw [← Set.union_sdiff_cancel hST, h2 _ _ Set.disjoint_sdiff_right]
    exact le_self_add
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let W (w : α × Bool) : Set (FreeGroup α) := FreeGroup.startsWith w
  have hW (c : α) : 1 ≤ μ (W (c, true) ∪ W (c, false)) := by
    have hc : Set.univ \ W (c, false) ⊆ (FreeGroup.mk [(c, true)])⁻¹ • W (c, true) := fun g hg =>
      Set.mem_inv_smul_set_iff.2 (FreeGroup.startsWith_mk_mul g hg.2)
    rw [← h1, ← Set.union_sdiff_cancel (Set.subset_univ (W (c, false))),
      h2 _ _ Set.disjoint_sdiff_right, h2 _ _ (FreeGroup.startsWith.disjoint_iff_ne.2 (by simp)),
      add_comm]
    gcongr
    exact (hmono hc).trans_eq (h3 _ _)
  have hd : Disjoint (W (a, true) ∪ W (a, false)) (W (b, true) ∪ W (b, false)) := by
    simp only [Set.disjoint_union_left, Set.disjoint_union_right, W,
      FreeGroup.startsWith.disjoint_iff_ne]
    simp [hab]
  have h := (add_le_add (hW a) (hW b)).trans
    ((h2 _ _ hd).symm.trans_le ((hmono (Set.subset_univ _)).trans_eq h1))
  norm_num at h

end Published2
