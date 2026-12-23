import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.ChainSystems
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Twists.Relators
import Canon.Surface.Wajnryb.Proofs.ChainsBasic
import Canon.Surface.Wajnryb.Proofs.Push.Complete

/-!
# The presentation from completeness

Modulo the normal closure of the relators of genus three and more the generators satisfy
Wajnryb's relations, the braid relators being those of Humphries' configuration. So twists that
satisfy the relations, generate and are complete present the mapping class group.

## Main results

* `FurtherProofs.DInvariant.Surface.Wajnryb.relations_of_relators`
* `FurtherProofs.DInvariant.Surface.Wajnryb.isPresentation_of_isComplete`
-/

open FreeGroup (of)

open Set

open scoped Manifold ContDiff commutatorElement

noncomputable section

namespace FurtherProofs.DInvariant.Surface.Wajnryb

open _root_.Surface _root_.Surface.Wajnryb

variable {g : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] {c : ℕ → Set X} {d N : Set X}

/-- The generator with a given label. -/
def generator (g : ℕ) (i : ℕ) : FreeGroup (Fin (2 * g + 1)) := of (Fin.ofNat _ i)

/-- The three relators that are not braid relators. -/
def extraRelators (g : ℕ) : Set (FreeGroup (Fin (2 * g + 1))) :=
  {(generator g 1 * generator g 2 * generator g 3) ^ 4 *
      (generator g 0 * otherWord (generator g))⁻¹,
    generator g 0 * lanternWord (generator g) 1 * lanternWord (generator g) 0 *
      (generator g 1 * generator g 3 * generator g 5 * lanternWord (generator g) 2)⁻¹,
    ⁅hyperWord g (generator g), holesWord (generator g) g⁆}

/-- A label up to `2 g` is its own residue. -/
theorem val_ofNat {i : ℕ} (hi : i ≤ 2 * g) : ((Fin.ofNat (2 * g + 1) i : Fin _) : ℕ) = i :=
  Nat.mod_eq_of_lt (by omega)

/-- A group in which the relators hold has the relations. -/
theorem relations_of_relators (hg : 3 ≤ g) (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1))
    (hN : IsWajnrybNeighbourhood g c d N) {Q : Type*} [Group Q]
    (f : FreeGroup (Fin (2 * g + 1)) →* Q)
    (hf : braidRelators (fun i : Fin (2 * g + 1) => c i) ∪ extraRelators g ⊆ f.ker) :
    Relations g fun i => f (generator g i) := by
  have hker : ∀ r ∈ braidRelators (fun i : Fin (2 * g + 1) => c i) ∪ extraRelators g, f r = 1 :=
    fun r hr => hf hr
  have hne : ∀ {i j : ℕ}, i ≤ 2 * g → j ≤ 2 * g → i ≠ j →
      (Fin.ofNat (2 * g + 1) i) ≠ Fin.ofNat (2 * g + 1) j := fun hi hj h e => h <| by
    rw [← val_ofNat hi, ← val_ofNat hj, e]
  have hcomm : ∀ {i j : ℕ}, i ≤ 2 * g → j ≤ 2 * g → i ≠ j → Disjoint (c i) (c j) →
      Commute (f (generator g i)) (f (generator g j)) := fun {i j} hi hj h hd => by
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    exact hker _ (.inl ⟨_, _, hne hi hj h, .inl ⟨by simp only [val_ofNat hi, val_ofNat hj, hd],
      rfl⟩⟩)
  have hbraid : ∀ {i j : ℕ}, i ≤ 2 * g → j ≤ 2 * g → i ≠ j → CrossOnce (c i) (c j) →
      f (generator g i) * f (generator g j) * f (generator g i) =
        f (generator g j) * f (generator g i) * f (generator g j) := fun {i j} hi hj h hx => by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← mul_inv_eq_one, ← map_inv, ← map_mul]
    exact hker _ (.inl ⟨_, _, hne hi hj h, .inr ⟨by simp only [val_ofNat hi, val_ofNat hj, hx],
      rfl⟩⟩)
  exact
  { three_le := hg
    braid := fun i hi hi' => hbraid (by omega) hi' (by omega) (crossOnce_chain hc hi hi')
    comm := fun i j hi hij hj => hcomm (by omega) hj (by omega)
      (disjoint_chain hc hi (by omega) (by omega) hj (by omega))
    braid_zero := hbraid (Nat.zero_le _) (by omega) (by omega) hN.crossOnce_zero
    comm_zero := fun i hi hi4 hig => hcomm (Nat.zero_le _) hig (by omega)
      (hN.disjoint_zero (by omega) hi4 hig)
    chain := by
      show _ = f (generator g 0) * otherWord (f ∘ generator g)
      rw [← map_otherWord, ← map_mul, ← map_mul, ← map_mul, ← map_pow, ← mul_inv_eq_one,
        ← map_inv, ← map_mul]
      exact hker _ (.inr (.inl rfl))
    lantern := by
      show f (generator g 0) * lanternWord (f ∘ generator g) 1 * lanternWord (f ∘ generator g) 0 =
        f (generator g 1) * f (generator g 3) * f (generator g 5) *
          lanternWord (f ∘ generator g) 2
      simp only [← map_lanternWord, ← map_mul]
      rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
      exact hker _ (.inr (.inr (.inl rfl)))
    hyper := by
      show Commute (hyperWord g (f ∘ generator g)) (holesWord (f ∘ generator g) g)
      rw [← map_hyperWord, ← map_holesWord, ← commutatorElement_eq_one_iff_commute,
        ← map_commutatorElement]
      exact hker _ (.inr (.inr (.inr rfl))) }

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S]

/-- **The presentation.** Twists that satisfy the relations, generate and are complete present
the mapping class group. -/
theorem isPresentation_of_isComplete (Sg : ClosedOriented S g) (hg : 3 ≤ g) {c : ℕ → Set S}
    {d N : Set S} (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1))
    (hN : IsWajnrybNeighbourhood g c d N)
    {T : Fin (2 * g + 1) → HomeoMod Sg.orientation (∅ : Set S)}
    (hT : ∀ i : Fin (2 * g + 1), IsLeftDehnTwist Sg.orientation (c i) (T i))
    (hR : Relations g fun i => T (Fin.ofNat _ i))
    (htop : Subgroup.closure (Set.range T) = ⊤)
    (hcomp : Wajnryb.IsComplete g fun i => T (Fin.ofNat _ i)) :
    (FreeGroup.lift T).IsPresentation
      (braidRelators (fun i : Fin (2 * g + 1) => c i) ∪ extraRelators g) := by
  have := Sg.isOfType.compactSpace
  have hsimple : ∀ i : Fin (2 * g + 1), IsSimpleClosedCurve (c i) := fun i => by
    by_cases h0 : (i : ℕ) = 0
    · exact h0 ▸ hN.isSimpleClosedCurve_fst
    · have := i.isLt
      exact isSimpleClosedCurve_chain hc (by omega) (by omega)
  refine ⟨MonoidHom.range_eq_top.1 (by rw [FreeGroup.range_lift_eq_closure, htop]),
    le_antisymm (fun u hu => ?_) (Subgroup.normalClosure_le_normal (union_subset
      (braidRelators_subset_ker hsimple fun i => by rw [FreeGroup.lift_apply_of]; exact hT i)
      ?_))⟩
  · set n := Subgroup.normalClosure
      (braidRelators (fun i : Fin (2 * g + 1) => c i) ∪ extraRelators g)
    have hmk : FreeGroup.lift (fun i : Fin (2 * g + 1) => QuotientGroup.mk' n (generator g i)) =
        QuotientGroup.mk' n := FreeGroup.ext_hom _ _ fun i => by
      rw [FreeGroup.lift_apply_of, generator, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
    have h := hcomp (Q := FreeGroup (Fin (2 * g + 1)) ⧸ n)
      (fun i => QuotientGroup.mk' n (generator g i)) ((hasRelations_iff hg).2
        (relations_of_relators hg hc hN (QuotientGroup.mk' n)
          ((QuotientGroup.ker_mk' n).symm ▸ Subgroup.subset_normalClosure)))
      u (by simpa [Fin.ofNat_eq_cast, Fin.cast_val_eq_self] using hu)
    rw [hmk] at h
    exact (QuotientGroup.eq_one_iff u).1 h
  · have e : (fun i => T (Fin.ofNat _ i)) = FreeGroup.lift T ∘ generator g :=
      funext fun i => (FreeGroup.lift_apply_of).symm
    rw [e] at hR
    rintro r (rfl | rfl | rfl) <;> rw [SetLike.mem_coe, MonoidHom.mem_ker]
    · rw [map_mul, map_inv, map_mul, map_pow, map_mul, map_mul, map_otherWord, mul_inv_eq_one]
      exact hR.chain
    · rw [map_mul, map_inv, mul_inv_eq_one]
      simp only [map_mul, map_lanternWord]
      exact hR.lantern
    · rw [map_commutatorElement, commutatorElement_eq_one_iff_commute, map_hyperWord,
        map_holesWord]
      exact hR.hyper

end FurtherProofs.DInvariant.Surface.Wajnryb
